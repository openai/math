module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelMemoryData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelMemoryCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Spectral memory at a station

We prove `Good.memory`. Here we combine it with the asymptotic
calculus to get full low-history bounds and the input to the
regularity upgrade (see `Retained.history`).

To see the rates:

* By `via_depth`, it suffices to bound the unstable projection on
  the seam just before each time of interest, provided the forcing
  fits the chosen geometric progression (flat, or slow decay).
* `back` does this via backward propagation from a reference seam,
  assuming only a flat estimate on the force.
* Thus `slow` gives bounds with controlled past growth (knowing
  the unstable bound at one seam); `cold` additionally gets future
  decay, given the ultimate unstable cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

noncomputable section

open Kernel Veil ER Set Tail Wedge Aug

variable {c : Source.Config} {s : Station c}

/-- From full-level estimates to the upgrade API on any deck.
Stated for ready configs and good stations like the estimates themselves;
this implication needs neither assumption. -/
public theorem Retained.history [c.Ready] (_hs : s.Good) {G} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)}
    {f : ℋ TenF} {x : ℋ (Run c ℝ)}
    (h : s.Retained G I w true f x) (D : Drum) :
    History G D s.orbit I w (.ofForce f) x := /-impl-/ by
  have hf (y : ℋ (X 3)) : ¬ Ev (y ∈ tsupport (0 : Source.Profile)) := by
    rw [← Ev.not_iff]
    evt []
    simp
  exact {
    past := h.past
    lin := h.lin.mono fun h => h.mono (subset_univ _)
    speed := by evt []; rfl
    profile := fun _ _ _ => .zero
    contained := ⟨fun _ hy => (hf _ hy).elim, fun _ hy => (hf _ hy).elim⟩
    valid := by evt []; exact Source.Valid.zero
    fits := by evt []; change FitsLow D (0 : Source.Profile); simp [FitsLow]
    slots := h.slots
    g := h.g
    snap := h.snap
  }

variable {G : Gauge}

namespace frostWeight

public theorem exp_compare {a b : ℋ ℝ} (r : ℝ) (h : Ev (a ≤ r + b)) :
    G.Dom (Real.exp a) (Real.exp b) := /-impl-/ by
  apply Gauge.Dom.of_const (C := Real.exp r)
  evt [h]
  rw [abs_of_pos (Real.exp_pos _), Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr h

public theorem warm {η : ℝ} (he : 0 < η) (T : ℝ) {t τ : ℋ ℝ}
    (ht : Ev (t < T + τ)) : G.Dom (1 : ℋ ℝ) (frostWeight η τ t) := /-impl-/ by
  have h : Ev (0 ≤ η*T + -η*(t-τ)) := by
    evt [ht]
    linear_combination η * ht.le
  simpa only [Real.exp_zero, frostWeight] using exp_compare (G := G) _ h

public theorem envelope {η ε : ℝ} (h : η ≤ ε) {I : ℋ (Set ℝ)} (τ : ℋ ℝ) :
    Envelope G ε I (frostWeight η τ) := /-impl-/ by
  constructor
  · evt []; exact fun _ _ => (Real.exp_pos _).le
  · intro u t hut
    apply Gauge.Dom.of_le
    evt [hut]
    rw [frostWeight, frostWeight, ← Real.exp_add, abs_of_pos (Real.exp_pos _),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linear_combination mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hut.1)

end frostWeight

-- begin internal

section
open Aug.Play frostWeight

/-! ## Pointwise bounds suffice -/

variable {high : Bool}
local notation "d" => (Play.depth c high)

theorem below {E : Type} [Norm E] {y : ℋ E} {a b : ℋ ℝ}
    (h : G.Dom a b) (e : Ev (‖y‖ ≤ a)) : G.Dom y b :=
  h.mono_left (e.mono fun he => he.trans (le_abs_self _))

theorem moment_sym {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {y : ℋ E} {a b : ℋ ℝ} {n : ℕ}
    (h : G.Dom a b)
    (e : Ev (CAt n f y ∧ ∀ w : List ι, w.length ≤ n → ‖pds w f y‖ ≤ a)) :
    G.Sym n f y 1 b := by
  refine ⟨fun m hm => e.mono fun he => he.1.of_le (by exact_mod_cast hm), fun w hw _ => ?_⟩
  have hw : w.length ≤ n := by exact_mod_cast hw
  have hp (w : List ι) : (w.map (1 : ι → ℝ)).prod = 1 := List.prod_map_one
  simpa only [hp, mul_one] using below h (y := pds w f y) (e.mono fun he => he.2 w hw)

variable {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {f : ℋ TenF} {x : ℋ (Run c ℝ)}

theorem moments (hp : Ev (Past I)) (hx : Ev (s.orbit.Lin univ (.ofForce f) x))
    (hm : ∀ t : ℋ ℝ, Ev (t ∈ I) → ∃ R : ℋ ℝ, G.Dom R (w t) ∧ Ev (Moment s.orbit d x t R)) :
    s.Retained G I w high f x := by
  refine ⟨⟨hp, hx, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨R, hr, h⟩ := hm t ht
    apply moment_sym hr
    evt [hx, h]
    exact ⟨hx.reg.slots _ (mem_univ _), h.slots⟩
  · intro y hy
    obtain ⟨R, hr, h⟩ := hm (y 0) (hy.mono fun h => ((Charts.lab _).mp h).2)
    apply moment_sym hr
    evt [hx, h, hy]
    exact ⟨hx.reg.g _ (lab_mono (subset_univ _) hy), h.g _ ((Charts.lab _).mp hy).1 rfl⟩
  · intro t ht
    obtain ⟨R, hr, h⟩ := hm t ht
    refine ⟨_, h.mono (fun h => ⟨h.reads.agree, h.reads.has⟩), below hr ?_⟩
    evt [h]
    rw [Real.norm_of_nonneg (HScale.norm_nonneg ..)]
    exact h.state.norm_le

/-! ## Reduction to unstable estimates -/

variable [c.Ready] {M : ℋ ℝ}

theorem past_open {a : ℋ ℝ} : Ev (Past (Iio a)) := by
  evt []
  exact ⟨isOpen_Iio, isLowerSet_Iio _⟩

theorem past_all : Ev (Past univ) := by
  evt []
  exact ⟨isOpen_univ, fun _ _ _ _ => mem_univ _⟩

variable (h : s.orbit.Host)
include h

theorem Payable.seed (hf : Payable c G high f) :
    ∃ M : ℋ ℝ, G.Dom M 1 ∧ Ev (s.orbit.Seed high f (s.orbit.ret f) M) := by
  obtain ⟨M, hm, hb⟩ := hf.bd
  exact ⟨M, hm, (hf.ret.and hb).mono (fun ⟨hr, hb⟩ => h.ret_seed hr hb)⟩

omit [c.Ready] in
theorem via_depth (hp : Ev (Past I)) (hs : Ev (s.orbit.Seed high f x M))
    {v} (hd : s.orbit.DepthBound high v)
    (m : ℋ (ℤ → ℝ))
    (hm : Ev ((∀ i, m (i+1) = v * m i) ∧ (∀ i, s.orbit.Allows high f i (m i))))
    (cost : ∀ (t : ℋ ℝ) (i : ℋ ℤ), Ev (t ∈ I) → Ev (t-i*s.L ∈ s.orbit.block) →
      G.Dom (m i) (w t) ∧ G.Dom (s.orbit.seamU x i) (w t)) :
    s.Retained G I w high f x := by
  obtain ⟨A, B, hd⟩ := hd
  refine moments hp (hs.mono fun h => h.lin) fun t ht => ?_
  obtain ⟨i, hi⟩ : ∃ i : ℋ ℤ, Ev (t-i*s.L ∈ s.orbit.block) := by
    refine Ev.exists_iff.mp (show Ev (∃ i : ℤ, t-i*s.L ∈ s.orbit.block) from ?_)
    evt []
    obtain ⟨i, hi, hi'⟩ := h.floor_time t
    exact ⟨i, hi.le, hi'⟩
  obtain ⟨a, b⟩ := cost t i ht hi
  refine ⟨_, (a.const_mul A).add (b.norm.const_mul B), ?_⟩
  evt [hs, hm, hi]
  exact hd hs _ hm.1 hm.2 i _ le_rfl _ hi

theorem via_flat (hp : Ev (Past I))
    (hs : Ev (s.orbit.Seed high f x M))
    (cost : ∀ (t : ℋ ℝ) (i : ℋ ℤ), Ev (t ∈ I) → Ev (t-i*s.L ∈ s.orbit.block) →
      G.Dom M (w t) ∧ G.Dom (s.orbit.seamU x i) (w t)) :
    s.Retained G I w high f x := by
  refine via_depth h hp hs h.depth_flat (fun _ => M) ?_ cost
  evt [hs]
  exact ⟨fun _ => (one_mul _).symm, fun _ => .of_cost hs.force⟩

/-! ## The unstable coordinate in exponential weight -/

theorem back {η : ℝ} (he : 0 < η) (R : ℝ)
    (hs : Ev (s.orbit.Seed high f x M)) (hm : G.Dom M 1)
    {i j : ℋ ℤ} (hij : Ev (i ≤ j)) (hj : G.Dom (s.orbit.seamU x j) 1)
    {t τ : ℋ ℝ} (hi : Ev (t-i*s.L ∈ s.orbit.block)) (hr : Ev (j*s.L ≤ τ + R)) :
    G.Dom (s.orbit.seamU x i) (frostWeight η τ t) := by
  have hl : 0 < s.L := h.stage.pos
  obtain ⟨K, hK⟩ := h.seam_back (mul_pos he hl)
  have hw : G.Dom (Real.exp (η*s.L*(j-i))) (frostWeight η τ t) := by
    apply exp_compare (η*(R+s.L))
    evt [hi, hr]
    have hi' : t-i*s.L ≤ s.L := hi.2
    linear_combination η * hr + η * hi'
  have cst := (hm.add hj.norm).mul_real hw
  simp only [one_mul] at cst
  apply below (cst.const_mul K)
  evt [hij, hs]
  exact hK hs _ _ hij

theorem few (hs : Ev (s.orbit.Seed high f x M)) (hm : G.Dom M 1)
    {i : ℋ ℤ} (hi : G.Dom (s.orbit.seamU x i) 1) (n : ℕ) :
    G.Dom (s.orbit.seamU x (i+n)) 1 := by
  obtain ⟨K, hK⟩ := h.kick_span n
  apply below ((hm.add hi.norm).const_mul K)
  evt [hs]
  exact hK (h.seed_drives hs) hs.cheaper _

theorem slow (hs : Ev (s.orbit.Seed high f x M)) (hm : G.Dom M 1)
    {j : ℋ ℤ} (hj : G.Dom (s.orbit.seamU x j) 1)
    (T : ℝ) {η} (he : 0 < η) :
    s.Retained G (Iio (T+j*s.L)) (frostWeight η (j*s.L)) high f x := by
  refine via_flat h past_open hs (fun t i ht hi => ⟨hm.trans (warm he T ht), ?_⟩)
  have hl : 0 < s.L := h.stage.pos
  -- Move j forward a bounded number of seams if necessary, to be after i.
  obtain ⟨n, hn⟩ := exists_nat_gt (T/s.L)
  refine back h he (n*s.L) hs hm ?_ (few h hs hm hj n) hi ?_
  · evt [ht, hi]
    have hlt : i*s.L < T+j*s.L := lt_of_le_of_lt (sub_nonneg.mp hi.1) ht
    rw [← Int.cast_le (R := ℝ), ← mul_le_mul_iff_of_pos_right hl, Int.cast_add,
      Int.cast_natCast, add_mul, add_comm]
    exact hlt.le.trans (add_le_add_left ((div_lt_iff₀ hl).mp hn).le _)
  · evt []
    rw [Int.cast_add, Int.cast_natCast, add_mul]

/-! ## Future decay -/

omit h [c.Ready] in
theorem allows_cold {η : ℝ} (he : 0 < η) {a b M : ℝ} {f : TenF}
    (hf : CBd (price c high) f M) (ha : During (Icc a b) f) (i : ℤ) :
    s.orbit.Allows high f i (M * frostWeight η b (i*s.L)) := by
  have hp := hf.nonneg
  rcases le_or_gt (i*s.L) b with hi | hi
  · have hw : 1 ≤ frostWeight η b (i*s.L) :=
      Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he.le) (sub_nonpos.mpr hi))
    exact .of_cost (hf.mono (le_mul_of_one_le_right hp hw))
  · exact .of_stop (ha.mono (fun _ hx => hx.2.trans_lt hi)) (by unfold frostWeight; positivity)

theorem cold {η : ℝ} (he : 0 < η)
    (hd : s.orbit.DepthBound high (Real.exp (-η*s.L)))
    (hf : Payable c G high f) (a b : ℝ) (ha : Ev (During (Icc a b) f)) :
    s.Retained G univ (frostWeight η 0) high f (s.colder f) := by
  obtain ⟨m, hm, hr⟩ := hf.seed h
  have hs : Ev (s.orbit.Seed high f (s.colder f) m) := hr.mono fun hr => h.cool_seed hr _
  -- The drive fits a decaying allowance since it stops at b.
  refine via_depth h past_all hs hd (fun i => m * frostWeight η b (i*s.L)) ?_ ?_
  · evt [hr, ha]
    refine ⟨fun i => ?_, allows_cold he hr.force ha⟩
    unfold frostWeight
    rw [Int.cast_add, Int.cast_one, mul_left_comm (Real.exp _), ← Real.exp_add]
    ring_nf
  intro t i _ hi
  constructor
  · have hw : G.Dom (frostWeight η b (i*s.L)) (frostWeight η 0 t) := by
      apply exp_compare (η*(b+s.L))
      evt [hi]
      have hi' : t - i*s.L ≤ s.L := hi.2
      linear_combination η * hi'
    simpa only [one_mul] using hm.mul_real hw
  -- After b, unstable projection vanishes; propagate back from right after b.
  have hl : 0 < s.L := h.stage.pos
  let j := ⌈b/s.L⌉
  have late (i : ℋ ℤ) (hi : Ev (j ≤ i)) : Ev (0 = s.orbit.seamU (s.colder f) i) := by
    evt [hi, ha, hr, hf.ret] with hi ha hr hf
    have ht := (div_le_iff₀ hl).mp (Int.ceil_le.mp hi)
    have hs' : During (Iic (i*s.orbit.L)) f := ha.mono (fun _ hx => hx.2.trans ht)
    simp only [colder, h.cool_seam hr, h.seam_late hf hs', sub_self]
  by_cases hij : Ev (j ≤ i)
  · exact Gauge.Dom.zero.congr (late i hij)
  exact back h he (j*s.L) hs hm ((Ev.not_iff.mpr hij).mono fun h => le_of_not_ge h)
    (Gauge.Dom.zero.congr (late j (by evt []; exact le_rfl))) hi (by evt []; rw [zero_add])

end

-- end internal

/-- Spectral memory. -/
public theorem Good.memory [c.Ready] (h : s.Good) : s.Memory := /-impl-/ by
  have h := h.host
  constructor
  · intro G b hb T _ he
    have hs : Ev (s.orbit.Seed true 0 (s.orbit.continued b) 0) := by
      evt []; exact h.continue_seed _
    have hu : G.Dom (s.orbit.seamU (s.orbit.continued b) 0) 1 := by
      apply hb.congr
      evt []
      simp only [h.continue_seam, ZEcho.zero]
    simpa only [Int.cast_zero, zero_mul, add_zero] using slow h hs .zero hu T he
  · intro G high f hf a ha T
    obtain ⟨C, hC⟩ := h.ret_moments high a T
    obtain ⟨m, hm, hr⟩ := hf.seed h
    refine moments past_open (hr.mono fun h => h.lin) (fun t ht => ⟨_, hm.const_mul C, ?_⟩)
    evt [hr, ha, ht]
    exact hC hr.force ha t (le_of_lt ht)
  · intro G high f hf hu
    obtain ⟨m, hm, hr⟩ := hf.seed h
    exact via_flat h past_all hr (fun _ i _ _ => ⟨hm, hu i⟩)
  · intro G high f hf n T _ he
    obtain ⟨m, hm, hr⟩ := hf.seed h
    refine slow h (hr.mono fun hr => h.cool_seed hr _) hm ?_ T he
    apply Gauge.Dom.zero.congr
    evt [hr]
    simp only [h.cool_seam hr, ZEcho.cancel, sub_self]
  · obtain ⟨ε, he, hb⟩ := h.depth_exp
    exact ⟨ε, he, fun {_} hp hη {_ _ _} hf => cold h hp (hb _ hη _) hf⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
