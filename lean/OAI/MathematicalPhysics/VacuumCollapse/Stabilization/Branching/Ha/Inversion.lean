module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopResponseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.GridProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Inversion

open scoped Names

open_stabilization_methods

/-!
# Inverting the reset equation

This is the ordinary (not box) inversion argument. The remaining inputs:

* `Marks`: localized and inner-vanishing slab correction force B; a
  solution realizing B with the low phase incoming but **zero** outgoing.
* `Band`: estimates on B, lows and IVP. Used to manufacture `Drum.Price`.

The inversion on the seam phases is a geometric series. We work directly
on the spaces of regular data; it is possible to get a regularity upgrade
using uniqueness of a limit at a weak level even without uniqueness of the
full response at that level.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Topology Filter Branching.Ground SmoothBranching.Ground Drum GridProof

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop} {D : Drum}
  {x : Phase (I → ℝ)} {f u : Ground (I → ℝ)} {T : Set ℝ}
  {s r α A C K : ℝ}

@[expose] public section

structure Marks (D : Drum) (l : Machine I) (c : Shop) : Prop where
  quiet {x : _} : (Phase.gauge 20).mem x → ∀ t ∈ D.slab,
    t < D.period / 4 ∨ D.period - D.period / 4 < t → D.B l c x t = 0
  safe {x : _} : (c.state 20 0).mem x → ∀ t ∈ D.slab, c.Safe t (D.B l c x t)
  shadow {x : _} : (c.state 20 0).mem x →
    ∃ u, l.Sol c 20 D.slab (D.B l c x) u ∧ u.pair 0 = D.low c x ∧ u.pair D.period = 0

structure Band (D : Drum) (l : Machine I) (c : Shop) (s L : ℝ) : Prop where
  pos : 0 < L
  ivp : l.Estimate c.erase s 0 D.period L
  low {x : Phase (I → ℝ)} {A : ℝ} :
    Phase.gauge 20 x A → Phase.gauge s (D.low c x) (L * A)
  bound {x : _} {A : _} : Phase.gauge 20 x A → c.erase.force s D.slab (D.B l c x) (L * A)

/-! ## Periodically assembling forcing terms -/

theorem stationary (h : D.Open l c) : l.Stationary c D.period :=
  ⟨h.positive, h.period, h.period_shop, h.ready⟩

theorem in_slab (hp : 0 < D.period) (t : ℝ) : t - D.seam t ∈ D.slab :=
  have h := under hp t
  ⟨sub_nonneg.mpr h.1, (sub_le_sub_right h.2 _).trans length.le⟩

theorem seam_mem (hp : 0 < D.period) (hT : D.Block T) {t : ℝ} (ht : t ∈ T) :
    D.seam t ∈ T := by
  obtain rfl|⟨i, j, _, rfl⟩ := hT
  · trivial
  · have hm := edges hp
    have hu := (inside hp (t := t)).mp rfl
    have hi := hm.lt_iff_lt.mp (ht.1.trans_lt hu.2)
    exact ⟨hm.monotone (by omega), hu.1.trans ht.2⟩

def mute (P : ℝ) (i : ℤ) : Set ℝ := Ioo (edge P i - P / 4) (edge P i + P / 4)
def mid (P : ℝ) (i : ℤ) : Set ℝ := Ioo (edge P i) (edge P (i + 1))

theorem cover (hp : 0 < D.period) (t : ℝ) :
    t ∈ mute D.period (slabNo D.period t) ∨ t ∈ mid D.period (slabNo D.period t) := by
  have hu := (inside hp (t := t)).mp rfl
  rcases hu.1.eq_or_lt with he|hlt
  · left; exact ⟨by linarith, by linarith⟩
  · exact .inr ⟨hlt, hu.2⟩

theorem mute_inside (hp : 0 < D.period) {i : ℤ} {t : ℝ} (ht : t ∈ mute D.period i) :
    t - D.seam t < D.period / 4 ∨ D.period - D.period / 4 < t - D.seam t := by
  rcases le_or_gt i (slabNo D.period t) with h|h
  · have he : edge D.period i ≤ D.seam t := (edges hp).monotone h
    left; linarith [ht.2]
  · have he : D.seam t + D.period ≤ edge D.period i :=
      edge_next ▸ (edges hp).monotone (show slabNo D.period t + 1 ≤ i from h)
    right; linarith [ht.1]

theorem slab_mid (hp : 0 < D.period) {i : ℤ} {t : ℝ} (ht : t ∈ mid D.period i) :
    slabNo D.period t = i :=
  (inside hp).mpr ⟨ht.1.le, ht.2⟩

theorem mid_maps (hp : 0 < D.period) (i : ℤ) :
    MapsTo (· + -edge D.period i) (mid D.period i) D.slab := by
  intro t ht
  rw [← slab_mid hp ht]
  exact in_slab hp t

def strip (D : Drum) (l : Machine I) (c : Shop) (y : ℤ → Phase (I → ℝ)) :
    Ground (I → ℝ) :=
  fun t => D.B l c (y (slabNo D.period t)) (t - D.seam t)

def samples (D : Drum) (u : Ground (I → ℝ)) (i : ℤ) : Phase (I → ℝ) :=
  Ground.trace (edge D.period i) u

theorem portrait_strip (D : Drum) (l : Machine I) (c : Shop) (u : Ground (I → ℝ)) :
    D.portrait l c u = strip D l c (samples D u) := rfl

variable {y : ℤ → Phase (I → ℝ)}

theorem strip_mid (hp : 0 < D.period) (i : ℤ) :
    EqOn (strip D l c y) (advance (-edge D.period i) (D.B l c (y i))) (mid D.period i) := by
  intro t ht
  rw [strip, seam, slab_mid hp ht]; rfl

theorem strip_mute (hp : 0 < D.period) (m : Marks D l c) (hT : D.Block T)
    (hy : ∀ i, edge D.period i ∈ T → (Phase.gauge 20).mem (y i)) (i : ℤ) :
    EqOn (strip D l c y) 0 (T ∩ mute D.period i) := by
  intro t ht
  exact m.quiet (hy _ (seam_mem hp hT ht.1)) _ (in_slab hp t) (mute_inside hp ht.2)

end

variable {y : ℤ → Phase (I → ℝ)}

theorem strip_erase (hp : 0 < D.period) (m : Marks D l c) (hT : D.Block T)
    (hy : ∀ i, edge D.period i ∈ T → (Phase.gauge 20).mem (y i))
    (hA : 0 ≤ A)
    (hb : ∀ i, edge D.period i ∈ T → c.erase.force s D.slab (D.B l c (y i)) A) :
    c.erase.force s T (strip D l c y) A := by
  refine ⟨fun _ _ => Shop.safe_erase, ?_, WS_zero_iff.mpr ⟨hA, ?_⟩⟩
  · intro t ht
    let i := slabNo D.period t
    rcases cover hp t with h|h
    · have hg : ContinuousOn (strip D l c y) (T ∩ mute D.period i) :=
        continuousOn_const.congr (strip_mute hp m hT hy i)
      exact (hg t ⟨ht, h⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds h))
    · have hg : ContinuousOn (strip D l c y) (mid D.period i) :=
        ((hb i (seam_mem hp hT ht)).cont.comp (by fun_prop) (mid_maps hp i)).congr (strip_mid hp i)
      exact ((hg t h).continuousAt (isOpen_Ioo.mem_nhds h)).continuousWithinAt
  · intro t ht
    exact (WS_zero_iff.mp (hb (slabNo D.period t) (seam_mem hp hT ht)).ws).2 _ (in_slab hp t)

theorem strip_safe (h : D.Open l c) (m : Marks D l c) (hT : D.Block T)
    (hy : ∀ i, edge D.period i ∈ T → (c.state 20 0).mem (y i)) :
    ∀ t ∈ T, c.Safe t (strip D l c y t) := by
  intro t ht x hx
  have he : c.inner t = c.inner (t - D.seam t) := by
    have hp := (h.period_shop.int_mul (slabNo D.period t)) (t - D.seam t)
    simpa [seam] using hp
  exact m.safe (hy (slabNo D.period t) (seam_mem h.positive hT ht)) _
    (in_slab h.positive t) x (he ▸ hx)

public theorem sample_bound (hu : Wave s T u A) (i : ℤ) (hi : edge D.period i ∈ T) :
    Phase.gauge s (samples D u i) A := by
  rw [samples, hu.smooth.trace_eq hi]; exact hu.pair _ hi

public theorem sample_mem (hu : (Wave s T).mem u) (i : ℤ) (hi : edge D.period i ∈ T) :
    (Phase.gauge s).mem (samples D u i) :=
  hu.imp fun _ hu => sample_bound hu _ hi

public theorem portrait_safe (h : D.Open l c) (m : Marks D l c) (hT : D.Block T)
    (hu : (Wave 20 T).mem u) (hf : c.FitsOn T u) :
    ∀ t ∈ T, c.Safe t (D.portrait l c u t) := by
  obtain ⟨_, hu⟩ := hu
  rw [portrait_strip]
  apply strip_safe h m hT
  intro i hi
  rw [samples, hu.smooth.trace_eq hi, ← (stationary h).seam_state 20 i]
  exact ⟨_, hf _ hi, hu.pair _ hi⟩

public theorem a0 (hp : 0 < D.period) : 0 ∈ D.slab := left_mem_Icc.mpr hp.le
public theorem a1 (hp : 0 < D.period) : D.period ∈ D.slab := right_mem_Icc.mpr hp.le

theorem strip_slab (hp : 0 < D.period) (m : Marks D l c) {i : ℤ}
    (hy : (Phase.gauge 20).mem (y i)) (hy' : (Phase.gauge 20).mem (y (i + 1))) :
    EqOn (advance (edge D.period i) (strip D l c y)) (D.B l c (y i)) D.slab := by
  intro t ht
  rw [advance_apply, strip, seam]
  change D.B l c _ (_ - edge D.period (slabNo D.period _)) = _
  rcases ht.2.eq_or_lt with rfl|hlt
  · rw [add_comm D.period, ← edge_next, slab_edge hp, sub_self,
      m.quiet hy' 0 (a0 hp) (.inl (by linarith)), m.quiet hy _ ht (.inr (by linarith))]
  · have he : slabNo D.period (t + edge D.period i) = i :=
      (inside hp).mpr ⟨by linarith [ht.1], by rw [edge_next]; linarith⟩
    rw [he, add_sub_cancel_right]

public theorem portrait_slab (hp : 0 < D.period) (m : Marks D l c)
    (hu : (Wave 20 D.slab).mem u) :
    EqOn (D.portrait l c u) (D.B l c (u.pair 0)) D.slab := by
  have he : edge D.period 0 = 0 := by simp [edge]
  have hg := strip_slab hp m (sample_mem hu 0 (he.symm ▸ a0 hp))
    (sample_mem hu _ (by rw [edge_next, he, zero_add]; exact a1 hp))

  obtain ⟨_, hu⟩ := hu
  have hx : samples D u 0 = u.pair 0 := by rw [samples, he, hu.smooth.trace_eq (a0 hp)]
  rwa [he, advance_zero_time, ← portrait_strip, hx] at hg

public theorem advance_portrait (l : Machine I) (c : Shop) (hp : 0 < D.period)
    (hu : u.Class 1 univ) (i : ℤ) :
    advance (i * D.period) (D.portrait l c u) =
      D.portrait l c (advance (i * D.period) u) := by
  have hv : (advance (i * D.period) u).Class 1 univ := hu.advance (mapsTo_univ ..)
  funext t
  rw [advance_apply]
  change D.B l c (Ground.trace (D.seam _) u) (_ - D.seam _) =
    D.B l c (Ground.trace (D.seam _) _) (_ - D.seam _)
  have he : D.seam (t + i * D.period) = D.seam t + i * D.period := by
    simp [seam, slabNo_add hp, add_mul]
  rw [he, add_sub_add_right_eq_sub, hu.trace_eq trivial, hv.trace_eq trivial, pair_advance]

/-! ## Single-slab endpoint relation -/

theorem episode (hp : 0 < D.period) (m : Marks D l c) :
    D.Episode l c 20 f u ↔ l.Sol c 20 D.slab (f + D.B l c (u.pair 0)) u := by
  rw [episode_iff]
  constructor
  · intro h
    refine h.congr_force (fun t ht _ _ => ?_)
    simp only [Pi.add_apply, portrait_slab hp m h.wave ht]
  · intro h
    refine h.congr_force (fun t ht _ _ => ?_)
    simp only [Pi.add_apply, portrait_slab hp m h.wave ht]

public theorem can (h : D.Open l c) : l.Can c s D.slab := h.can.mono (subset_univ _)

def impulse (D : Drum) (l : Machine I) (c : Shop) (f : Ground (I → ℝ)) :=
  Ground.trace D.period (l.solve c 0 D.period (0, f))

section
variable [RunAPI]

public theorem endpoint (h : D.Open l c) (m : Marks D l c)
    (hu : D.Episode l c 20 f u) :
    u.pair D.period = D.step l c (u.pair 0) +
      Ground.trace D.period (l.solve c 0 D.period (0, f)) := by
  have hp := h.positive
  have hv := (episode hp m).mp hu
  obtain ⟨v, hg, hi, he⟩ := m.shadow (hv.pair_mem (a0 hp))
  have hw := hv.sub hg
  rw [add_sub_cancel_right] at hw
  have hs {t : ℝ} (ht : t ∈ D.slab) : (u - v).pair t = u.pair t - v.pair t := by
    rw [← hw.class_one.trace_eq ht, map_sub, hv.class_one.trace_eq ht, hg.class_one.trace_eq ht]
  have hm := (h.ready.mono (subset_univ D.slab)).endpoint hp Machine.aligned_zero hw (hs (a0 hp))
  rw [hs (a1 hp), he, sub_zero, hi] at hm
  exact hm

/-! ## Manufacturing prices -/

variable [StateAPI]

theorem step_mem (h : D.Open l c) (hs : 20 ≤ s) (hx : (c.state s 0).mem x) :
    (c.state s 0).mem (D.step l c x) := by
  rw [← (stationary h).end_state s]
  exact (can h).cycle_mem h.positive Machine.aligned_zero hs
    (h.good.high_mem h.ready.shop hx)

omit [StateAPI] in
theorem impulse_bound (h : D.Open l c) (hs : 20 ≤ s) (he : l.Estimate c s 0 D.period C)
    (hf : c.force s D.slab f A) :
    c.state s 0 (impulse D l c f) (C * (D.period * A)) := by
  obtain ⟨hv, hi⟩ := (can h).solve h.positive Machine.aligned_zero hs
    Shop.state_valid.zero_mem ⟨_, hf⟩
  have hw := he.force (hv.of_le hs) hs (A := 0) (by rw [hi]; exact Phase.gauge_valid.zero) hf
  rw [zero_add, sub_zero] at hw
  rw [← (stationary h).end_state s, impulse, hv.class_one.trace_eq (a1 h.positive)]
  exact ⟨hv.fits _ (a1 h.positive), hw.pair _ (a1 h.positive)⟩

public theorem price (h : D.Open l c) (m : Marks D l c)
    (hs : 20 ≤ s) {L : ℝ} (hb : Band D l c s L) :
    D.Price l c s (L * (1 + L + D.period * (1 + L))) := by
  have hp := h.positive
  have hL := hb.pos
  have hc {A : ℝ} (ha : 0 ≤ A) : L * A ≤ L * (1 + L + D.period * (1 + L)) * A :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL.le
      (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))) ha
  have low {x A} (hx : c.state 20 0 x A) : c.state s 0 (D.low c x) (L * A) :=
    ⟨(Shop.state_mem.mp (StateAPI.low_state h.ready.shop h.good ⟨_, hx⟩ s)).1, hb.low hx.2⟩
  have cy {x A} (hx : c.state s 0 x A) :
      c.state s 0 (l.cycle c 0 D.period x) (L * A) := by
    have hm := (can h).cycle_mem hp Machine.aligned_zero hs ⟨_, hx⟩
    rw [(stationary h).end_state] at hm
    exact ⟨(Shop.state_mem.mp hm).1, (stationary h).map_bound hb.ivp.of_erase
      (Shop.state_mem_of_le ⟨_, hx⟩ hs) hx.2⟩
  refine
    { pos := by positivity
      cycle := fun hx => Shop.state_valid.mono (cy hx) (hc (Shop.state_valid.nonneg hx))
      low := fun hx => Shop.state_valid.mono (low hx) (hc (Shop.state_valid.nonneg hx))
      step := ?_
      portrait := ?_
      B := fun hx => Shop.force_valid.mono (hb.bound hx) (hc (Phase.gauge_valid.nonneg hx))
      gap := ?_
      wave := ?_ }
  · intro x A hx
    have ha := Shop.state_valid.nonneg hx
    refine Shop.state_valid.mono (cy (Shop.state_valid.sub hx (low (Shop.state_of_le hx hs)))) ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    rw [add_mul, add_mul, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  · intro T u A ht hu
    rw [portrait_strip]
    exact Shop.force_valid.mono
      (strip_erase hp m ht (sample_mem ⟨_, hu⟩) (mul_nonneg hL.le hu.nonneg)
        (fun i hi => hb.bound (sample_bound hu i hi))) (hc hu.nonneg)
  · intro f u A hu hf
    have ha := Shop.force_valid.nonneg hf
    have hu' := episode_iff.mp hu
    have hm := hu'.pair_mem (a1 hp)
    rw [(stationary h).end_state] at hm
    refine ⟨(Shop.state_mem.mp (Shop.state_valid.sub_mem hm
      (step_mem h le_rfl (hu'.pair_mem (a0 hp))))).1, ?_⟩
    rw [endpoint h m hu, add_sub_cancel_left]
    refine Phase.gauge_valid.mono (impulse_bound h.erase hs hb.ivp hf).2 ?_
    rw [← mul_assoc]
    gcongr
    exact (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right hL.le)).trans
      (le_add_of_nonneg_left (by positivity))
  · intro f u A A' hu hf hx
    have ha := Shop.force_valid.nonneg hf
    have ha' := Phase.gauge_valid.nonneg hx
    refine Wave_valid.mono (hb.ivp.force ((episode hp m).mp hu).erase hs hx
      (Shop.force_valid.add hf (hb.bound (Phase.gauge_of_le hx hs)))) ?_
    rw [sub_zero, mul_assoc, add_mul, mul_assoc D.period, add_mul, one_mul]
    gcongr
    · linarith [mul_nonneg hL.le (add_nonneg ha ha')]
    · exact le_add_of_nonneg_right ha'
    · exact le_add_of_nonneg_left ha

end

/-! ## Impulse series -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  (M : Module.End ℝ E) (v : ℤ → E)

def term (i : ℤ) (n : ℕ) := (M ^ n) (v (i - n))

theorem next (i : ℤ) (n : ℕ) : term M v (i + 1) (n + 1) = M (term M v i n) := by
  simp [term, pow_succ']

theorem telescope {z : ℤ → E} (he : ∀ i, v i = z i - M (z (i - 1))) (i : ℤ) (N : ℕ) :
    (∑ n ∈ Finset.range N, term M v i n) - z i = -(M ^ N) (z (i - N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm, ih, term, he, map_sub,
      show i - (N + 1 : ℕ) = i - N - 1 by omega, pow_succ, Module.End.mul_apply]
    abel

end

open Real (exp)

theorem decays {t : ℝ} (hr : 20 ≤ r) (hd : D.Decay l c r t α K)
    (hx : c.state r 0 x A) (n : ℕ) :
    Phase.gauge t ((D.step l c ^ n) x) (K * A * exp (α * D.period) ^ n) := by
  rw [mul_right_comm, ← Real.exp_nat_mul, mul_left_comm (n : ℝ)]
  exact hd n (Shop.state_mem_of_le ⟨_, hx⟩ hr) hx.2

-- Given a solution at level r, show that it equals the geometric sum
-- of impulse contributions which converges at the desired level s.
-- For the identification only, use a level q low enough to obtain
-- some decay of the remainder (no quantitative dependence here).

theorem series_bound [StateAPI] (hp : 0 < D.period) (hr : 20 ≤ r) (hs : 20 ≤ s)
    (h₀ : D.Stops l c r)
    {v : ℤ → Phase (I → ℝ)} {R B : ℝ} (hR : 0 ≤ R) (hR' : R < 1)
    (hy : ∀ i, c.state r 0 (y i) B)
    (he : ∀ i, v i = y i - D.step l c (y (i - 1)))
    (i : ℤ)
    (hv : ∀ n, Phase.gauge s (term (D.step l c) v i n) (A * R ^ n)) :
    Phase.gauge s (y i) (A / (1 - R)) := by
  obtain ⟨x, hx, ht⟩ :=
    sum_geo Phase.gauge_valid (StateAPI.phase_complete hs) hR hR' hv
  obtain ⟨q, β, hβ, L, hd⟩ := h₀
  let p := Phase.gauge (E := I → ℝ) (min s q)
  let g (N : ℕ) := ∑ n ∈ Finset.range N, term (D.step l c) v i n
  have ht₁ : p.Tendsto g atTop x := fun _ h => (ht _ h).mono
    (fun _ h => Phase.gauge_of_le h (min_le_left ..))
  have ht₂ : p.Tendsto g atTop (y i) := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hβ hp))).const_mul (L * B)
    rw [mul_zero] at lim
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with N hN
    unfold g
    rw [telescope _ _ he]
    exact Phase.gauge_of_le (Phase.gauge_valid.neg
      (Phase.gauge_valid.mono (decays hr hd (hy _) N) hN.le)) (min_le_right ..)
  rwa [← sub_eq_zero.mp (StateAPI.phase_separated (Phase.gauge_valid.tendsto_unique ht₁ ht₂))]

/-! ## Bound and uniqueness for given responses -/

theorem state_period (h : D.Open l c) (i : ℤ) (s : ℝ) :
    c.state (E := I → ℝ) s (edge D.period i) = c.state s 0 :=
  (stationary h).seam_state _ _

theorem force_shift (h : D.Open l c) (hf : c.force s univ f A) (i : ℤ) :
    c.force s D.slab (advance (edge D.period i) f) A := by
  show c.force _ _ (advance (i * D.period) f) A
  nth_rw 1 [← (h.period_shop.int_mul i).advance]
  exact Shop.force_advance hf (mapsTo_univ ..)

theorem pair_left (u : Ground (I → ℝ)) (a : ℝ) :
    (advance a u).pair 0 = u.pair a := by rw [pair_advance, zero_add]

theorem pair_right (u : Ground (I → ℝ)) (P : ℝ) (i : ℤ) :
    (advance (edge P i) u).pair P = u.pair (edge P (i + 1)) := by
  rw [pair_advance, edge_next, add_comm]

theorem seam_family (h : D.Open l c) (hu : D.Response l c r f u) :
    ∃ B, ∀ i, c.state r 0 (u.pair (edge D.period i)) B := by
  obtain ⟨B, hw⟩ := hu.wave
  refine ⟨B, fun i => ?_⟩
  rw [← state_period h i]
  exact ⟨hu.fits _ trivial, hw.pair _ trivial⟩

variable [RunAPI]

theorem shifted (h : D.Open l c) (hu : D.Response l c r f u) (i : ℤ) :
    D.Episode l c r (advance (edge D.period i) f) (advance (edge D.period i) u) := by
  apply Response.episode
  unfold edge
  rw [response_iff, ← advance_portrait l c h.positive hu.sol.class_one i]
  exact hu.sol.advance_period h.ready (h.period.int_mul i) (h.period_shop.int_mul i)
    (mapsTo_univ ..) h.ready.window_univ

variable [StateAPI]

public theorem wave (h : D.Open l c) {t C' : ℝ}
    (hr : 20 ≤ r) (hs : 20 ≤ s) (ht : s ≤ t)
    (h₀ : D.Stops l c r)
    (hd : D.Decay l c t s α K) (hα : α < 0)
    (hC : D.Price l c s C) (hC' : D.Price l c t C')
    (hu : D.Response l c r f u) (hf : c.erase.force t univ f A) :
    Wave s univ u ((C * (1 + K * C' / (1 - exp (α * D.period)))) * A) := by
  have hp := h.positive
  let y i := u.pair (edge D.period i)
  let v i := y i - D.step l c (y (i - 1))
  have he := shifted h (hu.of_le hr)
  have hg := force_shift h.erase hf
  have hv (i) : c.state t 0 (v i) (C' * A) := by
    simpa only [pair_right, pair_left, sub_add_cancel] using hC'.gap (he (i - 1)) (hg _)
  obtain ⟨_, hy⟩ := seam_family h hu
  have hb (i) := series_bound hp hr hs h₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα hp)) hy (v := v) (fun _ => rfl) i
    (A := K * (C' * A)) (fun n => decays (hs.trans ht) hd (hv (i - n)) n)
  rw [mul_assoc, add_mul, one_mul, div_mul_eq_mul_div, mul_assoc K]
  have hx (i) := hC.wave (he i) (Shop.force_of_le (hg i) ht) (pair_left u _ ▸ hb i)
  refine ⟨(hx 0).nonneg, hu.sol.class_one, fun z _ => ?_⟩
  have hz := (hx (slabNo D.period z)).pair _ (in_slab hp z)
  rwa [pair_advance, show edge D.period (slabNo D.period z) = D.seam z from rfl,
       sub_add_cancel] at hz

theorem eq_zero (h : D.Open l c) (m : Marks D l c)
    (hr : 20 ≤ r) (h₀ : D.Stops l c r) (hu : D.Response l c r 0 u) :
    u = 0 := by
  have hp := h.positive
  obtain ⟨_, hy⟩ := seam_family h hu
  have he (i) : D.Episode l c 20 0 (advance (edge D.period i) u) :=
    shifted h (hu.of_le hr) i
  have hv (i) :
      0 = u.pair (edge D.period i) - D.step l c (u.pair (edge D.period (i - 1))) := by
    symm
    rw [sub_eq_zero]
    simpa only [pair_right, pair_left, sub_add_cancel, Prod.mk_zero_zero, map_zero, add_zero]
      using endpoint h m (he (i - 1))
  have hx (i) : (advance (edge D.period i) u).pair 0 = 0 := by
    have hz := series_bound hp hr hr h₀ (le_refl 0) zero_lt_one hy (v := fun _ => 0) hv i
      (A := 0) (fun n => by rw [term, map_zero, zero_mul]; exact Phase.gauge_valid.zero)
    rw [zero_div] at hz
    rw [pair_left]; exact StateAPI.phase_separated hz
  have hg (i) : EqOn (advance (edge D.period i) u) 0 D.slab := by
    have hs := (episode hp m).mp (he i)
    rw [hx, map_zero, add_zero] at hs
    exact ((h.ready.mono (subset_univ _)).runs hp Machine.aligned_zero).unique hs .zero
      (by rw [hx, pair_zero])
  funext t
  have ht := hg (slabNo D.period t) (in_slab hp t)
  change u (t - _ + D.seam t) = 0 at ht
  rw [sub_add_cancel] at ht
  exact ht

public theorem unique (h : D.Open l c) (m : Marks D l c)
    (hr : 20 ≤ r) (h₀ : D.Stops l c r) {v : Ground (I → ℝ)}
    (hu : D.Response l c r f u) (hv : D.Response l c r f v) : u = v := by
  have hw := hu.sub hv
  rw [sub_self] at hw
  exact sub_eq_zero.mp (eq_zero h m hr h₀ hw)

/-! ## Existence -/

variable {t : ℝ}

theorem seams (h : D.Open l c) (hs : 20 ≤ s) (ht : s ≤ t)
    (hp : D.Price l c s C) (hd : D.Fades l c t s) (hf : (c.force t univ).mem f) :
    ∃ B, ∃ y : ℤ → Phase (I → ℝ), (∀ i, c.state s 0 (y i) B) ∧
      ∀ i, y (i + 1) = D.step l c (y i) + impulse D l c (advance (edge D.period i) f) := by
  obtain ⟨α, hα, K, hd⟩ := hd
  obtain ⟨A, hf⟩ := hf
  obtain ⟨L, he⟩ := (can h).estimate h.positive Machine.aligned_zero
    ((le_trans (by norm_num) hs).trans ht)
  let A' := L * (D.period * A)
  let v i := impulse D l c (advance (edge D.period (i - 1)) f)
  have hv (i) : c.state t 0 (v i) A' :=
    impulse_bound h (hs.trans ht) he (force_shift h hf _)
  have hm (i) (n : ℕ) : (c.state s 0).mem ((D.step l c ^ n) (v i)) := by
    induction n with
    | zero => rw [pow_zero]; exact ⟨_, Shop.state_of_le (hv i) ht⟩
    | succ n ih => rw [pow_succ']; exact step_mem h hs ih
  obtain ⟨y, hy, hy'⟩ := threads (p := fun _ => c.state s 0)
    (fun _ => Shop.state_valid) (fun _ => Shop.state_sep)
    (fun _ => StateAPI.state_complete h.ready.shop hs)
    (w := term (D.step l c) v) (M := fun _ => D.step l c)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα h.positive))
    hp.pos (fun _ _ _ hx => hp.step hx)
    (A := K * A')
    (fun i n => ⟨(Shop.state_mem.mp (hm (i - n) n)).1, decays (hs.trans ht) hd (hv _) n⟩)
    (next _ _)
  exact ⟨_, y, hy, fun i => by simpa [term, v] using hy' i⟩

public theorem exists_response (h : D.Open l c) (m : Marks D l c)
    (hs : 20 ≤ s) (ht : s ≤ t) (hp : D.Price l c s C)
    (hd : D.Fades l c t s) (hf : (c.force t univ).mem f) :
    ∃ u, D.Response l c s f u := by
  have hP := h.positive
  -- Solve exactly for the seam phases and assemble the modified force.
  obtain ⟨B, y, hy, hy'⟩ := seams h hs ht hp hd hf
  obtain ⟨A, hf⟩ := Shop.force_mem_of_le hf ht
  have hx (i) := Shop.state_of_le (hy i) hs
  have hm (i) : (Phase.gauge 20).mem (y i) := ⟨_, (hx i).2⟩
  let g := f + strip D l c y
  have hg : c.force s univ g (A + C * B) := by
    have he := strip_erase hP m block_univ (fun i _ => hm i)
      (mul_nonneg hp.pos.le (Shop.state_valid.nonneg (hy 0)))
      (fun i _ => hp.B (hx i).2)
    exact Shop.force_valid.add hf (Shop.force_of_safe he
      (strip_safe h m block_univ (fun i _ => ⟨_, hx i⟩)))
  let a := edge D.period
  have hy₀ (i) : (c.state 20 (a i)).mem (y i) :=
    (state_period h i 20).symm ▸ (show (c.state 20 0).mem (y i) from ⟨_, hx i⟩)
  have hgm := Shop.force_mem_of_le ⟨_, hg⟩ hs
  let v i := l.solve c (a i) (a (i + 1)) (y i, g)
  have hd₀ (i) := (stationary h).ready.solve (apart hP i) ((stationary h).aligned i) (hy₀ i)
    (Shop.force_mem_mono hgm (subset_univ _))
  have hv (i) : l.Sol c 20 (slit D.period i) g (v i) := (hd₀ i).1
  have hi (i) : (v i).pair (edge D.period i) = y i := (hd₀ i).2
  have hi' (i) : (advance (edge D.period i) (v i)).pair 0 = y i := by rw [pair_left, hi]
  -- Pull each piece to the reference slab.
  have he (i) : D.Episode l c 20 (advance (a i) f) (advance (a i) (v i)) := by
    have hshift : MapsTo (· + a i) D.slab (slit D.period i) := by
      rw [slit, edge_next, add_comm]
      simpa only [zero_add, a, slab] using Machine.shiftMaps 0 D.period (edge D.period i)
    have hs' := (hv i).advance_period (stationary h).ready
      (h.period.int_mul i) (h.period_shop.int_mul i) hshift
      (Delay.window_Icc Machine.aligned_zero)
    apply (episode hP m).mpr
    rw [show a = edge D.period from rfl, hi']
    refine hs'.congr_force (fun t ht => ?_)
    change EqOn (advance (a i) f t + advance (edge D.period i) (strip D l c y) t) _ _
    rw [strip_slab hP m (hm i) (hm (i + 1)) ht]
    exact fun _ _ => rfl
  have match_seam (i) :
      (v i).pair (edge D.period (i + 1)) = (v (i + 1)).pair (edge D.period (i + 1)) := by
    rw [hi, ← pair_right, endpoint h m (he i), hi', hy' i]
    rfl
  have hw (i) : Wave s (slit D.period i) (v i) (C * (A + B)) := by
    have hw' := hp.wave (he i) (Shop.force_erase (force_shift h hf i))
      ((hi' i).symm ▸ (hy i).2)
    refine ⟨hw'.nonneg, (hv i).class_one, fun t ht => ?_⟩
    have ht' : t - a i ∈ D.slab :=
      ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 _).trans length.le⟩
    simpa only [pair_advance, sub_add_cancel] using hw'.pair _ ht'
  -- Stitch and identify the correction from actual samples.
  obtain ⟨u, hu, heq⟩ := stitch_sol h.ready hP h.period.aligned hgm hv match_seam hw
  have hem : samples D u = y := by
    funext i
    rw [samples, hu.class_one.trace_eq trivial, heq i (left hP i), hi]
  refine ⟨u, response_iff.mpr ?_⟩
  rw [portrait_strip, hem]; exact hu

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Inversion
