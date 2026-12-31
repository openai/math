module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionAsCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionProofsPara -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt.WaveSpectralStrongLoss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Continuous dependence

Both coefficient dependence and the true-minus-para gain follow by the
same argument: Duhamel at a low common regularity, estimating the integral
in target regularity by the generator gap bound. Strong-star convergence
uses these estimates twice: for strong test first on inputs one level
higher; for dual, compare in a level lower and test on functionals from the
dual of this lower level.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq

set_option autoImplicit false

open scoped Price
open Torus Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

section Comparison

variable {a b : LinearEq ι} {m : Mode} {I : Set ℝ} {s r t : ℝ}

/-- Duhamel estimate for the propagator difference across levels. -/
theorem subtract_op {n : Mode} {j A B C : ℝ}
    (ha : a.Valid m I s) (ha' : a.Valid m I (min j s)) (hb : b.Valid n I j)
    (ht : t ∈ I) (hr : r ∈ I)
    (h₁ : ∀ p ∈ uIcc r t, (Y ι).Op s (Y ι) s (a.U m t p) A)
    (h₂ : ∀ p ∈ uIcc r t, (Y ι).Op j (Y ι) j (b.U n p r) B)
    (h₃ : ∀ p ∈ I, (Y ι).Op j (Y ι) s (fun x => a.gen m p x - b.gen n p x) C) :
    (Y ι).Op j (Y ι) s (fun x => a.U m t r x - b.U n t r x) (A * B * C * |t-r|) := /-impl-/ by
  obtain ⟨_, lo⟩ := ha'.evol.op ht hr
  have opa := lo.comp ((Y ι).op_lower (min_le_left j s))
  simp only [Function.comp_id] at opa
  have opb := h₂ _ right_mem_uIcc
  constructor
  · intro x y hx hy
    rw [opa.add hx hy, opb.add hx hy, add_sub_add_comm]
  · intro z x hx
    rw [opa.smul z hx, opb.smul z hx, smul_sub]
  · intro x R hx
    have hs := ha.interval.uIcc_subset hr ht
    have q := hb.uIcc hr ht
    have hz : (Y ι).Bd s (b.U n r r x - x) 0 := by
      rw [hb.U_self hr hx.has, sub_self]; exact (Y ι).bd_zero s
    have k := ((ha'.uIcc hr ht).evol.compare (ha.uIcc hr ht).evol
      (min_le_left j s) (min_le_right ..) q.generator
      (q.evol.sol left_mem_uIcc hx.has) (B := C * (B * R))
      (fun p hp => by
        simpa only [neg_sub, HScale.force] using ((h₃ p (hs hp)).bd ((h₂ p hp).bd hx)).neg)
      left_mem_uIcc right_mem_uIcc h₁ hz).neg
    rw [neg_sub] at k
    exact k.mono (le_of_eq (by ring))

/-- Lipschitz estimate with one derivative loss. -/
theorem op_U_sub (ι : Type) [Fintype ι] (s M N T : ℝ) (m : Mode) (d : ℝ)
    (hd : 4 ≤ d) (hl : m = .raw → s-1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : LinearEq ι} {I δ}, a.Bounds m I s M N →
      b.Bounds m I (s+1) M N →
      (∀ p ∈ I, Torus.Bd d (slice a p - slice b p) δ) →
      ∀ {t r}, t ∈ I → r ∈ I → |t-r| ≤ T →
      (Y ι).Op (s+1) (Y ι) s (fun y => a.U m t r y - b.U m t r y)
        (C * |t-r| * δ) := /-impl-/ by
  -- For op_gen_sub at input s+1, we can use band at s
  -- (even at top regularity).
  let w := min d (m.band s)
  have hw : 4 ≤ w := le_min hd ((by norm_num : (4 : ℝ) ≤ 5).trans (m.band_low s))
  obtain ⟨n, C, hC, e⟩ := op_gen_sub ι (s+1) w (by price)
  rw [add_sub_cancel_right] at e
  obtain ⟨A, hA, u⟩ := uniform_fixed ι m s M N T
  obtain ⟨B, hB, v⟩ := uniform_fixed ι m (s+1) M N T
  have := m.one_le_cost n
  refine ⟨A*B*(C * m.cost n ^ n), by positivity, ?_⟩
  intro a b I δ ha hb diff t r ht hr h
  have sub := ha.interval.uIcc_subset hr ht
  have hs : s ≤ s+1 := by price
  have hv := hb.lower hs ha.level
  have high : m = .raw → |s+1-2| ≤ w := by
    rintro rfl
    unfold w
    simp only [Mode.band]
    price only [hd, hl rfl, ha.level rfl]
  apply (subtract_op ha.valid (by rw [min_eq_right hs]; exact ha.valid) hb.valid ht hr
    (fun _ hp => u ha ht (sub hp) ((abs_sub_right_of_mem_uIcc hp).trans h))
    (fun _ hp => v hb (sub hp) hr ((abs_sub_left_of_mem_uIcc hp).trans h))
    (fun _ hp => e m high ((ha.band hp).has.lower (min_le_right ..))
      ((hv.band hp).has.lower (min_le_right ..))
      ((diff _ hp).lower (min_le_left ..)))).mono
  exact le_of_eq (by ring)

/-- Comparison with para: gains a derivative. -/
theorem op_U_rem (ι : Type) [Fintype ι] (s : ℝ) (hs : 0 ≤ s) :
    ∃ n : ℕ, ∀ M N T B : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ {a : LinearEq ι} {I}, a.Bounds .raw I s M N →
      ∀ {t r}, t ∈ I → r ∈ I → |t-r| ≤ T →
      ∀ c b, (Mode.para c b).cost n ≤ B →
      (Y ι).Op (s-1) (Y ι) s
        (fun y => a.U .raw t r y - a.U (.para c b) t r y)
        (C * |t-r|) := /-impl-/ by
  obtain ⟨n, C, hC, e⟩ := op_gen_gain ι s (by price)
  obtain ⟨m, v⟩ := uniform_U ι (s-1)
  refine ⟨max m n, ?_⟩
  intro M N T B
  obtain ⟨A, hA, u⟩ := uniform_fixed ι .raw s M N T
  obtain ⟨D, hD, v⟩ := v M 0 T B
  refine ⟨max 1 (A * D * (C * B^n * (M+N))), one_pos.trans_le (le_max_left ..), ?_⟩
  intro a I ha t r ht hr h c b cb
  have sub := ha.interval.uIcc_subset hr ht
  have hp := ha.low.bounds_para ha.interval ha.compact c b (s-1)
  have hv := ha.valid.lower (min_le_right (s-1) _) (fun _ => by price)
  have hd := (Gal.para_cost_mono c b (le_max_left m n)).trans cb
  apply (subtract_op ha.valid hv hp.valid ht hr
    (fun _ hj => u ha ht (sub hj) ((abs_sub_right_of_mem_uIcc hj).trans h))
    (fun _ hj => v hp hd (sub hj) hr ((abs_sub_left_of_mem_uIcc hj).trans h))
    (e ha c b)).mono
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_max_of_le_right
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (zero_le_one.trans ha.low.one) ha.nonneg)) (mul_nonneg hA.le hD.le)
  have hn := (Gal.cover_cost_le c b n).trans ((Gal.para_cost_mono c b (le_max_right m n)).trans cb)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (c.one_le_cost n)) hn n) hC.le

end Comparison

section StrongStar

variable {α : Type*} {l : Filter α} {a : α → LinearEq ι} {b : LinearEq ι}
variable {m : Mode} {I : Set ℝ} {s M N : ℝ} {t r : α → ℝ} {t₀ r₀ : ℝ}

-- begin internal

open HScale

private lemma criterion {u : α → State ι → State ι} {v : State ι → State ι} {C D : ℝ}
    (hu : ∀ᶠ i in l, (Y ι).Op s (Y ι) s (u i) C)
    (hv : (Y ι).Op s (Y ι) s v D)
    (hs : ∀ x, (Y ι).Has (s+1) x → (Y ι).Lim s (fun i => u i x) l (v x))
    (hd : ∀ ε > 0, ∀ᶠ i in l, ∀ x, (Y ι).Has s x →
      (Y ι).norm (s-1) (u i x - v x) ≤ ε * (Y ι).norm s x) :
    StrongStarAt
      (fun i => (Y ι).asCLM s (Y ι) s (u i)) l
      ((Y ι).asCLM s (Y ι) s v) := by
  refine StrongStarAt.of_loss ⟨C, hu.mono fun _ h => h.norm_asCLM_le⟩ ?_
    _ ((Y ι).incl_injective (sub_le_self s zero_le_one)) ?_
  · apply ((Y ι).dense_fast s).mono
    intro x hx
    apply lim_val_iff.mp
    rw [hv.asCLM_val]
    exact (hs _ (hx _)).congr (hu.mono fun _ h => (h.asCLM_val x).symm)
  · intro ε hε
    filter_upwards [hu, hd ε hε] with i hi he x
    rw [Space.norm_def, incl_val, Space.val_sub, hi.asCLM_val, hv.asCLM_val]
    exact he _ x.property

-- end internal

/-- Strong-star criterion using neighboring-level comparison to a reference wave. -/
theorem with_ref (h : b.Valid m I s) (hs : m = .raw → 0 ≤ s)
    (ht : t₀ ∈ I) (hr : r₀ ∈ I) (ht' : Tendsto t l (𝓝[I] t₀))
    (hr' : Tendsto r l (𝓝[I] r₀))
    {u : α → State ι → State ι} {C}
    (hu : ∀ᶠ i in l, (Y ι).Op s (Y ι) s (u i) C)
    (small : ∀ j, j = s ∨ j = s-1 → ∀ ε > 0, ∀ᶠ i in l,
      ∀ x, (Y ι).Has (j+1) x →
        (Y ι).norm j (u i x - b.U m (t i) (r i) x) ≤ ε * (Y ι).norm (j+1) x) :
    StrongStarAt
      (fun i => (Y ι).asCLM s (Y ι) s (u i)) l
      ((Y ι).asCLM s (Y ι) s (b.U m t₀ r₀)) := /-impl-/ by
  obtain ⟨D, _, w⟩ := h.evol.bounded
  have et := ht'.eventually self_mem_nhdsWithin
  have er := hr'.eventually self_mem_nhdsWithin
  refine criterion hu (w ht hr) ?_ ?_
  · intro x hx
    have hx' := hx.lower (le_add_of_nonneg_right zero_le_one)
    have tend : Tendsto (fun i => (t i, r i)) l (𝓝[I ×ˢ I] (t₀, r₀)) := by
      rw [nhdsWithin_prod_eq]
      exact ht'.prodMk hr'
    have h₁ := (h.joint_U hx' _ ⟨ht, hr⟩).comp tend
    refine h₁.of_close ((hu.and h₁.ev).mono fun _ ⟨op, hy⟩ => ((op.has hx').sub hy).bd) ?_
    refine tendsto_order.2 ⟨fun _ e => Eventually.of_forall fun _ =>
      e.trans_le ((Y ι).norm_nonneg _ _), fun ε hε => ?_⟩
    have hn := hx.bd.nonneg
    filter_upwards [small s (.inl rfl) (ε / ((Y ι).norm (s+1) x+1)) (by positivity)] with i hi
    exact (hi _ hx).trans_lt (by price only [hn, hε])
  · have hl : s-1 ≤ s := by price
    obtain ⟨B, _, g⟩ := (h.lower hl (fun e => by price [hs e])).evol.bounded
    obtain ⟨L, _, lip⟩ := h.evol.lip h.strong
    intro ε hε
    have he := small (s-1) (.inr rfl) (ε/2) (by positivity)
    rw [sub_add_cancel] at he
    -- Change times of the reference, using Lipschitz in the weaker norm.
    have cost : Tendsto (fun i => |t i-t₀| * L * D + B * (|r₀-r i| * L)) l (𝓝 0) := by
      have tt := (ht'.mono_right nhdsWithin_le_nhds).sub_const t₀
      have tr := (hr'.mono_right nhdsWithin_le_nhds).const_sub r₀
      simpa only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] using
        ((tt.abs.mul_const L).mul_const D).add ((tr.abs.mul_const L).const_mul B)
    filter_upwards [et, er, he, cost.eventually (gt_mem_nhds (half_pos hε)), hu]
      with i ti ri hi d op x hx
    change |t i-t₀| * L * D + B * (|r₀-r i| * L) < ε/2 at d
    have h₀ := (((op.has hx).sub ((w ti ri).has hx)).lower hl).bd.mono (hi x hx)
    have h₁ := (lip ti ht).bd ((w ht ri).bd hx.bd)
    have h₂ := (g ht hr).bd ((lip hr ri).bd hx.bd)
    rw [h.U_U ti ht ri hx] at h₁
    rw [(w ht hr).sub ((w hr ri).has hx) hx, h.U_U ht hr ri hx] at h₂
    have bnd := (h₀.add (h₁.add h₂)).norm_le
    rw [sub_add_sub_cancel _ (b.U m t₀ (r i) x), sub_add_sub_cancel] at bnd
    exact bnd.trans (by price only [d, hx.bd.nonneg])

/-- Strong-star continuity at a smoother reference. -/
theorem strongStarAt_U
    (ha : ∀ᶠ i in l, (a i).Bounds m I s M N) (hb : b.Valid m I (s+1))
    (hs : m = .raw → 0 ≤ s)
    (d : ℝ) (hd : 4 ≤ d) (hl : m = .raw → s-1 ≤ d)
    (hc : ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ I, Torus.Bd d (slice (a i) p - slice b p) ε)
    (ht : t₀ ∈ I) (hr : r₀ ∈ I) (ht' : Tendsto t l (𝓝[I] t₀))
    (hr' : Tendsto r l (𝓝[I] r₀)) :
    StrongStarAt
      (fun i => (Y ι).asCLM s (Y ι) s ((a i).U m (t i) (r i))) l
      ((Y ι).asCLM s (Y ι) s (b.U m t₀ r₀)) := /-impl-/ by
  let T := Metric.diam I + 1
  have dur {t r} (ht : t ∈ I) (hr : r ∈ I) : |t-r| ≤ T :=
    (Metric.dist_le_diam_of_mem hb.compact.isBounded ht hr).trans
      (le_add_of_nonneg_right zero_le_one)
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨C, _, e⟩ := uniform_fixed ι m s M N T
  have et := ht'.eventually self_mem_nhdsWithin
  have er := hr'.eventually self_mem_nhdsWithin
  have hv := hb.lower (show s ≤ s+1 by price) (fun h => by price [hs h])
  refine with_ref hv hs ht hr ht' hr' (C := C) ?_ ?_
  · filter_upwards [et, er, ha] with i ti ri ha
    exact e ha ti ri (dur ti ri)
  intro j hj ε hε
  obtain ⟨A, B, hb⟩ := hb
  obtain ⟨D, hD, g⟩ := op_U_sub ι j (max M A) (max N B) T m d hd
    (fun h => by price [hl h])
  have hdt := mul_pos hD hT
  have hd' := div_pos hε hdt
  filter_upwards [et, er, ha, hc _ hd'] with i ti ri ha diff x hx
  have op := g
    ((ha.lower (by price) (fun h => by price [hs h])).mono (le_max_left ..) (le_max_left ..))
    ((hb.lower (by price) (fun h => by price [hs h])).mono (le_max_right ..) (le_max_right ..))
    diff ti ri (dur ti ri)
  suffices cost : D * |t i-r i| * (ε/(D*T)) ≤ ε from (op.mono cost).norm_le hx
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dur ti ri) hD.le) hd'.le).trans_eq
    (mul_div_cancel₀ _ hdt.ne')

theorem Valid.strongStarAt_U_time
    (h : b.Valid m I s) (hs : m = .raw → 0 ≤ s)
    (ht : t₀ ∈ I) (hr : r₀ ∈ I) (ht' : Tendsto t l (𝓝[I] t₀))
    (hr' : Tendsto r l (𝓝[I] r₀)) :
    StrongStarAt
      (fun i => (Y ι).asCLM s (Y ι) s (b.U m (t i) (r i))) l
      ((Y ι).asCLM s (Y ι) s (b.U m t₀ r₀)) := /-impl-/ by
  obtain ⟨C, e⟩ := h.op_U
  refine with_ref h hs ht hr ht' hr' (C := C) ?_ ?_
  · filter_upwards [ht'.eventually self_mem_nhdsWithin, hr'.eventually self_mem_nhdsWithin]
      with i ti ri
    exact e _ ti _ ri
  · intro j _ ε hε
    filter_upwards with i x hx
    rw [sub_self, (Y ι).norm_zero]
    exact mul_nonneg hε.le hx.bd.nonneg

end StrongStar

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq
