module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coefficient classes and levels

Levels are bounds on the coefficients (`Bounds`) or availability
of such a bound (`Valid`). The low norm controls all the
paradifferential operators and the raw operator at low levels.
We also give criteria in terms of spacetime smoothness, and a
smooth clamp to keep strict hyperbolicity.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Set Torus Filter
open scoped ContDiff Topology
open scoped Accelerate FastAdditive

namespace WP
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- begin internal

private def sym (p : WP) : WP :=
  (fun i j => (p.c i j + p.c j i) / 2, p.d)

private theorem sym_self {p : WP} (h : ∀ i j, p.c i j = p.c j i) : sym p = p := by
  refine Prod.ext ?_ rfl
  funext i j
  change (p.c i j + p.c j i) / 2 = p.c i j
  rw [h i j]
  ring

/-- Blend completed square matrix towards identity. -/
private def blend (p : WP) (r : ℝ) : WP :=
  (fun i j => r^2 * p.c i j + (1-r) * (if i = j then (1 : ℝ) else 0), fun i => r * p.d i)

private theorem blend_quad (p : WP) (r : ℝ) (ξ : X 3) :
    (blend p r).quad ξ = r^2 * p.quad ξ + (1-r) * ∑ i, (ξ i)^2 := by
  calc
    _ = r^2 * p.quad ξ + (1-r) *
        ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j := by
      simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold blend a c d
      ring
    _ = _ := by simp [ite_mul, sq]

-- end internal

/-- Smooth clamping, with parameters. -/
theorem exists_clip_on {s : Set E} (hs : IsClosed s) {P : E → WP} (hP : ContDiff ℝ ∞ P)
    (hp : ∀ x ∈ s, (P x).Good) :
    ∃ f : E → WP, ContDiff ℝ ∞ f ∧ (∀ x, (f x).Good) ∧
      ∀ x ∈ s, ∀ᶠ y in 𝓝 x, (∀ i j, (P y).c i j = (P y).c j i) → f y = P y := /-impl-/ by
  let p := sym ∘ P
  have hc : ContDiff ℝ ∞ p := by
    unfold p Function.comp sym c d
    fun_prop
  obtain ⟨w, cw, hw, ew, bw⟩ := cutoff_closed hs (quad_open.preimage hc.continuous)
    (fun x hx => by
      change ∀ ξ ≠ 0, 0 < (sym (P x)).quad ξ
      rw [sym_self (hp _ hx).1]; exact (hp _ hx).2)
  refine ⟨fun x => blend (p x) (w x), ?_, fun x => ⟨?_, ?_⟩, ?_⟩
  · unfold blend c d
    fun_prop
  · intro i j
    simp only [blend, p, Function.comp_apply, sym, c]
    simp only [eq_comm, add_comm, mul_comm]
  · intro ξ hξ
    rw [blend_quad]
    rcases (bw x).1.eq_or_lt with e | e
    · simp only [← e, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero, one_mul, zero_add]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hξ
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos e _) (hw (subset_closure e.ne') ξ hξ))
        (mul_nonneg (sub_nonneg.mpr (bw x).2) (by positivity))
  · intro x hx
    filter_upwards [ew x hx] with y hy he
    simp [p, sym_self he, hy, blend, c, d]

end WP

/-- Smooth clamping for qualitative hyperbolic extension from a compact range. -/
theorem WP.exists_clip {s : Set WP} (hs : IsCompact s) (hp : ∀ p ∈ s, p.Good) :
    ∃ f : WP → WP, ContDiff ℝ ∞ f ∧ (∀ p, (f p).Good) ∧
      ∀ p ∈ s, ∀ᶠ q in 𝓝 p, (∀ i j, q.c i j = q.c j i) → f q = q :=
  WP.exists_clip_on hs.isClosed contDiff_id hp

namespace LinearEq

variable {ι : Type} [Fintype ι]
variable {a : LinearEq ι} {I J : Set ℝ} {s t M M' N N' : ℝ} {m : Mode}

theorem Low.subset (h : a.Low I M) (hs : J ⊆ I) : a.Low J M := /-impl-/
  { h with
    c1 := fun x hx => h.c1 x (hs hx)
    cont := h.cont.mono fun _ => fun hx => hs hx
    good := fun x hx => h.good x (hs hx)
    quad := fun x hx => h.quad x (hs hx)
    dt := fun x hx => h.dt x (hs hx)
    bd := fun t ht => h.bd t (hs ht) }

theorem Low.mono (h : a.Low I M) (hle : M ≤ M') : a.Low I M' := /-impl-/
  { h with
    one := h.one.trans hle
    quad := fun x hx ξ => (h.quad x hx ξ).trans
      (mul_le_mul_of_nonneg_right hle ((h.good x hx).quad_nonneg _))
    dt := fun x hx => (h.dt x hx).trans hle
    bd := fun x hx => (h.bd x hx).mono hle }

theorem Bounds.valid (h : a.Bounds m I s M N) : a.Valid m I s := /-impl-/ ⟨_, _, h⟩

theorem Bounds.subset (h : a.Bounds m I s M N) (hs : J ⊆ I) (ho : OrdConnected J)
    (hc : IsCompact J) : a.Bounds m J s M N := /-impl-/
  { h with interval := ho, compact := hc, low := h.low.subset hs,
           high := fun e x hx => h.high e x (hs hx) }

theorem Bounds.mono (h : a.Bounds m I s M N) (hM : M ≤ M') (hN : N ≤ N') :
    a.Bounds m I s M' N' := /-impl-/
  { h with low := h.low.mono hM, nonneg := h.nonneg.trans hN,
           high := fun e x hx => (h.high e x hx).mono hN }

theorem Bounds.lower (h : a.Bounds m I s M N) (hle : t ≤ s) (ht : m = .raw → -1 ≤ t) :
    a.Bounds m I t M N := /-impl-/
  { h with level := ht, high := fun e x hx => (h.high e x hx).lower (by gcongr) }

theorem Low.bounds_para (h : a.Low I M) (ho : OrdConnected I) (hc : IsCompact I)
    (c : ConeCover 3) (b : ℕ) (s : ℝ) : a.Bounds (.para c b) I s M 0 := /-impl-/
  ⟨ho, hc, h, le_rfl, by simp, by simp⟩

theorem Low.bounds (h : a.Low I M) (ho : OrdConnected I) (hc : IsCompact I)
    (m : Mode) (hl : -1 ≤ s) (hu : s ≤ 6) : a.Bounds m I s M M := /-impl-/
  ⟨ho, hc, h, zero_le_one.trans h.one, fun _ => hl, fun _ x hx => (h.bd x hx).lower (by linarith)⟩

namespace Valid

variable (h : a.Valid m I s)
include h

theorem interval : OrdConnected I := by obtain ⟨_, _, h⟩ := h; exact h.interval

theorem compact : IsCompact I := by obtain ⟨_, _, h⟩ := h; exact h.compact

theorem low : ∃ M, a.Low I M := by obtain ⟨_, _, h⟩ := h; exact ⟨_, h.low⟩

theorem level : m = .raw → -1 ≤ s := by obtain ⟨_, _, h⟩ := h; exact h.level

theorem subset (hs : J ⊆ I) (ho : OrdConnected J) (hc : IsCompact J) :
    a.Valid m J s := by
  obtain ⟨_, _, h⟩ := h
  exact (h.subset hs ho hc).valid

theorem uIcc {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) : a.Valid m (uIcc p q) s :=
  h.subset (h.interval.uIcc_subset hp hq) ordConnected_uIcc isCompact_uIcc

theorem lower (hle : t ≤ s) (ht : m = .raw → -1 ≤ t) : a.Valid m I t := by
  obtain ⟨_, _, h⟩ := h
  exact (h.lower hle ht).valid

theorem para (c : ConeCover 3) (b : ℕ) (t : ℝ) : a.Valid (.para c b) I t := by
  obtain ⟨_, _, h⟩ := h
  exact (h.low.bounds_para h.interval h.compact ..).valid

theorem of_low (m' : Mode) (hl : -1 ≤ t) (hu : t ≤ 6) :
    a.Valid m' I t := by
  obtain ⟨_, _, h⟩ := h
  exact (h.low.bounds h.interval h.compact _ hl hu).valid

end Valid

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.compact_image_slab {E : Type} [TopologicalSpace E]
    {u : X 4 → E} (hc : IsCompact I) (hu : ContinuousOn u {x | x 0 ∈ I})
    (hp : ∀ t ∈ I, Per (slice u t)) : IsCompact (u '' {x | x 0 ∈ I}) := /-impl-/ by
  let K := (Function.uncurry X.cons) '' (I ×ˢ closure (cube 3))
  have hk : IsCompact K :=
    (hc.prod (isBounded_cube 3).isCompact_closure).image X.continuous_cons
  have hs : K ⊆ {x | x 0 ∈ I} := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    exact ht
  have he : u '' {x | x 0 ∈ I} = u '' K := by
    apply Subset.antisymm _ (image_mono hs)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := (existsUnique_cube x.tail).exists
    refine ⟨_, mem_image_of_mem _ (mk_mem_prod hx (subset_closure hk)), ?_⟩
    exact (hp _ hx x.tail k).trans (congrArg u (X.cons_tail x))
  rw [he]
  exact hk.image_of_continuousOn (hu.mono hs)

/-- Obtain the quantitative bound by compactness. Nontriviality of the
interval ensures periodicity of ambient time derivatives follows. -/
theorem exists_low (ho : OrdConnected I) (hc : IsCompact I) (hi : I.Nontrivial)
    (hw : COn 1 a.wp {x | x 0 ∈ I}) (ha : ContinuousOn a {x | x 0 ∈ I})
    (hg : ∀ x, x 0 ∈ I → (a.wp x).Good)
    (hb : ∀ t ∈ I, Torus.Bd 5 (slice a t) M) : ∃ L, a.Low I L := /-impl-/ by
  have hu : UniqueDiffOn ℝ I := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hi.exists_ne x
    exact (uniqueDiffOn_uIcc e _ right_mem_uIcc).mono (ho.uIcc_subset hy hx)
  have hp : ∀ t ∈ I, Per (slice a.wp t) := fun t ht =>
    (hb t ht).has.per.comp Prod.fst
  obtain ⟨L, hL, hq⟩ := exists_quad_bound (compact_image_slab hc hw.continuousOn hp)
    (by rintro _ ⟨x, hx, rfl⟩; exact hg x hx)
  obtain ⟨K, hK⟩ := (compact_image_slab hc (hw.pd 0 (l := 0) (by simp)).continuousOn
    (per_slice_pd hu hw hp 0)).bddAbove_image continuous_norm.continuousOn
  refine ⟨max L (max K M), hL.trans (le_max_left ..), hw, ha, hg, ?_, ?_, ?_⟩
  · exact fun x hx ξ => (hq _ (mem_image_of_mem _ hx) ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) ((hg x hx).quad_nonneg _))
  · exact fun x hx => le_max_of_le_right (le_max_of_le_left
      (hK (mem_image_of_mem _ (mem_image_of_mem _ hx))))
  · exact fun t ht => (hb t ht).mono (le_max_of_le_right (le_max_right ..))

theorem valid_of_COn (ho : OrdConnected I) (hc : IsCompact I) (hi : I.Nontrivial)
    {k : ℕ} (hk : 5 ≤ k) (ha : COn k a {x | x 0 ∈ I}) (hp : ∀ t ∈ I, Per (slice a t))
    (hg : ∀ x, x 0 ∈ I → (a.wp x).Good)
    (hl : -1 ≤ s) (hu : s-1 ≤ k) : a.Valid .raw I s := /-impl-/ by
  have path := hPath_slice ha hp
  obtain ⟨N, hN⟩ := hc.bddAbove_image path.hnorm
  have bd t (ht : t ∈ I) : Torus.Bd k (slice a t) (max N 0) :=
    ⟨path.has t ht, le_max_of_le_left (hN (mem_image_of_mem _ ht))⟩
  have hw := ha.lower (l := 1) (by exact_mod_cast (show 1 ≤ 5 by decide).trans hk)
  obtain ⟨L, hL⟩ := exists_low ho hc hi (fun x hx => (hw x hx).fst) ha.continuousOn hg
    (fun t ht => (bd t ht).lower (by exact_mod_cast hk))
  exact ⟨L, max N 0, ho, hc, hL, le_max_right .., fun _ => hl,
    fun _ t ht => (bd t ht).lower hu⟩

theorem exists_low_of_COn (ho : OrdConnected I) (hc : IsCompact I) (hi : I.Nontrivial)
    (ha : COn 5 a {x | x 0 ∈ I}) (hp : ∀ t ∈ I, Per (slice a t))
    (hg : ∀ x, x 0 ∈ I → (a.wp x).Good) : ∃ L, a.Low I L := /-impl-/
  (valid_of_COn ho hc hi le_rfl ha hp hg le_rfl (by norm_num)).low

/-- From spacetime bounds directly. -/
theorem low_of_COn (ι : Type) [Fintype ι] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {a : LinearEq ι} {I : Set ℝ} {M : ℝ}, 1 ≤ M →
      COn 5 a {x | x 0 ∈ I} → (∀ t ∈ I, Per (slice a t)) →
      (∀ x, x 0 ∈ I → (a.wp x).Good) →
      (∀ x, x 0 ∈ I → ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (a.wp x).quad ξ) →
      (∀ x, x 0 ∈ I → ∀ w : List (Fin 4), w.length ≤ 5 → ‖pds w a x‖ ≤ M) →
      a.Low I (C*M) := /-impl-/ by
  obtain ⟨C, -, hC⟩ := torus_bd_contDiff (Coeff ι) 3 5
  simp only [Nat.cast_ofNat] at hC
  refine ⟨max C 1, le_max_right .., ?_⟩
  intro a I M hM ha hp hg hq hb
  have hl := zero_le_one.trans hM
  have hle := le_mul_of_one_le_left hl (le_max_right C 1)
  refine ⟨hM.trans hle, ?_, ha.continuousOn, hg, ?_, ?_, ?_⟩
  · exact fun x hx => (ha.lower (l := 1) (by decide) x hx).fst
  · exact fun x hx ξ => (hq x hx ξ).trans
      (mul_le_mul_of_nonneg_right hle ((hg x hx).quad_nonneg _))
  · intro x hx
    have e : pd 0 a.wp x = (pd 0 a x).1 :=
      pd_clm _ (.fst ..) ((ha x hx).diff (by decide))
    rw [e]
    exact (le_max_left ..).trans ((hb x hx [0] (by simp)).trans hle)
  · intro t ht
    refine (hC (hp t ht) ?_ ?_).mono (mul_le_mul_of_nonneg_right (le_max_left ..) hl)
    · exact contDiff_iff_contDiffAt.mpr fun x => cAt_slice (ha _ ht)
    · intro w hw x _
      rw [pds_slice w ((ha _ ht).lower (by exact_mod_cast hw))]
      exact hb _ ht _ (by simpa using hw)

end LinearEq

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
