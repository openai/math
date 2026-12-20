module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Spine
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Limits
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Concentration
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexBetween

noncomputable section
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open WithLp
open Finset Filter Topology
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {K : Type} [Field K] {σ₀ : Arch K}
variable {E F X : Type}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Finite X]

def up (f : E → F) (x : Grove E) : Grove F := toLp 2 (f x.fst, x.snd)

lemma affine {f : E → F} (h : Isometry f) :
    ∃ (r : E →ₗᵢ[ℝ] F) (z : F), ∀ x, f x = r x + z := by
  refine ⟨h.affineIsometryOfStrictConvexSpace.linearIsometry, f 0, fun x => ?_⟩
  simpa using h.affineIsometryOfStrictConvexSpace.map_vadd 0 x

lemma up_iso {f : E → F} (h : Isometry f) : Isometry (up f) :=
  Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq, Duet.dist_sq x]
    simp [up,h.dist_eq]

lemma up_dist (f g : E → F) (x : Grove E) :
    dist (up f x) (up g x) = dist (f x.fst) (g x.fst) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
  simp [up]

def Frost.affinePull (H : Frost (Grove F) ℂ) (f : E → F) (h : Isometry f) :
    Frost (Grove E) ℂ where
  ice := H.ice.pull (up f)
  exact_dist x y := by rw [QPrice.pull_dist, H.exact_dist, (up_iso h).dist_eq]
  hom L T s hs := by
    obtain ⟨r,z,e⟩ := affine h
    have a : up f ∘ (s • ·) = Grove.over (· + (z - s • z)) ∘ ((s • ·) ∘ up f) := by
      funext x
      refine ofLp_injective _ (Prod.ext ?_ rfl)
      change f (s • x.fst) = s • f x.fst + _
      rw [e,e,map_smul,smul_add]
      abel
    rw [QPrice.pull_real, QPrice.pull_real, ← Layout.map_comp, a, Layout.map_comp,
      H.translate, Layout.map_comp, H.hom _ _ hs]

namespace Sky

variable {v : Flavor K} {t : ℕ+}

def pull (A : Sky (Grove F) σ₀) (f : E → F) (h : Isometry f) : Sky (Grove E) σ₀ where
  frost := A.frost.affinePull f h
  law v t := {
    Ω := (A.law v t).Ω
    μ := (A.law v t).μ
    q ω := ((A.law v t).q ω).pull _ (up_iso h)
    dom ω _ _ L T := (A.law v t).dom ω (L.map _) T }
  cold t ω _ _ L T := A.cold t ω (L.map _) T
  pf t _ _ L := A.pf t (L.map _)

def uniform (J : Type) [Fintype J] [Nonempty J] : Mean J where
  avg f := 𝔼 j, f j
  const := Fintype.expect_const
  add _ _ := expect_add_distrib ..
  const_mul _ _ := (mul_expect ..).symm
  mono _ _ h := expect_le_expect fun j _ => h j

lemma avg_dev {Ω : Type*} (μ : Mean Ω) {J : Type} [Fintype J] [Nonempty J]
    (g : J → Ω → ℝ) (nn : ∀ i x, 0 ≤ g i x)
    {C : ℝ} (h : ∀ x, (𝔼 i, g i x) ≤ C) : (𝔼 i, μ.avg (g i)) ≤ C := by
  have hn (x) : 0 ≤ 𝔼 i, g i x := expect_nonneg fun i _ => nn i x
  have := μ.le_const (Mean.Bounded.sandwich (.const 0) (.const C) hn h) h
  simpa only [expect_eq_sum_div_card, Mean.div_const, Mean.sum] using this

def defect (f : E → E) (L : Layout (Grove E) X) (T : X → v.L)
    (q : Quote (Grove E) v t) :=
  |q.price.real (L.map (up f)) T - q.price.real L T|

lemma b_defect (f : E → E) (L : Layout (Grove E) X) (T : X → v.L) :
    Mean.Bounded (defect (v := v) (t := t) f L T) := by
  obtain ⟨C,h⟩ := (Quote.bounded (v := v) (t := t) (L.map (up f)) T).sub
    (Quote.bounded L T)
  exact ⟨C, fun q => by rw [defect, abs_abs]; exact h q⟩

def errorMean (A : Sky (Grove E) σ₀) (v : Flavor K) (t : ℕ+)
    (f : E → E) (L : Layout (Grove E) X) (T : X → v.L) :=
  (A.law v t).μ.avg (fun ω => defect f L T ((A.law v t).q ω))

lemma e_nn (A : Sky (Grove E) σ₀) (v : Flavor K) (t : ℕ+)
    (f : E → E) (L : Layout (Grove E) X) (T : X → v.L) :
    0 ≤ errorMean A v t f L T :=
  Mean.ge_const _ ((b_defect ..).comp _) fun _ => abs_nonneg _

def Invariant (A : Sky (Grove E) σ₀) (f : E → E) : Prop :=
  ∀ (v : Flavor K) (t : ℕ+) (ω) {X : Type} [Finite X] (L : Layout (Grove E) X) (T),
    let p := ((A.law v t).q ω).price
    p.real (L.map (up f)) T = p.real L T

lemma invariant_limit {J : Type} (u : Ultrafilter J) (A : J → Sky (Grove E) σ₀) :
    ∃ B : Sky (Grove E) σ₀, ∀ f : E → E,
      (∀ (v : Flavor K) (t : ℕ+) {X : Type} [Finite X] (L : Layout (Grove E) X) (T),
        Tendsto (fun j => errorMean (A j) v t f L T) u (𝓝 0)) → Invariant B f := by
  obtain ⟨B,h⟩ := Sky.limit u A
  refine ⟨B, ?_⟩
  intro f e v t ω X _ L T
  obtain ⟨p,c⟩ := h v t ω
  have h0 := at_zero p (defect f L T) (fun _ => abs_nonneg _) (b_defect ..) (e ..)
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique
    ((c ..).sub (c ..)).abs h0))

section Rotation

def weight (L : Layout (Grove E) X) :=
  ∑ i ∈ L.finite_supp.toFinset, ‖i.fst‖ * Real.log (Nat.card (L.Leg i))

lemma rotate_quote {ε : ℝ} (lot : FrameLot E ε)
    (q : Quote (Grove lot.F) v t) (f : E →ₗᵢ[ℝ] E) (L : Layout (Grove E) X) (T : X → v.L) :
    (𝔼 j, defect f L T (q.pull _ (up_iso (lot.frame j).isometry))) ≤ ε * weight L := by
  let g (r : E →ₗᵢ[ℝ] lot.F) := q.price.real (L.map (up r)) T
  simp only [defect, Quote.pull_real, ← Layout.map_comp]
  refine lot.estimate f g (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (QPrice.nn_log_card _)) ?_
  intro r s δ _ h
  refine (q.move_all L T (up r) (up s)).trans ?_
  rw [weight, mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [up_dist, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (QPrice.nn_log_card _)

def rotated {ε : ℝ} (lot : FrameLot E ε) (A : Sky (Grove lot.F) σ₀) (j : lot.J) :
    Sky (Grove E) σ₀ :=
  A.pull _ (lot.frame j).isometry

lemma rotated_error {ε : ℝ} (lot : FrameLot E ε)
    (A : Sky (Grove lot.F) σ₀) (v : Flavor K) (t : ℕ+) (f : E →ₗᵢ[ℝ] E)
    (L : Layout (Grove E) X) (T : X → v.L) :
    (𝔼 j, errorMean (rotated lot A j) v t f L T) ≤ ε * weight L :=
  avg_dev (A.law v t).μ
    (fun j ω => defect f L T (((rotated lot A j).law v t).q ω))
    (fun _ _ => abs_nonneg _) (fun ω => rotate_quote lot ((A.law v t).q ω) f L T)

lemma rotational (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
      Nonempty (Sky (Grove F) σ₀)) :
    ∃ B : Sky (Grove E) σ₀, ∀ f : E →ₗᵢ[ℝ] E, Invariant B f := by
  obtain ⟨ε,-,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let lot n := (FrameLot.exists_lot E (pos n)).some
  let A n := (h (lot n).F).some
  let R (x : Σ n, (lot n).J) := rotated (lot x.1) (A x.1) x.2
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨m,-⟩ := Typical.disintegration u (fun n => uniform (lot n).J)
  obtain ⟨p⟩ := m.nonempty
  obtain ⟨B,hB⟩ := invariant_limit p.f R
  refine ⟨B, fun f => hB f ?_⟩
  intro v t X _ L T
  refine p.tendsto_zero (.of_forall fun n => ?_) (.of_forall fun _ _ => e_nn ..) ?_
  · generalize (fun j => errorMean (R ⟨n,j⟩) v t f L T) = g
    obtain ⟨c,hc⟩ := (Set.finite_range (fun j => |g j|)).bddAbove
    exact ⟨c, fun j => hc ⟨j,rfl⟩⟩
  refine squeeze_zero (fun _ => expect_nonneg fun _ _ => e_nn ..)
    (fun n => rotated_error (lot n) (A n) v t f L T) ?_
  simpa using (lim.mono_left (Ultrafilter.of_le _)).mul_const (weight L)

end Rotation

section Lift

open scoped RealInnerProductSpace
open Submodule

def loft (n : ℝ) (x : E) : Duet E ℝ := toLp 2 (x,n)

lemma loft_iso (n : ℝ) : Isometry (loft (E := E) n) :=
  Isometry.of_dist_eq fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Duet.dist_sq]
    simp [loft]

lemma reflection_cost (v w : E) :
    dist ((ℝ ∙ v).reflection (v + w)) (v - w) = 2 * |⟪v,w⟫| / ‖v‖ := by
  rw [map_add, reflection_mem_subspace_eq_self (mem_span_singleton_self v), sub_eq_add_neg,
    dist_add_left, reflection_singleton_apply, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
  norm_num [two_smul, ← add_smul, ← two_mul, norm_smul]
  by_cases h : ‖v‖ = 0
  · simp [h]
  field_simp

lemma tilt {f : E → E} (hf : Isometry f) :
    ∃ R : ℝ → Duet E ℝ →ₗᵢ[ℝ] Duet E ℝ, ∀ x,
      Tendsto (fun n => dist (loft n (f x)) (R n (loft n x))) atTop (𝓝 0) := by
  obtain ⟨r,z,e⟩ := affine hf
  let s := (2:ℝ)⁻¹ • z
  have ss : s + s = z := by unfold s; rw [← add_smul]; norm_num
  let v n := loft n s
  let flip := ((LinearIsometryEquiv.neg ℝ).toLinearIsometry.comp r).withLpProdMap 2 (.id : ℝ →ₗᵢ[ℝ] ℝ)
  refine ⟨fun n => (ℝ ∙ v n).reflection.toLinearIsometry.comp flip, fun x => ?_⟩
  let w := -r x - s
  have h : Tendsto (fun n => ‖v n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_abs_self n).trans (norm_snd_le E (v n))) tendsto_id
  refine (tendsto_const_nhds.div_atTop (a := 2 * |⟪s,w⟫|) h).congr (fun n => ?_)
  change _ = dist (loft n (f x)) ((ℝ ∙ v n).reflection (loft n (-r x)))
  have a : loft n (f x) = v n - loft 0 w := by
    refine ofLp_injective _ (Prod.ext (show f x = s - w from ?_) (sub_zero _).symm)
    rw [e, ← ss]
    unfold w; abel
  have b : loft n (-r x) = v n + loft 0 w := by
    refine ofLp_injective _ (Prod.ext (show -r x = s + w from ?_) (add_zero _).symm)
    unfold w; abel
  rw [dist_comm,a,b,reflection_cost,prod_inner_apply]
  simp [v, loft]

lemma full_sym [FiniteDimensional ℝ E]
    (A : Sky (Grove (Duet E ℝ)) σ₀) (h : ∀ r : Duet E ℝ →ₗᵢ[ℝ] Duet E ℝ, Invariant A r) :
    ∃ B : Sky (Grove E) σ₀, B.Symmetric := by
  let u := Ultrafilter.of (atTop : Filter ℝ)
  let a n := A.pull (loft n) (loft_iso n)
  obtain ⟨B,hB⟩ := invariant_limit u a
  suffices g : ∀ f : E → E, Isometry f → Invariant B f from
    ⟨B, fun v t ω _ _ L T f hf => g f hf v t ω L T⟩
  intro f hf
  obtain ⟨R,lim⟩ := tilt hf
  refine hB f ?_
  intro v t X _ L T
  let bound n := ∑ i ∈ L.finite_supp.toFinset,
    dist (loft n (f i.fst)) (R n (loft n i.fst)) * Real.log (Nat.card (L.Leg i))
  have tend : Tendsto bound u (𝓝 0) := by
    simpa using (tendsto_finsetSum L.finite_supp.toFinset
      (fun i _ => (lim i.fst).mul_const (Real.log (Nat.card (L.Leg i))))).mono_left
        (Ultrafilter.of_le _)
  refine squeeze_zero (fun _ => e_nn ..) (fun n => ?_) tend
  refine Mean.le_const _ ((b_defect ..).comp _) (fun ω => ?_)
  let q := (A.law v t).q ω
  change |q.price.real ((L.map (up f)).map (up (loft n))) T -
    q.price.real (L.map (up (loft n))) T| ≤ _
  rw [← h (R n) v t ω (L.map (up (loft n))) T, ← Layout.map_comp, ← Layout.map_comp]
  have := q.move_all L T (up (loft n ∘ f)) (up (R n ∘ loft n))
  simp only [up_dist] at this
  exact this

end Lift
end Sky

public theorem symmetrize : Symmetrize := by
  intro K _ _ _ σ₀ h E _ _ _
  obtain ⟨A,hA⟩ := Sky.rotational (Duet E ℝ) h
  exact Sky.full_sym A hA

end OAI.NumberTheory.BSD.RADCOM.TPM
