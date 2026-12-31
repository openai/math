module

public import OAI.NumberTheory.Langlands.Duality.Over
public import OAI.NumberTheory.Langlands.Duality.Fseq
import OAI.NumberTheory.Langlands.FRep.PeriodLift
import OAI.NumberTheory.Langlands.FRep.TrivializedMap

/-!
# Orthogonality of the local conditions

A cocycle lifts if the period parameters of the connecting map lift.
This is where the Be parameter space involving *only* de Rham periods
matters: even for a lifting problem arising from a de Rham cocycle (g),
we have enough control.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality.Form

open DFun Fseq Function
open scoped TensorProduct

section

variable {k U V W : Type} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]
variable {A : Type} [CommRing A] [Algebra k A]

private def pairPT (f : U →ₗ[k] V →ₗ[k] W) :
    PT k k U A →ₗ[k] PT k k V A →ₗ[k] PT k k W A :=
  TensorProduct.curry (
    (PT.equivTensor k k W A).symm.toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.lift f) (TensorProduct.lift (LinearMap.mul k A)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k U A V A).toLinearMap ∘ₗ
      TensorProduct.map (PT.equivTensor k k U A).toLinearMap (PT.equivTensor k k V A).toLinearMap)

private theorem pairPT_tmul (f : U →ₗ[k] V →ₗ[k] W) (u : U) (v : V) (a b : A) :
    pairPT f (PT.tmul k k u a) (PT.tmul k k v b) = PT.tmul k k (f u v) (a*b) := by
  simp [pairPT]

end

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →ₜ* ℚ_[p]}
variable {X Y : FRep ℚ_[p] G} (P : Form χ X Y) (x : X.Z1)

private def bond : x.extension →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] P.Over x where
  toFun v := (-P.b v.1).prod (v.2 • LinearMap.id)
  map_add' u v := LinearMap.ext fun y => by
    change ((-P.b (u.1+v.1)) y, (u.2+v.2) • y) =
      (-P.b u.1 y + -P.b v.1 y, u.2 • y + v.2 • y)
    rw [map_add, neg_add, add_smul]; rfl
  map_smul' r u := LinearMap.ext fun y => by
    change ((-P.b (r • u.1)) y, (r * u.2) • y) =
      (r • (-P.b u.1 y), r • u.2 • y)
    rw [map_smul, ← smul_neg, mul_smul]; rfl

private theorem bond_equiv (g u y) :
    bond P x (x.extension.ρ g u) (Y.ρ g y) = (P.Over x).ρ g (bond P x u y) := by
  refine Prod.ext ?_ ?_
  · change -P.b (X.ρ g u.1 + u.2 • x g) (Y.ρ g y) =
      χ g * -P.b u.1 y - P.b (x g) (Y.ρ g (u.2 • y))
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      P.equiv, map_smul, map_smul, mul_neg, neg_add]
    rw [sub_eq_add_neg]
  · exact (map_smul (Y.ρ g) u.2 y).symm

variable {A : Type} [CommRing A] [Algebra ℚ_[p] A] (σ : Representation ℚ_[p] G A)

private theorem bond_diag (hm : ∀ g a b, σ g (a*b) = σ g a * σ g b)
    (g u v) :
    pairPT (bond P x) (x.extension.diag σ g u) (Y.diag σ g v) =
      (P.Over x).diag σ g (pairPT (bond P x) u v) := by
  induction u using PT.induction_on with
  | zero => simp
  | add _ _ i j => simp only [map_add, LinearMap.add_apply, i, j]
  | tmul =>
    induction v using PT.induction_on with
    | zero => simp
    | add _ _ i j => simp only [map_add, i, j]
    | tmul =>
      rw [FRep.diag_tmul, FRep.diag_tmul, pairPT_tmul, pairPT_tmul, FRep.diag_tmul, hm, bond_equiv]

private theorem bond_project (u v) :
    left A (P.project x) (pairPT (bond P x) u v) =
      pairPT (LinearMap.lsmul ℚ_[p] Y) (left A x.proj u) v := by
  induction u using PT.induction_on with
  | zero => simp
  | add _ _ i j => simp only [map_add, LinearMap.add_apply, i, j]
  | tmul =>
    induction v using PT.induction_on with
    | zero => simp
    | add _ _ i j => simp only [map_add, i, j]
    | tmul =>
      rw [pairPT_tmul, left_tmul, left_tmul, pairPT_tmul]
      rfl

omit [TopologicalSpace G] in
private theorem smul_one_left (v : PT ℚ_[p] ℚ_[p] Y A) :
    pairPT (LinearMap.lsmul ℚ_[p] Y) (PT.tmul ℚ_[p] ℚ_[p] 1 1) v = v := by
  induction v using PT.induction_on with
  | zero => simp
  | add _ _ i j => simp only [map_add, i, j]
  | tmul y a => rw [pairPT_tmul, one_mul, show LinearMap.lsmul ℚ_[p] Y 1 y = y from one_smul _ _]

/-- If the cocycle trivializes after tensoring with a period ring,
then every invariant lifts. -/
public theorem lift_periods
    (h1 : ∀ g, σ g 1 = 1) (hm : ∀ g a b, σ g (a*b) = σ g a * σ g b)
    (h : X.mkH1 x ∈ X.trivialized σ 1) :
    Surjective (L σ (P.project x)) := by
  obtain ⟨u, hu, he⟩ := (x.mem_trivialized_iff_lift σ h1).mp h
  intro v
  refine ⟨⟨pairPT (bond P x) u v, fun g => by rw [← bond_diag P x σ hm, hu g, v.prop g]⟩,
    Subtype.ext ?_⟩
  change left A x.proj u = _ at he
  change left A (P.project x) (pairPT (bond P x) u v) = _
  rw [bond_project, he, smul_one_left]

variable [PeriodRings] [PeriodRingFacts] (i : G →* Gp p)

private theorem lift_T (hq : Surjective (D Y (q i))) (h : X.mkH1 x ∈ X.pCondition i .g) :
    Surjective (L (T i) (P.project x)) := by
  intro y
  obtain ⟨v, rfl⟩ := hq y
  obtain ⟨w, rfl⟩ := P.lift_periods x (BdR.rep i) (fun g => smul_one (i g))
    (fun g => smul_mul' (i g)) h v
  exact ⟨_, natural (q i) (P.project x) w⟩

public theorem orth_g_e (ci : Continuous i) (cY : Y.IsContinuous)
    (hq : Surjective (D Y (q i))) :
    P.Orth (X.pCondition i .g) (Y.pCondition i .e) := by
  refine P.orth_lift fun a ha => ?_
  obtain ⟨z, rfl⟩ := X.mkH1_surjective a
  exact ⟨z, rfl, (e_res i ci).lift cY (P.over_cont z cY) _ (e_surj i) (lift_T P z i hq ha)⟩

public theorem orth_f (ci : Continuous i) (cY : Y.IsContinuous)
    (hq : Surjective (D Y (q i))) :
    P.Orth (X.pCondition i .f) (Y.pCondition i .f) := by
  have le : X.pCondition i .f ≤ X.pCondition i .g :=
    FRep.trivialized_le (inclC i).toLinearMap ((inclC i).isIntertwining _ _) (inclC_one i)
  refine P.orth_lift fun a ha => ?_
  obtain ⟨z, rfl⟩ := X.mkH1_surjective a
  have lc := P.lift_periods z (BCris.rep i) (fun g => smul_one (i g))
    (fun g => smul_mul' (i g)) ha
  exact ⟨z, rfl, (f_res i ci).lift cY (P.over_cont z cY) _ (f_surj i)
    (L_prod _ lc (lift_T P z i hq (le ha)))⟩

end OAI.NumberTheory.Langlands.Duality.Form
