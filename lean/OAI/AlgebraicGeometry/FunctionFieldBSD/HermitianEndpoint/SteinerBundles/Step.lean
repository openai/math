module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Layer

/-!
Lifting a triangle across one layer. Assume the determinant already lifted;
choose arbitrary lifts on edges and adjust to the correct determinant. The
failure of the cyclic identity, divided by the square-zero parameter, is
then traceless. TrVanish on the special fibre enables a traceless correction.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

variable {Y Z : Scheme.{0}} {n : Type} [Fintype n] [DecidableEq n]

abbrev back (f : X ⟶ Y) (U : Fin 3 → Y.Opens) : Fin 3 → X.Opens :=
  fun i ↦ f ⁻¹ᵁ U i

lemma back_edge (f : X ⟶ Y) (U : Fin 3 → Y.Opens) (i) :
    f ⁻¹ᵁ edge U i = edge (back f U) i := rfl

lemma back_center (f : X ⟶ Y) (U : Fin 3 → Y.Opens) :
    f ⁻¹ᵁ center U = center (back f U) := by
  ext
  change _ ∈ (center U : Set Y) ↔ _ ∈ (center (back f U) : Set X)
  simp only [center, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

lemma Tri.unit {U : Fin 3 → X.Opens} {d : Fin 3 → X.Raw} (h : Tri U d) (i) :
    IsUnit (d i) := by
  obtain ⟨a, b, c⟩ : IsUnit (d 0) ∧ IsUnit (d 1) ∧ IsUnit (d 2) := by
    rw [← and_assoc, ← IsUnit.mul_iff, ← IsUnit.mul_iff, h.mul]; exact isUnit_one
  fin_cases i
  · exact a
  · exact b
  · exact c

lemma matMap_comp (q₀ : Z ⟶ X) (f : X ⟶ Y) (a : Matrix n n Y.Raw) :
    matMap (q₀ ≫ f) a = matMap q₀ (matMap f a) := by
  apply Matrix.ext; intro i j
  change (q₀ ≫ f).rawMap _ = _
  rw [Scheme.Hom.comp_rawMap]
  rfl

namespace Layer

variable {f : X ⟶ Y} {q : Z ⟶ Y} {t : Y.Raw} (H : Layer f q t)
include H

local notation "M" => Matrix n n Y.Raw

private lemma prod_lin (x a y b : M) :
    (x + t • a)*(y + t • b) = x*y + t • (a*y + x*b) := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, ← pow_two, H.sq, zero_smul,
    smul_mul_assoc, mul_smul_comm, smul_add]
  abel

private lemma correction (x y z a b c u : M)
    (eu : x*y*z = 1 + t • u)
    (h : -matMap q u =
      matMap q a + matMap q x * matMap q b * matMap q y * matMap q z +
        matMap q x * matMap q y * matMap q c * matMap q z) :
    (1 + t • a)*x*((1 + t • b)*y)*((1 + t • c)*z)=1 := by
  have e0 : matMap q (x*y*z) = 1 := by
    rw [eu, map_add, map_one, matMap_smul,
      (H.ann_raw t).mpr (by rw [← pow_two, H.sq]), zero_smul, add_zero]
  have mul (a x : M) : (1 + t • a)*x = x + t • (a*x) := by rw [add_mul, one_mul, smul_mul_assoc]
  rw [mul, mul, mul, H.prod_lin, H.prod_lin, eu, add_assoc, ← smul_add]
  apply add_eq_left.mpr
  apply H.smul_zero
  simp only [map_mul, mul_assoc] at e0 h
  simpa only [map_add, map_mul, add_mul, mul_assoc, e0, mul_one] using neg_eq_iff_add_eq_zero.mp h

lemma step [IsClosedImmersion f] [IsClosedImmersion q] [Nonempty n]
    {U : Fin 3 → Y.Opens} (aff : ∀ i, IsAffineOpen (edge U i))
    {g : Fin 3 → Matrix n n X.Raw} (cg : Cocycle (back f U) g)
    {d : Fin 3 → Y.Raw} (td : Tri U d) (det : ∀ i, f.rawMap (d i) = (g i).det)
    (q₀ : Z ⟶ X) (fac : q₀ ≫ f = q)
    (tv : TrVanish (back q U) (fun i ↦ matMap q₀ (g i))) :
    ∃ G : Fin 3 → M, Cocycle U G ∧ (∀ i, matMap f (G i) = g i) ∧
      ∀ i, (G i).det = d i := by
  choose A r e h using fun i ↦ H.lift_edge (aff i) (cg.reg i) (td.reg i)
    (td.unit i) (det i) (Classical.arbitrary n)
  have r' (i) := (r i).mono (center_edge U i)
  obtain ⟨u, eu, ru⟩ := H.error_mat
    ((((r' 0).lmul (r' 1)).lmul (r' 2)).sub RMat.one)
    (by rw [map_sub, map_mul, map_mul, e, e, e, cg.mul, map_one, sub_self])
  rw [sub_eq_iff_eq_add, add_comm] at eu
  rw [back_center] at ru
  obtain ⟨b, rb, tr, decomp⟩ := tv (-matMap q u) (fun i j ↦ (ru i j).neg)
    (by rw [trace_neg, neg_eq_zero, ← H.det, ← eu, det_mul, det_mul, h, h, h, td.mul])
  choose B rB eB using fun i ↦ closed_lift_mat q (aff i) (rb i)
  refine ⟨fun i ↦ (1 + t • B i)*A i, ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (RMat.one.add ?_).lmul (r i)
    simpa using (rB i).smul («M» := 1) (fun _ _ ↦ H.reg _)
  · have e₀ (i) : matMap q (A i) = matMap q₀ (g i) := by
      rw [← fac, matMap_comp, e]
    exact H.correction _ _ _ _ _ _ _ eu (by simpa only [e₀, eB])
  · rw [map_mul, map_add, map_one, matMap_smul, (H.ker t).mpr dvd_rfl,
      zero_smul, add_zero, one_mul, e]
  · rw [det_mul, (H.det _).mpr (by rw [eB, tr]), one_mul, h]

end Layer

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
