module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Tensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Local
import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.TwistedImage

/-!
# Rank one in a twisted tensor

Prove that a section of a tensor of twisted bundles, if of rank one,
neutralizes the twisting gerbe.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Slab

variable {X : Scheme.{0}} {R S : Type*} [CommRing R] [CommRing S] {i j : Type}

/-- The (redundant) vector of all two-by-two minors. -/
def minors (z : i × j → R) : (i × j) × (i × j) → R :=
  tVec z z - (fun p => tVec z z ((p.1.1, p.2.2), (p.2.1, p.1.2)))

lemma comp_minors (f : R →+* S) (z : i × j → R) :
    f ∘ minors z = minors (f ∘ z) := by
  funext p
  simp only [Function.comp_apply, minors, Pi.sub_apply, tVec_apply, map_sub, map_mul]

lemma minors_tVec (s : i → R) (t : j → R) :
    minors (tVec s t) = 0 := by
  funext p
  simp only [minors, Pi.sub_apply, tVec_apply, Pi.zero_apply, sub_eq_zero]
  ac_rfl

variable [Fintype i] [Fintype j]

private lemma split {A : Matrix j i R} (h : minors A.vec = 0)
    (ha : ∃ p, IsUnit (A.vec p)) :
    ∃ (F : Matrix Unit i R) (G : Matrix j Unit R)
      (F' : Matrix i Unit R) (G' : Matrix Unit j R),
      G * F = A ∧ F * F' = 1 ∧ G' * G = 1 := by
  classical
  obtain ⟨⟨a,b⟩, u⟩ := ha
  obtain ⟨v,e⟩ := isUnit_iff_exists_inv.mp (show IsUnit (A b a) from u)
  refine ⟨.of (fun _ x => A b x * v), .of (fun y _ => A y a),
    Matrix.single a () 1, Matrix.single () b v,
    Matrix.ext (fun y x => ?_), ?_, ?_⟩
  · have hz : A y a * A b x = A b a * A y x :=
      sub_eq_zero.mp (congrFun h ((a,y), (x,b)))
    rw [Matrix.mul_apply, Fintype.sum_unique, of_apply, of_apply, ← mul_assoc, hz,
      mul_comm _ (A y x), mul_assoc, e, mul_one]
  · ext ⟨⟩ ⟨⟩
    simp [e]
  · ext ⟨⟩ ⟨⟩
    simp [(mul_comm _ _).trans e]

private lemma splitGlobal {A : Matrix j i X.R0} (h : minors A.vec = 0)
    (ha : ∀ p : X.GeomPt, ∃ x, IsUnit (p.r0 (A.vec x))) :
    ∃ (F : Matrix Unit i X.R0) (G : Matrix j Unit X.R0)
      (F' : Matrix i Unit X.R0) (G' : Matrix Unit j X.R0),
      G * F = A ∧ F * F' = 1 ∧ G' * G = 1 := by
  choose f g f' g' e l r using fun p : X.GeomPt =>
    split (A := A.map p.r0) (by rw [vec_map, ← comp_minors, h, vmap_zero]) (ha p)
  refine ⟨R0.mat f, R0.mat g, R0.mat f', R0.mat g', R0.mat_ext ?_, R0.mat_ext ?_, R0.mat_ext ?_⟩
  all_goals intro p; rw [Matrix.map_mul, R0.eval_mat, R0.eval_mat]
  · exact e _
  · rw [l,rmap_one]
  · rw [r,rmap_one]

variable [DecidableEq i] [DecidableEq j] {A : X.TB i} {B : X.TB j} {z : i × j → X.R0}

lemma reg_minors (hz : (A.tensor B).Reg z) :
    ((A.tensor B).tensor (A.tensor B)).Reg (minors z) := by
  apply (hz.tensor hz).sub
  let e : Equiv.Perm ((i × j) × (i × j)) :=
    let s (p : (i × j) × (i × j)) := ((p.1.1, p.2.2), (p.2.1, p.1.2))
    ⟨s,s,fun _ => rfl,fun _ => rfl⟩
  have he : ((A.tensor B).tensor (A.tensor B)).reindex e =
      ((A.tensor B).tensor (A.tensor B)) := by
    apply TB.ext
    simp only [TB.mat_reindex, TB.mat_tensor]
    ext p q
    simp only [submatrix_apply, kroneckerMap_apply, e, Equiv.coe_fn_symm_mk]
    ac_rfl
  exact he ▸ (hz.tensor hz).reindex e

/-- A global tensor of rank exactly one everywhere clears the gerbe. -/
theorem exists_clearer {g : X.Gerb} (hA : A.Charge g) (hz : (A.tensor B).Reg z)
    (hm : minors z = 0) (hn : ∀ p : X.GeomPt, ∃ x, IsUnit (p.r0 (z x))) :
    ∃ L : X.TL, L.curv = g := by
  obtain ⟨Z,rfl⟩ := vec_bijective.surjective z
  obtain ⟨F,G,U,V,rfl,f,v⟩ := splitGlobal hm hn
  have hF := mulVec_surj_iff.mpr ⟨U,f⟩
  have hG : V.map X.v1 * G.map X.v1 = 1 := by rw [← Matrix.map_mul,v,rmap_one]
  have h : A.dual.Hom B (G * F) := TB.reg_dual_tensor.mp (by simpa using hz)
  obtain ⟨L,hL,_⟩ := h.image hF (mulVec_inj_of_leftInv hG)
  refine ⟨L.det⁻¹, ?_⟩
  simp [(hL.charge_of_surjective hF hA.dual).curv_det]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Slab
