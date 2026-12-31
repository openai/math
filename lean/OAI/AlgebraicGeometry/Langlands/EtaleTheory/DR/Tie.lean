module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Thread
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Canvas.Color
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Silhouette

/-! # Regularity after pairing relative forms with dlog -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG

variable {K : Type} [CommRing K] {B E T : Spc} (u : B ⟶ spec K)

lemma surj_r {f : E ⟶ B} (a : IsAffine B) (h : ClosedImm f) (i) :
    Function.Surjective (((forms full K).r u f).f i) := by
  obtain ⟨b⟩ := Plot.exists_of (h.affine.isAffine a)
  obtain ⟨a⟩ := Plot.exists_of a
  intro y
  obtain ⟨z,m,k⟩ := Forms.surj_grade (a.allowed b u f) (a.surj b h)
    (read_graded (I:=full) (f ≫ u) b.x y)
  obtain ⟨x,e⟩ := read_range (I:=full) u a.x (Nat.zero_le _) trivial m
  exact ⟨x,read_inj (f ≫ u) b.x ((a.read_map b u f x).trans ((congrArg _ e).trans k))⟩

namespace Needle

open Forms Gm QIdeal Canvas
variable {X : Spc} (s : Stamp X) {v : B ⟶ X}
    {i : ℕ} (x : ((forms full K).val u).X i)

lemma propagate (y : ((forms full K).val u).X (i+1)) (a : Plot B) (r : Func B)
    (h : D _ (a.capture r) * read u a.x x = a.capture r • read u a.x y)
    {A : Type} [CommRing A] (q : spec A ⟶ B) :
    D _ (Func.test q r) * read u q x = Func.test q r • read u q y := by
  obtain ⟨g,rfl⟩ : ∃ g, q = g ≫ a.x := ⟨q ≫ inv a.x, by simp⟩
  have m : AffCoeff.ring g (a.capture r) = Func.test (g ≫ a.x) r := by
    have := Func.test_sp (AffCoeff.ring g) a.x r
    rw [AffCoeff.sp_ring] at this
    exact this
  rw [read_point,read_point,← m]
  have z := congrArg (Forms.map _ (allows_point u a.x g)) h
  rw [map_mul,map_D,map_form_smul] at z
  exact z

lemma tie (a : IsAffine B) (e : Window s.L v)
    {f : E ⟶ B} (h : (s.ideal.pull v).Defines f)
    (hz : ((forms full K).r u f).f i x = 0)
    (j : T ⟶ B) (r : Section T) (hr : r.toMul.val = Func.pull j (thread s e)) :
    ∃ y, ((forms full K).r u j).f (i+1) y =
      ((product K (self full)).app (j ≫ u)).cup (Nat.add_comm 1 i)
        (dye (j ≫ u) (full_tail 1) r) (((forms full K).r u j).f i x) := by
  obtain ⟨b⟩ := Plot.exists_of (h.closedImm.affine.isAffine a)
  obtain ⟨a⟩ := Plot.exists_of a
  have k := a.read_map b u f x
  rw [hz,map_zero] at k
  obtain ⟨z,m,_,eq⟩ := (cut s u a b e h).dlog_mul (read_graded u a.x x) k.symm
  obtain ⟨y,rfl⟩ := read_range (I:=full) u a.x (Nat.zero_le _) trivial m
  refine ⟨y,read_ext _ fun w A _ p => ?_⟩
  rw [read_r, read_product _ _ _ _ _ _ w, read_dye _ _ _ _ trivial, read_r]
  apply (test p r).toMul.isUnit.smul_left_cancel.mp
  rw [← smul_mul_assoc,smul_dlog]
  have e' : (test p r).toMul.val = Func.test (p ≫ j) (thread s e) :=
    congrArg (Func.test p) hr
  rw [e']
  exact (propagate u x y a _ eq _).symm

end Needle
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
