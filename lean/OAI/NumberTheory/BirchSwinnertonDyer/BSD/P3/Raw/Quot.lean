module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx

/-!
# Passage to principal sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.Common

namespace BSD.P3.Raw
open P4

variable {C : Context} {S : Finset Nat.Primes}
variable (X : Wide (Place ℚ) (Curr C))

abbrev adeleParts (S : Finset Nat.Primes) :
    Parts (fun v : SPlace ℚ S => (X.band v.val).L) (X.adeles (Splaces ℚ S)) :=
  Parts.pi _

def component (v : SPlace ℚ S) : (X.band v.val).L ⟶ X.Y (Splaces ℚ S) :=
  (adeleParts X S).ι v ≫ cokernel.π _

variable {X} {Y : Wide (Place ℚ) (Curr C)}

@[reassoc] lemma component_map (f : X ⟶ Y) (h : f.Integral (Splaces ℚ S))
    (v : SPlace ℚ S) :
    component X v ≫ f.mapY h =
    (f.localMap v.val).mapL ≫ component Y v := by
  rw [component, component, Category.assoc, Wide.Hom.π_mapY, ← Category.assoc,
    ← Category.assoc]
  rw [(Parts.comm_ι_iff_comm_π (adeleParts X S) (adeleParts Y S) _
    (fun w => (f.localMap w.val).mapL)).mpr (f.mapA_π _)]

namespace Sheet

variable (D : Sheet C) (a : Wheel C (.glob S))

/-- Local to principal. -/
def quot (v : SPlace ℚ S) :
    D.V (a.up (Node.toLaur S v.val)) ⟶ D.Y a where
  app M := component (D.wide a.val M) v
  naturality _ _ f := (component_map (D.coeff a.val f)
    ((D.coeff_fits a.val f).integral _) v).symm

variable (M : FAb)

abbrev adeles := (D.wide a.val M).adeles (Splaces ℚ S)

abbrev adelesParts :
    Parts (fun v : SPlace ℚ S => (D.V (a.up (Node.toLaur S v.val))).obj M)
      (D.adeles a M) :=
  adeleParts (D.wide a.val M) S

abbrev diag : (D.V a).obj M ⟶ D.adeles a M := (D.wide a.val M).diag _

abbrev quotient : D.adeles a M ⟶ (D.Y a).obj M := cokernel.π (D.diag a M)

lemma diagSES : IsSES (D.diag a M) (D.quotient a M) := IsSES.cokernel _

@[reassoc] lemma ι_quotient (v) :
    (D.adelesParts a M).ι v ≫ D.quotient a M = (D.quot a v).app M := by rfl

@[reassoc] lemma diag_π (v : SPlace ℚ S) :
    D.diag a M ≫ (D.adelesParts a M).π v =
    (move (a := a) (b := a.up (Node.toLaur S v.val))
      (le_refl D) (Node.toLaur S v.val) le_rfl).app M := by
  rw [move_up]
  exact ((D.wide a.val M).diag_π (Splaces ℚ S) v).trans
    (Node.jump_laur _ _).symm

lemma quot_ext {Z} {f g : (D.Y a).obj M ⟶ Z}
    (h : ∀ v, (D.quot a v).app M ≫ f = (D.quot a v).app M ≫ g) : f = g := by
  rw [← cancel_epi (D.quotient a M)]
  apply (D.adelesParts a M).ι_ext
  intro v
  rw [ι_quotient_assoc,ι_quotient_assoc,h]

end Sheet

@[reassoc] lemma quot_moveY {D E : Sheet C} {a b : Wheel C (.glob S)}
    (d : D ≤ E) (h : a.val ≤ b.val) (v : SPlace ℚ S) :
    D.quot a v ≫ moveY d h =
    move (a := a.up (Node.toLaur S v.val)) (b := b.up (Node.toLaur S v.val))
      d le_rfl h ≫ E.quot b v := by
  rw [move_change]
  ext M : 2
  exact component_map (D.shift E a.val b.val M)
    (((Pass.ofWheel d h).integral M).mono (Set.empty_subset _)) v


lemma Sheet.jump_app (D : Sheet C) (a : Spokes) {n n'} (e : n ≤ n') (M) :
    (D.jump a e).app M = Node.jump (D.wide a M) e := rfl

/-- Scalar excision. -/
lemma Sheet.excision (D : Sheet C) (a : Spokes) {p : Nat.Primes} (h : p ∉ S) (M) :
    IsSES
      (biprod.lift
        ((D.jump a (Node.enlarge (Finset.subset_insert p S))).app M)
        ((D.jump a (Node.toDisc h)).app M))
      (biprod.desc
        ((D.jump a (Node.toLaur (insert p S) _)).app M)
        (- (D.jump a (Node.incl p)).app M)) := by
  rw [Sheet.jump_app,Sheet.jump_app,Sheet.jump_app,Sheet.jump_app,
      Node.jump_glob,Node.jump_disc,Node.jump_laur,Node.jump_incl]
  refine (Wide.excision _ _ _ (by rw [finite_mem_Splaces]; exact Finset.mem_insert_self ..) ?_).ses
  rintro (v|v)
  · rw [finite_mem_Splaces,finite_mem_Splaces,Finset.mem_insert]
    intro hv he
    have := hv.resolve_right he
    subst p; rfl
  · simp

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
