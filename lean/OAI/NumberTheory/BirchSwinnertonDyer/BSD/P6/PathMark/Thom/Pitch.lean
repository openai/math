module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Orientation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Day

/-!
# Apply rank bounds to fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open CategoryTheory Character Mesh Cord

namespace Banner
open Dia

variable {A C : Type*} [Category A] [Category C] {H Q : A ⥤ C} (η : H ⟶ Q)
variable {D : Dia A}

lemma lower (T : Theory C) (n)
    (cell : ∀ i, ((hull η (of (D.X i))).ev T).GE (n - D.deg i)) :
    ((hull η D).ev T).GE n := by
  have ge := D.ev_ge (T.nat η).fiber n cell
  intro j hj z d
  apply (DG.Hom.qi_of_bijective _ ((v η D).toFiber_bijective T)).bijective.1
  rw [_root_.map_zero]
  obtain ⟨x,dx,e⟩ := ((T.nat η).fiberCmp D).H.lift_deg (((v η D).toFiber T).H.deg₀ d)
    (((T.nat η).fiberCmp_qi D).bijective.2 _)
  exact e.symm.trans (by rw [ge (by omega) dx,_root_.map_zero])

end Banner

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable (x : R →+* Qbar) {r : ℕ}

lemma space_ge (D : Dia (VI R))
    (slope : ∀ i, 2 * (r:ℤ) ≤ D.deg i + 2 * (D.X i).rank) :
    (fiber x (space k a ha D)).GE (2*r) :=
  Banner.lower (hyp k a ha) ((Sing ℚ).pre (QP.ptFunctor (arch x))) _
    (fun i _ h => Hang.ge_relative k a ha x (D.X i) (by have := slope i; omega))

lemma cabin_ge {T : Dia (Bfun R r)} (p : Tip T) :
    (fiber x (cabin k a ha T)).GE (2*r) :=
  space_ge k a ha x (T.map _) (fun i => le_add_of_nonneg_left (p.pos i))

open scoped Common.Analytic in
lemma space_threaded (D : Dia (VI R)) :
    (space k a ha D).Threaded (.spec a archQ) := by
  have t (X : QP ℚ) : ((Dia.of X).bc a).Threaded (.spec a archQ) := by
    have c := ((Dia.of X).fibered_const (A := (Sch.spec a).pt archQ) archQ).threaded
    exact (c.of_eq ((Param.spec a archQ).pre a) id (fun _ => Subsingleton.elim ..)
      continuous_id).bc _ _
  rintro (i|i)
  · exact t (H0 k _) ()
  · exact t (Q0 k _) ()

lemma tail_weight (D : Dia (VI R)) (h : ∀ i, 2 ≤ D.deg i) (w : ℤ) :
    NoRay ((space k a ha D).cordN (only x) (2*w+1)) () w := by
  refine .cells _ _ ?_
  rintro (i|i)
  · exact .bc a _ ((whiteH k (D.X i).rank).dim (n := 2*w+1 - (D.deg i + 1))
      (by have := h i; omega))
  · exact .bc a _ ((whiteQ k (D.X i).rank).dim (n := 2*w+1 - D.deg i)
      (by have := h i; omega))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
