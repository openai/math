module

public import OAI.NumberTheory.BSD.C15.Pencil.Basic
public import OAI.NumberTheory.BSD.C15.PK.Test
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Mixed
open C15.PK ShaFiniteness Stage Obj HeckeWeil.AR

class DetectionAPI : Prop where
  detect {X S} (F : Bank X S) {P q} {t s : Shape}
    (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    (c : Weier) {i} {r : ℚ} (hi : i ∈ s.z) (hr : 0 < r)
    (h : t.Step s (r • c.weight i)) (hg : (s.dec ((5*r) • c.weight i)).Good) :
    ⨅ j, (F.powHom P t s (c.pencil X.E i j) r).dker = ⊥

variable {s t : Shape} {i : Axis} {w u : ℚ}

namespace Shape.Unary
variable (hx : s.Unary i w)
include hx

theorem dec_weight (c : Weier) (u : ℚ) :
    (s.dec (u • c.weight i)).Unary i (w - u * c.degree) := by
  simpa only [Weier.weight, mul_smul, Nat.cast_smul_eq_nsmul] using hx.dec (u * c.degree)

theorem sq_weight (c : Weier) (u : ℚ) :
    GoodWidthIn s.z (u • c.weight i) := by
  simpa only [Weier.weight, mul_smul, Nat.cast_smul_eq_nsmul] using hx.sq (u * c.degree)

end Shape.Unary

namespace Bank
export DetectionAPI (detect)

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {P : S.A.Point} {q : Option Nat.Primes}

variable [DetectionAPI]

/-- Looser constant for some applications. -/
theorem detect_unary (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    (hx : s.Unary i w) (c : Weier) (hu : 0 < u) (hw : 30*u < w)
    (h : t.Step s (u • c.weight i)) :
    ⨅ j, (F.powHom P t s (c.pencil X.E i j) u).dker = ⊥ := by
  apply F.detect hp hq c hx.mem hu h
  apply (hx.dec_weight c _).good
  cases c <;> simp <;> linarith

variable [TestAPI]

theorem exists_not_kill_pencil
    (hp : PlaceOK S P q) (hq : ∀ p, q = some p → X.E.Good p)
    (hx : s.Unary i w) (c : Weier) (hu : 0 < u) (hw : 30*u < w)
    {U : (P.obj (F.obj s)).DCut} (hn : U ≠ ⊥) :
    ∃ a, ¬ (F.test P q s U).Kill (c.weight i) (c.pencil X.E i a) u := by
  by_contra! hh
  have h := Shape.Step.dec hx.toValid (hx.sq_weight c u)
  apply hn
  apply bot_unique
  rw [← F.detect_unary hp hq hx c hu hw h]
  exact le_iInf fun a => (hh a).le_dker hp h

theorem exists_not_kill_pencil_gen
    (hx : s.Unary i w) (c : Weier) (hu : 0 < u) (hw : 30*u < w)
    {U : (F.obj s).DCut} (hn : U ≠ ⊥) :
    ∃ a, ¬ (F.gen s U).Kill (c.weight i) (c.pencil X.E i a) u :=
  F.exists_not_kill_pencil (placeOK_gen S) (by simp) hx c hu hw hn

end Bank
end OAI.NumberTheory.BSD.Mixed
