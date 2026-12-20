module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Rooted

/-!
# Lifting cuts and goodness criteria

Auxiliary results for the treatment of rooted cuts along a single
varying vertical coordinate.

* Cylinder of an arbitrary family on vertical objects lifts to a
  Lex cut on `C.F.red P`, provided the family is preserved by
  vertical actions on steps and has basic pencil reflection.
* Separate affinity on a fitted tail implies Good there; pointwise
  sup version gives that the sup is Good and computed pointwise.
-/

public section
noncomputable section

open OrderDual
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Coupled

@[expose] section

variable (P : S.A.Point)

-- Annihilator convention
structure Reflects (W : RootFamily C.pkt P C.B C.w) : Prop where
  step {a b} (ha : C.view.Fit a) (hb : C.view.Fit b)
    {y : Y} (step : AxisStep (C.view.e y) a b)
    {s} (hs : s ∈ BSD.marks E (y.val.w (b (C.view.e y) - a (C.view.e y)))) :
    (P.map ((C.marks.arrow y (C.view.e y) a b s).rf.slot C.B C.w)).dmap (W b) ≤ W a
  basic {a b} (ha : C.view.Fit a) (hb : C.view.Fit b)
    {y : Y} (step : AxisStep (C.view.e y) a b)
    (h : b (C.view.e y) = a (C.view.e y) + 2) :
    let f := fun s =>
      (P.map ((C.marks.arrow y (C.view.e y) a b s).rf.slot C.B C.w)).dmap (W b)
    W a ≤ f (markZ E y ^ 2) ⊔ f (markX E y)

/-- Separately affine on fitted coordinates. -/
structure AffineOn (p : (κ → ℚ) → (η → ℚ) → Prop)
    (R : (κ → ℚ) → (η → ℚ) → ℝ) : Prop where
  vert {a c} (ha : p a c) (i : Y) :
    ∃ u v : ℝ, ∀ b, p b c → AxisStep (C.view.e i) a b →
    R b c = (b (C.view.e i) : ℝ) * u + v
  horiz {a c} (hc : p a c) (j : η) :
    ∃ u v : ℝ, ∀ d, p a d → AxisStep j c d →
    R a d = (d j : ℝ) * u + v

end

structure Valid.LiftLaw [AmbientAPI] [LexRedAPI]
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid) (P : S.A.Point) : Prop where
  lift (W : RootFamily C.pkt P C.B C.w) (hw : C.Reflects P W) :
    ∃ X : (C.F.red P).Cut, ∀ {a c} (hf : C.Fit a c),
      toDual (X.eval (C.wt a c)) =
        (h.splitAt P hf).hom.dmap
          (P.dbox (C.board a c).vert (C.board a c).horiz (W a) ⊤)
  good {p} (hp : C.IsTail p) (X : (C.F.red P).Cut)
    (hlen : C.AffineOn p (fun a c => len (toDual (X.eval (C.wt a c))))) :
    ∀ {a c}, p a c → X.Good (C.wt a c)
  sup {p} (hp : C.IsTail p) {X₁ X₂ : (C.F.red P).Cut}
    (h₁ : ∀ {a c}, p a c → X₁.Good (C.wt a c))
    (h₂ : ∀ {a c}, p a c → X₂.Good (C.wt a c))
    (hlen : C.AffineOn p (fun a c =>
      len (toDual (X₁.eval (C.wt a c) ⊔ X₂.eval (C.wt a c))))) :
    ∀ {a c}, p a c →
      (X₁ ⊔ X₂).Good (C.wt a c) ∧
      (X₁ ⊔ X₂).eval (C.wt a c) = X₁.eval (C.wt a c) ⊔ X₂.eval (C.wt a c)

namespace AffineOn

variable {C} {p q : (κ → ℚ) → (η → ℚ) → Prop}
variable {R R' : (κ → ℚ) → (η → ℚ) → ℝ}

theorem mono (h : C.AffineOn p R) (hle : ∀ a c, q a c → p a c) : C.AffineOn q R where
  vert ha i := by
    obtain ⟨u,v,h'⟩ := h.vert (hle _ _ ha) i
    exact ⟨u,v,fun b hb => h' b (hle _ _ hb)⟩
  horiz hc j := by
    obtain ⟨u,v,h'⟩ := h.horiz (hle _ _ hc) j
    exact ⟨u,v,fun d hd => h' d (hle _ _ hd)⟩

theorem congr (h : C.AffineOn p R) (he : ∀ a c, p a c → R a c = R' a c) :
    C.AffineOn p R' where
  vert ha i := by
    obtain ⟨u,v,h'⟩ := h.vert ha i
    exact ⟨u,v,fun b hb e => (he _ _ hb).symm.trans (h' b hb e)⟩
  horiz hc j := by
    obtain ⟨u,v,h'⟩ := h.horiz hc j
    exact ⟨u,v,fun d hd e => (he _ _ hd).symm.trans (h' d hd e)⟩

end AffineOn
end Coupled

class CoupledLiftAPI [AmbientAPI] [LexRedAPI] : Prop where
  liftLaw {S : ArithSys} {E G : Geo} {cv ch : Color}
    {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
    {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid) (P : S.A.Point) :
    h.LiftLaw P

alias Coupled.Valid.liftLaw := CoupledLiftAPI.liftLaw

end OAI.NumberTheory.BSD.C07
