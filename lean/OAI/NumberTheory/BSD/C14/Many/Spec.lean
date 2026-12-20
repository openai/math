module

public import OAI.NumberTheory.BSD.C13.Milestone
public import OAI.NumberTheory.BSD.C14.Product
public import OAI.NumberTheory.BSD.C14.Cost.Link
public import OAI.NumberTheory.BSD.C14.Register.Blocks
public import OAI.NumberTheory.BSD.C14.Separate.Spec
public import OAI.NumberTheory.BSD.C14.Signed.Spec

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

class Theorem : Prop where
  simultaneous {X : Case} {S : ArithSys} (M : Mixed.Bank X S)
    (C : ℝ) (hC : 0 < C) (supply : C13.Supply M C) (p : Nat.Primes) (hp : X.E.Good p) :
    ∀ᶠ u in large, ∀ {w : Word S.A} {F : Frames w}
      (r : Row X u) {Z} (f : F.Frame (r.Z M) Z)
      (b : Blocks (r.Z M).DCut (Key u)) {q} {s : Separator u F.B},
      s.Cheap → Separate.Many S X.E s → Disjoint (bits s.I) Z → r.Tabbed M b →
      (∀ k, (r.Z M).DGood (b.block k)) →
      (∀ t, 0 < t → (⨆ k, (S.place p).dspec t (r.Z M) (b.block k)) = ⊤) →
      F.Lifted (S.place p) u.T q →
      ∃ scale, 0 ≤ scale ∧ scale ≤ u.P ^ 2 ∧
        Signed.Simultaneous s Z q (f.sendBlocks b) scale

end OAI.NumberTheory.BSD.C14.Many
