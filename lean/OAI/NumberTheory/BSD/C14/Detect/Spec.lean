module

public import OAI.NumberTheory.BSD.C14.Product
public import OAI.NumberTheory.BSD.C14.Milestone
public import OAI.NumberTheory.BSD.C14.Signed.Spec
public import OAI.NumberTheory.BSD.C14.Separate.Spans
public import OAI.NumberTheory.BSD.C14.Detect.Scales
public import OAI.NumberTheory.BSD.C14.Cost.Link
public import OAI.NumberTheory.BSD.C14.Register.Blocks

/-!
# Detection: one-direction return from signed-price estimates

Constants large enough independent of the direction and centers,
separator and signed-price data. Only the system, prime and fixed sizes can
affect the lower thresholds.
-/

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Mixed Filter
open scoped HeckeWeil.AR.DualLen

public class Theorem : Prop where
  detect {X : Case} {S : ArithSys} (F : Mixed.Bank X S) (p : Nat.Primes) (a : Sizes) :
    ∀ᶠ W : ℚ in atTop, ∀ᶠ u in large,
    ∀ {w : Word S.A} {B : Frames w} {s : Separator u B.B} {q : Purse B.B}
      (r : Row X u) (b : Blocks (r.Z F).DCut (Key u)) {I} (f : B.Frame (r.Z F) I)
      (probe : Reg (Fin a.m)) (e : Fin u.d → ℤ),
      r.Tabbed F b →
      (⨆ i, (S.place p).dspec u.T _ (b.block i)) = ⊤ →
      B.Lifted (S.place p) u.T q →
      s.Cheap →
      s.Detects a.m →
      s.Small a.m (F.obj ((slot X r.dir 0).line 0 a.f))
        (fun t => F.J _ (slot X r.dir 0).z.row (u.asDyad t) (2 * (a.h : ℝ))) →
      Disjoint s.I probe.bits →
      Disjoint I (bits (s.I ∪ probe.bits)) →
      IsEdge e →
      Signed.Price s q (f.sendBlocks b) probe e →
      Return F p (u.T / W) W r.dir (a.M * ∑ j, e j * r.b j)

end OAI.NumberTheory.BSD.C14.Detect
