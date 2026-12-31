module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.PigmentDetect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.PigmentGuard
public import OAI.ArithmeticGeometry.Langlands.Script.Req.RequestColumn

/-!
# Elliptic columns are testable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}

open Filter

namespace Pigment

abbrev Test (V J : Type) [Finite J] := PalColumn (fun l : Lens V => l.Index) Unit J

def blind (l : Lens V) : Test V l.Index where
  cut g _ := g l ⊓ ((bipro.proj _ (.inl false)).ker ⊓ (bipro.proj _ (.inl true)).ker)
  natural F he _ _ _ a _ _ := by
    rw [AF.colVia, he.subVia_inf, he.subVia_inf]
    exact congrArg (_ ⊓ ·) (congrArg₂ (· ⊓ ·)
      ((F.carries_proj_bipro (fun _ => a) _).subVia_ker he)
      ((F.carries_proj_bipro (fun _ => a) _).subVia_ker he))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sliceColumn (ls : ι → Lens V) : Test V (Lens.Entries ls) where
  cut g _ := slices g ls
  natural F he hs _ _ a g _ := by
    simp only [slices, Req.colVia_sol F a he hs, AF.subVia_top]

def nullRow (ls : ι → Lens V) (c : Lens.Entries ls → K0) : Test V (Lens.Entries ls) where
  cut {_ _ _ X} _ _ := (Req.row X c).ker
  natural F he hs _ _ a _ _ := (Req.carries_row F a hs c).subVia_ker he

def rowsColumn (ls : ι → Lens V) (l : Lens V) (c : l.Index → Lens.Entries ls → K0) :
    Test V (Lens.Entries ls) where
  cut {_ _ _ X} g _ := (bipro.lift (fun i => Req.row X (c i))).pull (g l)
  natural F he hs _ _ a _ _ :=
    (F.carries_bipro_lift (fun _ => a) _ (fun i => Req.carries_row F a hs (c i))).subVia_pull he _

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Scalar (C i)]
  {D : Ac.{0}} [Abel D] [Scalar D]
  {x : ∀ i, C i} {X : D}

/-- Transfer of all finite clause tests. -/
def Follows (μ : Filter I) (γ : ∀ i, Pigment V (x i)) (g : Pigment V X) : Prop :=
  ∀ {J : Type} [Finite J] (A B : Test V J),
    (∀ᶠ i in μ, A.cut (γ i) (fun _ => ⊤) ≤ B.cut (γ i) (fun _ => ⊤)) →
      A.cut g (fun _ => ⊤) ≤ B.cut g (fun _ => ⊤)

namespace Follows

variable {μ : Filter I} {γ : ∀ i, Pigment V (x i)} {g : Pigment V X}
  {l : Lens V} {ls : ι → Lens V}

theorem detect (h : Follows μ γ g) (p : ∀ᶠ i in μ, (γ i).Detect l) :
    g.Detect l :=
  (g.detect_iff _).mpr (h (blind l) .zero
    (p.mono fun _ k => (detect_iff ..).mp k))

variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

theorem vanish (h : Follows μ γ g) (p : ∀ᶠ i in μ, VanishLaw (γ i).col ls) :
    VanishLaw g.col ls :=
  (g.vanish_iff _).mpr fun c hc =>
    h (sliceColumn ls) (nullRow ls c)
      (p.mono fun _ k => (vanish_iff ..).mp k c hc)

theorem hit (h : Follows μ γ g) (p : ∀ᶠ i in μ, HitLaw (γ i).col ls l) :
    HitLaw g.col ls l :=
  (g.hit_iff ..).mpr fun c hc =>
    h (sliceColumn ls) (rowsColumn ls l c)
      (p.mono fun _ k => (hit_iff ..).mp k c hc)

end Follows
end Pigment
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
