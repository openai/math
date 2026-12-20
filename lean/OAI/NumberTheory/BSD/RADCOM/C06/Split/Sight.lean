module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.CellDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Scale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open OAI.NumberTheory.HeckeWeil.AR Sheet
variable {W : Coh} {B C D : W.C.Ob}

/-- A family of observable cuts. -/
structure Domain (B : W.C.Ob) where
  Sees : W.C.Ob → W.G.Cut → Prop

structure Domain.Sound (L : Domain B) : Prop where
  anchor : W.Bundle B
  bundle {P x} : L.Sees P x → W.Bundle P
  reg {P x} : L.Sees P x → W.Reg (P*B) x
  old {P x} : W.Reg P x → L.Sees P (x * (gen B).full)
  inf {P x y} : L.Sees P x → L.Sees P y → L.Sees P (x ⊓ y)
  sup {P x y} : L.Sees P x → L.Sees P y → L.Sees P (x ⊔ y)
  left {P Q x} : W.Bundle P → L.Sees Q x → L.Sees (P*Q) ((gen P).full * x)
  map {P Q g x} : W.Integral P Q g → L.Sees P x → L.Sees Q ((g * (gen B).id).map x)
  closed {P} : W.Bundle P →
    IsClosed {z : W.G.Cut × ℝ | L.Sees P z.1 ∧ z.2 ≤ W.deg (P*B) z.1}
  opt {P x y} : L.Sees P x → L.Sees P y → x ≤ y → ∀ t, L.Sees P (peak (P*B) x y t)

structure Sight (B : W.C.Ob) extends Domain B where
  view : W.C.Ob → W.G.Cut → ℕ → W.G.Cut

namespace Sight

variable (L : Sight B) (R : Sight C)

structure Good (D : W.C.Ob) (u : ℕ → W.G.Cut) : Prop extends L.toDomain.Sound where
  slope : W.slope B = 1
  reg_view {P x} : L.Sees P x → ∀ n, W.Reg (P*D) (L.view P x n)
  old_view {P x} : W.Reg P x → ∀ n, L.view P (x * (gen B).full) n = x * u n
  view_inf {P x y} : L.Sees P x → L.Sees P y →
    L.view P (x ⊓ y) = L.view P x ⊓ L.view P y
  view_sup {P x y} : L.Sees P x → L.Sees P y →
    L.view P (x ⊔ y) = L.view P x ⊔ L.view P y
  view_left {P Q x} : W.Bundle P → L.Sees Q x →
    ∀ n, L.view (P*Q) ((gen P).full * x) n = (gen P).full * L.view Q x n
  view_map {P Q g x} : W.Integral P Q g → L.Sees P x →
    ∀ n, L.view Q ((g * (gen B).id).map x) n = (g * (gen D).id).map (L.view P x n)

def mixed (P Q : W.C.Ob) (x y : W.G.Cut) : ℕ → W.G.Cut :=
  L.view (P*Q) (gcyl B P Q x) ⊓ R.view (P*Q) ((gen P).full * y)

structure Coupled (D : W.C.Ob) (u : ℕ → W.G.Cut) (p : Scale) : Prop where
  cap (n) : W.Reg D (u n)
  left : L.Good D u
  right : R.Good D u
  law {P Q x x' y y'} :
    L.Sees P x → L.Sees P x' → x ≤ x' → R.Sees Q y → R.Sees Q y' → y ≤ y' → ∀ n,
    cellLaw (P*Q*D) (mixed L R P Q x y' n ⊔ mixed L R P Q x' y n) (mixed L R P Q x' y' n) =
      p.mass n • (cellLaw (P*B) x x' * cellLaw (Q*C) y y')

structure Match (p : Scale) (P : W.C.Ob) (x y : W.G.Cut) : Prop where
  left : L.Sees P x
  right : R.Sees P y
  near : p.Near (L.view P x) (R.view P y)

def retain (p : Scale) : Retention B where
  Keep P x := ∃ y, Match L R p P x y

end Sight

/-- Length scaling in a view. -/
def Sight.Scales (L : Sight B) (p : Scale) : Prop :=
  ∀ ⦃P x⦄, L.Sees P x → ∀ n, len (L.view P x n) = len x * p.mass n

class SightTheory : Prop where
  apply {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {B C D : W.C.Ob} {L : Sight B} {R : Sight C} {u} {p} (h : L.Coupled R D u p) :
    L.Scales p ∧ R.Scales p ∧ (L.retain R p).Good

end OAI.NumberTheory.BSD.RADCOM.Split
