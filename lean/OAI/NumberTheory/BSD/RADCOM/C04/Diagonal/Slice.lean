module

public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

/-!
# Claims and accounting

Intersecting specialized kernels can give larger cuts than specializing
the intersection. This excess is a gain in the cost submodularity
inequality. Here we further take sector parts (zones of the places) to
estimate it. Durations are allowed to vary by sector.

We package local inequalities used in the diagonal proof. A slice is
one local setup (sector, duration); `take` is the specialized kernel on
that sector.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

structure Slice (W : Coh) [W.Zonal] where
  r : RP
  F : NF
  s : Sector F r
  d : ℝ

variable {W : Coh} [W.Zonal]

namespace Slice
variable (Z : Slice W)

abbrev v := W.place Z.r

abbrev wt := Z.s.weight

abbrev red (A) := Z.v.red Z.d A
abbrev spec (A) := Z.v.spec Z.d A
abbrev power (A) (t) := Z.v.power t (Z.red A)
abbrev part (A) := W.part Z.s.zone (Z.red A)

def take (A) (X) := Z.part A (Z.spec A X)

/-- Local specialization defect on the slice, in charge units. -/
def reward (A) (X Y) :=
  Z.wt * Z.d * gap X Y - W.charge.gap (Z.take A X) (Z.take A Y)

end Slice

/-- A claim of amount `c` on one sector, in units of its weight. -/
def Claim (A : W.C.Ob) (X Y : W.G.Cut) {F : NF} {r : RP} (s : Sector F r) (c : ℝ) : Prop :=
  ∃ d, 0 < d ∧ s.weight * c ≤ (Slice.reward (W := W) ⟨r,F,s,d⟩ A X Y)

/-- A way for an array `M` of cuts to force `Y` on a slice, through
subduration `t`. -/
def Slice.Force (Z : Slice W) (A : W.C.Ob) (t : ℝ) {ι : Type}
    (M : ι → W.G.Cut) (Y : W.G.Cut) : Prop :=
  ∀ U ≤ (Z.red A).full, (∀ i, U ≤ Z.spec A (M i)) →
    Z.part A U ≤ Z.power A t ⊔ Z.spec A Y

section
variable {A : W.C.Ob} {X Y : W.G.Cut} {F : NF} {r : RP} {s : Sector F r}

theorem Claim.mono {a b : ℝ} (h : Claim A X Y s b) (hle : a ≤ b) : Claim A X Y s a :=
  h.imp fun _ ⟨hd,h⟩ => ⟨hd, (mul_le_mul_of_nonneg_left hle s.weight_pos.le).trans h⟩

theorem Slice.claim (Z : Slice W) (hd : 0 < Z.d) (h : Z.take A X ≤ Z.take A Y) :
    Claim A X Y Z.s (Z.d * gap X Y) := by
  refine ⟨_, hd, ?_⟩
  change Z.wt * _ ≤ Z.reward A X Y
  rw [reward, Charge.gap, inf_of_le_left h, sub_self, sub_zero, mul_assoc]

end

def loss {W : Coh} (A : W.C.Ob) (X Y : W.G.Cut) :=
  W.qdeg A X + W.qdeg A Y - (W.qdeg A (X ⊓ Y) + W.qdeg A (X ⊔ Y))

/-- Accounting for claims. -/
class Accounts : Prop where
  pay {W : Coh} [W.Zonal] {A X Y} : W.Reg A X → W.Reg A Y → ∀ b : Bill,
    (∀ᶠ F in atTop, ∀ (r : RP) (s : Sector F r),
      0 < b s.lift → Claim A X Y s (b s.lift)) →
    b.deg ≤ loss A X Y
  force {W : Coh} [W.Zonal] {Z : Slice W} {A X Y t} {ι : Type} [Fintype ι]
      {M : ι → W.G.Cut} :
    W.Reg A X → W.Reg A Y → (∀ i, W.Reg A (M i)) → 0 < t → t ≤ Z.d →
    Z.Force A t M Y →
    Claim A X Y Z.s (t * gap X Y - Z.d * ∑ i, gap X (M i))

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
