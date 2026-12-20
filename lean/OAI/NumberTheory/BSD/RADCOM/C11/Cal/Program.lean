module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Ticket
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Filter
open scoped Topology

section

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

structure Program (C : Sheet) [C.Tensor] [C.Linear KB] where
  D : Desk C
  p : Spot → Ticket D
  fee : Spot → Bool → Axis → ℝ

namespace Program

variable (P : Program C)

def menu : Menu := fun s => (P.p s).lot

variable [C.Rectangle]

structure Valid (β : Beta) (G : Guard C) : Prop where
  desk : P.D.Valid β G
  valid (s) : (P.p s).Valid
  -- Within a mode, only the chain changes.
  atlas (p i j) : (P.p (p,i)).atlas = (P.p (p,j)).atlas
  X (p i j) : (P.p (p,i)).X = (P.p (p,j)).X
  Y (p i j) : (P.p (p,i)).Y = (P.p (p,j)).Y
  h (s x) : (P.p s).vh x ≤
    ((β.val * P.fee s false x + (P.p s).e x x -
      (1-β.val)*(P.p s).lot.gram false false x x : ℝ) : EReal)
  d (s y) : (P.p s).vd y ≤ P.fee s true y

/-- A realized product ticket. -/
def Claim (β : Beta) (G : Guard C) (l : Lot) (t : Time) : Prop :=
  ∃ (D : Desk C) (p : Ticket D),
    D.Valid β G ∧ p.Valid ∧ p.Ready ∧ p.lot = l ∧
    (∀ x y, p.e x y = bill t (fun s => (P.p s).e x y)) ∧
    (∀ x, p.vh x ≤ bill t (fun s => P.fee s false x)) ∧
    (∀ y, Whole y → p.vd y ≤ bill t (fun s => P.fee s true y))

end Program

variable [C.Rectangle]

/-- The asymptotically usable plane data. -/
structure Prepared (β : Beta) (G : Guard C) (f : Filter ℕ) (α : ℝ) (P : ℕ → Program C)
    : Prop where
  valid (n) : (P n).Valid β G
  input : Market.Input f (fun n => (P n).menu)
  fee (s i x) : Tendsto (fun n => (P n).fee s i x) f (𝓝 0)
  defect (s i x y) : Tendsto (fun n => ((P n).p s).defect β i x y) f (𝓝 0)
  idle (s) : ¬ Live s → ∀ n, ((P n).p s).e = 0 ∧ (P n).fee s = 0
  pos : 0 < α
  mix (x y) : Tendsto (fun n => ((P n).menu (none,true)).gram false true x y)
    f (𝓝 (α * (x ⬝ᵥ y)^2))

end

class Planes : Prop where
  prepare {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {β} {u : Ultrafilter ℕ} {A : ℕ → StageA C} {G : Guard C} :
    (u : Filter ℕ) ≤ atTop →
    StageA.ValidSeq β u A → (∀ n, G.Holds (A n).raw) →
    ∃ α P, Prepared β G u α P

class Products : Prop where
  run {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {P : Program C} {G : Guard C} {β} :
    G.Valid β → P.Valid β G →
    ∃ R, P.menu.Open R ∧ ∀ l t, R l t → P.Claim β G l t

class Launch : Prop where
  produce {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {β} {G : Guard C} {u : Ultrafilter ℕ} {K D p} :
    (u : Filter ℕ) ≤ atTop → Calibrated β G u K D p →
    ∃ (S : Finset TBin) (s : ℕ → Sample C β) (P : (i : ℕ) → PiData (s i).W),
      Nonempty S ∧ Sample.ValidSeq u S s ∧
      (∀ i, (s i).chain.Strict) ∧ (∀ i, G.Holds (s i).raw) ∧
      PiData.ValidSeq u S s P

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
