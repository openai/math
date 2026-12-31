module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Load
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Staged.Engine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Shutter
public import OAI.NumberTheory.Langlands.Mask.Basic

/-!
# Resolution interface

The photo-studio economics is encapsulated in a certificate Paid
for a receipt and a sequence of mask partitions indexed by the speed n.

Resolution checks each bin cell separately. To check one of these cells
the law also supplies a reduction. Given a paid receipt, enough to check
the tags correspond to taps on scheduled masks here, and prove the blade
bridge for this receipt. The latter is now a purely formal statement about
locations across slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot Shuttle Galley Supply

section
variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S}
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
    {D : Type} [SmallCategory D] {Room : Type} [SmallCategory Room] [Preadditive Room]
    {G : Sweep.Grid} {a : K}

def Receipt.Paid (r : Receipt G W a M D Room) (q : ℕ → Finpartition Ω)
    (n : ℕ → ℕ) : Prop :=
  ∃ v, (r.invoice v).Pays (fun t => {m | Mask.Decides (q (n t)) m}) n

variable {X Y : RatSlot} {E : Edge G X Y 0}

/-- Tags are taps on schedule. -/
structure ScheduledAt (tap : M → (E.S ⟶ E.S))
    (q : ℕ → Finpartition Ω) (n : ℕ → ℕ)
    (tags : ℕ → Tags E.S) (V : X.Act) : Prop where
  full : (tap Ω).app V = 𝟙 _
  tag (t j) : ∃ w, Mask.Decides (q (n t)) w ∧ (tap w).app V = ((tags t).tap j).app V

end

class ResolveLaw : Prop where
  read : ∀ {G X Y f} {E : Edge G X Y 0} {P : Partner Y f}
    {h : Colors Y} {F : Film E P h} {R : Receiver Y}
    {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} [W.Sound] [LengthComplete W.C]
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
    {D : Type} [SmallCategory D] {Room : Type} [SmallCategory Room] [Preadditive Room]
    {a} {r : Receipt G W a M D Room}
    {q : ℕ → Finpartition Ω} {n tags} {V : X.Act} {tap},
    Staged R F → r.Paid q n → ScheduledAt tap q n tags V →
    Cooled G X V → r.Bridges R tap F V →
    Readable F (Set.range tap) tags n V
  resolve : ∀ {G X Y f} {E : Edge G X Y 0} {P : Partner Y f}
    {h : Colors Y} {F : Film E P h} {R : Receiver Y}
    {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {T : Theme I}
    {p : Port x T} {m : T.Records} {A : Face} {L : Layout S}
    {B : Crate A} {ι : (p.dock m A L .direct).D.Obj ⥤ X.Act}
    {rx : Carry X} {masks tags n},
    Staged R F → Loaded G B ι rx →
    (∀ V, Bins B ι V → Readable F masks tags n V) →
    ∃ O : Ore E, Resolves O f rx ∧ Cameras O F tags n
