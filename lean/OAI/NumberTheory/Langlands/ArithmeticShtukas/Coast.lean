module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Sound
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub.Tag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Terrain on a disk

Packets high, except possibly one; all packets except that
one at restriction lags. This allows both tied and separated
lags. We use a point of the disk even in the lag cases,
to keep a uniform endpoint through angle replays.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply FieldSetup

namespace Nub
variable {p : ℕ} [Fact p.Prime] {J : Type} [DecidableEq J]
  (y : J) (k : J → ℤ) (z : Cyc.Pt p)

/-- Disk point on each packet. -/
def pts (j : J) : Cyc.Pt p :=
  ⟨points y k z j, by
    by_cases h : j = y
    · rw [h, points, Function.update_self]
      exact z.2
    · rw [points, Function.update_of_ne h]
      exact Cyc.good_base ..⟩

lemma pts_self : pts y k z y = z := Subtype.ext (by simp [pts, points])

lemma pts_ne {j} (h : j ≠ y) : pts y k z j = ⟨_,Cyc.good_base p (k j)⟩ :=
  Subtype.ext (by simp [pts, points,h])

end Nub
namespace Config

open Nub
variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p)
  {s : Stage g.d.N} (y : s.Packet) (k : s.Packet → ℤ) (z : Cyc.Pt p)
  (X : Col → g.clock.Color)

/-- Tags on a disk. -/
def bay : g.setup.clock.Panel → StringTag p :=
  g.legTags (Sum.elim (fun _ => Coil.hue p (some 0)) (diskTag ∘ pts y k z ∘ s.pack))

/-- Terrain at these tags. Like on the plain,
`X` already denotes folded colors. -/
def coast : Terrain l (fun _ => g.slot l) where
  colors := X
  side _ := false
  venue := ⟨fun _ => g.bay y k z⟩

lemma bay_low (j) :
    g.bay y k z (.inl (.inl j)) = Coil.beta p := Tag.F_zero _

lemma bay_high (j) :
    g.bay y k z (.inl (.inr j)) = diskTag (pts y k z (s.pack j)) := rfl

lemma bay_base (n : ℤ) :
    g.bay y k ⟨_,Cyc.good_base p n⟩ =
    g.tags p (g.d.highFold ((Function.update k y n) ∘ s.pack)).turn := by
  funext i
  rcases i with ((j|j)|j)
  · rfl
  · rw [bay_high]
    change _ = Coil.hue p (some (Function.update k y n (s.pack j)))
    by_cases h : s.pack j = y
    · rw [h,pts_self,Function.update_self,diskTag_base]
    · rw [pts_ne _ _ _ h,Function.update_of_ne h,diskTag_base]
  · exact Fin.elim0 j

lemma bay_congr {z z' : Cyc.Pt p} (h : Associated (Cyc.B z.val) (Cyc.B z'.val)) :
    g.bay y k z = g.bay y k z' := by
  suffices step : diskTag ∘ pts y k z ∘ s.pack = diskTag ∘ pts y k z' ∘ s.pack by
    delta bay
    rw [step]
  funext j
  change diskTag (pts y k z (s.pack j)) = diskTag (pts y k z' (s.pack j))
  by_cases e : s.pack j = y
  · rw [e,pts_self,pts_self]
    exact diskTag_congr h
  · rw [pts_ne _ _ _ e,pts_ne _ _ _ e]

lemma coast_congr {z z' : Cyc.Pt p} (h : Associated (Cyc.B z.val) (Cyc.B z'.val)) :
    g.coast l y k z X = g.coast l y k z' X := by
  unfold coast
  rw [g.bay_congr y k h]

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
