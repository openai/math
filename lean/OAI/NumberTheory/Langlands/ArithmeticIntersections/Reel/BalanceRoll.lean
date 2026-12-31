module

import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Balance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Scale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ZoomTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLTensor

/-!
# Balance persistence

For literal reels, across Roll and scaling.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel



open Choir Arith Filter
open scoped Ac

section Roll

variable {I : Type} {U : UFrame I} [GoodModelAPI]

theorem ReelCase.Roll.balance
    {R : I → Arith} {S : Arith} {p : ℕ} [Fact p.Prime]
    [∀ i, SlopeTensor (R i)] [SlopeTensor S]
    {d : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    {br : PlaceBridge d v w} {f : ∀ i, ReelCase p (v i)} {g : ReelCase p w}
    (h : ReelCase.Roll br f g) (k : ∀ᶠ i in U.f, (f i).Balance) : g.Balance := by
  obtain ⟨q, e, _⟩ := h
  let : ∀ i, (v i).Central := fun i => (f i).central
  let := g.central
  dsimp only [ReelCase.Balance]
  intro n c hc a
  let fits (x : ∀ i, Chord (v i).L n) (y : Chord w.L n) :=
    ∃ (A : Bridge d (fun i => (x i).X) y.X) (B : Bridge d (fun i => (x i).Y) y.Y),
      ∀ j, br.LMaps A B (fun i => (x i).map j) (y.map j)
  have fit (b : Choir p n) :
      fits (fun i => b.chord ((f i).shelf a)) (b.chord (g.shelf a)) := by
    induction b with
    | leaf _ _ _ sm => exact ⟨q .., q .., fun j => e a (sm j)⟩
    | fork _ _ h h' =>
      obtain ⟨A, B, m⟩ := h
      obtain ⟨A', B', m'⟩ := h'
      exact ⟨A.tensor A', B.tensor B', fun j => (m j).tensor (m' j)⟩

  obtain ⟨A, B, m⟩ := fit c
  have s (t : Finset (Fin n)) :
      br.LMaps A B (fun i => ∑ j ∈ t, (c.chord ((f i).shelf a)).map j)
        (∑ j ∈ t, (c.chord (g.shelf a)).map j) := by
    induction t using Finset.induction with
    | empty => simp_rw [Finset.sum_empty]; exact br.LMaps_zero ..
    | @insert i t hi ih => simp_rw [Finset.sum_insert hi]; exact (m i).add ih
  exact ((s _).congr (g := fun _ => 0) (k.mono fun _ h' => h' c hc a)).unique (br.LMaps_zero ..)

theorem Archive.Roll.balance {A : I → Base} {B : Base}
    [∀ i, SlopeTensor (A i).R] [SlopeTensor B.R]
    {r : Base.Relay U A B} {a : ∀ i, Archive (A i)} {b : Archive B}
    (h : Archive.Roll r a b) (k : ∀ᶠ i in U.f, (a i).Balance) : b.Balance :=
  fun p => (h p).balance (k.mono fun _ e => e p)

end Roll


theorem ReelCase.Balance.scaleCase
    {R : Arith} {p : ℕ} [Fact p.Prime] {c d : PosReal}
    [SlopeTensor R] [SlopeTensor (R.scale c)]
    {v : R.Place} {w : (R.scale c).Place} (s : v.Scales w d)
    {f : ReelCase p v} (h : f.Balance) : (f.scaleCase s).Balance := by
  let := f.central
  let := s.central
  dsimp only [ReelCase.Balance]
  intro n b hc a
  let step (x : Chord v.L n) : Chord w.L n :=
    ⟨_, _, fun k => s.onL.map (x.map k)⟩
  have e (t : Choir p n) :
      t.chord ((f.scaleCase s).shelf a) = step (t.chord (f.shelf (a/d))) := by
    induction t with
    | leaf => rfl
    | fork _ _ h h' =>
      rw [chord, chord, h, h']
      exact congrArg (Chord.mk _ _) (funext fun k => (s.lMap_tensor _ _).symm)
  rw [e]
  have z := h b hc (a/d)
  unfold Chord.Safe at *
  change ∑ _, s.onL.map _ = 0
  rw [← AF.map_sum, z, AF.map_zero]

theorem Archive.Balance.scale {B : Base} (c : PosReal)
    [SlopeTensor B.R] [SlopeTensor (B.scale c).R]
    {b : Archive B} (h : b.Balance) : (b.scale c).Balance :=
  fun p => ReelCase.Balance.scaleCase _ (h p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
