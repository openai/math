module

public import OAI.NumberTheory.BSD.C02.Mark.Canvas
public import OAI.NumberTheory.BSD.C02.Shear.Portable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter
open Format (atom)

universe u

variable {I : Type u} {K : Type} {D : Catalog Arena2} {R : Rack D}

/-- Center scores `f`, ordinary spectator `F`, and a slot moving along
the wall ray. -/
@[implicit_reducible] def Tile.swing
    (A X : I → Slot) (f : ∀ i, A i → ℝ) (F : I → Format Arena2)
    (t : ∀ i, A i → F i → X i → R → K) (j : I → ℝ) :
    Tile I K R where
  fmt i := atom (0 : Arena2) (A i) (f i) * F i * atom (wall (j i)) (X i)
  data i y := t i y.1.1 y.1.2 y.2

variable [Field K] {C : Canvas I K}

class ShearAPI : Prop where
  shorten {I : Type 1} {K : Type} [Field K] {C : Canvas I K}
      {D : Catalog Arena2} {p : Ink C D} (hp : p.Sound) {R : Rack D}
      (A X : I → Slot) (f : ∀ i, A i → ℝ) (F : I → Format Arena2)
      (t : ∀ i, A i → F i → X i → R → K) (j k b : I → ℝ)
      (h : ∀ᶠ i in C.U, 0 < j i ∧ j i ≤ k i ∧ 0 ≤ b i ∧
        Portable (C.tariff i).scalar (f i)
          (fun a (y : F i × R) x => t i a y.1 x y.2) (b i)) :
    p.val (Tile.swing (R := R) A X f F t j) ≤
      p.val (Tile.swing (R := R) A X f F t k) + ↑(Cost.mk C.U
        (fun i => (j i - k i) * Real.log (Fintype.card (X i)) + 2 * b i ^ 2 / j i))

/-- Eventually the tile can display a center slot to which rack
matrix-unit operations can be transferred with budget `b`. -/
def Tile.Carried (T : Tile I K R) (C : Canvas I K) (b : ℝ) : Prop :=
  ∀ᶠ i in C.U, ∃ (A : Slot) (f : A → ℝ) (F : Format Arena2)
    (t : A → F → R → K), Portable (C.tariff i).scalar f t b ∧
    (T.fmt i).Match (atom (0 : Arena2) A f * F) (T.data i) (fun y => t y.1 y.2)

theorem Tile.carried_wire (C : Canvas I K) (R : Rack D) :
    (Tile.wire I K R).Carried C 0 := by
  classical
  refine Eventually.of_forall fun i => ⟨R.slot,0,1,
    fun a _ x => if a = x then 1 else 0, Portable.wire _ _ _, ?_⟩
  apply Format.Match.symm
  exact (Format.emb_mulOne _).match_equiv (fun _ => rfl)

structure Ink.Shortening (lo hi : Ink C D) (j : ℝ) : Prop where
  sharp : hi.Sharp j
  le : lo ≤ hi
  bound {R : Rack D} (T : Tile I K R) (hT : T.Near C.U)
      {b : ℝ} (hb : 0 ≤ b) (hp : T.Carried C b) :
    hi.val T ≤ lo.val T + ↑(Cost.real C.U (32 * Fintype.card R.Pos * b^2 / j))

class ShortenAPI : Prop where
  shorten {I : Type 1} {K : Type} [Field K] {C : Canvas I K}
      {D : Catalog Arena2} {p : Ink C D} {k : ℝ} (hp : p.Sharp k)
      (hf : p.FiniteFee) {j : ℝ} (hj : 0 < j) (hle : j ≤ k) :
    ∃ q : Ink C D, p.Shortening q j

theorem Ink.Shortening.wire {p q : Ink C D} {j : ℝ} (h : p.Shortening q j) (R : Rack D) :
    q.val (Tile.wire I K R) = p.val (Tile.wire I K R) := by
  refine le_antisymm ?_ (h.le _)
  have hn : (Tile.wire I K R).Near C.U := by
    refine ⟨0, Eventually.of_forall fun _ x hx => ?_⟩
    have e : x = 0 := Format.supp_atom (0 : Arena2) R.slot 0 hx
    simp [e]
  simpa using h.bound _ hn le_rfl (Tile.carried_wire C R)

structure Calipers (lo : Ink C D) (hi : ℝ → Ink C D) : Prop where
  sound : lo.Sound
  shorten : ∀ j, 0 < j → lo.Shortening (hi j) j

namespace Calipers

variable {lo : Ink C D} {hi : ℝ → Ink C D} (h : Calipers lo hi) (j : ℝ) (hj : 0 < j)

include h hj

theorem sharp : (hi j).Sharp j := (h.shorten j hj).sharp

theorem le : lo ≤ hi j := (h.shorten j hj).le

theorem bound (T : Tile I K R) (hT : T.Near C.U)
    {b : ℝ} (hb : 0 ≤ b) (hp : T.Carried C b) :
    (hi j).val T ≤ lo.val T + ↑(Cost.real C.U (32 * Fintype.card R.Pos * b^2 / j)) :=
  (h.shorten j hj).bound T hT hb hp

theorem wire (R : Rack D) :
    (hi j).val (Tile.wire I K R) = lo.val (Tile.wire I K R) :=
  (h.shorten j hj).wire R

theorem fee (R : Rack D) : (hi j).fee R = lo.fee R :=
  congrArg (fun x => x.unbotD 0) (h.wire j hj R)

end Calipers
end OAI.NumberTheory.BSD.C02
