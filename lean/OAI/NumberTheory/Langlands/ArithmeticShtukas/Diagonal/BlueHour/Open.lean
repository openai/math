module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Hoist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Sun

/-!
# Open generated sun rays back to passive ones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K} {s : Stage σ S}
  {G H : Stock K S} {O : Orchestra σ G H} {t d : ℝ} {X Y Z : K}
variable {b : s.Floor H.F} {p : s.Score O.motif} {j : s.Day t} {u : Filter (Key H)}

local notation "A" => s.D
local notation "W" => s.D.W
local notation "act" => s.D.R.active
local notation "r" => s.root
local notation "cf" f:max => s.D.W.coeff f t

namespace Clock

variable {f : s.Ray X Y} {g : s.SunRay j.big X Y} {h : s.SunRay j.small X Y}
variable (c : Clock b p j d u)
include c

def iso (i : IsoA (H.F X) (H.F Y)) : Sail A (r X) (r Y) where
  hom := b.fixed i.hom
  inv := b.fixed i.inv
  hom_inv := by rw [← fixed_seq c, i.hom_inv, fixed_aid c]
  inv_hom := by rw [← fixed_seq c, i.inv_hom, fixed_aid c]

def up (l : Key H) (X : K) : Sail A (r X) (r (l.E ⊗ₒ X)) :=
  c.iso (l.ascend X)

theorem up_eq (l : Key H) (X : K) :
    c.up l X = hoist (c.iso l.e) (r X) := by
  apply IsoA.ext
  change b.fixed (H.F.map (tLUnit X).inv ≫ₐ H.A.wr _ X) = _
  rw [fixed_seq c, fixed_wire c, fixed_wr c]
  rfl

/-- A generated sun opens to a pale one, for typical keys. -/
theorem open_sun (a : Sun b j f g h) :
    ∀ᶠ l in u, ∃ f' g' h',
      j.Sun (l.E ⊗ₒ X) (l.E ⊗ₒ Y) f' g' h' ∧
      Band (c.up l X) (c.up l Y) f f' ∧
      Band (aft (c.up l X) _) (aft (c.up l Y) _) g g' ∧
      Band (aft (c.up l X) _) (aft (c.up l Y) _) h h' := by
  induction a with
  | pale a =>
    obtain ⟨hf,hg,hh⟩ := c.dawn.supports a
    filter_upwards with l
    rw [up_eq, up_eq]
    exact ⟨_, _, _, c.dawn.left l.E a, hoist_band _ hf, hoist_aft _ hg, hoist_aft _ hh⟩
  | @fixed X Y f =>
    filter_upwards [c.unlock f] with l hl
    have m : Band (c.up l X) (c.up l Y) (b.fixed f) (b.fixed (l.opens f)) := by
      rw [Key.opens, fixed_seq c, fixed_seq c]
      exact Band.band (c.up l X) (c.up l Y) _
    exact ⟨_, _, _, hl, m, m.aft' _, m.aft' _⟩
  | add _ _ i j =>
    filter_upwards [i,j] with l hl hl'
    obtain ⟨_,_,_,o,a,b,d⟩ := hl
    obtain ⟨_,_,_,o',a',b',d'⟩ := hl'
    exact ⟨_,_,_,c.dawn.add o o', a.add a', b.add b', d.add d'⟩
  | seq _ _ i j =>
    filter_upwards [i,j] with l hl hl'
    obtain ⟨_,_,_,o,a,b,d⟩ := hl
    obtain ⟨_,_,_,o',a',b',d'⟩ := hl'
    exact ⟨_,_,_,c.dawn.seq o o', a.seq a', b.seq b', d.seq d'⟩

end Clock

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
