module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import Mathlib.Data.Fintype.EquivFin

/-!
# Grouping API

`[Grouping R]` packages the central grouping theorems, at the level of a bare
arithmetic category. For grouping `h : u.Groups v`:
* `h.api` for group laws
* `(h.sector i).api` for laws on sector i

Further derivable facts available via imports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {u v w : R.Place}

theorem path_le_iff (a b : ℝ) :
    v.path a ≤ u.path b ↔ (v.lineBundle a).Integral (u.lineBundle b) (aid _) :=
  Form.le_iff ..

theorem under_self (u : R.Place) : u.Under u := fun _ _ => le_rfl

theorem Under.trans (h : w.Under v) (k : v.Under u) : w.Under u :=
  fun t ht => (h t ht).trans (k t ht)

theorem Under.killed (h : v.Under u) {d X} (hx : v.Killed d X) : u.Killed d X := by
  obtain ⟨f,hf⟩ := (path_le_iff _ _).mp (h d hx.1)
  obtain ⟨g,hg⟩ := (path_le_iff _ _).mp
    (show u.path 0 ≤ v.path 0 by rw [u.path_zero, v.path_zero])
  have eqn : u.step 0 d = g ≫ₐ v.step 0 d ≫ₐ f := by
    apply (u.lineBundle 0).map_injective (u.lineBundle d)
    rw (transparency := .instances) [Bundle.map_seq _ (v.lineBundle 0),
      Bundle.map_seq _ (v.lineBundle d), u.map_step hx.1, v.map_step hx.1, hf, hg, Mor.aid_seq,
      Mor.aid_seq]
    rfl
  refine ⟨hx.1, ?_⟩
  have hz : X ◁ₐ v.step 0 d = 0 := hx.2
  show X ◁ₐ u.step 0 d = 0
  rw [eqn, wl_seq, wl_seq, hz, Mor.zero_seq, Mor.seq_zero]

theorem Under.isLocal (h : v.Under u) {X} (hx : v.IsLocal X) : u.IsLocal X := by
  obtain ⟨_, hd⟩ := hx
  exact ⟨_, h.killed hd⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {u v : R.Place}

/-- `v` is a sector of `u`. -/
def SectorOf (v u : R.Place) : Prop :=
  ∃ (ι : Type) (w : ι → R.Place), u.Groups w ∧ v ∈ Set.range w

theorem SectorOf.under (h : v.SectorOf u) : v.Under u := by
  obtain ⟨_, _, g, i, rfl⟩ := h
  exact g.under i

theorem Groups.sector {ι : Type} {v : ι → R.Place} (h : u.Groups v) (i : ι) :
    (v i).SectorOf u :=
  ⟨ι, v, h, i, rfl⟩

theorem groups_self (v : R.Place) : v.Groups (fun _ : Unit => v) :=
  ⟨inferInstance, fun _ _ _ => le_rfl, fun _ _ h => (h (Subsingleton.elim _ _)).elim, by simp⟩

theorem sector_self (v : R.Place) : v.SectorOf v := v.groups_self.sector ()

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Place
open scoped Ac

variable {R : Arith} {ι : Type}

/-- API about one sector. -/
structure SectorLaw (u v : R.Place) : Prop where
  part {X} : u.IsLocal X → v.IsPartProj (v.partProj X)
  tensor_left {X} (h : u.IsLocal X) (Y) :
    v.partProj (X ⊗ₒ Y) = v.partProj X ▷ₐ Y
  tensor_right {Y} (h : u.IsLocal Y) (X) :
    v.partProj (X ⊗ₒ Y) = X ◁ₐ v.partProj Y
  killed_part {d X} : u.Killed d X → v.Killed d (v.part X).obj

  iff_sectorProj {a b p} : u.IsSectorProj v a b p ↔ p = u.sectorProj v a b
  proj_in (a b) :
    u.sectorProj v a b ≫ₐ u.sectorIn v a b = v.partProj _
  in_proj (a b) :
    u.sectorIn v a b ≫ₐ u.sectorProj v a b = aid _
  out_in (a b X) :
    u.partOut v a b X ≫ₐ u.partIn v a b X = v.partProj _
  in_out (a b X) :
    u.partIn v a b X ≫ₐ u.partOut v a b X = aid _
  slide (a b c d) :
    u.windowSlide a b c d ≫ₐ u.sectorProj v c d =
    u.sectorProj v a b ≫ₐ v.windowSlide a b c d
  slide_out (a b c d X) :
    u.slide a b c d X ≫ₐ u.partOut v c d X =
    u.partOut v a b X ≫ₐ v.slide a b c d X
  out_test (A B : R.Bundle) {b} (f : Mor A.obj (u.shift b B.obj))
      (g : Mor A.obj (v.shift b B.obj))
      (h : A.map (B.shift u b) f = A.map (B.shift v b) g) (a) :
    f ≫ₐ u.proj a b _ ≫ₐ u.partOut v a b _ = g ≫ₐ v.proj a b _
  /-- Detect equality on the sector using common testers. -/
  out_ext (B : R.Bundle) {a b Y} (hy : v.IsLocal Y)
      {k l : Mor (u.reduce a b B.obj) Y}
      (h : ∀ (A : R.Bundle) (f : Mor A.obj (u.shift b B.obj)) (g : Mor A.obj (v.shift b B.obj)),
        A.map (B.shift u b) f = A.map (B.shift v b) g →
        f ≫ₐ u.proj a b _ ≫ₐ k = f ≫ₐ u.proj a b _ ≫ₐ l) :
    k = l

/-- API about a group. -/
structure GroupLaw (u : R.Place) (v : ι → R.Place) : Prop where
  unique {u' : R.Place} : u'.Groups v → u = u'
  coprime_iff (w : R.Place) : u.Coprime w ↔ ∀ i, (v i).Coprime w
  sum_proj [Fintype ι] {X} (hx : u.IsLocal X) : ∑ i, (v i).partProj X = aid _
  sum_deg [Fintype ι] {X} (hx : u.IsLocal X) : ∑ i, R.deg ((v i).part X).obj = R.deg X

/-- The grouping theorems. -/
class Grouping (R : Arith) : Prop where
  exists_groups {ι : Type} [Finite ι] [Nonempty ι] (v : ι → R.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : ∃ u : R.Place, u.Groups v
  onGroup {ι : Type} {u : R.Place} {v : ι → R.Place} : u.Groups v → GroupLaw u v
  onSector {u v : R.Place} : v.SectorOf u → SectorLaw u v

variable [Grouping R] {u : R.Place}

theorem Place.Groups.api {v : ι → R.Place} (h : u.Groups v) : GroupLaw u v :=
  Grouping.onGroup h

theorem Place.SectorOf.api {v : R.Place} (h : v.SectorOf u) : SectorLaw u v :=
  Grouping.onSector h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
