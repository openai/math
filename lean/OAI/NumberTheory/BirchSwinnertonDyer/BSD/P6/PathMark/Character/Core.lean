module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Rim

/-!
# Finite vertical presentations

We evaluate characters on vertical homology by presenting cycles on
finite labelled diagrams, called skirts. The labels of a skirt are
tiles; the differential in the diagram models that on tiles with local
coefficients. We can put other labels on it as well, e.g. vectors of
bundles.

Here we make precise the compatibility with differential and thereby the
map `sample` to vertical homology from ink on the skirt.
The definition is flexible to yield good functoriality (including box
products). A saturation construction, below, justifies sufficiency and
independence of choices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark.Character

open BSD.Plate Paint Function

variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']
open Rim Dia

attribute [local instance_reducible] Tile.push

structure Skirt (C : Type 1) [Category.{0} C] where
  D : Dia C
  tag : Tag D.X
  degree : ∀ i, ((tag i).n : ℤ) = D.deg i
  fits : tag.Fits D.δ

namespace Skirt

variable {d e : ℤ}
variable (s : Skirt C)

abbrev tile (i : s.D.I) := s.tag.bare i

lemma tile_degree (i) : ((s.tile i).n : ℤ) = s.D.deg i := s.degree i

lemma nonneg (i) : 0 ≤ s.D.deg i := by rw [← s.degree]; omega

abbrev dust (w : Word s.D.I) : Row C := rice (w.map s.tile)

lemma at_dust {w : Word s.D.I} (h : w.All (fun i => s.D.deg i = d)) : At d (s.dust w) :=
  at_rice.mpr (h.map fun i hi => (s.tile_degree i).trans hi)

lemma bd_dust (w : Word s.D.I) :
    bd (s.dust w) = s.dust (s.D.eraseWord w) := by
  rw [dust,← rice_bind,Word.bind_map]
  simp_rw [tile, ← s.fits.bare]
  rfl

def skein (d) : s.D.Ink d →+ Cy C d where
  toFun z := ⟨s.dust z.word, mem_cy.mpr ⟨s.at_dust z.degree,
    by rw [s.bd_dust,show s.D.eraseWord z.word = 0 from z.word_closed]; exact map_zero rice⟩⟩
  map_add' z z' := Subtype.ext (map_add rice (z.word.map s.tile) (z'.word.map s.tile))
  map_zero' := Subtype.ext (map_zero rice)

/-- Sample on a skirt. Includes a sign in the definition,
so that products are the usual ones. -/
def sample (d) : s.D.Ink d →+ V C d where
  toFun z := (hook d : ℚ) • mark (s.skein d z)
  map_zero' := by simp
  map_add' _ _ := by simp

lemma sample_apply (z : s.D.Ink d) : s.sample d z = (hook d : ℚ) • mark (s.skein d z) := rfl

/-- Degree-zero augmentation: one at each vertex in degree zero. -/
def ends : s.D.Ends :=
  Coda.ofVal (fun i => if s.D.deg i = 0 then 1 else 0)
    (fun i => by contrapose!; exact fun h => _root_.ite_eq_right h)
    (fun i => by
      rw [show (s.D.δ i).run (fun a => if s.D.deg a.1 = 0 then 1 else 0) =
          (s.D.δ i).run (fun _ => if s.D.deg i = 1 then (1 : ℤ) else 0) from
        (s.D.δ_deg i).congr (f := fun a => if s.D.deg a.1 = 0 then 1 else 0) (by
          intro a ha; change s.D.deg i = _ at ha
          simp [ha])]
      by_cases h : s.D.deg i = 1
      · simp_rw [_root_.ite_eq_left h]
        have := rake_aug (s.tile i)
        rw [tile, ← s.fits.bare] at this
        exact this
      · simp [h])

lemma val_ends (i) : s.ends.val i = if s.D.deg i = 0 then 1 else 0 :=
  Coda.ofVal_val ..


@[instance_reducible]
def map (F : C ⥤ C') : Skirt C' where
  D := s.D.map F
  tag i := carry F (s.tag i)
  degree := s.degree
  fits i := by
    rw [rake_carry, ← s.fits i, Word.map_map, δ_map,DMat.map_apply,Word.map_map]
    simp_rw [Tag.zip,carry_turn]; rfl

lemma tile_map (F : C ⥤ C') (i) : (s.map F).tile i = (s.tile i).push F := rfl

lemma ends_map (F : C ⥤ C') : (s.map F).ends = s.ends := rfl

lemma sample_map (F : C ⥤ C') (z : s.D.Ink d) :
    (s.map F).sample d z = run F (s.sample d z) := by
  rw [sample_apply,sample_apply,map_smul,run_mark]
  exact congrArg (_ • mark ·) (Subtype.ext (rice_push (z.word.map s.tile) F))

variable (t : Skirt C')

@[instance_reducible]
def box : Skirt (C × C') where
  D := s.D.box t.D
  tag i := Rim.cross (s.tag i.1) (t.tag i.2)
  degree i := by
    change ((↑((s.tag _).n + (t.tag _).n)) : ℤ) = s.D.deg i.1 + t.D.deg i.2
    rw [Nat.cast_add,s.degree,t.degree]
  fits i := by
    rw [Rim.rake_cross, ← s.fits i.1, ← t.fits i.2, s.degree]
    obtain ⟨i,j⟩ := i
    rw [δ_box_apply]
    simp [Tag.zip, cross_turn_left, cross_turn_right]; rfl

lemma tile_box (i) : (s.box t).tile i = (s.tile i.1).cross (t.tile i.2) := rfl


lemma ends_box : (s.box t).ends = s.ends.weave t.ends := by
  apply Coda.ext
  rintro ⟨i,j⟩
  rw [val_ends,Ends.val_weave,val_ends,val_ends]
  change (if s.D.deg i + t.D.deg j = 0 then _ else _) = _
  have := s.nonneg i
  have := t.nonneg j
  split_ifs <;> omega

lemma sample_box (z : s.D.Ink d) (w : t.D.Ink e) :
    (s.box t).sample _ (z.weave w) = outer (s.sample _ z) (t.sample _ w) := by
  rw [sample_apply,sample_apply,sample_apply,map_smul outer,LinearMap.smul_apply,map_smul,
    outer_mark, smul_smul, ← map_smul mark, ← map_smul mark]
  apply congrArg mark
  apply Subtype.ext
  change (hook (d+e) : ℚ) • rice ((z.weave w).word.map (s.box t).tile) =
    ((hook d : ℚ) * hook e) • Paint.cross (s.dust z.word) (t.dust w.word)
  rw [Ink.word_weave,Word.map_zsmul,map_zsmul, ← Int.cast_smul_eq_zsmul ℚ,smul_smul]
  rw [dust,dust, ← rice_cross, hook_add]
  suffices h : sg (e*d) * (hook d * hook e) * sg (e*d) = hook d * hook e by
    rw [← Int.cast_mul,h,Int.cast_mul]
    rfl
  rw [mul_right_comm,sg_mul_self, one_mul]

variable {s} {s' : Skirt C}

/-- Refinement relation preserving tile labels. -/
def Threads (u : s.D ⟶ᵈ s'.D) : Prop := s.tag.Touch s'.tag u.mat

namespace Threads

variable {u : s.D ⟶ᵈ s'.D} (h : Threads u)
include h

lemma sample (z : s.D.Ink d) :
    s'.sample d (z.push u) = s.sample d z := by
  have he : (z.push u).word.map s'.tile = z.word.map s.tile := by
    rw [Intro.push_word,Word.map_bind]
    simp_rw [Word.map_map, tile, Tag.Touch.bare h]
    rfl
  rw [sample_apply,sample_apply]
  exact congrArg (_ • mark ·) (Subtype.ext (congrArg rice he))

lemma ends : s'.ends.fetch u = s.ends := by
  let val : Tile C → ℤ := fun t => if (t.n : ℤ) = 0 then 1 else 0
  have eq (s : Skirt C) (i) : s.ends.val i = val (s.tile i) := by
    simp only [val,val_ends,tile_degree]
  apply Coda.ext
  intro i
  simp_rw [Coda.fetch_val,eq]
  exact congrArg (fun w => w.run val) (Tag.Touch.bare h i)

end Threads
end Skirt
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
