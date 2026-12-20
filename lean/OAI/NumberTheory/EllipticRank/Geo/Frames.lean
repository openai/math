module

public import OAI.NumberTheory.EllipticRank.Geo.Folio
public import OAI.NumberTheory.EllipticRank.Geo.Prism

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Frames
open Hue FW

abbrev Bit := ZMod 2
abbrev Strip := Fin 16 → Bit
abbrev Tape := Strip × Strip × Strip

def spot (i : Fin 16) (b : Bit) : Strip := fun j => if j = i then b else 0

def spread (g : Glyph) : Bit →+ Tape where
  toFun b := (spot g.1 b, spot g.2.1 b, spot g.2.2 b)
  map_zero' := by ext <;> simp [spot]
  map_add' := by intros; ext <;> simp [spot] <;> split_ifs <;> simp

def detect (g : Glyph) : Tape →+ Bit where
  toFun x := x.1 g.1 + x.2.1 g.2.1 + x.2.2 g.2.2
  map_zero' := by simp
  map_add' := by intros; simp; abel

theorem cross (g h : Glyph) (b) : detect g (spread h b) = (g.cross h : Bit) * b := by
  simp [detect,spread,spot,Glyph.cross,add_mul]

theorem detect_self (g : Glyph) (b) : detect g (spread g b) = b := by
  rw [cross,Glyph.cross_self,show ((3:ℕ) : Bit) = 1 by decide,one_mul]

/-- Binary rank-one orthogonal projection onto the triple-indicator vector. -/
def redLight (g : Glyph) : Prism Tape where
  pro := (spread g).comp (detect g)
  idem x := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,detect_self]

@[simp] theorem mass_redLight (g) : (redLight g).mass = 2 := by
  rw [(redLight g).mass_of (detect g) (spread g) (fun _ => rfl) (detect_self g),
    Nat.card_eq_fintype_card,ZMod.card]

theorem card_tape : Nat.card Tape = 2^48 := by
  simp only [Tape, Strip, Bit, Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  norm_num

@[simp] theorem mass_other (g) : (redLight g).other.mass = 2^47 := by
  have := (redLight g).mass_other
  rw [mass_redLight,card_tape] at this
  omega

theorem orth {g h : Glyph} (o : g.Orthogonal h) :
    (redLight g).Apart (redLight h) := by
  intro x
  have z : (g.cross h : Bit) = 0 := by rcases o with a|a <;> rw [a] <;> decide
  change spread g (detect g (spread h _)) = _
  rw [cross,z,zero_mul,map_zero]

/-- Projection on one row; blue uses complementary projection. -/
def tapeLight (a : Block) : Prism Tape :=
  match a.hue with
  | red | mark => redLight a.glyph
  | blue => (redLight a.glyph).other
  | fog => Prism.black _

theorem tape_apart {a b} (h : Block.Compat a b) :
    (tapeLight a).Apart (tapeLight b) := by
  rcases a with ⟨i,g⟩; rcases b with ⟨j,k⟩
  cases i <;> cases j <;> simp [Block.Compat,Compat] at h <;>
    simp only [tapeLight, Prism.apart_black, Prism.black_apart]
  · rw [h]; exact Prism.apart_other _
  · exact orth h
  · rw [h]; exact Prism.other_apart _
  · rw [h]; exact Prism.other_apart _
  · exact orth h
  · rw [h]; exact Prism.apart_other _

abbrev Row (n : ℕ) := Fin n → Bit

@[simp] theorem card_row (n) : Nat.card (Row n) = 2^n := by
  simp [Row,Bit,Nat.card_eq_fintype_card]

variable (p : Stage)

abbrev Extras := Hue → Row p.cat

def extra (i : Hue) (b : Row p.cat) : Extras p := fun j => if j = i then b else 0

def addOn (i : Hue) : Prism (Extras p) where
  pro := {
    toFun x := extra p i (x i)
    map_zero' := by funext; simp [extra]
    map_add' := by intros; funext; simp [extra]; split_ifs <;> simp
  }
  idem x := by simp [extra]

@[simp] theorem mass_addOn (i) : (addOn p i).mass = 2^p.cat := by
  rw [(addOn p i).mass_of (fun x => x i) (extra p i) (fun _ => rfl) (by simp [extra]),
    card_row]

def onlyAt (n : ℕ) (k i : Hue) : Prism (Row n) :=
  if i = k then Prism.full _ else Prism.black _

theorem apart_onlyAt (n k) {i j} (ne : i ≠ j) :
    (onlyAt n k i).Apart (onlyAt n k j) := by
  unfold onlyAt
  split_ifs <;> first | exact Prism.apart_black _ | exact Prism.black_apart _ | grind

/-- Whole tape space: catalyst bits (`Extras`), shared rows,
remaining mark and fog bits. -/
abbrev Space :=
  Extras p × (Fin p.w → Tape) × Row (p.marker - p.w) × Row p.spec

/-- One block's projection. -/
def lights (a : Block) : Prism (Space p) :=
  (addOn p a.hue).prod (((tapeLight a).repeatOn _).prod
    ((onlyAt _ mark a.hue).prod (onlyAt _ fog a.hue)))

/-- Compatible blocks project independently (zero composition). -/
theorem lights_apart {a b} (h : Block.Compat a b) :
    (lights p a).Apart (lights p b) := by
  have ne := FW.Compat.ne h
  refine Prism.apart_prod ?_ (Prism.apart_prod (Prism.apart_repeatOn (tape_apart h))
    (Prism.apart_prod (apart_onlyAt _ _ ne) (apart_onlyAt _ _ ne)))
  intro x
  funext
  simp [addOn,extra,ne]

open scoped Stage

theorem lights_mass (a) : (lights p a).mass = a.rank p := by
  have : p.w ≤ p.marker := p.full_lo mark
  rcases a with ⟨i,g⟩
  cases i <;>
    simp [lights,tapeLight,onlyAt,Block.rank,Stage.full,Stage.width,←pow_add,
      Nat.add_sub_of_le this]
  rw [pow_add,pow_mul]
  norm_num

theorem space_card : Fintype.card (Space p) = p.blank.lanes := by
  have le : p.w ≤ p.marker := p.full_lo mark
  rw [← Nat.card_eq_fintype_card]
  simp only [Space,Extras,Nat.card_prod,Nat.card_fun,Nat.card_fin,
    Shape.lanes,Shape.bits,Hue.sum,Stage.blank,Stage.full,←pow_mul,←pow_add]
  rw [Nat.card_eq_fintype_card,ZMod.card,Nat.card_eq_fintype_card,hue_card]
  congr 1
  omega

end Frames
end OAI.NumberTheory.EllipticRank.Geo
