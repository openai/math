module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chart
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Drawing

/-!
# Stamps

A plate transfers raw data of a Stage register into a homogeneous
row. Extra pay-off: references between 0 and a one-place roof give
line-bounded twins with charge cost. Applied to whole rows and to
the singleton stack.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

structure Plate (A : c.S.F) (a : c.g.G) (I : Slots) where
  row : c.S.X A → Row c.S.X (c.g.R a) I
  ind {x} : IsInd x → IsInd (row x)
  row_len (x) : len (row x) = len x
  row_h (x) : c.S.h (row x) = c.S.h x
  row_zero : row 0 = 0
  row_one : row (anchor 1) = anchor 1
  row_inf (x y) : row (x ⊓ y) = row x ⊓ row y
  row_sup (x y) : row (x ⊔ y) = row x ⊔ row y
  loc (v) : c.S.Y v A → Row (c.S.Y v) (c.g.R a) I
  cap {v : c.P} {t z} : InCap 0 t z → InCap 0 t (loc v z)
  row_charge (v x z) :
    charge (c.S.R v) (row x) (loc v z) = charge (c.S.R v) x z

namespace Plate

def single (g : A ⟶ᵍ c.g.R a) : Plate A a Uno where
  row x := stack Uno fun _ => g ▷ᵍ x
  ind hx := (ind_stack_iff ..).mpr (fun _ => (ind_invariant c.S.X).act g hx)
  row_len _ := by simp [len_stack]
  row_h _ := by simp [c.S.h_stack, c.S.h_act]
  row_zero := by simp
  row_one := by simp
  row_inf _ _ := by simp only [Lat.act_inf, Blocks.stack_inf]
  row_sup _ _ := by simp only [Lat.act_sup, Blocks.stack_sup]
  loc _ z := stack Uno fun _ => g ▷ᵍ z
  cap hz := inCap_stack Uno fun _ => hz.gact g
  row_charge _ _ _ := by simp [Bare.charge_stack, Bare.charge_act]

def wide (g : A ⟶ᵍ c.g.R a) (I : Slots) : Plate (c.S.F.copy I ▣ A) a I where
  row x := (c.S.F.id _ ⊠ᵍ g) ▷ᵍ x
  ind hx := (ind_invariant c.S.X).act _ hx
  row_len _ := len_act ..
  row_h _ := c.S.h_act ..
  row_zero := by simp
  row_one := by simp
  row_inf _ _ := Lat.act_inf ..
  row_sup _ _ := Lat.act_sup ..
  loc _ z := (c.S.F.id _ ⊠ᵍ g) ▷ᵍ z
  cap hz := hz.gact _
  row_charge _ _ _ := c.S.charge_act ..

variable (p : Plate A a I) {x y : c.S.X A}

def chip (hx : IsInd x) : Core a I :=
  Chip.ofRow (ι := I) inferInstance (p.row x) (p.ind hx)

lemma tile_row (hx : IsInd x) (h) :
    (p.chip hx).tile.row h = p.row x := rfl

lemma chip_eq (hx : IsInd x) {z : Core a I}
    (e : p.row x = z.tile.row (by infer_instance)) :
    p.chip hx = z :=
  Chip.tile_injective (Tile.ext_row _ e)

lemma reg_chip (hx : IsInd x) (h : c.S.h x ≠ ⊤) : (p.chip hx).Reg :=
  fun _ => (p.row_h x).trans_ne h

variable (C : Chart X a I)

/-- Move the plate's local row into the palette. -/
lemma exists_palette {v : c.P} {t : ℝ} {z : c.S.Y v A} (hz : InCap 0 t z) :
    ∃ (w : Tile (c.S.Y v) (c.g.R a) I) (q : Palette X),
      w.row (by infer_instance) = p.loc v z ∧
      Dye.Part C.lab (Dye.single v w) (q a) ∧
      0 ≤ q ∧ q ≤ Palette.line X v t := by
  let w : Tile (c.S.Y v) (c.g.R a) I :=
    ⟨fun _ => p.loc v z,fun _ => (p.cap hz).capped⟩
  let r := Tile.perm C.lab w
  have k (h) : InCap 0 t (r.row h) := by
    rw [Tile.row_perm]
    exact (p.cap hz).gact _
  let f : Tiling (c.S.Y v) X := atGrade 0 a r
  have e : f a = r := atGrade_self ..
  have m (b) (h) : InCap 0 t ((f b).row h) := by
    obtain rfl := C.only h.some
    rw [e]
    exact k _
  refine ⟨w,Palette.single v f,rfl,?_,?_,Palette.single_mono fun b h => (m b h).2⟩
  · change Dye.Part C.lab _ (Dye.single v (f a))
    rw [e]
    intro i
    by_cases h : i = v
    · subst i
      rw [Dye.hue_single,Dye.hue_single]
      exact Tile.part_perm _ _
    · rw [Dye.hue_single_ne h,Dye.hue_single_ne h]
      exact Tile.part_zero _ C.lab.injective
  · rw [← Palette.single_zero v]
    refine Palette.single_mono fun b h => ?_
    change 0 ≤ _
    rw [← anchor_zero]
    exact (m b h).1

variable [Cell.ExactTheory]

open scoped Classical in
def cut (x : c.S.X A) : Ledger X :=
  if hx : IsInd x then C.cut (p.chip hx) else ⊥

lemma contains (hx : IsInd x) : C.Contains (p.chip hx) (p.cut C x) := by
  rw [cut, dite_eq_left hx]
  exact C.contains _

lemma len_cut (hx : IsInd x) : len (p.cut C x) = Ledger.rk X * len x := by
  rw [(p.contains C hx).len_eq,C.rk,Chip.mass_eq _ (by infer_instance),tile_row,row_len,
    mul_assoc]

lemma deg_cut (hx : IsInd x) (h : c.S.h x ≠ ⊤) :
    Ledger.deg 0 (p.cut C x) = -(Ledger.rk X * (c.S.h x).untopD 0) := by
  have k : Dye.Part C.lab 0 ((0 : Palette X) a) := Dye.part_zero _ C.lab.injective
  rw [(p.contains C hx).deg_eq (p.reg_chip hx h) k,C.rk,
    Chip.deg_eq _ _ (by infer_instance),Dye.ref_zero,tile_row,Stage.val,
    c.S.prize_zero,row_h]
  ring

lemma form {v : c.P} {t : ℝ} {z : c.S.Y v A} (hz : InCap 0 t z) :
    ∃ q, 0 ≤ q ∧ q ≤ Palette.line X v t ∧
      ∀ x, IsInd x → c.S.h x ≠ ⊤ →
        Ledger.deg q (p.cut C x) - Ledger.deg 0 (p.cut C x) =
          c.ν v * Ledger.rk X * charge (c.S.R v) x z := by
  obtain ⟨w,q,r,s,l,u⟩ := p.exists_palette C hz
  refine ⟨q,l,u,?_⟩
  intro x hx h
  have k : Dye.Part C.lab 0 ((0 : Palette X) a) := Dye.part_zero _ C.lab.injective
  rw [(p.contains C hx).deg_eq (p.reg_chip hx h) s,(p.contains C hx).deg_eq (p.reg_chip hx h) k,
    ← mul_sub,Chip.deg_single _ _ _ (by infer_instance),r,tile_row,row_charge,C.rk]
  ring

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Stage.GridTheory]

/-- The data for casting at one register. -/
def stamp : Stamp c.S c.drawing A X.blank where
  neutral := Loom.bare X
  cut := p.cut C
  len_cut := p.len_cut C
  cut_zero := (p.contains C isInd_zero).same C.contains_bot
    (p.chip_eq _ p.row_zero)
  cut_one := (p.contains C isInd_one).same C.contains_top
    (p.chip_eq _ p.row_one)
  cut_inf hx hy := (p.contains C (hx.inf hy)).same
    ((p.contains C hx).inf (p.contains C hy)) (p.chip_eq _ (p.row_inf ..))
  cut_sup hx hy := (p.contains C (hx.sup hy)).same
    ((p.contains C hx).sup (p.contains C hy)) (p.chip_eq _ (p.row_sup ..))
  reg hx h := (p.contains C hx).reg (p.reg_chip hx h)
  deg := p.deg_cut C
  form v t _ z hz := by
    obtain ⟨q,l,u,r⟩ := p.form C hz
    obtain ⟨k,h₁,h₂,h₃⟩ := Loom.form l u
    exact ⟨Palette.twin q,k,h₁,h₂,h₃,fun x hx h =>
      (congrArg (· - Ledger.deg 0 (p.cut C x)) (Palette.cost q _)).trans (r x hx h)⟩

end Plate
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
