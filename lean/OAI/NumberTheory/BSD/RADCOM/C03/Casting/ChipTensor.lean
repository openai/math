module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Mass
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cylinder
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Typed
public import OAI.NumberTheory.HeckeWeil.G.CrossGrid

/-!
# Tensor cylinders for chips

Lattice properties, wiring, mass and grid, still at individual pairs
of grades. No compatibility of concrete models across grades
is assumed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
open OAI.NumberTheory.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

variable (z : A ▣ B ⟶ᵍ C)

def right (κ : Type) [Fintype κ] (x : Chip S A ι) : Chip S C (ι × κ) where
  tile := Tile.tensor z x.tile 0
  ind h := (ind_invariant S.X).act
    (Row.zip z (tray _ (h.map Prod.fst)) (tray _ (h.map Prod.snd)))
    (Screen.ind_l (x.ind (h.map Prod.fst)))

def left (ι : Type) [Fintype ι] (y : Chip S B κ) : Chip S C (ι × κ) where
  tile := Tile.tensor z 0 y.tile
  ind h := (ind_invariant S.X).act
    (Row.zip z (tray _ (h.map Prod.fst)) (tray _ (h.map Prod.snd)))
    (Screen.ind_r (y.ind (h.map Prod.snd)))

lemma tile_right (x : Chip S A ι) :
    (right z κ x).tile = Tile.tensor z x.tile 0 := rfl

lemma tile_left (y : Chip S B κ) :
    (left z ι y).tile = Tile.tensor z 0 y.tile := rfl

lemma right_bot : right z κ (⊥ : Chip S A ι) = ⊥ := by
  apply tile_injective
  rw [tile_right,tile_bot,tile_bot,Tile.tensor_zero]

lemma right_top : right z κ (⊤ : Chip S A ι) = ⊤ := by
  apply tile_injective
  rw [tile_right,tile_top,tile_top,← Tile.flat_zero,Tile.tensor_flat,add_zero]

lemma right_sup (x y : Chip S A ι) :
    right z κ (x ⊔ y) = right z κ x ⊔ right z κ y := by
  ext
  simp [tile_right,Tile.row_tensor,Row.tensor,Lat.sup_ten,Lat.act_sup]

lemma mass_right (x : Chip S A ι) :
    (right z κ x).mass = x.mass * Fintype.card κ := by
  rcases isEmpty_or_nonempty ι with i|i
  · simp [mass_empty]
  rcases isEmpty_or_nonempty κ with k|k
  · simp [mass_empty]
  rw [mass_eq _ (inferInstanceAs (Nonempty (ι × κ))),mass_eq x i,tile_right,Tile.row_tensor,Row.tensor,
    len_act,len_ten,Tile.row_zero,len_zero_eq,Fintype.card_prod,Nat.cast_mul]
  ring

lemma Reg.right {x : Chip S A ι} (hx : x.Reg) : (right z κ x).Reg := by
  intro h
  rw [tile_right,Tile.row_tensor,Row.tensor,S.h_act,S.h_ten,Tile.row_zero,
    show S.h (0 : Row S.X B (tray _ (h.map Prod.snd))) = 0 from S.h_zero,add_zero]
  exact hx _

lemma Reg.left {y : Chip S B κ} (hy : y.Reg) : (left z ι y).Reg := by
  intro h
  rw [tile_left,Tile.row_tensor,Row.tensor,S.h_act,S.h_ten,Tile.row_zero,
    show S.h (0 : Row S.X A (tray _ (h.map Prod.fst))) = 0 from S.h_zero,zero_add]
  exact hy _

lemma Reg.inf {x y : Chip S A ι} (hx : x.Reg) (hy : y.Reg) : (x ⊓ y).Reg :=
  fun h => (S.h_inf_sup_finite (hx h) (hy h)).1

lemma Reg.sup {x y : Chip S A ι} (hx : x.Reg) (hy : y.Reg) : (x ⊔ y).Reg :=
  fun h => (S.h_inf_sup_finite (hx h) (hy h)).2

lemma mass_grid (x : Chip S A ι) (y : Chip S B κ) :
    (right z κ x ⊓ left z ι y).mass = x.mass * y.mass := by
  rcases isEmpty_or_nonempty ι with i|i
  · simp [mass_empty]
  rcases isEmpty_or_nonempty κ with k|k
  · simp [mass_empty]
  rw [mass_eq _ (inferInstanceAs (Nonempty (ι × κ))),mass_eq x i,mass_eq y k,Fintype.card_prod,Nat.cast_mul]
  simp only [tile_inf,tile_right,tile_left,Tile.row_inf,Tile.row_tensor,Tile.row_zero,
    Row.tensor,← Lat.act_inf,len_act]
  rw [mul_mul_mul_comm _ (len (x.tile.row i))]
  exact congrArg _ (Screen.len_rect (x.ind i) (y.ind k))

lemma ref_tensor (a : Dye S A ι) (b : Dye S B κ) (h) :
    (Dye.tensor z a b).ref h = fun v =>
      Row.zip z (tray _ (h.map Prod.fst)) (tray _ (h.map Prod.snd)) ▷ᵍ
        (a.ref (h.map Prod.fst) v ⊗ᵍ b.ref (h.map Prod.snd) v) := rfl

lemma deg_grid [Stage.GridTheory] (hr : Robust S)
    (a : Dye S A ι) (b : Dye S B κ) {x y} (hx : Reg x) (hy : Reg y) :
    let d := deg (Dye.tensor z a b)
    let X := right z κ x
    let Y := left z ι y
    d (X ⊓ Y) = deg a x * y.mass + x.mass * deg b y ∧
    d (X ⊔ Y) = d X + d Y - d (X ⊓ Y) := by
  dsimp only
  rcases isEmpty_or_nonempty ι with i|i
  · simp [deg_empty,mass_empty]
  rcases isEmpty_or_nonempty κ with k|k
  · simp [deg_empty,mass_empty]
  obtain ⟨u,v⟩ := S.val_grid hr (a.valid i) (b.valid k) (x.ind i) (y.ind k) (hx i) (hy k)
  have p : Nonempty (ι × κ) := inferInstance
  simp only [fun t => deg_eq (Dye.tensor z a b) t p, deg_eq a x i, deg_eq b y k,
    mass_eq x i,mass_eq y k,Fintype.card_prod,Nat.cast_mul,
    tile_inf,tile_sup,tile_right,tile_left,Tile.row_inf,Tile.row_sup,Tile.row_tensor,
    Tile.row_zero,Row.tensor,← Lat.act_inf,← Lat.act_sup,ref_tensor,S.val_act]
  constructor
  · rw [u]; ring
  · rw [v,mul_sub,mul_add]

lemma pane_right (x : Chip S A ι) (h : Nonempty (ι × κ)) :
    (right z κ x).pane h =
      Row.cyl z (x.pane (h.map Prod.fst)) (tray _ (h.map Prod.snd)) :=
  Pane.ext (Row.cyl_val z (x.pane (h.map Prod.fst)) (tray _ (h.map Prod.snd))).symm

variable [Polished S.X]

lemma Part.right {e : ι → τ} {x : Chip S A ι} {y}
    (p : Part e x y) (f : κ → υ) (hf : Function.Injective f) :
    Part (Prod.map e f) (right z κ x) (right z υ y) :=
  Tile.Part.tensor z p (Tile.part_zero _ hf)

variable [Cell.ExactTheory]

lemma right_map [DecidableEq κ] (m : Wire A ι τ) (x : Chip S A ι) :
    right z κ (map m x) =
      map (Wire.tensor z m (1 : Wire B κ κ)) (right z κ x) := by
  rcases isEmpty_or_nonempty (τ × κ) with k|k
  · exact Subsingleton.elim ..
  rcases isEmpty_or_nonempty ι with i|i
  · rw [Subsingleton.elim x ⊥,(gc _).l_bot,right_bot,right_bot,(gc _).l_bot]
  have j := k.map Prod.snd
  have a := k.map Prod.fst
  have b : Nonempty (ι × κ) := inferInstance
  apply pane_injective k
  dsimp only
  rw [pane_map _ _ b k, pane_right, pane_right, pane_map _ _ i a]
  exact Row.cyl_push z (I := tray _ i) (K := tray _ a) (model S A) (model S C)
    m (x.pane i) (tray _ j)

lemma passive [DecidableEq ι] (x : Chip S A ι) (n : Wire B κ τ) :
    map (Wire.tensor z (1 : Wire A ι ι) n) (right z κ x) ≤ right z τ x := by
  rcases isEmpty_or_nonempty (ι × κ) with j|j
  · rw [Subsingleton.elim (right z κ x) ⊥,(gc _).l_bot]
    exact bot_le
  intro k
  have i := j.map Prod.fst
  change (map (Wire.tensor z (1 : Wire A ι ι) n) (right z κ x)).pane k ≤ (right z τ x).pane k
  rw [pane_map _ _ j k, pane_right, pane_right]
  exact Row.cyl_passive z (I := tray _ i) (J := tray _ (j.map Prod.snd)) (K := tray _ (k.map Prod.snd))
    (model S C) (x.pane i) n

lemma swap (z' : B ▣ A ⟶ᵍ C) (x : Chip S A ι) :
    map (Wire.line (Equiv.prodComm ..) (fun _ => z⁻¹ᵍ ≫ᵍ S.F.swap _ _ ≫ᵍ z'))
      (right z κ x) = left z' κ x := by
  apply tile_injective
  rw [tile_line,tile_right,tile_left]
  exact Tile.tensor_swap ..

end OAI.NumberTheory.BSD.RADCOM.C03.Casting.Chip
