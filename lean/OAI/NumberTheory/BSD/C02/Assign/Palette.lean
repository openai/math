module

public import OAI.NumberTheory.BSD.C02.Assign.RowWeb

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G

universe u
variable {Site : Type}
section labels
variable {I : Type u} {C : Catalog Site}

namespace Assign

/-- Labels: row plus one color per layout position. -/
@[ext (iff := false)]
structure Color (R : Rack C) (A : Row I) (i : I) : Type 1 where
  val : A i
  mark : R.Pos → Bool

variable {R S T H : Rack C} {A B D E : Row I}

instance (i) : Nonempty (Color R A i) := ⟨⟨Classical.ofNonempty, fun _ => false⟩⟩

instance (i : I) : Subsingleton (Color (C:=C) 1 1 i) where
  allEq x y := Color.ext (show (x.val : Unit) = y.val from rfl) (funext fun j => Empty.elim j)

namespace Color

def pack {i : I} : Color R A i × Color S B i ≃ Color (R*S) (A*B) i where
  toFun x := ⟨(x.1.val, x.2.val), Sum.elim x.1.mark x.2.mark⟩
  invFun y :=
    (⟨y.val.1, fun j => y.mark (Sum.inl j)⟩, ⟨y.val.2, fun j => y.mark (Sum.inr j)⟩)
  left_inv _ := rfl
  right_inv _ := by
    apply Color.ext
    · rfl
    · funext j
      cases j <;> rfl

end Color

/-- Permute the rows, and for each row route the positions. -/
@[ext (iff := false)]
structure Transit (R : Rack C) (A : Row I) (S : Rack C) (B : Row I) : Type (max 1 u) where
  perm : A.Iso B
  route : ∀ i, A i → R.Iso S

namespace Transit

def fixed (e : R.Iso S) (a : A.Iso B) : Transit R A S B :=
  ⟨a, fun _ _ => e⟩

def refl (R : Rack C) (A : Row I) : Transit R A R A := fixed (.refl R) (.refl A)

def symm (g : Transit R A S B) : Transit S B R A where
  perm := g.perm.symm
  route i b := (g.route i ((g.perm i).symm b)).symm

def trans (g : Transit R A S B) (h : Transit S B T D) : Transit R A T D where
  perm := g.perm.trans h.perm
  route i a := (g.route i a).trans (h.route i (g.perm i a))

def prod (g : Transit R A S B) (h : Transit T D H E) : Transit (R*T) (A*D) (S*H) (B*E) where
  perm := g.perm.prod h.perm
  route i x := (g.route i x.1).prod (h.route i x.2)

def eval (g : Transit R A S B) (i) : Color R A i ≃ Color S B i where
  toFun x := ⟨g.perm i x.val, fun j => x.mark ((g.route i x.val).pos.symm j)⟩
  invFun y := ⟨(g.perm i).symm y.val,
    fun j => y.mark ((g.route i ((g.perm i).symm y.val)).pos j)⟩
  left_inv x := by
    apply Color.ext
    · exact (g.perm i).symm_apply_apply _
    · funext j; simp
  right_inv y := by
    apply Color.ext
    · exact (g.perm i).apply_symm_apply _
    · funext j; simp

theorem faithful {g h : Transit R A S B}
    (eq : ∀ i x, g.eval i x = h.eval i x) : g = h := by
  classical
  apply Transit.ext
  · funext i
    exact Equiv.ext fun a => congrArg Color.val (eq i ⟨a, fun _ => false⟩)
  · funext i a
    apply Rack.Iso.ext
    intro j
    let col (k : R.Pos) := decide (k = j)
    have e := congrArg (fun x : Color S B i => x.mark ((g.route i a).pos j))
      (eq i ⟨a, col⟩)
    change col ((g.route i a).pos.symm ((g.route i a).pos j)) =
      col ((h.route i a).pos.symm ((g.route i a).pos j)) at e
    rw [Equiv.symm_apply_apply] at e
    exact (h.route i a).pos.symm_apply_eq.mp (by simpa [col] using e.symm)

theorem eval_refl (i) (x : Color R A i) : (refl R A).eval i x = x := rfl

theorem eval_symm (g : Transit R A S B) (i) :
    g.symm.eval i = (g.eval i).symm :=
  Equiv.ext fun _ => rfl

theorem eval_trans (g : Transit R A S B) (h : Transit S B T D) (i x) :
    (g.trans h).eval i x = h.eval i (g.eval i x) := rfl

theorem eval_prod (g : Transit R A S B) (h : Transit T D H E)
    (i) (x : Color R A i) (y : Color T D i) :
    (g.prod h).eval i (Color.pack (x,y)) = Color.pack (g.eval i x, h.eval i y) := by
  apply Color.ext
  · rfl
  · funext j; cases j <;> rfl

theorem eval_swap (i) (x : Color R A i) (y : Color S B i) :
    (fixed (.swap R S) (Row.prodComm A B)).eval i (Color.pack (x,y)) =
      Color.pack (y,x) := by
  apply Color.ext
  · rfl
  · funext j; cases j <;> rfl

theorem eval_assoc (i) (x : Color R A i) (y : Color S B i) (z : Color T D i) :
    (fixed (.assoc R S T) (Row.prodAssoc A B D)).eval i
      (Color.pack (Color.pack (x,y), z)) = Color.pack (x, Color.pack (y,z)) := by
  apply Color.ext
  · rfl
  · funext j
    rcases j with _|(_|_) <;> rfl

theorem eval_unit (i) (x : Color R A i) (y : Color (C:=C) 1 1 i) :
    (fixed (.rightUnit R) (Row.prodUnit A)).eval i (Color.pack (x,y)) = x := rfl

end Transit
end Assign
end labels

section palette
open Assign
variable {I : Type}

/-- Register in the palette frame. -/
structure Badge (C : Catalog Site) (ρ : Roster I) where
  rack : Rack C
  row : Row I
  allowed : ρ.allows row

variable [Nonempty I]

/-- Frame of badges, with gates allowed to route the layout differently
at different rows. -/
@[implicit_reducible]
def palette (C : Catalog Site) (ρ : Roster I) : Frame where
  Reg := Badge C ρ
  box A B := ⟨A.rack * B.rack, A.row * B.row, ρ.mul A.allowed B.allowed⟩
  unit := ⟨1, 1, ρ.slot 1⟩
  Gate A B := Transit A.rack A.row B.rack B.row
  Ω := ULift I
  L A i := Color A.rack A.row i.down
  pack := Color.pack
  eval g i := Transit.eval g i.down
  faithful h := Transit.faithful (fun i => h ⟨i⟩)
  id A := Transit.refl A.rack A.row
  inv := Transit.symm
  seq := Transit.trans
  par := Transit.prod
  swap A B := Transit.fixed (.swap A.rack B.rack) (Row.prodComm A.row B.row)
  assoc A B D := Transit.fixed (.assoc A.rack B.rack D.rack) (Row.prodAssoc A.row B.row D.row)
  unitor A := Transit.fixed (.rightUnit A.rack) (Row.prodUnit A.row)
  eval_id _ i := Transit.eval_refl i.down
  eval_inv g i := Transit.eval_symm g i.down
  eval_seq g h i := Transit.eval_trans g h i.down
  eval_par g h i := Transit.eval_prod g h i.down
  eval_swap _ _ i := Transit.eval_swap i.down
  eval_assoc _ _ _ i := Transit.eval_assoc i.down
  eval_unitor _ i := Transit.eval_unit i.down

variable {C : Catalog Site} {ρ : Roster I}

namespace Palette

local notation "F" => palette C ρ

/-- Gate constructor. -/
abbrev gate (A B : F) (a : A.row.Iso B.row) (e : ∀ i, A.row i → A.rack.Iso B.rack) : A ⟶ᵍ B :=
  ⟨a, e⟩

abbrev regular (A B : F) (e : A.rack.Iso B.rack) (a : A.row.Iso B.row) : A ⟶ᵍ B :=
  Transit.fixed e a

abbrev permute (A : F) (a : A.row.Iso A.row) : A ⟶ᵍ A :=
  regular A A (.refl _) a

theorem gate_ext {A B : F} {g h : A ⟶ᵍ B} (perm : g.perm = h.perm) (route : g.route = h.route) :
    g = h :=
  Transit.ext perm route

theorem gate_ext_empty {A B : F} {g h : A ⟶ᵍ B} (e : A.rack.Iso 1) (perm : g.perm = h.perm) :
    g = h :=
  gate_ext perm (by
    funext i a
    exact Rack.Iso.ext (fun j => Empty.elim (e.pos j)))

variable (C ρ)
abbrev badge (R : Rack C) (A : Row I) (h : ρ.allows A) : palette C ρ :=
  ⟨R, A, h⟩

abbrev spacer (K : G.Slots) : palette C ρ :=
  badge C ρ 1 (Slot.ofSlots K).row (ρ.slot _)

variable {C ρ}

/-- Control the route by copy index. -/
def control (K : G.Slots) {A B : F} (g : K → (A ⟶ᵍ B)) :
    spacer C ρ K ▣ A ⟶ᵍ spacer C ρ K ▣ B :=
  gate _ _ (Row.copyIso (.ofSlots K) (.ofSlots K) (.refl _) (fun k => (g k).perm))
    (fun i x => .prod (.refl 1) ((g x.1).route i x.2))

def writer (K : G.Slots) (i) : K ≃ (F).L (spacer C ρ K) i where
  toFun k := ⟨k, fun _ => false⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := Color.ext rfl (funext fun j => Empty.elim j)

instance : Copies (palette C ρ) where
  copy := spacer C ρ
  write := writer
  perm K L p := regular _ _ (.refl 1) (fun _ => p)
  fuse K L := regular _ _ (.rightUnit 1)
    (.refl ((Slot.ofSlots K).row * (Slot.ofSlots L).row))
  ctrl := control
  eval_perm _ _ _ _ _ := Color.ext rfl (funext fun j => Empty.elim j)
  eval_fuse _ _ _ _ _ := Color.ext rfl (funext fun j => Empty.elim j)
  eval_ctrl K _ _ g i k a := by
    apply Color.ext
    · rfl
    · funext j
      cases j <;> rfl

end Palette
end palette

namespace RowWeb
open Assign

variable {I : Type 1} {C : Catalog Site}

/-- Uniform gates embed faithfully in per-row routes. -/
theorem fixed_injective [Nonempty I] {A B : Rack C × Row I} :
    Function.Injective (fun p : (A.1.Iso B.1) × (A.2.Iso B.2) => Transit.fixed p.1 p.2) := by
  intro a b e
  refine Prod.ext ?_ (congrArg Transit.perm e)
  exact congrFun (congrFun (congrArg Transit.route e) Classical.ofNonempty) Classical.ofNonempty

/-- Frame with layout permutations not controlled by row. -/
@[implicit_reducible]
def frame (I : Type 1) [Nonempty I] (C : Catalog Site) : Frame where
  Reg := Rack C × Row I
  box A B := A * B
  unit := (1,1)
  Gate A B := (A.1.Iso B.1) × (A.2.Iso B.2)
  Ω := I
  L A := Color A.1 A.2
  pack := Color.pack
  eval g := (Transit.fixed g.1 g.2).eval
  faithful {A B} _ _ h := fixed_injective (A := A) (B := B) (Transit.faithful h)
  id A := (.refl A.1, .refl A.2)
  inv g := (g.1.symm, g.2.symm)
  seq g h := (g.1.trans h.1, g.2.trans h.2)
  par g h := (g.1.prod h.1, g.2.prod h.2)
  swap A B := (.swap A.1 B.1, Row.prodComm A.2 B.2)
  assoc A B D := (.assoc A.1 B.1 D.1, Row.prodAssoc A.2 B.2 D.2)
  unitor A := (.rightUnit A.1, Row.prodUnit A.2)
  eval_id _ := Transit.eval_refl
  eval_inv g := Transit.eval_symm (.fixed g.1 g.2)
  eval_seq g h := Transit.eval_trans (.fixed g.1 g.2) (.fixed h.1 h.2)
  eval_par g h := Transit.eval_prod (.fixed g.1 g.2) (.fixed h.1 h.2)
  eval_swap _ _ := Transit.eval_swap
  eval_assoc _ _ _ := Transit.eval_assoc
  eval_unitor _ := Transit.eval_unit

variable [Nonempty I] (W : RowWeb I C)

/-- Repackage as a web. -/
@[implicit_reducible]
def web : Web (frame I C) where
  Pt A := W A.1 A.2
  act g := W.move g.1 g.2
  ten := W.ten
  act_id := W.move_refl
  act_seq g h := W.move_trans g.1 h.1 g.2 h.2
  act_par g h := W.move_prod g.1 h.1 g.2 h.2
  act_swap := W.move_swap
  act_assoc := W.move_assoc
  act_unitor := W.move_rightUnit
  act_zero g := W.move_zero g.1 g.2
  dist_act g := W.dist_move g.1 g.2
  ten_zero A B := W.ten_zero A.1 B.1 A.2 B.2
  dist_ten_r := W.dist_ten_r

instance : CompleteCat W.web where
  comparison A := Cat.comparison (X := W A.1 A.2)
  complete A := Cat.complete (X := W A.1 A.2)

instance : Lat W.web where
  kit A := LatKit.of (W A.1 A.2)
  rate_one A := W.rate_one A.1 A.2
  act_inf g := W.move_inf g.1 g.2
  act_shift g := W.move_shift g.1 g.2
  inf_ten := W.inf_ten
  sup_ten := W.sup_ten
  shift_ten := W.shift_ten

instance : AllTight W.web where
  tight {A} := BT.tight (X := W A.1 A.2)

end RowWeb
end OAI.NumberTheory.BSD.C02
