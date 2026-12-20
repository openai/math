module

public import OAI.NumberTheory.BSD.C04.Wall.Lexact
public import OAI.NumberTheory.BSD.C05.Action.FromWall
public import OAI.NumberTheory.BSD.C05.DSys.Split
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# One-color arrows; padding object

The row remembers the original operator as well as the stabilized
one. Equality of rows only needs to be checked on original operators.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function
open OAI.NumberTheory.BSD.C05

namespace OAI.NumberTheory.BSD.TensorWall

open scoped BSD.GOp
open WallSys

variable {α β γ : Type} [Finite α] [Finite β] [Finite γ]
variable {C : Stage} [C.Tensor] [C.Strict] {W : TensorWall ℝ C}
variable {F F' F'' : Face α ℝ} {G G' : Face β ℝ} {H H' : Face γ ℝ}
variable {M : MarkAlg} {k : C.Scalars Kalg}
variable (e : α ⊕ β ≃ γ)

namespace Row

theorem ext {a b : W.Row F F'} (h : a.raw = b.raw) : a = b := by
  have : a.op = b.op := (W.desk _).uniq (W.desk _) a.le a.comm b.comm
    (by rw [a.ent,b.ent,h])
  cases a
  cases b
  cases h
  cases this
  rfl

theorem comp_at (x y z : PVtx α)
    (b : W.Row y.face z.face) (a : W.Row x.face y.face)
    (h : x.width + a.op.deg = y.width) :
    (b.comp a).atSlots x z = b.atSlots y z ∘ₒ a.atSlots x y :=
  GOp.run_comp_right _ _ h _

end Row

section

variable (W)

/-- Restriction combined with walls (unmarked). -/
def plain (h : F ≤ F') (p : WallPos α ℝ) : W.Row F F' :=
  (W.downRow h).comp (W.wallRow F p)

theorem plain_raw (h : F ≤ F') (p) : (W.plain h p).raw = W.D p :=
  GOp.one_comp _

theorem plain_zero (h : F ≤ F') :
    (W.plain h 0).op = (W.desk _).down (W.desk _) h := by
  simp only [plain, Row.comp, downRow, wallRow, WallAct.zero, GOp.comp_one]

theorem plain_refl (F : Face α ℝ) (p) :
    (W.plain (le_refl F) p).op = (W.desk F).D p := by
  simp only [plain, Row.comp, downRow, wallRow, Desk.down_refl, GOp.one_comp]

theorem plain_id (x : PVtx α) :
    (W.plain le_rfl 0).atSlots x x = (W.slot x).id := by
  rw [Row.atSlots, plain_refl, WallAct.zero, GOp.run_one]

theorem plain_add (h : F ≤ F') (i : F' ≤ F'') (p q) :
    W.plain (h.trans i) (p+q) = (W.plain i q).comp (W.plain h p) := by
  apply Row.ext
  simp only [Row.comp, plain_raw]
  exact W.D.add' _ _

theorem plain_deg (h : F ≤ F') (p) : (W.plain h p).op.deg = p.weight := by
  simp only [plain, Row.comp, downRow, wallRow, GOp.deg_comp, WallAct.deg, Desk.down_deg,
    add_zero]

theorem plain_aligned (f : F ≤ F') (g : G ≤ G') (h : H ≤ H') {p q r}
    (hr : mix e p q = r) :
    Aligned e (W.plain f p) (W.plain g q) (W.plain h r) := by
  subst r
  exact (W.down_aligned e f g h).comp (W.wall_aligned e _ _ _ p q)

end

namespace Mark

variable (μ : W.Mark M k)

/-- Restriction combined with walls and marker. -/
def full (h : F ≤ F') (p : WallPos α ℝ) (a : M.Lbl α) : W.Row F F' :=
  (μ.row F' a).comp (W.plain h p)

theorem full_raw (h : F ≤ F') (p a) :
    (μ.full h p a).raw = μ.act a * W.D p := by
  simp only [full, Row.comp, plain_raw]
  rfl

theorem full_one (h : F ≤ F') (p) : μ.full h p 1 = W.plain h p := by
  apply Row.ext
  rw [full_raw, plain_raw, MarkerAct.one, one_mul]

theorem full_mark (F : Face α ℝ) (a) :
    (μ.full (le_refl F) 0 a).op = μ.onDesk F a := by
  simp only [full, Row.comp, row, plain_refl, WallAct.zero, GOp.comp_one]

theorem full_mul (h : F ≤ F') (i : F' ≤ F'') (p q a b) :
    μ.full (h.trans i) (p+q) (a*b) = (μ.full i q b).comp (μ.full h p a) := by
  apply Row.ext
  simp only [Row.comp, full_raw]
  rw [WallAct.add', mul_comm a b, MarkerAct.mul, mul_assoc,
    ← mul_assoc (μ.act a), (μ.commutes α a q).eq, mul_assoc, ← mul_assoc]
  rfl

theorem full_deg (h : F ≤ F') (p a) :
    (μ.full h p a).op.deg = p.weight + a.wt.cast ℝ := by
  simp only [full, Row.comp, row, GOp.deg_comp, plain_deg, MarkerAct.deg, Herm.castAdd_apply]

theorem full_aligned (f : F ≤ F') (g : G ≤ G') (h : H ≤ H')
    {p q r a b c} (hr : mix e p q = r) (hc : markMix e a b = c) :
    Aligned e (μ.full f p a) (μ.full g q b) (μ.full h r c) := by
  subst c
  exact (μ.aligned e _ _ _ a b).comp (W.plain_aligned e f g h hr)

end Mark

/-! ### Padding -/

variable (W)

@[implicit_reducible] def plainRep (α : Type) [Finite α] : BSD.C05.Rep (pShape α) C where
  obj := W.slot
  map {x y} p h := (W.plain h.1 p.toAdd).atSlots x y
  map_one x := W.plain_id x
  map_mul {x y z p q} h k := by
    change PLbl α at p q
    change (W.plain (h.1.trans k.1) (p.toAdd + q.toAdd)).atSlots _ _ = _
    rw [W.plain_add h.1 k.1]
    exact Row.comp_at x y z _ _ (by rw [plain_deg]; exact h.2)

theorem fits_pad {x y z} (s : (padShape α).VSplit x y z) :
    Fits (.refl _) x y z := ⟨s.1,s.2.symm⟩

open Padding

def rootEnt (A : Herm α ℝ) : W.obj A ≅ₒ W.slot (wallSlot A) :=
  ⟨W.ent (wallSlot A), (W.desk _).enter_bijective A⟩

variable [C.TensorVol]

@[implicit_reducible] def pad (α : Type) [Finite α] : Pad α C where
  layer _ := W.plainRep _
  split s := W.cut (fits_pad s)
  naturality {x y z x' y' z' a b c} s s' h ha hb hc := by
    cases h
    exact W.cut_nat (fits_pad s) (fits_pad s') (W.plain_aligned _ ha.1 hb.1 hc.1
      (p := a.toAdd) (q := b.toAdd) rfl)

theorem padOK (α : Type) [Finite α] : (W.pad α).OK where
  vol _ f A := W.vol_slot ⟨f,A⟩
  detect l A := by
    obtain ⟨f,h,d,k⟩ := (W.desk ⊥).detect A
    refine ⟨f,d,?_⟩
    change Injective ((W.plain h 0).op.run A A)
    rw [plain_zero]
    exact k _

def padFrom (α : Type) [Finite α] : (W.pad α).FromWall W where
  iso _ A := (W.rootEnt A).symm
  wall l p {U V} h := by
    symm
    apply (invertSquare ..).mp
    change _ = (W.plain (le_refl ⊥) p).op.run U V ∘ₒ _
    rw [plain_refl]
    exact (W.desk ⊥).natural p U V
  split {U V Z} h := by
    symm
    rw [← Iso.tens_hom, ← Iso.tens_symm]
    apply (invertSquare ..).mp
    rw [← W.splitEquiv_refl h]
    exact (W.cut_ent (fits_pad (wallSplit h))).symm

end OAI.NumberTheory.BSD.TensorWall

end

/-!
# External tensor product of graded operators

Two colors; tensor order **true, false** (to simplify padding).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function

namespace OAI.NumberTheory.BSD.GOp

variable {C : Stage}

/-! ### Functoriality of Koszul exactness -/

section

variable {X Y Z W : C.Obj}

def Good4 (a : X ⟶ₒ Y) (b : X ⟶ₒ Z) (a' : Z ⟶ₒ W) (b' : Y ⟶ₒ W) : Prop :=
  (a.prod b).LExact (b' ∘ₒ fst _ _ - a' ∘ₒ snd _ _)

-- As in `Lex.project` in BSD.C04.Wall.Lexact
theorem Good4.map {D : Stage} (F : C.AddFun D) [F.LExact]
    {a : X ⟶ₒ Y} {b : X ⟶ₒ Z} {a' : Z ⟶ₒ W} {b' : Y ⟶ₒ W}
    (h : Good4 a b a' b') :
    Good4 (F.map a) (F.map b) (F.map a') (F.map b') := by
  refine Sq.lexact (t := .refl _) (b := F.prodIso _ _) (b' := .refl _) ?_ ?_
    (F.map_lexact h)
  · apply Sq.of_apply
    intro x
    exact Prod.ext
      (DFunLike.congr_fun (F.map_comp (fst _ _) (a.prod b)) x)
      (DFunLike.congr_fun (F.map_comp (snd _ _) (a.prod b)) x)
  · constructor
    rw [Iso.refl_hom, Hom.id_comp]
    symm
    rw [sub_eq_add_neg, F.map_add, F.map_neg, F.map_comp, F.map_comp, ← sub_eq_add_neg]
    rfl

theorem Good4.right [C.Tensor] [C.TensorFlat]
    {a : X ⟶ₒ Y} {b : X ⟶ₒ Z} {a' : Z ⟶ₒ W} {b' : Y ⟶ₒ W}
    (h : Good4 a b a' b')
    {I : Type} [AddCommGroup I] (V : I → C.Obj)
    {i j k l : I} (hj : i = j) (hk : i = k) (hl : j = l) :
    let f : GOp V V := 1
    Good4 (a ⊗ₕ f.run i j) (b ⊗ₕ f.run i k) (a' ⊗ₕ f.run k l) (b' ⊗ₕ f.run j l) := by
  subst j k l
  simp only [run_one]
  exact h.map (V i).tensRight

theorem Good4.left [C.Tensor] [C.TensorFlat]
    {a : X ⟶ₒ Y} {b : X ⟶ₒ Z} {a' : Z ⟶ₒ W} {b' : Y ⟶ₒ W}
    (h : Good4 a b a' b')
    {I : Type} [AddCommGroup I] (V : I → C.Obj)
    {i j k l : I} (hj : i = j) (hk : i = k) (hl : j = l) :
    let f : GOp V V := 1
    Good4 (f.run i j ⊗ₕ a) (f.run i k ⊗ₕ b) (f.run k l ⊗ₕ a') (f.run j l ⊗ₕ b') := by
  subst j k l
  simp only [run_one]
  exact h.map (V i).tensLeft

theorem lex_good {I : Type} [AddCommGroup I] {U : I → C.Obj} {a b : GOp U U} :
    a.Lex b ↔ ∀ {i j k l}, i + a.deg = j → i + b.deg = k → j + b.deg = l →
      Good4 (a.run i j) (b.run i k) (a.run k l) (b.run j l) :=
  lex_iff

theorem range_one_all {I : Type} [AddCommGroup I] (U : I → C.Obj) (i : I) :
    (1 : GOp U U).range i = ⊤ := by
  rw [range_eq (i := i) _ (by simp), run_one, Hom.range_id]

end

/-! ### Tensoring two colors -/

variable [C.Tensor] (I : Bool → Type) [∀ b, AddCommGroup (I b)]
    {X : I true → C.Obj} {Y : I false → C.Obj}

/-- Pair object. -/
abbrev bothObj (X : I true → C.Obj) (Y : I false → C.Obj) (i : ∀ b, I b) :=
  X (i true) ⊗ₒ Y (i false)

def both (a : GOp X X) (b : GOp Y Y) : GOp (bothObj I X Y) (bothObj I X Y) where
  deg
    | true => a.deg
    | false => b.deg
  run i j := a.run (i true) (j true) ⊗ₕ b.run (i false) (j false)
  off {i j} h := by
    by_cases ha : i true + a.deg = j true
    · have hb : i false + b.deg ≠ j false := fun hb =>
        h (funext fun | true => ha | false => hb)
      rw [b.off hb, Hom.tens_zero]
    · rw [a.off ha, Hom.zero_tens]

theorem range_both (a : GOp X X) (b : GOp Y Y) (i) :
    (both I a b).range i = (a.range (i true)).tens (b.range (i false)) := by
  let j := i - (both I a b).deg
  have h : j + (both I a b).deg = i := sub_add_cancel ..
  rw [range_eq _ h, a.range_eq (i := j true) (congrFun h true),
      b.range_eq (i := j false) (congrFun h false), ← Hom.range_tens]
  rfl

variable [C.TensorFlat]

theorem Lex.both_true {a b : GOp X X} (h : a.Lex b) (Y : I false → C.Obj) :
    (both I a (1 : GOp Y Y)).Lex (both I b 1) := by
  rw [lex_good] at *
  intro i j k l ha hb hl
  apply Good4.right (i := i false) (j := j false) (k := k false) (l := l false)
  · exact h (congrFun ha true) (congrFun hb true) (congrFun hl true)
  · exact (add_zero _).symm.trans (congrFun ha false)
  · exact (add_zero _).symm.trans (congrFun hb false)
  · exact (add_zero _).symm.trans (congrFun hl false)

theorem Lex.both_false {a b : GOp Y Y} (h : a.Lex b) (X : I true → C.Obj) :
    (both I (1 : GOp X X) a).Lex (both I 1 b) := by
  rw [lex_good] at *
  intro i j k l ha hb hl
  apply Good4.left (i := i true) (j := j true) (k := k true) (l := l true)
  · exact h (congrFun ha false) (congrFun hb false) (congrFun hl false)
  · exact (add_zero _).symm.trans (congrFun ha true)
  · exact (add_zero _).symm.trans (congrFun hb true)
  · exact (add_zero _).symm.trans (congrFun hl true)

end OAI.NumberTheory.BSD.GOp

end

/-!
# Regular two-color stabilization

Tensor order true (marked), false (unmarked).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj Function

namespace OAI.NumberTheory.BSD.C05

open TensorWall WallSys

structure Duo (M : MarkAlg) (C : Stage) [C.Tensor] where
  X : TensorWall ℝ C
  Y : TensorWall ℝ C
  k : C.KLin Kalg
  mark : Y.Mark M k.toScalars

namespace Duo

abbrev Vertex (ι : Bool → Type) := FVtx ι (fun _ => True)
abbrev Faces (ι : Bool → Type) := {f : DFace ι // (fun _ => True) f}
abbrev axes (ι : Bool → Type) (b : Bool) := Herm (ι b) ℝ

variable {ι : Bool → Type}

abbrev side (x : Vertex ι) (b) : PVtx (ι b) := ⟨x.face.val b, x.width b⟩

variable [∀ b, Finite (ι b)] {M : MarkAlg} {C : Stage} [C.Tensor] [C.Strict] (P : Duo M C)

abbrev obj (x : Vertex ι) :=
  P.Y.slot (side x true) ⊗ₒ P.X.slot (side x false)

def rowT {f g : Faces ι} (h : f ≤ g) (a : FLbl M ι) :=
  P.mark.full (h true) (a.walls true) a.mark

def rowF {f g : Faces ι} (h : f ≤ g) (a : FLbl M ι) :=
  P.X.plain (h false) (a.walls false)

theorem deg_rowT {f g : Faces ι} (h : f ≤ g) (a : FLbl M ι) :
    (P.rowT h a).op.deg = a.deg true := by
  rw [rowT, Mark.full_deg, FLbl.deg, Pi.add_apply, DWidth.single_same]
  rfl

theorem deg_rowF {f g : Faces ι} (h : f ≤ g) (a : FLbl M ι) :
    (P.rowF h a).op.deg = a.deg false := by
  rw [rowF, plain_deg, FLbl.deg, Pi.add_apply, DWidth.single_ne (by decide), add_zero]
  rfl

theorem mul_rowT {f g k : Faces ι} (h : f ≤ g) (j : g ≤ k) (a b : FLbl M ι) :
    P.rowT (h.trans j) (a*b) = (P.rowT j b).comp (P.rowT h a) :=
  P.mark.full_mul (h true) (j true) _ _ _ _

theorem mul_rowF {f g k : Faces ι} (h : f ≤ g) (j : g ≤ k) (a b : FLbl M ι) :
    P.rowF (h.trans j) (a*b) = (P.rowF j b).comp (P.rowF h a) :=
  P.X.plain_add (h false) (j false) _ _

abbrev arrow (x y : Vertex ι) (h : x.face ≤ y.face) (a : FLbl M ι) :
    P.obj x ⟶ₒ P.obj y :=
  (P.rowT h a).atSlots (side x true) (side y true) ⊗ₕ
  (P.rowF h a).atSlots (side x false) (side y false)

theorem arrow_one (x : Vertex ι) : P.arrow x x le_rfl 1 = (P.obj x).id := by
  simp only [arrow, rowT, rowF, FLbl.walls_one, Pi.zero_apply, FLbl.mark_one,
    Mark.full_one]
  rw [plain_id, plain_id]
  exact id_tens_id ..

@[implicit_reducible] def d (ι : Bool → Type) [∀ b, Finite (ι b)] : FDiag M ι C where
  obj := P.obj
  map {x y} a h := P.arrow x y h.1 a
  map_one := P.arrow_one
  map_mul {x y z a b} h j := by
    rw [arrow, arrow, arrow, P.mul_rowT h.1 j.1, P.mul_rowF h.1 j.1,
      Row.comp_at _ (side y true), Row.comp_at _ (side y false), Hom.tens_comp]
    · rw [deg_rowF]
      exact congrFun h.2 false
    · rw [deg_rowT]
      exact congrFun h.2 true

theorem vol [C.TensorVol] (f : Faces ι) (W) :
    ((P.d ι).cell f W).vol = f.val.cap W := by
  change (P.obj ⟨f,W⟩).vol = _
  rw [obj, TensorVol.vol_tens, vol_slot, vol_slot, mul_comm]
  rfl

theorem op (f : Faces ι) (a : FLbl M ι) :
    (P.d ι).op f a =
      GOp.both (axes ι) (P.rowT (le_refl f) a).op (P.rowF (le_refl f) a).op := by
  refine GOp.ext_on (funext ?_) ?_
  · rintro (_|_)
    · exact (P.deg_rowF _ _).symm
    · exact (P.deg_rowT _ _).symm
  · intro U V h
    rw [(P.d _).op_run f a h]
    rfl

abbrev T (f : Faces ι) := P.Y.desk (f.val true)
abbrev F (f : Faces ι) := P.X.desk (f.val false)
abbrev Mkr (f : Faces ι) := P.mark.onDesk (f.val true)

theorem op_mark (f : Faces ι) (a) :
    (P.d ι).op f (.ofMark a) =
      GOp.both (axes ι) (P.Mkr f a) (1 : GOp (P.F f).obj (P.F f).obj) := by
  simp only [P.op, rowT, rowF, FLbl.walls_ofMark, Pi.zero_apply, FLbl.mark_ofMark,
    Mark.full_mark, plain_refl, WallAct.zero, Mkr, F]

theorem op_walls (f : Faces ι) (p) :
    (P.d ι).op f (.ofWalls p) =
      GOp.both (axes ι) ((P.T f).D (p true)) ((P.F f).D (p false)) := by
  simp only [P.op, rowT, rowF, FLbl.walls_ofWalls, FLbl.mark_ofWalls,
    Mark.full_one, plain_refl, T, F]

theorem op_T (f : Faces ι) (a) {t} (ht : 0 ≤ t) :
    (P.d ι).op f (.wall ⟨true,a⟩ t) =
      GOp.both (axes ι) ((P.T f).D.single a ⟨t,ht⟩) (1 : GOp (P.F f).obj (P.F f).obj) := by
  rw [FLbl.wall, op_walls, DWall.single_mk _ _ ht, DWallPos.single_same,
      DWallPos.single_ne (by decide), WallAct.zero]
  rfl

theorem op_F (f : Faces ι) (a) {t} (ht : 0 ≤ t) :
    (P.d ι).op f (.wall ⟨false,a⟩ t) =
      GOp.both (axes ι) (1 : GOp (P.T f).obj (P.T f).obj) ((P.F f).D.single a ⟨t,ht⟩) := by
  rw [FLbl.wall, op_walls, DWall.single_mk _ _ ht, DWallPos.single_same,
      DWallPos.single_ne (by decide), WallAct.zero]
  rfl

theorem res {f g : Faces ι} (h : f ≤ g) (W) :
    (P.d ι).res h W =
      (P.T f).res (P.T g) (h true) (W true) ⊗ₕ (P.F f).res (P.F g) (h false) (W false) := by
  change P.arrow ⟨f,W⟩ ⟨g,W⟩ h 1 = _
  simp only [arrow, rowT, rowF, FLbl.walls_one, FLbl.mark_one, Pi.zero_apply,
      Mark.full_one, Row.atSlots, plain_zero]
  rfl

omit [∀ b, Finite (ι b)] [C.Strict] in
theorem run_both {X : Herm (ι true) ℝ → C.Obj} {Y : Herm (ι false) ℝ → C.Obj}
    (a : GOp X X) (b : GOp Y Y) (U V) :
    (GOp.both (axes ι) a b).run U V =
      a.run (U true) (V true) ⊗ₕ b.run (U false) (V false) := rfl

theorem rels : (P.d ι).Rels P.k.toScalars where
  add f {_ _ _} h U V := by
    rw [op_mark, op_mark, op_mark, run_both, run_both, run_both,
      ← Hom.add_tens, ← (P.Mkr f).add h]
  scalar f r U := by
    have lin : (P.Mkr f).Linear P.k.toScalars :=
      (P.T f).mark_linear (P.mark.commutes _) (P.mark.linear _)
    rw [FLbl.scalar, op_mark, run_both, GOp.run_one, lin]
    exact (P.k.map_tens _ _ _).symm
  zero f w {_} ht h U V := by
    have h' := ht.le.trans h
    rcases w with ⟨(_|_),a⟩
    · rw [op_F _ _ _ h', run_both]
      have ha : a ∈ (f.val false).support := Face.mem_support.mpr ht.ne'
      rw [(P.F f).zero_thick ha (s := ⟨_,h'⟩) h, Hom.tens_zero]
    · rw [op_T _ _ _ h', run_both]
      have ha : a ∈ (f.val true).support := Face.mem_support.mpr ht.ne'
      rw [(P.T f).zero_thick ha (s := ⟨_,h'⟩) h, Hom.zero_tens]

theorem pencils [C.TensorFlat] : (P.d ι).Pencils := by
  intro f a b h
  cases h with
  | mark hm =>
    rw [op_mark, op_mark]
    exact GOp.Lex.both_true _ ((P.T f).mark_lex_cast (P.mark.commutes _) (P.mark.cover _) hm) _
  | wall halt ht ht' =>
    cases halt with
    | @mk c u v h =>
      cases c
      · rw [P.op_F _ _ ht.le, P.op_F _ _ ht'.le]
        exact GOp.Lex.both_false _ ((P.F f).lex h _ _) _
      · rw [P.op_T _ _ ht.le, P.op_T _ _ ht'.le]
        exact GOp.Lex.both_true _ ((P.T f).lex h _ _) _

section

variable {α : Type} [Finite α] (W : TensorWall ℝ C)
    {f g : Face α ℝ} {A B : Herm α ℝ}

private theorem cuttingDesk {a} (ha : f.Free a) {t} (ht : 0 < t)
    (h : f ≤ g) (hg : g = f.add a t)
    (e : A + t • a.sq ℝ = B) :
    (((W.desk f).D.single a ⟨t,ht.le⟩).run A B).LExact
      ((W.desk f).res (W.desk g) h B) := by
  subst g
  have dd : A + ((W.desk f).D.single a ⟨t,ht.le⟩).deg = B := by
    rw [WallAct.single, WallAct.deg, WallPos.weight_single]
    exact e
  refine ⟨(W.desk f).mono_single ha _ dd, ?_⟩
  rw [Hom.Exact, ← GOp.range_eq _ dd]
  exact ((W.desk f).append_exact ha (s := ⟨t,ht.le⟩) ht (W.desk _) B).1.symm

private theorem passive [C.TensorFlat] (h : f ≤ g) (hg : g = f) (e : A = B)
    {X Y Z : C.Obj} {r : X ⟶ₒ Y} {s : Y ⟶ₒ Z} (k : r.LExact s) :
    let t := (1 : GOp (W.desk f).obj (W.desk f).obj).run A B
    let u := (W.desk f).res (W.desk g) h B
    (r ⊗ₕ t).LExact (s ⊗ₕ u) ∧ (t ⊗ₕ r).LExact (u ⊗ₕ s) := by
  subst g A
  simp only [GOp.run_one, Desk.res_refl]
  exact ⟨k.tens_id (Obj.flat _), k.id_tens (Obj.flat _)⟩

end

variable [C.TensorFlat]

theorem cutting : (P.d ι).Cutting := by
  intro f g w t h U V e
  have ag : g.val w.1 = (f.val w.1).add w.2 t := by rw [h.eq_add, DFace.add_fst]
  have pg (b) (hb : b ≠ w.1) : g.val b = f.val b := by
    rw [h.eq_add, DFace.add_ne _ hb]
  have aw : U w.1 + t • w.2.sq ℝ = V w.1 := by rw [← w.cost_fst]; exact congrFun e w.1
  have pw (b) (hb : b ≠ w.1) : U b = V b := by
    rw [← e, Pi.add_apply, Pi.smul_apply, w.cost_ne hb, smul_zero, add_zero]
  rw [P.res _]
  rcases w with ⟨(_|_),a⟩
  · rw [P.op_F _ _ h.pos.le, run_both]
    have n : true ≠ false := by decide
    exact (passive P.Y (h.le true) (pg _ n) (pw _ n)
      (cuttingDesk P.X h.free h.pos (h.le _) ag aw)).2
  · rw [P.op_T _ _ h.pos.le, run_both]
    have n : false ≠ true := by decide
    exact (passive P.X (h.le false) (pg _ n) (pw _ n)
      (cuttingDesk P.Y h.free h.pos (h.le _) ag aw)).1

theorem reg : (P.d ι).Reg P.k.toScalars :=
  ⟨P.rels, P.pencils, P.cutting⟩

end Duo
end OAI.NumberTheory.BSD.C05

end
