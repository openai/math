module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy

/-!
# Degree-one tuple cocycles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {Y Y' : QP k} {p : Y ⟶ X} {q : Y' ⟶ X'}
variable {A A' : Type} [CommRing A] [CommRing A']

@[ext]
structure Nibble (B : Vista k) (p : Y ⟶ X) (A : Type) [CommRing A] where
  val (y z : B.pt Y) (e : B.map p y = B.map p z) : A
  cocycle {y z u : B.pt Y} (e : B.map p y = B.map p z) (e' : B.map p z = B.map p u) :
    val y z e + val z u e' = val y u (e.trans e')
  move {y z : unitInterval → B.pt Y} (hy : Continuous y) (hz : Continuous z)
      (e : ∀ t, B.map p (y t) = B.map p (z t)) :
    val (y 0) (z 0) (e _) = val (y 1) (z 1) (e _)

namespace Nibble

variable (w : Nibble B p A)

lemma congr {y z y' z' : B.pt Y} (hy : y = y') (hz : z = z') {e e'} :
    w.val y z e = w.val y' z' e' := by subst y' z'; rfl

@[simp] lemma self (y : B.pt Y) : w.val y y rfl = 0 :=
  add_left_cancel ((w.cocycle rfl rfl).trans (add_zero _).symm)

lemma swap {y z : B.pt Y} (e : B.map p y = B.map p z) :
    w.val y z e = -w.val z y e.symm :=
  eq_neg_of_add_eq_zero_left ((w.cocycle e e.symm).trans (w.self _))

lemma path {y z y' z' : B.pt Y} (u : Path y y') (v : Path z z')
    (h : ∀ t, B.map p (u t) = B.map p (v t)) {e e'} :
    w.val y z e = w.val y' z' e' :=
  (w.congr u.source.symm v.source.symm).trans
    ((w.move u.continuous v.continuous h).trans (w.congr u.target v.target))

lemma move_turn (t : B.Turn) {y z : B.pt Y} (e : B.map p y = B.map p z) :
    B.map p (t.on _ y) = B.map p (t.on _ z) :=
  ((t.on_map _ _).symm.trans (congrArg _ e)).trans (t.on_map _ _)

def Respects (τ : GalAbs k →* A) : Prop :=
  ∀ (t : B.Turn) (y z : B.pt Y) (e : B.map p y = B.map p z),
    w.val (t.on _ y) (t.on _ z) (move_turn t e) = τ t.res * w.val y z e

/-- Read on a tuple. -/
def atTuple (t : Tuple (B.map p) 1) : A :=
  w.val _ _ (t.eq 0 1)

@[simp] lemma atTuple_pair (y z : B.pt Y) (e : B.map p y = B.map p z) :
    w.atTuple (.pair y z e) = w.val y z e := rfl

lemma steady_atTuple : Steady w.atTuple := by
  rintro _ _ ⟨γ⟩
  exact w.path (γ.map (Arrayed.continuous_v 0)) (γ.map (Arrayed.continuous_v 1))
    (fun t => (γ t).eq ..)

/-- The tuple cocycle as an element of Net. -/
def stroke : Net (B.map p) A := Net.single 1 w.atTuple w.steady_atTuple

@[simp] lemma val_stroke (t : Tuple (B.map p) 1) :
    Net.val w.stroke 1 t = w.atTuple t :=
  Net.val_single_apply ..

lemma deg_stroke : (Net (B.map p) A).Deg 1 w.stroke := Net.deg_single ..

lemma cycle_stroke : (Net (B.map p) A).Cycle w.stroke := by
  apply (Net.cycle_iff_deg 1 w.deg_stroke).mpr
  intro t
  rw [Net.delta_one_two]
  simp only [val_stroke,atTuple_pair]
  rw [← w.cocycle (t.eq 0 1) (t.eq 1 2)]
  abel

/-- Degree-one part of a tuple cocycle. -/
def ofCycle (a : Net (B.map p) A) (ha : (Net (B.map p) A).Cycle a) :
    Nibble B p A where
  val y z e := Net.val a 1 (.pair y z e)
  move hy hz e := Net.steady _ _
    ⟨⟨⟨_,Tuple.continuous_pair (p.hom.continuous_app _) hy hz e⟩,rfl,rfl⟩⟩
  cocycle {y z u} e e' := by
    have h := Net.cycle_iff.mp ha 1 (.triple y z u e e')
    rw [Net.delta_one_two] at h
    simp only [Tuple.triple_v_zero, Tuple.triple_v_one, Tuple.triple_v_two] at h
    linear_combination h


@[simp] lemma ofCycle_val (a : Net (B.map p) A) (ha y z e) :
    (ofCycle a ha).val y z e = Net.val a 1 (.pair y z e) := rfl

lemma stroke_injective : Function.Injective (stroke (B := B) (p := p) (A := A)) :=
  fun _ _ h => by
    ext
    rw [← atTuple_pair, ← val_stroke, h,val_stroke,atTuple_pair]

@[simp] lemma ofCycle_atTuple (a : Net (B.map p) A) (ha t) :
    (ofCycle a ha).atTuple t = Net.val a 1 t := by
  rw [atTuple,ofCycle_val,Tuple.pair_self]

lemma ofCycle_stroke (a : Net (B.map p) A) (ha) :
    (ofCycle a ha).stroke = (Net (B.map p) A).part 1 a :=
  Net.ext_deg 1 (deg_stroke _) (DG.deg_part ..) (fun _ => by
    rw [val_stroke, ofCycle_atTuple, Net.val_part]; simp)

lemma ofCycle_stroke_of_deg (a : Net (B.map p) A) (ha)
    (h : (Net (B.map p) A).Deg 1 a) :
    (ofCycle a ha).stroke = a := (ofCycle_stroke ..).trans h.eq

def post (f : A →+ A') : Nibble B p A' where
  val y z e := f (w.val y z e)
  cocycle e e' := by rw [← map_add,w.cocycle]
  move hy hz e := congrArg f (w.move hy hz e)


instance : Neg (Nibble B p A) := ⟨fun w => w.post (-AddMonoidHom.id _)⟩

instance : SMul A (Nibble B p A) :=
  ⟨fun a w => w.post (AddMonoidHom.mulLeft a)⟩

def coeff (φ : A →+* A') : Nibble B p A' :=
  w.post φ.toAddMonoidHom

instance : Zero (Nibble B p A) := ⟨⟨fun _ _ _ => 0,fun _ _ => add_zero _,fun _ _ _ => rfl⟩⟩

instance : Add (Nibble B p A) where
  add w w' := {
    val := fun y z e => w.val y z e + w'.val y z e
    cocycle := fun e e' => by rw [add_add_add_comm,w.cocycle,w'.cocycle]
    move := fun hy hz e => congrArg₂ _ (w.move hy hz e) (w'.move hy hz e)
  }

instance : Sub (Nibble B p A) where
  sub w w' := {
    val := fun y z e => w.val y z e - w'.val y z e
    cocycle := fun e e' => by rw [sub_add_sub_comm,w.cocycle,w'.cocycle]
    move := fun hy hz e => congrArg₂ _ (w.move hy hz e) (w'.move hy hz e)
  }

variable (w' : Nibble B p A)

@[simp] lemma neg_val (y z h) :
    (-w).val y z h = -w.val y z h := rfl

@[simp] lemma neg_atTuple (t) :
    (-w).atTuple t = -w.atTuple t := rfl

@[simp] lemma neg_stroke :
    (-w).stroke = -w.stroke :=
  Net.ext_deg 1 (deg_stroke _) (w.deg_stroke.neg) (by simp)

@[simp] lemma smul_val (a : A) (y z h) :
    (a • w).val y z h = a • w.val y z h := rfl

@[simp] lemma smul_atTuple (a : A) (t) :
    (a • w).atTuple t = a • w.atTuple t := rfl

@[simp] lemma smul_stroke (a : A) :
    (a • w).stroke = a • w.stroke :=
  Net.ext_deg 1 (deg_stroke _) (w.deg_stroke.smul _) (by simp)

@[simp] lemma coeff_val (φ : A →+* A') (y z h) :
    (w.coeff φ).val y z h = φ (w.val y z h) := rfl

@[simp] lemma coeff_atTuple (φ : A →+* A') (t) :
    (w.coeff φ).atTuple t = φ (w.atTuple t) := rfl

@[simp] lemma coeff_stroke (φ : A →+* A') :
    (w.coeff φ).stroke = Net.coeff (B.map p) φ w.stroke :=
  Net.ext_deg 1 (deg_stroke _) ((Net.coeff _ _).graded w.deg_stroke) (by simp)

@[simp] lemma add_val (y z h) :
    (w+w').val y z h = w.val y z h + w'.val y z h := rfl

@[simp] lemma add_atTuple (t) :
    (w+w').atTuple t = w.atTuple t + w'.atTuple t := rfl

@[simp] lemma add_stroke :
    (w+w').stroke = w.stroke + w'.stroke :=
  Net.ext_deg 1 (deg_stroke _) (w.deg_stroke.add w'.deg_stroke) (by simp)

@[simp] lemma sub_val (y z h) :
    (w-w').val y z h = w.val y z h - w'.val y z h := rfl

@[simp] lemma sub_atTuple (t) :
    (w-w').atTuple t = w.atTuple t - w'.atTuple t := rfl

@[simp] lemma sub_stroke :
    (w-w').stroke = w.stroke - w'.stroke :=
  Net.ext_deg 1 (deg_stroke _) (w.deg_stroke.sub w'.deg_stroke) (by simp)

@[simp] lemma zero_val (y z h) :
    (0 : Nibble B p A).val y z h = 0 := rfl

@[simp] lemma zero_atTuple (t) :
    (0 : Nibble B p A).atTuple t = 0 := rfl

@[simp] lemma zero_stroke :
    (0 : Nibble B p A).stroke = 0 :=
  Net.ext_deg 1 (deg_stroke _) (DG.deg_zero ..) (by simp)

lemma move_boxed (s : Boxed (B.map q) (B.map p)) {y z : B.pt Y'}
    (e : B.map q y = B.map q z) : B.map p (s.g y) = B.map p (s.g z) :=
  (s.w _).trans ((congrArg _ e).trans (s.w _).symm)

def pull (s : Boxed (B.map q) (B.map p)) : Nibble B q A where
  val y z e := w.val (s.g y) (s.g z) (move_boxed s e)
  cocycle _ _ := w.cocycle _ _
  move hy hz e := w.move (s.cg.comp hy) (s.cg.comp hz) (fun t => move_boxed s (e t))

@[simp] lemma pull_val (s : Boxed (B.map q) (B.map p)) (y z e) :
    (w.pull s).val y z e = w.val (s.g y) (s.g z) (move_boxed s e) := rfl

@[simp] lemma pull_atTuple (s : Boxed (B.map q) (B.map p)) (t) :
    (w.pull s).atTuple t = w.atTuple (s.map t) := rfl

@[simp] lemma pull_stroke (s : Boxed (B.map q) (B.map p)) :
    (w.pull s).stroke = Net.pull s A w.stroke :=
  Net.ext_deg 1 (deg_stroke _) ((Net.pull ..).graded w.deg_stroke) (by simp)

def bc (s : C.Step k) (w : Nibble s.src p A) :
    Nibble C (p.bc s.map) A where
  val := w.val
  cocycle := w.cocycle
  move := w.move

lemma bc_val (s : C.Step k) (w : Nibble s.src p A) (y z e) :
    (w.bc s).val y z e = w.val y z e := rfl

lemma bc_stroke (s : C.Step k) (w : Nibble s.src p A) :
    (w.bc s).stroke = w.stroke := rfl

end Nibble

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
