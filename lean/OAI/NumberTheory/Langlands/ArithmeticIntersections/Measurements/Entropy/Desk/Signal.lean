module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Stack
public import OAI.NumberTheory.Langlands.Direction
public import Mathlib.Data.Setoid.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Finite information kernels and records at a station

Encoding independent of the choice of (finite) alphabet.
Note order: higher code has more information.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open PF

variable {L M X Y : Type}

def Code (L : Type) := (Setoid L)ᵒᵈ

instance : CompleteLattice (Code L) := inferInstanceAs (CompleteLattice (Setoid L)ᵒᵈ)

def info (x : L → X) : Code L := Setoid.ker x

namespace Code

def rel (c : Code L) : Setoid L := c
def pull (c : Code L) (f : M → L) : Code M := c.rel.comap f
def read (c : Code L) := Quotient.mk c.rel

lemma read_eq (c : Code L) (i j) : c.read i = c.read j ↔ c.rel i j :=
  ⟨Quotient.exact,Quotient.sound⟩

lemma le_def (c d : Code L) : c ≤ d ↔ ∀ i j, d.rel i j → c.rel i j := .rfl

lemma pull_mono {c d : Code L} (h : c ≤ d) (f : M → L) : c.pull f ≤ d.pull f :=
  fun _ _ e => h e

@[simp] lemma info_read (c : Code L) : info c.read = c := Setoid.ext c.read_eq

@[simp] lemma pull_info (x : L → X) (f : M → L) :
    (info x).pull f = info (fun i => x (f i)) := rfl

end Code

lemma info_le (x : L → X) (y : L → Y) :
    info x ≤ info y ↔ ∀ i j, y i = y j → x i = x j := .rfl

lemma info_prod (x : L → X) (y : L → Y) :
    info (fun i => (x i,y i)) = info x ⊔ info y :=
  Setoid.ext (fun _ _ => Prod.mk.injEq .. |>.to_iff)

@[simp] lemma info_const (x : X) : info (fun _ : L => x) = ⊥ :=
  bot_unique (fun _ _ _ => rfl)

variable [VerticalSystem] {V : Venue} [Finite L] [Finite M]

def record (v : Book V.N) (c : Code L) : Pad V L :=
  fun p i => (V.cross.loc p i).D.record v c.read

lemma record_info [Finite X] (v : Book V.N) (x : L → X) :
    record (V := V) v (info x) = fun p i => (V.cross.loc p i).D.record v x :=
  funext fun _ => funext fun _ => Scene.record_eq _ v (info x).read_eq

lemma record_mono (v : Book V.N) {c d : Code L} (h : c ≤ d) :
    record (V := V) v c ≤ record v d :=
  fun _ _ => Scene.record_le _ v fun i j e =>
    (c.read_eq i j).mpr (h ((d.read_eq i j).mp e))

@[simp] lemma pull_record (v : Book V.N) (c : Code L) (f : M → L) :
    (record (V := V) v c).pull f = record v (c.pull f) := by
  rw [← c.info_read, Code.pull_info, record_info, record_info]
  exact funext fun _ => funext fun _ => Scene.pull_record ..

@[simp] lemma record_bot (v : Book V.N) :
    record (V := V) v (⊥ : Code L) = ⊥ := by
  rw [← info_const (), record_info]
  exact funext fun _ => funext fun _ => Scene.record_const ..

@[simp] lemma record_sup (v : Book V.N) (c d : Code L) :
    record (V := V) v (c ⊔ d) = record v c ⊔ record v d := by
  rw [← c.info_read, ← d.info_read, ← info_prod, record_info, record_info, record_info]
  exact funext fun _ => funext fun _ => Scene.record_prod ..

lemma vert_record (v : Book V.N) (c : Code L) (t) :
    (record (V := V) v c).vert t = record (higher t v) c :=
  funext fun _ => funext fun _ => Scene.vert_record ..

section
variable (a : Apt V.N) (c : Code L)

lemma arc_record (t : ℝ) {x y z : Plane}
    (e : z = (1-t) • x + t • y) :
    Pad.Arc (V := V) t (record (a.site z) c) (record (a.site x) c) (record (a.site y) c) := by
  intro ht p i
  have he : z = (Weight.pair t ht).bary (fun j => if j then y else x) := by
    rw [Weight.pair_bary,e]; rfl
  convert! (V.cross.loc p i).D.blend_record _ a c.read he using 1
  funext j; cases j <;> rfl

lemma shape_record : Shape (V := V) (fun x => record (a.site x) c) :=
  ⟨fun _ => V.M.dil_record .., fun _ _ _ => arc_record _ _ _ rfl⟩

lemma compare_record (E) (x : Plane) :
    V.M.Compare E (fun _ => (record (a.site x) c).pack) (record (a.site x) c).pack 0 :=
  V.M.compare_record E a x (fun _ => x) c.read (by simp)

end

lemma Pad.Arc.le {t : ℝ} {x y m z : Pad V L} (h : Pad.Arc t m x y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ z) (hy : y ≤ z) : m ≤ z := by
  intro p i
  refine (h ht p i).le (V.cross.loc p i).bookLaw ?_
  rintro (_|_)
  · exact hx p i
  · exact hy p i

/-- Cost of adding y to a stock x. -/
def Pays (x y : Pad V L) (c : ℝ) : Prop :=
  y.pack ≤ V.B.shift x.pack c

namespace Pays
variable {x y z w : Pad V L} {c d : ℝ}

lemma mono (h : Pays x y c) (hx : x ≤ z) (hy : w ≤ y) (hc : c ≤ d) : Pays z w d :=
  (Pad.pack_mono hy).trans (h.trans (V.B.shift_mono (Pad.pack_mono hx) (EReal.coe_le_coe hc)))

lemma free (hy : y ≤ x) : Pays x y 0 := by simpa [Pays] using Pad.pack_mono hy

lemma have_more (h : Pays x y c) (hx : x ≤ z) : Pays z y c :=
  h.mono hx le_rfl le_rfl

lemma sup (h : Pays x y c) (k : Pays x z d) : Pays x (y ⊔ z) (c + d) := by
  refine (show y.pack * z.pack ≤ V.B.shift x.pack c * V.B.shift x.pack d from
    fun p i => mul_le_mul' (h p i) (k p i)).trans ?_
  rw [Samples.mul_shift, Samples.shift_mul, Samples.shift_shift, EReal.coe_add,
    ← Pad.pack_sup, sup_idem]

lemma keep (h : Pays x y c) : Pays x (x ⊔ y) c := by
  simpa using (free (x := x) le_rfl).sup h

lemma vert (h : Pays x y c) (t) : Pays (x.vert t) (y.vert t) c := by
  simpa [Pays, Samples.vert_shift] using V.B.vert_mono t h

lemma rate (h : Pays x y c) (hx : x.Nice) (hy : y.Nice) : y.rate ≤ x.rate + c :=
  hy.rate_le_add hx h

lemma add (h : Pays x y c) (hx : x.Nice) (hy : y.OK) :
    (x ⊔ y).rate ≤ x.rate + c :=
  h.keep.rate hx (hx.sup hy)

end Pays

lemma pay_record_info [Finite X] [Nonempty X]
    (a : Apt V.N) (v w : Plane) (x : L → X) :
    Pays (V := V) (record (a.site v) (info x)) (record (a.site w) (info x))
      (dist v w * Real.log (Nat.card X)) := by
  classical
  rw [record_info, record_info]
  intro p i
  rw [← Tensor.meanWidth_pair, ← (V.B.loc p i).bookLaw.width_apt a]
  apply le_trans _ ((V.B.loc p i).D.records_cost (by simp) x)
  exact State.val_mono ((V.B.loc p i).D.record_mem (by simp) x)

def Code.size (c : Code L) := Real.log (Nat.card (Quotient c.rel))

lemma pay_record [Nonempty L] (a : Apt V.N) (v w : Plane) (c : Code L) :
    Pays (V := V) (record (a.site v) c) (record (a.site w) c)
      (dist v w * c.size) := by
  have : Nonempty (Quotient c.rel) := ⟨c.read Classical.ofNonempty⟩
  simpa [Code.size] using pay_record_info (V := V) a v w c.read

/-- Station address, giving position scale and direction of motion. -/
structure Post where
  clock : Clock
  pole : Pole

def axis (c : Code L) (t : ℝ) : Pad V L := record (0,t) c

lemma axis_zero (c : Code L) : axis (V := V) c 0 = record (V.ap.site 0) c := by simp [axis]; rfl

lemma vert_axis (c : Code L) (t u) :
    (axis (V := V) c t).vert u = axis c (t+u) :=
  vert_record ..

lemma axis_eq (c : Code L) (t) :
    axis (V := V) c t = record (V.ap.site (t • Complex.I)) c := by
  simp [axis,Apt.site]

lemma shape_axis (c : Code L) : Shape (V := V) (axis c) := by
  rw [funext (axis_eq c)]
  exact (shape_record V.ap c).pre (· • Complex.I) (add_smul · · _) (mul_smul · · _)

namespace Post

variable (b : Post)

def time (σ : Scale) (d : ℝ) : ℝ := b.clock.read σ + b.pole.sign * d

/-- Address at the given fresh offset. -/
def next (n : ℕ) : Post := ⟨b.clock + b.pole.sign • Clock.tick n,b.pole⟩

def lift (c : Clock) : Post := ⟨b.clock+c,b.pole⟩

section
omit [VerticalSystem]
@[simp] lemma time_zero (σ) : b.time σ 0 = b.clock.read σ := by simp [time]

@[simp] lemma time_lift (σ d c) :
    (b.lift c).time σ d = b.time σ d + c.read σ := by
  simp [lift,time]
  ring

@[simp] lemma time_next (n σ d) : (b.next n).time σ d = b.time σ (σ n + d) := by
  simp [next,time]
  ring

lemma affine (σ) (t x y : ℝ) :
    b.time σ ((1-t)*x + t*y) = (1-t)*b.time σ x + t*b.time σ y := by unfold time; ring

end

variable (c : Code L)

def send (σ : Scale) (d : ℝ) : Pad V L := axis c (b.time σ d)

lemma shape : Shape (V := V) (fun x : Scale × ℝ => b.send c x.1 x.2) :=
  (shape_axis c).pre (fun x : Scale × ℝ => b.time x.1 x.2)
    (by intros; simp [time]; ring)
    (by intros; simp [time]; ring)

lemma ok (σ d) : (b.send (V := V) c σ d).OK := (b.shape c).ok (σ,d)

lemma sparse : Sparse (b.send (V := V) c) :=
  b.clock.sparse.map (fun x d => axis (V := V) c (x+b.pole.sign*d))

lemma shape_zero : Shape (V := V) (fun σ => b.send c σ 0) :=
  (b.shape c).pre (fun σ => (σ,0)) (by intros; simp) (by intros; simp)

lemma stable : Stable (V := V) (fun σ _ => b.send c σ 0) :=
  (b.shape_zero c).stable ((b.sparse c).map (fun x => x 0))

lemma compare (E σ d) :
    V.M.Compare E (fun _ => (b.send c σ d).pack) (b.send c σ d).pack 0 := by
  simp only [send,axis_eq]
  exact compare_record ..

lemma arc (σ t x y) :
    Pad.Arc (V := V) t (b.send c σ ((1-t)*x+t*y)) (b.send c σ x) (b.send c σ y) := by
  rw [send, affine]
  exact (shape_axis c).arc t _ _

lemma pay [Nonempty L] (σ d u) :
    Pays (V := V) (b.send c σ d) (b.send c σ (d+u)) (|u| * c.size) := by
  rw [send, axis_eq, send, axis_eq]
  convert pay_record V.ap _ _ c using 2
  rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,
    show b.time σ (d+u)-b.time σ d = b.pole.sign*u by unfold time; ring]
  simp

lemma interpolate (σ) {x m y : ℝ} (hx : x ≤ m) (hy : m ≤ y) {a : Pad V L}
    (lx : b.send c σ x ≤ a) (ly : b.send c σ y ≤ a) :
    b.send c σ m ≤ a := by
  rcases hx.eq_or_lt with rfl | h
  · exact lx
  have hp := sub_pos.mpr (h.trans_le hy)
  let t := (m-x)/(y-x)
  have ht : t ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx) hp.le, (div_le_one hp).mpr (by linarith)⟩
  rw [show m = (1-t)*x+t*y by unfold t; field_simp; ring]
  exact (b.arc c σ t x y).le ht lx ly

@[simp] lemma send_next (σ n d) :
    (b.next n).send (V := V) c σ d = b.send c σ (σ n+d) := by simp [send]

@[simp] lemma send_lift (σ d t) :
    (b.lift t).send (V := V) c σ d = (b.send c σ d).vert (t.read σ) := by
  simp [send,vert_axis]

@[simp] lemma pull (σ d) (f : M → L) :
    (b.send (V := V) c σ d).pull f = b.send (c.pull f) σ d :=
  pull_record ..

@[simp] lemma sup (c' : Code L) (σ d) :
    b.send (V := V) (c ⊔ c') σ d = b.send c σ d ⊔ b.send c' σ d :=
  record_sup ..

lemma mono {c c' : Code L} (h : c ≤ c') (σ d) :
    b.send (V := V) c σ d ≤ b.send c' σ d :=
  record_mono _ h

end Post

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
