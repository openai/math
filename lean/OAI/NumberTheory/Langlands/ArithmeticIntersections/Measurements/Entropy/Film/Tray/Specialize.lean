module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Resolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Syntax

/-!
# The kernels in resolution specialize to our ternary kernel language
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

namespace Tray

def seats : Finset ℕ := {0,1,2}

universe u

/-- Three seats; zero elsewhere. -/
def row {X : Type u} [Zero X] (x y z : X) : ℕ → X
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => 0

lemma map_row {X : Type*} [Zero X] {Y : Type*} [Zero Y]
    (f : X → Y) (h : f 0 = 0) (x y z : X) (i : ℕ) :
    f (row x y z i) = row (f x) (f y) (f z) i := by
  match i with
  | 0 | 1 | 2 => rfl
  | _+3 => exact h

def cellRun (k : (ℕ → Air D) → Air D → Air D) (x y z) :=
  slot D .ab 1 2 (k (row x y z) 1)

namespace Check

/- As in `Chord` and `Syntax`, use graded relations. Here applied *at*
a coordinate of the ultrapower: hence a method to use on any
kernel, even if it uses internally finite sums of unbounded lengths. -/

structure Grade (D : Tube) (X : Type 1) (G : Type) [AddCommMonoid G] where
  rel : G → AddSubgroup (X → D.R)
  one : 1 ∈ rel 0
  mul {a b x y} : x ∈ rel a → y ∈ rel b → x*y ∈ rel (a+b)

  gate {a x} (h : x ∈ rel a) (i c) : (fun t => (D.cuts i).proj c (x t)) ∈ rel a

variable {X : Type 1} {G : Type} [AddCommMonoid G]

lemma respects (g : Grade D X G) {a b c x y z}
    (hx : x ∈ g.rel a) (hy : y ∈ g.rel b) (hz : z ∈ g.rel c)
    {d m f} (h : Shape D d m f) :
    (fun t => f (row (x t) (y t) (z t)) 1) ∈
      g.rel (m.map (Option.elim · 0 (row a b c))).sum := by
  induction h with
  | zero => exact zero_mem _
  | one => simpa using! g.one
  | arg i =>
    simp
    match i with
    | 0 => exact hx
    | 1 => exact hy
    | 2 => exact hz
    | _+3 => exact zero_mem _
  | extra => simpa using! g.one
  | mono _ _ ih => exact ih
  | add _ _ h k => exact add_mem h k
  | neg _ h => exact neg_mem h
  | mul _ _ h k => rw [Multiset.map_add,Multiset.sum_add]; exact g.mul h k
  | cut _ _ _ h => exact g.gate h _ _

def Ternary (F : D.R → D.R → D.R → D.R) :=
  ∀ {X G} [AddCommMonoid G] (g : Grade D X G) {a b c x y z},
    x ∈ g.rel a → y ∈ g.rel b → z ∈ g.rel c →
    (fun t => F (x t) (y t) (z t)) ∈ g.rel (a+b+c)

def Inside (f : Air D → Air D → Air D → Air D) :=
  ∃ F : ℕ → D.R → D.R → D.R → D.R, (∀ n : ℕ, Ternary (D := D) (F n)) ∧
    ∀ x y z, f (feed x) (feed y) (feed z) = feed fun n => F n (x n) (y n) (z n)

lemma inside {k : (ℕ → Air D) → Air D → Air D} (h : Kernel seats k) :
    Inside (cellRun k) := by
  obtain ⟨d,k₀,shape,eval⟩ := h
  let q n a := D.ax.proj (ear D a true n)
  let r n x y z := k₀ n (row x y z) 1
  refine ⟨fun n x y z => q n 1 (r n x y z) - q n 2 (r n x y z),?_,?_⟩
  · intro n X G _ g a b c x y z hx hy hz
    have h : (fun t => r n (x t) (y t) (z t)) ∈ g.rel (a+b+c) := by
      simpa [seats,row,r,add_assoc,add_comm,add_left_comm] using respects g hx hy hz (shape n)
    exact sub_mem (g.gate h _ _) (g.gate h _ _)
  · intro x y z
    rw [cellRun,← funext (map_row (feed (D := D)) rfl x y z),
      show (1 : Air D) = feed (fun _ => 1) from rfl,eval]
    have e (n i) : row x y z i n = row (x n) (y n) (z n) i :=
      map_row (fun a => a n) rfl x y z i
    simp_rw [e]
    rfl

def axial (D : Tube) (v : Plane) (h : v = D.v ∨ v = -D.v) : Grade D PUnit ℝ where
  rel a := {
    carrier := {x | Margin D.ax v a (x .unit)}
    zero_mem' := .zero
    add_mem' := Margin.add
    neg_mem' := Margin.neg
  }
  one := .one
  mul := Margin.mul
  gate {a x} hx i c := by
    change Margin D.ax v a _ at hx ⊢
    rcases h with rfl|rfl
    · exact (D.same i ..).mp (((D.same i ..).mpr hx).proj _)
    · exact (D.same_neg i ..).mp (((D.same_neg i ..).mpr hx).proj _)

def tape (T : Tape D) : Grade D PUnit ℕ where
  rel n := {
    carrier := {x | x .unit ∈ T.track.layer n}
    zero_mem' := (T.track.layer n).zero_mem
    add_mem' hx hy := (T.track.layer n).add_mem hx hy
    neg_mem' hx := (T.track.layer n).neg_mem hx
  }
  one := T.track.init _
  mul hx hy := T.track.mul hx hy
  gate hx i c := T.track.cut hx i c

def plus (D : Tube) : Grade D D.R ℕ where
  rel n := {
    carrier := {f | (n = 0 → ∀ x, f x = f 0) ∧ (n = 1 → ∀ x y, f (x+y) = f x + f y)}
    zero_mem' := by simp
    add_mem' h k := ⟨fun e x => congrArg₂ (·+·) (h.1 e _) (k.1 e _), fun e x y =>
      (congrArg₂ (·+·) (h.2 e x y) (k.2 e x y)).trans (add_add_add_comm ..)⟩
    neg_mem' h := ⟨fun e x => congrArg (-·) (h.1 e x),fun e x y => by simp [h.2 e,add_comm]⟩
  }
  one := ⟨fun _ _ => rfl, by simp⟩
  mul {a b _ _} h k := by
    refine ⟨fun e x => congrArg₂ (·*·) (h.1 (by omega) x) (k.1 (by omega) x),?_⟩
    intro e x y
    simp only [Pi.mul_apply]
    rcases show a = 0 ∨ b = 0 by omega with p|p
    · rw [h.1 p (x+y),h.1 p x,h.1 p y,k.2 (by omega),mul_add]
    · rw [k.1 p (x+y),k.1 p x,k.1 p y,h.2 (by omega),add_mul]
  gate h i c := ⟨fun e x => congrArg _ (h.1 e x),fun e x y => by simp only [h.2 e,map_add]⟩

lemma plus_id : id ∈ (plus D).rel 1 := ⟨by simp,fun _ _ _ => rfl⟩
lemma plus_const (D : Tube) (x) : (fun _ => x) ∈ (plus D).rel 0 := ⟨fun _ _ => rfl,by simp⟩

lemma plus_reg {f : Air D → Air D} (g : ℕ → D.R → D.R)
    (h : ∀ n, g n ∈ (plus D).rel 1)
    (e : ∀ x, f (feed x) = feed fun n => g n (x n)) : Reg D f :=
  ⟨fun n => AddMonoidHom.mk' (g n) ((h n).2 rfl),e⟩

def toTri {f} (h : Inside (D := D) f) : Tri D where
  run := f
  reg1 y z := by
    obtain ⟨F,s,e⟩ := h
    induction y using hence with | _ y =>
    induction z using hence with | _ z =>
    exact plus_reg (fun n x => F n x (y n) (z n))
      (fun n => s n _ plus_id (plus_const D _) (plus_const D _)) (fun x => e x y z)
  reg2 x z := by
    obtain ⟨F,s,e⟩ := h
    induction x using hence with | _ x =>
    induction z using hence with | _ z =>
    exact plus_reg (fun n y => F n (x n) y (z n))
      (fun n => s n _ (plus_const D _) plus_id (plus_const D _)) (fun y => e x y z)
  reg3 x y := by
    obtain ⟨F,s,e⟩ := h
    induction x using hence with | _ x =>
    induction y using hence with | _ y =>
    exact plus_reg (fun n z => F n (x n) (y n) z)
      (fun n => s n _ (plus_const D _) (plus_const D _) plus_id) (fun z => e x y z)
  flow := by
    intro v hv a b c x y z
    obtain ⟨F,s,e⟩ := h
    induction x using hence with | _ x =>
    induction y using hence with | _ y =>
    induction z using hence with | _ z =>
    rw [e,flow_feed,flow_feed,flow_feed,flow_feed]
    intro hx hy hz
    filter_upwards [hx,hy,hz] with n i j k
    exact s n (axial D v hv) (x := fun _ => x n)
      (y := fun _ => y n) (z := fun _ => z n) i j k
  grade := by
    intro T a b c x y z
    obtain ⟨F,s,e⟩ := h
    induction x using hence with | _ x =>
    induction y using hence with | _ y =>
    induction z using hence with | _ z =>
    rw [e,T.mem,T.mem,T.mem,T.mem]
    intro hx hy hz
    filter_upwards [hx,hy,hz] with n i j k
    exact s n (tape T) (x := fun _ => x n)
      (y := fun _ => y n) (z := fun _ => z n) i j k


end Check

def cell {k : (ℕ → Air D) → Air D → Air D} (h : Kernel seats k) : Tri D :=
  Check.toTri (Check.inside h)


end Tray

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
