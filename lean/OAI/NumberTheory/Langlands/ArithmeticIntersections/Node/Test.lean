module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Paths
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Bounds
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# A budget test

Notation for the raw-space cell points
* `o`: moving origin on cell row
* `u`: old generic point times requested sensor
* `v`: test point against a cell automorphism.

We prove their links with the target/test cone points `U`, `V`, evaluated
along rays at system level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory _root_.Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

abbrev Raw.cell (P : Raw I C) (A : Row C) (s : P.stack) : P.Table := fun n => (P.K n).cell A (s n)

theorem Station.cell (S : Station P L) (A) (s : P.stack) :
    S.reg.Rep (P.cell A s) (L.cell A s) :=
  S.reg.rep_mul (S.reg.old _) (S.reg.sensor _)

theorem Station.cell_aut (S : Station P L) {A} {s : P.stack}
    (g : Row.Iso (L.cell A s) (L.cell A s)) :
    ∃ G : P.RowAut A s, ∀ᶠ n in P.U.f, S.reg.Mark g n (G n) := by
  let (n) (X : Row (P.K n).cat) : Nonempty (X.Iso X) := ⟨.refl _⟩
  refine ⟨fun n => Classical.epsilon (S.reg.Mark g n), ?_⟩
  filter_upwards [S.reg.ae_mark (S.cell A s) (S.cell A s) g] with n hn
  exact Classical.epsilon_spec hn.exists

structure Test [Fintype I] (S : Station P L) (q : P.Menu) (A : Row C) (s : P.stack) where
  valid : q.Valid
  e : ∀ i, q.gen.Embedding ((S.M i).pull L.inclR)
  solar (i : I) {B} (x : q.gen B) : S.solar i (e i x) = S.old i (q.ray i x)
  c : ℝ
  x : P.Path s
  cap : q.cap s x c
  X : S.Ray s
  carries : S.Carries x X
  f : q.gen A
  y : q.gen A
  sf : q.gen.Split f
  sy : q.gen.Split y
  rf : rk f = 0
  ry : rk y = 0
  g : Row.Iso (L.cell A s) (L.cell A s)
  G : P.RowAut A s
  mark : ∀ᶠ n in P.U.f, S.reg.Mark g n (G n)

namespace Test

open Langlands

variable [Fintype I] {S : Station P L} {q : P.Menu} {A : Row C} {s : P.stack}
variable (T : Test S q A s)

abbrev N (_T : Test S q A s) := (Fintype.card I : ℝ)

theorem path : P.PathGood T.x := T.valid.good T.cap
theorem bf : IsScalarBound 0 T.f := bound_split T.sf
theorem by' : IsScalarBound 0 T.y := bound_split T.sy

theorem pos [Nonempty I] : 0 < T.N := Nat.cast_pos.mpr Fintype.card_pos

def H : q.gen A := coneAdd (q.hn A) (dilate T.N T.y)
def cost : ℝ := pairing T.f (q.hn A)
theorem bH : IsScalarBound 0 T.H :=
  bound_add (T.valid.hn_bound A) (bound_dilate T.by' _)

def U (i) := Requests.target T.e T.f T.X i
def V (b : q.gen A) (i) := Requests.test T.e i T.g b

variable {n : ℕ}

def o (_T : Test S q A s) (ω : P.Ω i n) (M : ℝ) : P.S i n ω (P.cell A s n) :=
  (P.S i n ω).mul 0 (P.base s i n ω M)

def u (a : q.gen A) (t : ℝ) (ω : P.Ω i n) (M : ℝ) : P.S i n ω (P.cell A s n) :=
  (P.S i n ω).mul (q.castRay i n ω a) (T.x i n ω M t)

def v (b : q.gen A) (ω : P.Ω i n) (M : ℝ) : P.S i n ω (P.cell A s n) :=
  (P.S i n ω).act (T.G n) ((P.S i n ω).mul (q.castRay i n ω b) (P.base s i n ω M))

abbrev w (t : ℝ) (ω : P.Ω i n) (M : ℝ) := T.u (dilate t T.f) t ω M

theorem o_eq (ω : P.Ω i n) (M : ℝ) :
    T.o ω M = P.heat i n ω M (P.cell A s n) := by
  change _ = P.heat i n ω M ((P.K n).inclR.row A * P.sensor s n)
  rw [LMS.Section.mul, S.sound.heat_old]
  rfl

theorem act_o (ω : P.Ω i n) (M : ℝ) : (P.S i n ω).act (T.G n) (T.o ω M) = T.o ω M := by
  rw [T.o_eq, LMS.Section.act]

theorem link_o (i) : (S.D i).Link (S.cell A s) (fun j => T.o j.ω j.m) 0 :=
  ((S.D i).ref (S.cell A s)).congr (Eventually.of_forall fun _ => (T.o_eq ..).symm)

theorem link_cast (i) {a : q.gen A} (ha : IsScalarBound 0 a) (t : ℝ) :
    (S.D i).Link (S.reg.old A)
      (fun j => q.castRay i j.n j.ω (dilate t a)) (S.solar i (dilate t (T.e i a))) := by
  have h : T.e i (dilate t a) = dilate t (T.e i a) :=
    ((T.e i).isometry A).dilate ((T.e i).map_zero A) t a
  rw [← h, T.solar]
  exact S.report _ (bound_solar (bound_dilate ha t) (q.ray i))

theorem link_w (i) {t} (ht : 0 ≤ t) :
    (S.D i).Link (S.cell A s)
      (fun j => T.w t j.ω j.m) (S.solar i (dilate t (T.U i))) := by
  unfold U Requests.target
  rw [← LMS.mul_dilate, Solar.map_mul]
  exact (S.D i).mul (T.link_cast i T.bf t) (T.carries i t ht)

theorem link_v_dilate (i) {b : q.gen A} (hb : IsScalarBound 0 b) (r : ℝ) :
    (S.D i).Link (S.cell A s)
      (fun j => T.v (dilate r b) j.ω j.m) (S.solar i (dilate r (T.V b i))) := by
  unfold V Requests.test
  rw [← LMS.act_dilate, ← LMS.mul_dilate, dilate_zero, Solar.map_act, Solar.map_mul,
    Solar.map_zero]
  apply (S.D i).act _ ((S.D i).mul (T.link_cast i hb r) ((S.D i).ref (S.reg.sensor s)))
  filter_upwards [(P.big_stage i).eventually T.mark] with j hj
  exact ⟨_, hj, rfl⟩

theorem link_y (i) :
    (S.D i).Link (S.cell A s) (fun j => T.v T.y j.ω j.m) (S.solar i (T.V T.y i)) := by
  simpa only [one_dilate] using T.link_v_dilate i T.by' 1

theorem dist_v_o {b : q.gen A} (hb : IsScalarBound 0 b) (ω : P.Ω i n) (M : ℝ) :
    dist (T.v b ω M) (T.o ω M) = dist b 0 := by
  rw [v, ← T.act_o, LMS.dist_act, o, LMS.dist_mul_left]
  exact T.valid.ray_dist_zero _ _ _ b hb

theorem dist_u_o {a : q.gen A} (ha : IsScalarBound 0 a)
    (ω : P.Ω i n) (M t : ℝ) (hx : rk (T.x i n ω M t) = 0) :
    dist (T.u a t ω M) (T.o ω M)^2 =
      dist a 0 ^ 2 + dist (T.x i n ω M t) (P.base s i n ω M) ^ 2 := by
  let := S.sound.pure i n ω
  have h : rk (P.base s i n ω M) = 0 := S.sound.heat_rk ..
  rw [u, o, LMS.dist_mul_sq_of_pure, h, hx, sub_self, mul_zero, add_zero,
    T.valid.ray_dist_zero _ _ _ a ha]

end Test
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
