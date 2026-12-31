module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat

/-!
# Abstract power balls

Axiomatize just the ball filtration needed for contractions etc. Here
`Bd b` is the family of points of size exponent ≤ b (heuristically: the
axioms themselves don't require closedness in b). We do not take any
quotient; these families may impose e.g. exact support conditions.

`IsSat` on balls will imply completeness modulo negligible points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- Abstract balls on sequences. `Scale.ball` is the basic example.
Scalars use the Scale bounds; zero, addition within balls, scalar multiplication,
monotonicity in the exponent and congruence under eventual equality are built in. -/
structure PowerBall (K : Scale) (A : ℋ (Type*))
    [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A] where
  Bd : ℝ → (ℋ A) → Prop
  zero {a} : Bd a 0
  add {a} {x y : ℋ A} : Bd a x → Bd a y → Bd a (x + y)
  smul {a b} {c : ℋ ℝ} {x : ℋ A} : K.Bd a c → Bd b x → Bd (a + b) (c • x)
  mono {a b} {x : ℋ A} : Bd a x → a ≤ b → Bd b x
  congr {a} {x y : ℋ A} : Bd a x → Ev (x = y) → Bd a y

/-- The canonical example, using `K.Bd`. -/
def Scale.ball (K : Scale) (A : ℋ (Type*))
    [∀ [Cur], SeminormedAddCommGroup A] [∀ [Cur], NormedSpace ℝ A] : PowerBall K A where
  Bd b x := K.Bd b x
  zero := Bd.zero
  add := Bd.add
  smul := Bd.smul
  mono := Bd.mono
  congr := Bd.congr

namespace PowerBall
variable {K : Scale} {A : ℋ (Type*)} [∀ [Cur], AddCommGroup A] [∀ [Cur], Module ℝ A]

def Modt (B : PowerBall K A) (x : ℋ A) : Prop := ∃ a, B.Bd a x
def Negl (B : PowerBall K A) (x : ℋ A) : Prop := ∀ a, B.Bd a x
def IsSat (B : PowerBall K A) : Prop := ∀ a, Sat (B.Bd a)

variable {B : PowerBall K A} {a b : ℝ} {x y : ℋ A} {c : ℋ ℝ}

theorem Bd.modt (hx : B.Bd a x) : B.Modt x := ⟨_, hx⟩
theorem Negl.modt (hx : B.Negl x) : B.Modt x := ⟨0, hx _⟩

namespace Bd

theorem zero : B.Bd a 0 := B.zero

theorem congr (hx : B.Bd a x) (h : Ev (x = y)) : B.Bd a y := B.congr hx h

theorem mono (hx : B.Bd a x) (h : a ≤ b) : B.Bd b x := B.mono hx h

theorem add (hx : B.Bd a x) (hy : B.Bd a y) : B.Bd a (x + y) := B.add hx hy

theorem smul (hx : B.Bd b x) (hc : K.Bd a c) : B.Bd (a + b) (c • x) :=
  B.smul hc hx

theorem smul_zero (hx : B.Bd b x) (hc : K.Bd 0 c) : B.Bd b (c • x) :=
  (hx.smul hc).mono (zero_add b).le

theorem const_smul (hx : B.Bd b x) (c : ℝ) : B.Bd b (c • x) :=
  hx.smul_zero (K.const_bd c)

theorem neg (hx : B.Bd a x) : B.Bd a (-x) :=
  (hx.const_smul (-1)).congr (Ev.all (neg_one_smul ℝ _))

theorem sub (hx : B.Bd a x) (hy : B.Bd a y) : B.Bd a (x - y) :=
  (hx.add hy.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

theorem add_max (hx : B.Bd a x) (hy : B.Bd b y) : B.Bd (max a b) (x + y) :=
  (hx.mono (le_max_left ..)).add (hy.mono (le_max_right ..))

theorem sub_max (hx : B.Bd a x) (hy : B.Bd b y) : B.Bd (max a b) (x - y) :=
  (hx.mono (le_max_left ..)).sub (hy.mono (le_max_right ..))

theorem sum {ι : Type*} (s : Finset ι) {f : ℋ (ι → A)}
    (h : ∀ i ∈ s, B.Bd a (f i)) : B.Bd a (∑ i ∈ s, f i) :=
  seq_sum_induction (B.Bd a) add zero h

theorem of_smul (hc : K.Lo a c) (h : B.Bd b (c • x)) : B.Bd (b - a) x := by
  rw [sub_eq_neg_add]
  refine (h.smul hc.inv).congr ?_
  evt [hc.ne_zero] with hn
  exact inv_smul_smul₀ hn _

end Bd

namespace Negl

theorem zero : B.Negl 0 := fun _ => B.zero

theorem congr (hx : B.Negl x) (h : Ev (x = y)) : B.Negl y := fun a => (hx a).congr h

theorem add (hx : B.Negl x) (hy : B.Negl y) : B.Negl (x + y) :=
  fun a => (hx a).add (hy a)

theorem neg (hx : B.Negl x) : B.Negl (-x) := fun a => (hx a).neg

theorem sub (hx : B.Negl x) (hy : B.Negl y) : B.Negl (x - y) :=
  fun a => (hx a).sub (hy a)

theorem smul (hx : B.Negl x) (hc : K.Modt c) : B.Negl (c • x) := by
  obtain ⟨a, hc⟩ := hc
  intro b
  exact ((hx (b - a)).smul hc).mono (add_sub_cancel ..).le

end Negl

namespace Modt

theorem zero : B.Modt 0 := Negl.zero.modt

theorem congr (hx : B.Modt x) (h : Ev (x = y)) : B.Modt y :=
  hx.elim fun _ hx => (hx.congr h).modt

theorem add (hx : B.Modt x) (hy : B.Modt y) : B.Modt (x + y) :=
  hx.elim fun _ hx => hy.elim fun _ hy => (hx.add_max hy).modt

theorem neg (hx : B.Modt x) : B.Modt (-x) :=
  hx.elim fun _ hx => hx.neg.modt

theorem sub (hx : B.Modt x) (hy : B.Modt y) : B.Modt (x - y) :=
  hx.elim fun _ hx => hy.elim fun _ hy => (hx.sub_max hy).modt

theorem smul (hx : B.Modt x) (hc : K.Modt c) : B.Modt (c • x) :=
  hx.elim fun _ hx => hc.elim fun _ hc => (hx.smul hc).modt

theorem negl_smul (hx : B.Modt x) (hc : K.Negl c) : B.Negl (c • x) := by
  obtain ⟨a, hx⟩ := hx
  intro b
  exact (hx.smul (hc (b - a))).mono (sub_add_cancel ..).le

end Modt

variable {A' : ℋ (Type*)} [∀ [Cur], AddCommGroup A'] [∀ [Cur], Module ℝ A']

def prod (B : PowerBall K A) (B' : PowerBall K A') : PowerBall K (A × A') where
  Bd a x := B.Bd a x.1 ∧ B'.Bd a x.2
  zero := ⟨B.zero, B'.zero⟩
  add hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  smul hc hx := ⟨hx.1.smul hc, hx.2.smul hc⟩
  mono hx h := ⟨hx.1.mono h, hx.2.mono h⟩
  congr hx h :=
    ⟨hx.1.congr (h.mono fun h => congrArg _ h), hx.2.congr (h.mono fun h => congrArg _ h)⟩

theorem prod_negl {B' : PowerBall K A'} {x : ℋ (A × A')} :
    (B.prod B').Negl x ↔ B.Negl x.1 ∧ B'.Negl x.2 := forall_and

theorem prod_modt {B' : PowerBall K A'} {x : ℋ (A × A')} :
    (B.prod B').Modt x ↔ B.Modt x.1 ∧ B'.Modt x.2 := by
  constructor
  · rintro ⟨_, h, h'⟩
    exact ⟨h.modt, h'.modt⟩
  · rintro ⟨⟨_, h⟩, _, h'⟩
    exact ⟨_, h.mono (le_max_left ..), h'.mono (le_max_right ..)⟩

end PowerBall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
