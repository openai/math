module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.EventsDefs
import Mathlib.Algebra.Ring.GeomSum


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set TopologicalSpace

namespace BSD.P3
open P2 SharedCat Common.Hodge Marker

variable {p : Nat.Primes} {R S T : Type*} [Ring R] [Ring S] [Ring T]


@[ext] structure WindowActions (p : Nat.Primes) (R : Type*) [Ring R] where
  marker : Ops Qbar R
  place : Clopens (PhasePlace p) → R
  time : Events ℝ R
  t : AInf p →+* R

def PInt (p : Nat.Primes) (a : Qbar) : Prop :=
  ∀ w : PhasePlace p, w.val.abs a ≤ 1

def PUnitAt (p : Nat.Primes) (a : Qbar) : Prop :=
  ∀ w : PhasePlace p, w.val.abs a = 1

lemma PUnitAt.int {a : Qbar} (ha : PUnitAt p a) : PInt p a :=
  fun w => (ha w).le

@[simp] lemma pint_zero : PInt p 0 := fun w => by simp

@[simp] lemma punit_one : PUnitAt p 1 := fun w => by simp

@[simp] lemma pint_one : PInt p 1 := punit_one.int

lemma PUnitAt.inv {a : Qbar} (ha : PUnitAt p a) : PUnitAt p (a⁻¹) :=
  fun w => by simp [ha w]

/-- Physical jump at time x, Frobenius exponent j. -/
def Phase.wave (p : Nat.Primes) (j : ℤ) (x : ℝ) : ℝ := p^j * Real.exp (-x)

lemma Phase.wave_pos (p : Nat.Primes) (j : ℤ) (x : ℝ) : 0 < wave p j x := by
  have := p.prop.pos
  unfold wave
  positivity

/-- Admissibility of one jump from I to J, step v, jet depth r.
Also enough valuation duration D with coefficient precision n. -/
structure Leap (n : ℕ) (D : ℝ) (I J : NonemptyInterval ℝ) (r v : ℝ) : Prop where
  depth : D ≤ n * v
  width : J.length ≤ r
  step : r ≤ v
  shift : I + NonemptyInterval.pure v ≤ J


/-- The factor used in reading jumps mod p^n; z can be any tilt parameter
with z-sharp = p. -/
def jumpFactor (n : ℕ) (j : ℤ) (z : TiltInt p) : AInf p :=
  ∑ i ∈ Finset.range n, ((AInf.phi^j) (AInf.teich z)) ^ i * p ^ (n - 1 - i)

lemma jumpFactor_mul (n : ℕ) (j : ℤ) (z : TiltInt p) :
    jumpFactor n j z * ((AInf.phi^j) (AInf.teich z) - p) =
      ((AInf.phi^j) (AInf.teich z)) ^ n - p ^ n :=
  geom_sum₂_mul _ _ _

@[simp] lemma jumpFactor_one (j : ℤ) (z : TiltInt p) : jumpFactor 1 j z = 1 := by
  simp [jumpFactor]

/-- Jump read forward and backward on an input (or factor) e. -/
structure Marker.Ops.Jump {K : Type*} [One K] (O : Ops K R) (u : Ori) (a : K)
    (I J : NonemptyInterval ℝ) (r : ℝ) (l e : R) : Prop where
  fwd : O.tay u a r * (O.repl u 1 J - l) * O.proj u I * e = 0
  bwd : O.tay u.flip a r * (l * O.repl u 1 J - 1) * O.proj u I * e = 0

namespace Marker.Ops.Jump

variable {K : Type*} [One K] {O : Ops K R} {u : Ori} {a : K}
  {I J : NonemptyInterval ℝ} {r : ℝ} {l e : R} (h : O.Jump u a I J r l e)
include h


lemma map (φ : R →+* S) : (O.map φ).Jump u a I J r (φ l) (φ e) :=
  ⟨by simpa using! congrArg φ h.fwd, by simpa using! congrArg φ h.bwd⟩

lemma mul (x : R) : O.Jump u a I J r l (e * x) :=
  ⟨by rw [← mul_assoc, h.fwd, zero_mul], by rw [← mul_assoc, h.bwd, zero_mul]⟩

lemma of_mul {x : R} (hx : e * x = x) : O.Jump u a I J r l x := hx ▸ h.mul x

end Marker.Ops.Jump

namespace WindowActions

variable (A : WindowActions p R)

inductive Key (p : Nat.Primes) where
| repl (u : Ori) (a : Qbar) (I : NonemptyInterval ℝ)
| proj (u : Ori) (I : NonemptyInterval ℝ)
| place (s : Clopens (PhasePlace p))
| time (B : Set ℝ)
| t (x : AInf p)

def eval : Key p → R
| .repl u a I => A.marker.repl u a I
| .proj u I => A.marker.proj u I
| .place s => A.place s
| .time B => A.time B
| .t x => A.t x

def Rel (B : WindowActions p S) (r : R → S → Prop) : Prop :=
  ∀ i, r (A.eval i) (B.eval i)

structure Laws : Prop where
  marker : A.marker.Laws (PUnitAt p)
  place_top : A.place ⊤ = 1
  place_inf (s t) : A.place (s ⊓ t) = A.place s * A.place t
  place_compl (s) : A.place sᶜ = 1 - A.place s

  time_range : A.time (Ico 0 (Phase.period p)) = 1
  place_comm (s i) : Commute (A.place s) (A.eval i)
  time_comm (B i) : Commute (A.time B) (A.eval i)
  t_comm (x i) : Commute (A.t x) (A.eval i)

/-- Coefficient, depth and jump laws for a window. Measurability of B need not be
specified as non-measurable events are automatically zero. -/
structure Stamp (n : ℕ) (D : ℝ) : Prop where
  killed : (p : R)^n = 0
  depth (a : TiltInt p) (B : Set ℝ)
    (h : ∀ t ∈ B, ↑(D * Real.exp t) ≤ Tilt.v (a : Tilt p)) :
    A.t (AInf.teich a) * A.time B = 0
  jump {u : Ori} {I J} {a : Qbar} {s : Clopens (PhasePlace p)}
      {j : ℤ} {B : Set ℝ} {r : ℝ} {b z : TiltInt p}
    (ha : PInt p a) (hb : ∀ w ∈ s, w.read a = (TiltInt.sharp b : Cp p))
    (hz : TiltInt.sharp z = p)
    (hi : I ≤ u.span) (hj : J ≤ u.span)
    (h : ∀ t ∈ B, Leap n D I J r (Phase.wave p j t)) :
    A.marker.Jump u a I J r (A.t ((AInf.phi^j) (AInf.teich b)))
      (A.t (jumpFactor n j z) * (A.time B * A.place s))


lemma ext_eval {A B : WindowActions p R} (h : ∀ i, A.eval i = B.eval i) : A = B :=
  WindowActions.ext
    (Ops.ext
      (funext fun u => funext fun I => h (.proj u I))
      (funext fun u => funext fun a => funext fun I => h (.repl u a I)))
    (funext fun s => h (.place s))
    (DFunLike.ext _ _ fun B => h (.time B))
    (DFunLike.ext _ _ fun x => h (.t x))

section

variable (φ : R →+* S)

/-- Change target. -/
def map : WindowActions p S where
  marker := A.marker.map φ
  place s := φ (A.place s)
  time := A.time.map φ
  t := φ.comp A.t

theorem map_marker : (A.map φ).marker = A.marker.map φ := rfl

@[simp] theorem map_repl (u a I) :
    (A.map φ).marker.repl u a I = φ (A.marker.repl u a I) := rfl
@[simp] theorem map_tay (u a r) :
    (A.map φ).marker.tay u a r = φ (A.marker.tay u a r) := rfl
@[simp] theorem map_proj (u I) : (A.map φ).marker.proj u I = φ (A.marker.proj u I) := rfl
@[simp] theorem map_place (s) : (A.map φ).place s = φ (A.place s) := rfl
theorem map_time : (A.map φ).time = A.time.map φ := rfl
@[simp] theorem map_time_apply (B) : (A.map φ).time B = φ (A.time B) := rfl
@[simp] theorem map_t (x) : (A.map φ).t x = φ (A.t x) := rfl
@[simp] theorem map_eval (i) : (A.map φ).eval i = φ (A.eval i) := by cases i <;> rfl

@[simp] theorem map_id : A.map (RingHom.id _) = A := rfl


theorem map_map (ψ : S →+* T) : (A.map φ).map ψ = A.map (ψ.comp φ) := rfl

end

variable {A} {n : ℕ} {D : ℝ}

lemma Laws.map (h : A.Laws) (φ : R →+* S) : (A.map φ).Laws where
  marker := h.marker.map φ
  place_top := by simp [h.place_top]
  place_inf _ _ := by simp [h.place_inf]
  place_compl _ := by simp [h.place_compl]
  time_range := by simp [h.time_range]
  place_comm s i := by simp; exact (h.place_comm s i).map φ
  time_comm B i := by simp; exact (h.time_comm B i).map φ
  t_comm x i := by simp; exact (h.t_comm x i).map φ

lemma Stamp.map (h : A.Stamp n D) (φ : R →+* S) : (A.map φ).Stamp n D where
  killed := by simpa using congrArg φ h.killed
  depth a B h' := by simp [← map_mul, h.depth a B h']
  jump ha hb hz hi hj h' := by
    simpa only [map_marker, map_place, map_t, map_time_apply, map_mul]
      using (h.jump ha hb hz hi hj h').map φ

/-- Monotonicity in duration. -/
lemma Stamp.mono (h : A.Stamp n D) {D'} (hd : D ≤ D') : A.Stamp n D' where
  killed := h.killed
  depth a B h' := h.depth a B fun t ht =>
    le_trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hd (Real.exp_pos t).le)) (h' t ht)
  jump ha hb hz hi hj h' :=
    h.jump ha hb hz hi hj fun t ht => { h' t ht with depth := hd.trans (h' t ht).depth }


namespace Rel

variable {C : WindowActions p S} {r : R → S → Prop} (h : A.Rel C r)
include h

lemma repl (u a I) : r (A.marker.repl u a I) (C.marker.repl u a I) :=
  h (.repl u a I)

lemma proj (u I) : r (A.marker.proj u I) (C.marker.proj u I) :=
  h (.proj u I)

lemma place (s) : r (A.place s) (C.place s) :=
  h (.place s)

lemma time (B) : r (A.time B) (C.time B) :=
  h (.time B)

lemma t (x) : r (A.t x) (C.t x) :=
  h (.t x)

lemma tay (u a d) : r (A.marker.tay u a d) (C.marker.tay u a d) :=
  h.repl u a (u.head d)

lemma mono {r'} (hr : ∀ a b, r a b → r' a b) : A.Rel C r' :=
  fun i => hr _ _ (h i)

end Rel

namespace Laws

variable (h : A.Laws)
include h

lemma place_repl (s u a I) : Commute (A.place s) (A.marker.repl u a I) :=
  h.place_comm s (.repl u a I)

lemma place_proj (s u I) : Commute (A.place s) (A.marker.proj u I) :=
  h.place_comm s (.proj u I)

lemma place_tay (s u a d) : Commute (A.place s) (A.marker.tay u a d) :=
  h.place_comm s (.repl u a (u.head d))

lemma time_repl (B u a I) : Commute (A.time B) (A.marker.repl u a I) :=
  h.time_comm B (.repl u a I)

lemma time_proj (B u I) : Commute (A.time B) (A.marker.proj u I) :=
  h.time_comm B (.proj u I)

lemma time_place (B s) : Commute (A.time B) (A.place s) :=
  h.time_comm B (.place s)

lemma time_tay (B u a d) : Commute (A.time B) (A.marker.tay u a d) :=
  h.time_comm B (.repl u a (u.head d))

lemma t_repl (x u a I) : Commute (A.t x) (A.marker.repl u a I) :=
  h.t_comm x (.repl u a I)

lemma t_proj (x u I) : Commute (A.t x) (A.marker.proj u I) :=
  h.t_comm x (.proj u I)

lemma t_place (x s) : Commute (A.t x) (A.place s) :=
  h.t_comm x (.place s)

lemma t_time (x B) : Commute (A.t x) (A.time B) :=
  h.t_comm x (.time B)

lemma t_tay (x u a d) : Commute (A.t x) (A.marker.tay u a d) :=
  h.t_comm x (.repl u a (u.head d))


lemma place_place (s t) : Commute (A.place s) (A.place t) :=
  h.place_comm s (.place t)

lemma t_t (x y) : Commute (A.t x) (A.t y) :=
  h.t_comm x (.t y)

lemma place_bot : A.place ⊥ = 0 := by
  simpa [h.place_top] using h.place_compl ⊤

lemma place_mul_of_le {s t} (hst : s ≤ t) : A.place s * A.place t = A.place s := by
  rw [← h.place_inf, inf_eq_left.mpr hst]

lemma place_idem (s) : IsIdempotentElem (A.place s) :=
  h.place_mul_of_le le_rfl

lemma place_sup (s t) :
    A.place (s ⊔ t) = A.place s + A.place t - A.place (s ⊓ t) := by
  rw [← compl_compl (s ⊔ t), compl_sup, h.place_compl, h.place_inf,
    h.place_compl, h.place_compl, h.place_inf, sub_mul, one_mul, mul_sub, mul_one]
  abel

lemma place_sup_disjoint {s t} (hst : Disjoint s t) :
    A.place (s ⊔ t) = A.place s + A.place t := by
  rw [h.place_sup, hst.eq_bot, h.place_bot, sub_zero]

lemma place_mul_disjoint {s t} (hst : Disjoint s t) :
    A.place s * A.place t = 0 := by
  rw [← h.place_inf, hst.eq_bot, h.place_bot]

lemma time_inter_range {B} (hb : MeasurableSet B) :
    A.time (B ∩ Ico 0 (Phase.period p)) = A.time B := by
  rw [A.time.inter hb measurableSet_Ico, h.time_range, mul_one]

end Laws
end WindowActions
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
