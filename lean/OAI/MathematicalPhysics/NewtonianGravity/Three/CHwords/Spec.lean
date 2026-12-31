module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Weight
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cmd

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open PolyHam MvPolynomial

universe u

variable {R : Type u} [CommRing R] [Poisson R] [Algebra ℚ R]

/-- Polynomial error Hamiltonians on the right of each letter. `count` is
an auxiliary interpretation in which just the pure inputs survive; it
lets us recover the count from the algebra itself instead of tracking
a separate count coordinate. -/
structure Input (c : Seed R) (d : ℕ) where
  err : Letter d → PolyHam d R
  err_mem : ∀ a, err a ∈ c.W d 0 1
  count : R →+* ℚ
  count_pb : ∀ x y, count (pb x y) = 0
  count_eta : count c.eta = 0
  count_zero : ∀ x ∈ c.coeff, count x = 0
  count_one : ∀ a, count ((err a).coeff 0) = 1

variable {d : ℕ} [NeZero d] {c : Seed R}

def nominal (c : Seed R) (a : Letter d) :=
  a.shape.ham c.s (a.time 0)

/-- Hamiltonian of the small translation, inserted as an error. -/
def small (c : Seed R) (a : Letter d) :=
  if a = Letter.small then a.shape.ham c.s c.eta else 0

def liftWord (w : List (Letter d)) : Lift d ℝ :=
  (w.reverse.map fun a => (a.elem 0).lift).prod

/-- A calculation of the positive-weight residual on the right of
the nominal map, starting with `exp frame` on the left. At each step,
the adjoint exponential terminates modulo weight `h+1`, as certified
by the `tail` condition. -/
inductive Residual (I : Input c d) (frame : PolyHam d R) (h : ℕ) :
    List (Letter d) → PolyHam d R → Prop
  | nil : Residual I frame h [] frame
  | cons {w a p y} (prev : Residual I frame h w p) (pos : p ∈ c.W d 1 1)
      (n : ℕ) (npos : 0 < n)
      (tail : pbIter n (-nominal c a) p ∈ c.W d 1 (h + 1))
      (transport : y = pbExp n (-nominal c a) p)
      (ypos : y ∈ c.W d 1 1) :
      Residual I frame h (a :: w) (pbTrunc h [y, small c a, I.err a])

/-- The framed word, `exp frame · w · exp(-frame)`, is nominally the
linear `S` and has right logarithmic error `p` modulo the truncation. -/
def Realizes (I : Input c d) (frame : PolyHam d R) (t : Trunc)
    (w : List (Letter d)) (S : Sp d ℝ) (p : PolyHam d R) : Prop :=
  liftWord w = Lift.linear S ∧
  ∃ x, Residual I frame t.h w x ∧ x ∈ c.W d 1 1 ∧
    pbTrunc t.h [x, -frame] - p ∈ c.discard d t

def twoUnit : ℝˣ := Units.mk0 2 (by norm_num)

/-- Recorded pulse Hamiltonian on an axis
`s² * coeff * (x(axis)/s)^degree`, using `nmono`. -/
structure Pulse (R : Type u) where
  degree : ℕ
  coeff : R

def Pulse.ham (p : Pulse R) (s : Rˣ) (a : Axis d) :=
  nmono s (Finsupp.single a p.degree) p.coeff

/-- Data returned, not including the finitely many word witnesses.
`D` is the drift per block; `W` the blank linear coefficients, in the
original units with no sign change; `F` another coefficient, coming
from the small letter. The positive integer `k` gives the step size
of linear pulses. -/
structure Table (d : ℕ) (R : Type u) [CommRing R] where
  frame : PolyHam d R
  D : R
  W : Axis d → R
  F : R
  d3 : R
  length : ℕ
  k : ℕ
  size : Axis d → ℕ
  pulse : (a : Axis d) → Fin (size a) → Pulse R

namespace Table

variable {t : Trunc}

/-- Calibration bounds in algebraic form. -/
structure Bounds (T : Table d R) (I : Input c d) : Prop where
  frame : T.frame ∈ c.W d 0 1
  D : C T.D ∈ c.W d 1 1
  W : ∀ a, T.W a - ncoeff c.s (Finsupp.single a 1) (I.err .blank) ∈ c.A 0 2
  F : T.F - c.eta ∈ c.A 0 1
  d3 : T.d3 - 1 ∈ c.A 0 1
  degree : ∀ a i, 0 < (T.pulse a i).degree
  coeff : ∀ a i, (T.pulse a i).coeff ∈ c.A 1 1

def Available (T : Table d R) (I : Input c d) (t : Trunc)
    (S : Sp d ℝ) (p : PolyHam d R) : Prop :=
  ∃ w, w.length = T.length ∧ Realizes I T.frame t w S p

/-- All needed pulses are available with the same drift. -/
structure Words (T : Table d R) (I : Input c d) (t : Trunc) : Prop where
  length : 0 < T.length
  k : 0 < T.k
  idle : ∃ w, w.length = T.length ∧ Realizes I T.frame t w 1 (C T.D) ∧
    ∃ b ∈ c.P 2, ∃ a ∈ c.A 1 1,
      T.D - (w.map (fun l => AddMonoidAlgebra.coeff (I.err l) 0)).sum = b + (c.s : R) ^ 2 * a
  axis : ∀ a i (neg : Bool),
    T.Available I t 1
      (pbTrunc t.h [C T.D,
        if neg then -(T.pulse a i).ham c.s a else (T.pulse a i).ham c.s a])
  shear : ∀ (r : Root d) (neg : Bool),
    T.Available I t (r.sp (if neg then -(T.k : ℝ) else T.k)) (C T.D)
  squeeze : ∀ (i : Fin d) (neg : Bool),
    T.Available I t
      (Sp.squeeze i (if neg then (twoUnit ^ T.k)⁻¹ else twoUnit ^ T.k)) (C T.D)

def vector (T : Table d R) (J : Cut c d t) (a) (i : Fin (T.size a)) :=
  J.proj ((T.pulse a i).ham c.s a)

/-- On each axis the pulses span a nilpotent subalgebra stable under
the drift, with indicated elements. They are chosen adapted to the
weight filtration; no basis property is required. -/
structure Generates (T : Table d R) (J : Cut c d t) (a : Axis d)
    (V : Submodule ℚ J.L) : Prop where
  bracket : ∀ {x y}, x ∈ V → y ∈ V → ⁅x, y⁆ ∈ V
  drift : ∀ {x}, x ∈ V → ⁅J.proj (C T.D), x⁆ ∈ V
  span : Submodule.span ℚ (Set.range (T.vector J a)) = V
  adapted : ∀ j, V ⊓ J.F j ≤ Submodule.span ℚ (Set.range (T.vector J a) ∩ J.F j)
  quad : ∀ b, J.proj (nmono c.s (Finsupp.single a 2) (T.d3 * T.W b)) ∈ V
  linear : ∀ j : ℕ, J.proj (nmono c.s (Finsupp.single a 1)
    (T.F * (T.d3 * T.F) ^ j)) ∈ V
  cubic : ∀ j : ℕ, J.proj (nmono c.s (Finsupp.single a 3)
    (T.d3 ^ 2 * T.F * (T.d3 * T.F) ^ j)) ∈ V

structure Valid (T : Table d R) (I : Input c d) (J : Cut c d t) : Prop where
  bounds : T.Bounds I
  words : T.Words I t
  generates : ∀ a, ∃ V, T.Generates J a V

end Table

/-- Algebraic word theorem. -/
def Contract : Prop :=
  ∀ {R : Type u} [CommRing R] [Poisson R] [Algebra ℚ R]
    {d : ℕ} [NeZero d] {c : Seed R} {t : Trunc}
    (I : Input c d) (J : Cut c d t),
    2 ≤ d → 0 < t.h → t.width ≠ none → ∃ T : Table d R, T.Valid I J

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

end
end

/-!
## A universal input

A model for building the words independently of the actual data, as
long as a degree bound is known in advance. The construction simply
takes a product over all models (in the small universe).
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open PolyHam MvPolynomial

public structure Universal (d B : ℕ) where
  R : Type 1
  [ring : CommRing R]
  [poisson : Poisson R]
  [alg : Algebra ℚ R]
  c : Seed R
  I : Input c d
  pure : ∀ x ∈ c.pure, ∃ a, x = (I.err a).coeff 0
  coeff : ∀ x ∈ c.coeff, ∃ a, ∃ m : Index d, m ≠ 0 ∧ m.degree ≤ B ∧
    x = ncoeff c.s m (I.err a)
  eval : ∀ (S : Type) [CommRing S] [Poisson S] [Algebra ℚ S]
    (s : Sˣ) (eta : S) (err : Letter d → PolyHam d S),
    (∀ a, totalDegree (err a) ≤ B) →
      ∃ f : R →+* S, (∀ x y, f (pb x y) = pb (f x) (f y)) ∧
        Units.map f c.s = s ∧ f c.eta = eta ∧ ∀ a, map f (I.err a) = err a

attribute [instance] Universal.ring Universal.poisson Universal.alg

universe u v

structure Model (d B : ℕ) where
  R : Type u
  [ring : CommRing R]
  [poisson : Poisson R]
  [alg : Algebra ℚ R]
  s : Rˣ
  eta : R
  err : Letter d → PolyHam d R
  coeff_zero : ∀ a (m : Index d), B < m.degree → (err a).coeff m = 0

attribute [local instance] Model.ring Model.poisson Model.alg

namespace Model

variable {d B : ℕ}

def Maps (M : Model.{u} d B) (N : Model.{v} d B) :=
  ∃ f : M.R →+* N.R, (∀ x y, f (pb x y) = pb (f x) (f y)) ∧
    Units.map f M.s = N.s ∧ f M.eta = N.eta ∧ ∀ a, map f (M.err a) = N.err a

def box (d B : ℕ) : Finset (Index d) := (Finsupp.finite_of_degree_le B).toFinset
lemma mem_box {m : Index d} : m ∈ box d B ↔ m.degree ≤ B :=
  Set.Finite.mem_toFinset _

section Product

variable {ι : Type v} (M : ι → Model.{u} d B)

abbrev base := ∀ i, (M i).R

def errPi (a : Letter d) : PolyHam d (base M) :=
  ∑ m ∈ box d B, monomial m (fun i => AddMonoidAlgebra.coeff ((M i).err a) m)

lemma coeff_errPi (a) (m : Index d) :
    (errPi M a).coeff m = fun i => AddMonoidAlgebra.coeff ((M i).err a) m := by
  simp only [errPi, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_box]
  split
  · rfl
  · rename_i h
    exact (funext fun i => (M i).coeff_zero a m (not_le.mp h)).symm

def prod : Model.{max u v} d B where
  R := base M
  s := ⟨fun i => (M i).s, fun i => ↑((M i).s⁻¹),
    funext fun i => (M i).s.val_inv, funext fun i => (M i).s.inv_val⟩
  eta i := (M i).eta
  err := errPi M
  coeff_zero := by
    intros a m h
    rw [coeff_errPi]
    exact funext fun i => (M i).coeff_zero a m h

lemma prod_maps (i) : (prod M).Maps (M i) := by
  refine ⟨Pi.evalRingHom (fun j => (M j).R) i, fun _ _ => rfl, Units.ext rfl, rfl, fun a => ?_⟩
  change map _ (errPi M a) = _
  apply MvPolynomial.ext
  intro m
  rw [coeff_map, coeff_errPi]
  rfl

end Product

variable (M : Model d B)

open scoped Classical in
def seed : Seed M.R where
  s := M.s
  pure := Finset.univ.image fun a => AddMonoidAlgebra.coeff (M.err a) 0
  coeff := Finset.univ.biUnion fun a => ((box d B).erase 0).image fun m =>
    ncoeff M.s m (M.err a)
  eta := M.eta

lemma mem_pure {x} : x ∈ M.seed.pure ↔ ∃ a, (M.err a).coeff 0 = x := by
  simp only [seed, Finset.mem_image, Finset.mem_univ, true_and]

lemma mem_coeff {x} : x ∈ M.seed.coeff ↔
    ∃ a, ∃ m : Index d, (m ≠ 0 ∧ m.degree ≤ B) ∧ ncoeff M.s m (M.err a) = x := by
  simp only [seed, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, true_and, mem_box]

lemma err_mem (a) : M.err a ∈ M.seed.W d 0 1 := by
  apply mem_space_iff.mpr
  refine ⟨⟨_, Seed.Pure.mem (.atom ((M.mem_pure).mpr ⟨a, rfl⟩)),
    0, (M.seed.A _ _).zero_mem, by rw [mul_zero, add_zero]⟩, ?_⟩
  intro m hm
  rcases le_or_gt m.degree B with h | h
  · exact Seed.Coeff.mem (.atom ((M.mem_coeff).mpr ⟨a, m, ⟨hm, h⟩, rfl⟩))
  · rw [(ncoeff_eq_zero ..).mpr (M.coeff_zero a m h)]
    exact Submodule.zero_mem _

local instance : Poisson ℚ where
  pb _ _ := 0
  pb_add _ _ _ := (add_zero _).symm
  add_pb _ _ _ := (add_zero _).symm
  pb_self _ := rfl
  pb_mul _ _ _ := by rw [zero_mul, mul_zero, add_zero]
  jacobi _ _ _ := (add_zero _).symm

lemma pack (M : Model.{1} d B) (h : ∀ N : Model.{0} d B, M.Maps N) :
    Nonempty (Universal d B) := by
  have ev (S : Type) [CommRing S] [Poisson S] [Algebra ℚ S] (s : Sˣ) (eta : S)
      (err : Letter d → PolyHam d S) (de : ∀ a, totalDegree (err a) ≤ B) :
      ∃ f : M.R →+* S, (∀ x y, f (pb x y) = pb (f x) (f y)) ∧
        Units.map f M.s = s ∧ f M.eta = eta ∧ ∀ a, map f (M.err a) = err a :=
    h { R := S, s, eta, err,
        coeff_zero := fun a _ lt => coeff_eq_zero_of_totalDegree_lt ((de a).trans_lt lt) }
  obtain ⟨count, cpb, cs, ceta, cerr⟩ := ev ℚ 1 0 (fun _ => C 1)
    (fun _ => (totalDegree_C _).le.trans (Nat.zero_le _))
  refine ⟨{
    R := M.R
    c := M.seed
    I := {
      err := M.err
      err_mem := M.err_mem
      count := count
      count_pb := cpb
      count_eta := ceta
      count_zero := ?_
      count_one := fun a => by rw [← coeff_map, cerr, coeff_C, ite_eq_left rfl]
    }
    pure := fun _ hx => let ⟨a, h⟩ := M.mem_pure.mp hx; ⟨a, h.symm⟩
    coeff := fun _ hx => let ⟨a, m, ⟨hm, le⟩, h⟩ := M.mem_coeff.mp hx; ⟨a, m, hm, le, h.symm⟩
    eval := ev
  }⟩
  intro x hx
  obtain ⟨a, m, ⟨hm, _⟩, rfl⟩ := M.mem_coeff.mp hx
  rw [← ncoeff_map, cerr, ncoeff_C, ite_eq_right (Ne.symm hm)]

end Model

public instance (d B : ℕ) : Nonempty (Universal d B) :=
  Model.pack (Model.prod id) (Model.prod_maps id)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

end

/-!
## BCH at weight truncation; count and drift calibration

Here we only need elementary properties of the truncated series,
not the group law.

Modulo pure terms of weight two and normal terms of weight one, the
final logarithmic error of a word as in `Realizes` is just the sum of
the letter errors. Thus the drift meets the stated calibration, and
the length can be recovered from it by the `count` interpretation.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords

open Poisson PolyHam MvPolynomial

variable {R : Type*} [CommRing R] [Poisson R]

section

variable [Module ℚ R]

lemma pbTrunc_tail {M : Submodule ℚ R} {xs : List R} {k : ℕ} (hk : 0 < k)
    (pair : ∀ x ∈ xs, ∀ y ∈ xs, pb x y ∈ M)
    (stable : ∀ x ∈ xs, ∀ y ∈ M, pb x y ∈ M) :
    pbTrunc k xs - xs.sum ∈ M :=
  BCH.trunc_tail_mem (L := AsLie R) hk pair stable

private lemma proj_pbTrunc_aux {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (M : Submodule ℚ R) (f : R →ₗ[ℚ] L)
    (closed : ∀ {x y}, x ∈ M → y ∈ M → pb x y ∈ M)
    (bracket : ∀ {x y}, x ∈ M → y ∈ M → f (pb x y) = ⁅f x, f y⁆)
    (n) {ys : List R} (hy : ∀ y ∈ ys, y ∈ M) :
    f (pbTrunc n ys) = BCH.trunc n (ys.map f) := by
  let r := fun (x : R) (y : L) => x ∈ M ∧ f x = y
  rw [← List.ofFn_get ys, List.map_ofFn]
  refine (BCH.trunc_rel (L := AsLie R) r ⟨M.zero_mem, map_zero f⟩ ?_ ?_ ?_ n
    (x := ys.get) (x' := f ∘ ys.get) (fun i => ⟨hy _ (List.get_mem ..), rfl⟩)).2
  · rintro x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨M.add_mem a b, map_add f _ _⟩
  · rintro x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨closed a b, bracket a b⟩
  · rintro q x _ ⟨a, rfl⟩
    exact ⟨M.smul_mem q a, map_smul f _ _⟩

end

variable [Algebra ℚ R]

variable {d : ℕ} {c : Seed R} {e i j k : ℕ} {xs : List (PolyHam d R)}
  {p q : PolyHam d R}

namespace Seed

lemma trunc_tail (hk : 0 < k) (hx : ∀ x ∈ xs, x ∈ c.W d e i) :
    pbTrunc k xs - xs.sum ∈ c.W d e (i + i) :=
  pbTrunc_tail hk (fun _ a _ b => pb_mem_W (hx _ a) (hx _ b))
    (fun _ a _ b => pb_mem_W (hx _ a) (W_anti (Nat.le_add_right ..) b))

lemma pbTrunc_mem (k) (hx : ∀ x ∈ xs, x ∈ c.W d e i) :
    pbTrunc k xs ∈ c.W d e i := by
  cases k with
  | zero =>
    rw [pbTrunc_def, Finset.sum_range_one, pbTerm_zero]
    exact Submodule.zero_mem _
  | succ k =>
    exact (Submodule.sub_mem_iff_left _ (list_sum_mem hx)).mp
      (W_anti (Nat.le_add_right ..) (trunc_tail (Nat.succ_pos k) hx))

end Seed

variable {t : Trunc}

lemma Cut.proj_pbTrunc (J : Cut c d t) (n : ℕ) (hx : ∀ x ∈ xs, x ∈ c.W d 1 1) :
    J.proj (pbTrunc n xs) = BCH.trunc n (xs.map J.proj) :=
  proj_pbTrunc_aux (c.W d 1 1) J.proj Seed.pb_positive J.bracket n hx

/-! ### Counting -/

namespace Seed

/-- Negligible for the purpose of counting. -/
def noise (c : Seed R) (d : ℕ) := space c.s (c.P 2) (fun _ : Index d => c.A 1 1)

lemma noise_positive : c.noise d ≤ c.W d 1 1 :=
  space_mono (P_anti (Nat.le_succ 1)) fun _ => le_rfl

lemma two_noise : c.W d 1 2 ≤ c.noise d :=
  space_mono le_rfl fun _ => A_anti (Nat.le_succ 1)

lemma discard_noise (h : 0 < t.h) : c.discard d t ≤ c.noise d :=
  space_mono (P_anti (Nat.succ_le_succ h)) fun _ => A_anti (t.pos _)

lemma pb_noise (hp : p ∈ c.W d 1 0) (hq : q ∈ c.W d 1 1) :
    pb p q ∈ c.noise d := by
  refine BracketRule.pb_mem ?_ hp hq
  exact
    { pure_pb := fun ha hb => pb_mem_P (P_zero.le ha) hb
      left := fun ha hb => onCoeff_mem ha hb _
      right := fun ha hb => onCoeff_mem hb ha _
      base := fun ha hb => A_anti (Nat.le_succ 1) (baseCoeff_mem ha hb _ _)
      mul := fun ha hb _ _ _ _ _ => mul_mem_A ha hb }

lemma pbIter_mem (hp : p ∈ c.W d e 0) (hq : q ∈ c.W d e i) (n) :
    pbIter n p q ∈ c.W d e i := by
  induction n with
  | zero => exact hq
  | succ n ih => rw [pbIter_succ]; exact zero_add i ▸ pb_mem_W hp ih

lemma pbExp_mem (hp : p ∈ c.W d e 0) (hq : q ∈ c.W d e i) (n) :
    pbExp n p q ∈ c.W d e i := by
  simp only [pbExp_def]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (pbIter_mem hp hq _)

lemma exp_noise (hp : p ∈ c.W d 1 0) (hq : q ∈ c.W d 1 1) (hk : 0 < k) :
    pbExp k p q - q ∈ c.noise d := by
  obtain _ | k := k; · contradiction
  rw [pbExp_def, Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    pbIter_zero, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
  rw [pbIter_succ]
  exact pb_noise hp (pbIter_mem hp hq n)

lemma weak : c.W d 0 i ≤ c.W d 1 i := W_mono (Nat.zero_le 1)

lemma weak_coeff : c.A 0 i ≤ c.A 1 i := A_mono (Nat.zero_le 1)

end Seed

open Seed

variable [NeZero d]

lemma nominal_mem (a : Letter d) : nominal c a ∈ c.W d e 0 := by
  rw [nominal, Letter.time_zero, Algebra.algebraMap_eq_smul_one, Shape.ham]
  exact nmono_mem_W _ ((c.A e 0).smul_mem _ ((c.A e 0).smul_mem _ one_mem_A))

lemma small_noise (a : Letter d) : small c a ∈ c.noise d := by
  unfold small
  split
  · exact nmono_mem_space ((c.A 1 1).smul_mem _ eta_mem_A)
  · exact (c.noise d).zero_mem

lemma small_pos (a : Letter d) : small c a ∈ c.W d 1 1 :=
  noise_positive (small_noise a)

variable {I : Input c d}

omit [NeZero d] in
lemma Input.err_pos (I : Input c d) (a) : I.err a ∈ c.W d 1 1 := weak (I.err_mem _)

variable {frame : PolyHam d R} {w : List (Letter d)} {g : Sp d ℝ}

lemma Residual.noise (h : Residual I frame k w p) (hk : 0 < k) :
    (p - frame) - (w.map I.err).sum ∈ c.noise d := by
  induction h with
  | nil => rw [sub_self, List.map_nil, List.sum_nil, sub_zero]; exact Submodule.zero_mem _
  | @cons w a p y prev pos n hn tail transport yp ih =>
    have e : y - p ∈ c.noise d := transport ▸
      exp_noise ((c.W d 1 0).neg_mem (nominal_mem a)) pos hn
    have b := two_noise (trunc_tail (xs := [y, small c a, I.err a]) hk
      (List.forall_mem_cons.mpr ⟨yp, List.forall_mem_cons.mpr ⟨small_pos a,
        List.forall_mem_singleton.mpr (I.err_pos a)⟩⟩))
    rw [List.sum_cons, List.sum_cons, List.sum_singleton] at b
    rw [List.map_cons, List.sum_cons]
    convert add_mem (add_mem b (small_noise a)) (add_mem e ih) using 1
    abel

lemma Realizes.noise (h : Realizes I frame t w g p)
    (hf : frame ∈ c.W d 1 1) (ht : 0 < t.h) :
    p - (w.map I.err).sum ∈ c.noise d := by
  obtain ⟨_, x, r, px, e⟩ := h
  have b := two_noise (trunc_tail (xs := [x, -frame]) ht
    (List.forall_mem_cons.mpr ⟨px, List.forall_mem_singleton.mpr (neg_mem hf)⟩))
  rw [List.sum_cons, List.sum_singleton, ← sub_eq_add_neg] at b
  have m := add_mem (sub_mem b (discard_noise ht e)) (r.noise ht)
  rwa [sub_sub_sub_cancel_left, sub_add_sub_cancel] at m

lemma Realizes.calibration {D : R} (h : Realizes I frame t w g (C D))
    (hf : frame ∈ c.W d 1 1) (ht : 0 < t.h) :
    ∃ b ∈ c.P 2, ∃ a ∈ c.A 1 1,
      D - (w.map (fun l => AddMonoidAlgebra.coeff (I.err l) 0)).sum = b + (c.s : R) ^ 2 * a := by
  have h' := coeff_zero_split (h.noise hf ht)
  rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C, ite_eq_left rfl, ← lcoeff_apply,
    map_list_sum, List.map_map] at h'

section

omit [NeZero d]

namespace Input
variable (I : Input c d)

lemma count_P {x} (hx : x ∈ c.P 2) : I.count x = 0 := by
  change I.count x ∈ (⊥ : Submodule ℚ ℚ)
  refine high_map _ (map_add I.count) hx ?_
  intro j hj x h
  cases h with
  | atom => contradiction
  | bracket => exact I.count_pb ..

private lemma count_coeff {x} (h : c.Coeff 1 i x) (hi : 0 < i) : I.count x = 0 := by
  induction h with
  | atom a => exact I.count_zero _ a
  | eta => exact I.count_eta
  | one => contradiction
  | @mul i j x y _ _ a b =>
    rw [map_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [b (by rwa [zero_add] at hi), mul_zero]
    · rw [a hp, zero_mul]
  | action => exact I.count_pb ..
  | log => rw [logPb, map_mul, I.count_pb, mul_zero]
  | bracket => rw [thinPb, map_mul, I.count_pb, mul_zero]
  | scaled => rw [thin, logPb, map_mul, map_mul, I.count_pb, mul_zero, mul_zero]

lemma count_A {x} (hx : x ∈ c.A 1 1) : I.count x = 0 := by
  change I.count x ∈ (⊥ : Submodule ℚ ℚ)
  exact high_map _ (map_add I.count) hx fun _ hj _ h => I.count_coeff h hj

lemma count_noise (hp : p ∈ c.noise d) : I.count (p.coeff 0) = 0 := by
  obtain ⟨_, hb, _, ha, e⟩ := coeff_zero_split hp
  rw [e, map_add, map_mul, I.count_P hb, I.count_A ha, mul_zero, add_zero]

lemma count_list (w : List (Letter d)) : I.count ((w.map I.err).sum.coeff 0) = w.length := by
  induction w with
  | nil => rw [List.map_nil, List.sum_nil, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero,
    List.length_nil, Nat.cast_zero]
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add,
      I.count_one, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm]

end Input
end

lemma Realizes.length_eq {D : R} (h : Realizes I frame t w g p)
    (hf : frame ∈ c.W d 1 1) (ht : 0 < t.h) (hp : p - C D ∈ c.noise d) :
    (w.length : ℚ) = I.count D := by
  have e := I.count_noise (sub_mem (h.noise hf ht) hp)
  rw [sub_sub_sub_cancel_left, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C,
    ite_eq_left rfl, map_sub, I.count_list,
    sub_eq_zero] at e
  exact e.symm

end OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords
