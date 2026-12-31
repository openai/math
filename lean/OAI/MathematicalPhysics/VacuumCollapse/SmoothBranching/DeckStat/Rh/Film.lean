module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.SignalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo

/-!
# Testing signals by waves

A finite number of plane profiles over phase space describe the
covariance of a prepared tape in rank-one terms. This file develops the
test-by-profile idiom on a tape with this extra data (a film). It lets us
compute principal means without expanding full symbols for derived fields.
Formally we keep the existence of symbols responding correctly to a set
of probes.

* `Film.Ray`: a signal with given responses. We specify the real and
  imaginary parts separately, since spatial differentiation naturally
  switches between the two in the wave formulas. See the later Low and High
  calculi.
* `Film.Mist`: blur, without profiles.
* While `T` is effectively a microlocal expansion, the Ray predicate is
  only asserted for specific signals. E.g. two tapes can describe different
  components of the same noise-dependent field; we won't assume their sum
  is a signal on either tape without proof.
* Second part: adding fresh white noise to a film; playing on the
  fresh coordinates.
* Third part: smooth symbol construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

local notation "N" => Freq.N
local notation "ii" => Complex.I

section

structure Spot (J : Type) where
  x : V 3
  η : V 3
  label : J

abbrev Amp (J E : Type) := Hy (Spot J → E)

def cell : ℝ := (2 * Real.pi)^3

/-- Sum of rank-one contributions. -/
def fan {I J : Type} [Fintype J] (w : Spot J → ℝ) (v : Spot J → I → ℂ)
    (x η : V 3) : Matrix I I ℂ :=
  Matrix.of fun i k => cell * ∑ j, w ⟨x,η,j⟩ * (v ⟨x,η,j⟩ i * conj (v ⟨x,η,j⟩ k))

variable [Freq]

structure Film {S : Session} (c : Codec S) (I J : Type) [Fintype I] [Fintype J] where
  tape : Tape I
  good : Sound S tape
  w : Amp J ℝ
  v : Amp J (I → ℂ)
  far : Ev (∀ p, w p ≠ 0 → p.η ≠ 0 ∧ 2 ≤ eucl (N • p.η))
  spec : Ev (∀ x η, tape.q (x,N • η) = fan w v x η)
  const_macro (r : ℝ) : Macro (fun _ => r) 1

theorem always {S : Session} {p : Toss → Hy Prop}
    (h : ∀ ω, ∀ [UIdx], p ω) : ∀ᶠ ω in S.hp, Ev (p ω) :=
  .of_forall fun ω => .of_forall (h ω)

variable {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]

namespace Film

variable (F : Film c I J)

lemma rules : Rules S F.tape c.emit c.Blur (c.Reads F.tape) := c.rules F.good

/-! ## Scalar responses -/

def See (y : Shot ℝ) (A B : Amp J ℝ) : Prop :=
  ∃ m : Hy (Row I), c.Reads F.tape y m ∧
    Ev (∀ p, F.w p ≠ 0 → m (p.x,N • p.η) ⬝ᵥ F.v p = A p + ii * B p)

namespace See

variable {F} {y z : Shot ℝ} {A B A' B' : Amp J ℝ}

lemma congr (h : F.See y A B) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω))
    (ha : Ev (∀ p, F.w p ≠ 0 → A p = A' p ∧ B p = B' p)) :
    F.See z A' B' := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨_, F.rules.congr hm he (.of_forall rfl), ?_⟩
  filter_upwards [h,ha] with _ h ha p hp
  rw [h p hp, (ha p hp).1, (ha p hp).2]

lemma add (h : F.See y A B) (k : F.See z A' B') :
    F.See (fun ω => y ω + z ω) (A+A') (B+B') := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,k⟩ := k
  refine ⟨_, F.rules.add hm hn, ?_⟩
  filter_upwards [h,k] with _ h k p hp
  simp only [Pi.add_apply, add_dotProduct, h p hp, k p hp, Complex.ofReal_add, mul_add]
  exact add_add_add_comm ..

lemma of_blur (h : c.Blur y) : F.See y 0 0 :=
  ⟨_, F.rules.blur.mpr h, .of_forall (by simp)⟩

lemma zero : F.See (fun _ => 0) 0 0 :=
  of_blur (F.rules.paid (.of_forall fun _ => .zero))

lemma mul {d : Stage ℝ} (h : F.See y A B) (hd : Macro d 1) :
    F.See (fun ω => d * y ω)
      (fun p => d p.x * A p) (fun p => d p.x * B p) := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨_, F.rules.mul hm hd, ?_⟩
  filter_upwards [h] with _ h p hp
  rw [scale, smul_dotProduct, smul_eq_mul, h p hp, Complex.ofReal_mul, Complex.ofReal_mul,
    mul_add]
  exact congrArg (_ + ·) (mul_left_comm ..)

lemma read (i : I) :
    F.See (F.tape.read i) (fun p => (F.v p i).re) (fun p => (F.v p i).im) := by
  classical
  refine ⟨_, F.rules.begin i, .of_forall ?_⟩
  intro p _
  rw [mul_comm ii, Complex.re_add_im]
  simp [coord, dotProduct]

/-- Emit a wave with prescribed response, by an order-zero symbol on actual
frequency. -/
lemma emit (h : F.See y A B) {d : Hy Out} (hd : Valid d)
    (hr : Ev (∀ p, F.w p ≠ 0 → d (p.x,N • p.η) * (A p + ii * B p) =
      A' p + ii * B' p)) :
    F.See (c.emit d y) A' B' := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨_, F.rules.play hm hd, ?_⟩
  filter_upwards [h,hr] with _ h hr p hp
  rw [scale, smul_dotProduct, smul_eq_mul, h p hp, hr p hp]

lemma grad (h : F.See y A B) (i : Fin 3) :
    F.See (fun ω => pd i (lighter (y ω)))
      (fun p => -(p.η i / eucl p.η * B p))
      (fun p => p.η i / eucl p.η * A p) := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨_, F.rules.grad hm i, ?_⟩
  filter_upwards [h,F.far,Freq.huge.one_lt] with _ h f hN p hp
  have hpN : 0 < N := lt_trans zero_lt_one hN
  rw [scale, smul_dotProduct, smul_eq_mul, h p hp, rSymbol,
    Real.smoothTransition.one_of_one_le (by linarith only [(f p hp).2]), one_mul,
    eucl_smul, abs_of_pos hpN]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hpN.ne',
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul, mul_add]
  rw [add_comm, mul_assoc, mul_left_comm _ ii, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    mul_assoc]

lemma light (h : F.See y A B) : c.Blur (fun ω => lighter (y ω)) := by
  obtain ⟨_,hm,_⟩ := h
  exact F.rules.light hm

lemma in_light (h : F.See y A B) (k : F.See z A' B') :
    c.Blur (fun ω => y ω * lighter (z ω)) := by
  obtain ⟨_,hm,_⟩ := h
  obtain ⟨_,hn,_⟩ := k
  exact F.rules.in_light hm hn

lemma wide (h : F.See y A B) :
    ∀ᶠ ω in S.hp, Wide (y ω) 1 ∧ Wide (lighter (y ω)) N⁻¹ := by
  obtain ⟨_,hm,_⟩ := h
  exact F.rules.wide hm

lemma paidProduct (h : F.See y A B) (k : c.Blur z) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (y ω * z ω) := by
  obtain ⟨_,hm,_⟩ := h
  exact F.rules.product hm k

lemma sum {ι : Type} {t : Finset ι} {ys : ι → Shot ℝ} {As Bs : ι → Amp J ℝ}
    (h : ∀ i ∈ t, F.See (ys i) (As i) (Bs i)) :
    F.See (fun ω => ∑ i ∈ t, ys i ω) (∑ i ∈ t, As i) (∑ i ∈ t, Bs i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (F := F))
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end See

/-! ## Vectorial signals -/

variable {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Ray (y : Shot E) (A B : Amp J E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, F.See (fun ω => L ∘ y ω) (L ∘ A) (L ∘ B)

/-- Defined piecewise by real probes. Mist can be read across
different films with the same codec (by definitional equality). -/
def Mist (_F : Film c I J) (y : Shot E) : Prop :=
  ∀ L : E →L[ℝ] ℝ, c.Blur (fun ω => L ∘ y ω)

variable {F} {y z : Shot E} {A B A' B' : Amp J E}

namespace Ray

lemma congr (h : F.Ray y A B) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω))
    (ha : Ev (∀ p, F.w p ≠ 0 → A p = A' p ∧ B p = B' p)) :
    F.Ray z A' B' := by
  intro L
  refine (h L).congr (he.mono fun _ he => he.mono fun he => congrArg _ he) ?_
  filter_upwards [ha] with _ ha p hp
  exact ⟨congrArg _ (ha p hp).1, congrArg _ (ha p hp).2⟩

lemma change_field (h : F.Ray y A B) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    F.Ray z A B := h.congr he (.of_forall fun _ _ => ⟨rfl,rfl⟩)

lemma change_amp (h : F.Ray y A B)
    (ha : Ev (∀ p, F.w p ≠ 0 → A p = A' p ∧ B p = B' p)) :
    F.Ray y A' B' := h.congr (always fun _ _ => rfl) ha

lemma add (h : F.Ray y A B) (k : F.Ray z A' B') :
    F.Ray (fun ω => y ω + z ω) (A+A') (B+B') :=
  fun L => ((h L).add (k L)).congr
    (always fun _ _ => funext fun _ => (map_add L _ _).symm)
    (.of_forall fun _ _ => ⟨(map_add L _ _).symm, (map_add L _ _).symm⟩)

lemma sum {ι : Type} {t : Finset ι} {ys : ι → Shot E} {As Bs : ι → Amp J E}
    (h : ∀ i ∈ t, F.Ray (ys i) (As i) (Bs i)) :
    F.Ray (fun ω => ∑ i ∈ t, ys i ω) (∑ i ∈ t, As i) (∑ i ∈ t, Bs i) := by
  intro L
  refine (See.sum fun i hi => h i hi L).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall fun _ _ => ⟨?_,?_⟩) <;>
    simp only [Finset.sum_apply, Function.comp_apply, map_sum]

lemma map (h : F.Ray y A B) (L : E →L[ℝ] G) :
    F.Ray (fun ω => L ∘ y ω) (L ∘ A) (L ∘ B) :=
  fun L' => h (L'.comp L)

lemma smul {d : Stage ℝ} (h : F.Ray y A B) (hd : Macro d 1) :
    F.Ray (fun ω => fun x => d x • y ω x) (fun p => d p.x • A p) (fun p => d p.x • B p) :=
  fun L => ((h L).mul hd).congr
    (always fun _ _ => funext fun _ => (L.map_smul _ _).symm)
    (.of_forall fun _ _ => ⟨(L.map_smul _ _).symm, (L.map_smul _ _).symm⟩)

lemma neg (h : F.Ray y A B) :
    F.Ray (fun ω => -y ω) (-A) (-B) :=
  (h.smul (F.const_macro (-1))).congr
    (always fun _ _ => funext fun _ => neg_one_smul ..)
    (.of_forall fun _ _ => ⟨neg_one_smul .., neg_one_smul ..⟩)

lemma sub (h : F.Ray y A B) (k : F.Ray z A' B') :
    F.Ray (fun ω => y ω - z ω) (A-A') (B-B') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma prod {z' : Shot G} {U V : Amp J G} (h : F.Ray y A B) (k : F.Ray z' U V) :
    F.Ray (fun ω => fun x => (y ω x, z' ω x))
      (fun p => (A p,U p)) (fun p => (B p,V p)) := by
  refine ((h.map (.inl ℝ E G)).add (k.map (.inr ℝ E G))).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall fun _ _ => ⟨?_,?_⟩)
  all_goals exact Prod.ext (add_zero _) (zero_add _)

end Ray

/-! ## Blur -/

section

variable (F) {u v : Shot ℝ}
include F

lemma blur_congr (h : c.Blur u) (he : ∀ᶠ ω in S.hp, Ev (u ω = v ω)) : c.Blur v :=
  F.rules.blur.mp (F.rules.congr (F.rules.blur.mpr h) he (.of_forall rfl))

lemma blur_add (h : c.Blur u) (k : c.Blur v) : c.Blur (fun ω => u ω + v ω) := by
  apply F.rules.blur.mp
  simpa only [add_zero] using F.rules.add (F.rules.blur.mpr h) (F.rules.blur.mpr k)

lemma blur_mul {d : Stage ℝ} (h : c.Blur u) (hd : Macro d 1) :
    c.Blur (fun ω => d * u ω) :=
  F.rules.blur.mp (F.rules.congr
    (F.rules.mul (F.rules.blur.mpr h) hd) (always fun _ _ => rfl)
    (.of_forall (funext fun _ => smul_zero _)))

end

namespace Mist

lemma congr (h : F.Mist y) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    F.Mist z :=
  fun L => F.blur_congr (h L) (he.mono fun _ he => he.mono fun he => congrArg _ he)

lemma add (h : F.Mist y) (k : F.Mist z) : F.Mist (fun ω => y ω + z ω) :=
  fun L => F.blur_congr (F.blur_add (h L) (k L))
    (always fun _ _ => funext fun _ => (map_add L _ _).symm)

lemma smul {d : Stage ℝ} (h : F.Mist y) (hd : Macro d 1) :
    F.Mist (fun ω => fun x => d x • y ω x) :=
  fun L => F.blur_congr (F.blur_mul (h L) hd)
    (always fun _ _ => funext fun _ => (L.map_smul _ _).symm)

lemma neg (h : F.Mist y) : F.Mist (fun ω => -y ω) :=
  (h.smul (F.const_macro (-1))).congr (always fun _ _ => funext fun _ => neg_one_smul ..)

lemma zero : F.Mist (E := E) (fun _ => 0) :=
  fun L => F.rules.paid (.of_forall fun _ => Paid.zero.congr
    (.of_forall (funext fun _ => (map_zero L).symm)))

lemma sub (h : F.Mist y) (k : F.Mist z) : F.Mist (fun ω => y ω - z ω) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma map (h : F.Mist y) (L : E →L[ℝ] G) : F.Mist (fun ω => L ∘ y ω) :=
  fun L' => h (L'.comp L)

lemma sum {ι : Type} {t : Finset ι} {ys : ι → Shot E}
    (h : ∀ i ∈ t, F.Mist (ys i)) :
    F.Mist (fun ω => ∑ i ∈ t, ys i ω) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma prod {z' : Shot G} (h : F.Mist y) (k : F.Mist z') :
    F.Mist (fun ω => fun x => (y ω x, z' ω x)) :=
  ((h.map (.inl ℝ E G)).add (k.map (.inr ℝ E G))).congr
    (always fun _ _ => funext fun _ => Prod.ext (add_zero _) (zero_add _))

lemma ray (h : F.Mist y) : F.Ray y 0 0 :=
  fun L => (See.of_blur (h L)).congr (always fun _ _ => rfl)
    (.of_forall fun _ _ => ⟨(map_zero L).symm,(map_zero L).symm⟩)

end Mist

lemma Ray.zero : F.Ray (E := E) (fun _ => 0) 0 0 := Mist.zero.ray

lemma Ray.change (h : F.Ray y A B) (hm : F.Mist (fun ω => z ω - y ω)) :
    F.Ray z A B :=
  (hm.ray.add h).congr (always fun _ _ => sub_add_cancel ..)
    (.of_forall fun _ _ => ⟨zero_add _, zero_add _⟩)

lemma Ray.see {y : Shot ℝ} {A B : Amp J ℝ} (h : F.Ray y A B) : F.See y A B :=
  h (.id ℝ ℝ)

lemma See.ray {y : Shot ℝ} {A B : Amp J ℝ} (h : F.See y A B) : F.Ray y A B := by
  intro L
  have l (r : ℝ) : L 1 * r = L r := by rw [mul_comm, ← smul_eq_mul, ← L.map_smul,
    smul_eq_mul, mul_one]
  exact (h.mul (F.const_macro (L 1))).congr
    (always fun _ _ => funext fun _ => l _)
    (.of_forall fun _ _ => ⟨l _,l _⟩)

lemma mist_of_blur {y : Shot ℝ} (h : c.Blur y) : F.Mist y := by
  intro L
  refine F.blur_congr (F.blur_mul h (F.const_macro (L 1)))
    (always fun _ _ => funext fun _ => ?_)
  change L 1 * _ = L _
  rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

lemma Mist.blur {y : Shot ℝ} (h : F.Mist y) : c.Blur y :=
  h (.id ℝ ℝ)

/-! ## Coordinate expansions -/

section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Part := Fin (Module.finrank ℝ E)

variable [FiniteDimensional ℝ E]

def unitVec (i : Part E) : E := Module.finBasis ℝ E i

def get (i : Part E) : E →L[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord i).toContinuousLinearMap

def put (i : Part E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (unitVec E i)

omit [Freq] in
theorem restore (x : E) : ∑ i, put E i (get E i x) = x :=
  (Module.finBasis ℝ E).sum_repr x

omit [Freq] in
theorem eval (x : E) (L : E →L[ℝ] G) :
    ∑ i, get E i x • L (unitVec E i) = L x := by
  simp_rw [← L.map_smul, ← map_sum]
  exact congrArg _ (restore E x)

end

section

variable [FiniteDimensional ℝ E]

lemma ray_of_coord (h : ∀ i,
    F.See (fun ω => get E i ∘ y ω) (get E i ∘ A) (get E i ∘ B)) :
    F.Ray y A B :=
  (Ray.sum (t := .univ) fun i _ => (h i).ray.map (put E i)).congr
    (always fun _ _ => funext fun _ => by rw [Finset.sum_apply]; exact restore ..)
    (.of_forall fun _ _ => by
      rw [Finset.sum_apply, Finset.sum_apply]
      exact ⟨restore .., restore ..⟩)

lemma mist_of_coord (h : ∀ i, c.Blur (fun ω => get E i ∘ y ω)) :
    F.Mist y :=
  (Mist.sum (t := .univ) fun i _ => (mist_of_blur (h i)).map (put E i)).congr
    (always fun _ _ => funext fun _ => by rw [Finset.sum_apply]; exact restore ..)

end

section
variable {K : Type} [Fintype K]

lemma Ray.pi {u : Shot (K → E)} {A B : Amp J (K → E)}
    (h : ∀ i, F.Ray (fun ω => fun x => u ω x i) (fun p => A p i) (fun p => B p i)) :
    F.Ray u A B := by
  classical
  refine (Ray.sum (t := .univ) fun i _ => (h i).map (.single ℝ (fun _ => E) i)).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall fun _ _ => ⟨?_,?_⟩)
  all_goals rw [Finset.sum_apply]; exact Finset.univ_sum_single _

lemma Mist.pi {u : Shot (K → E)}
    (h : ∀ i, F.Mist (fun ω => fun x => u ω x i)) :
    F.Mist u := by
  classical
  refine (Mist.sum (t := .univ) fun i _ => (h i).map (.single ℝ (fun _ => E) i)).congr
    (always fun _ _ => funext fun _ => ?_)
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single _

end

section

variable [FiniteDimensional ℝ E]

lemma Ray.mulCLM {d : Stage (E →L[ℝ] G)}
    (h : F.Ray y A B)
    (hd : ∀ (v : E) (L : G →L[ℝ] ℝ), Macro (fun x => L (d x v)) 1) :
    F.Ray (fun ω => fun x => d x (y ω x))
      (fun p => d p.x (A p)) (fun p => d p.x (B p)) := by
  intro L
  have l [UIdx] (x : V 3) (e : E) :
      ∑ i, L (d x (unitVec E i)) * get E i e = L (d x e) := by
    simp_rw [mul_comm _ (get E _ e)]
    exact eval E _ (L.comp (d x))
  refine (See.sum (t := .univ) fun i _ =>
    (h (get E i)).mul (hd (unitVec E i) L)).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall fun _ _ => ⟨?_,?_⟩)
  all_goals rw [Finset.sum_apply]; exact l ..

lemma Mist.mulCLM {d : Stage (E →L[ℝ] G)}
    (h : F.Mist y)
    (hd : ∀ (v : E) (L : G →L[ℝ] ℝ), Macro (fun x => L (d x v)) 1) :
    F.Mist (fun ω => fun x => d x (y ω x)) := by
  intro L
  refine F.blur_congr
    (Mist.sum (t := .univ) fun i _ => (h.map (get E i)).smul (hd (unitVec E i) L)).blur
    (always fun _ _ => funext fun x => ?_)
  simp only [Finset.sum_apply, Function.comp_apply, smul_eq_mul,
    mul_comm _ (get E _ _)]
  exact eval E _ (L.comp (d x))

end

/-! ## Sending through an operator-valued symbol -/

section

variable (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Gate where
  re : Hy (PS 3 → E →L[ℝ] G)
  im : Hy (PS 3 → E →L[ℝ] G)
  valid (v : E) (L : G →L[ℝ] ℝ) :
    Valid (fun z => L (re z v) + ii * L (im z v))

end

section

variable [FiniteDimensional ℝ E]

namespace Gate

variable (g : Gate E G)

def slot (c : Codec S) (y : Shot E) (L : G →L[ℝ] ℝ) : Shot ℝ :=
  fun ω => ∑ i, c.emit
    (fun z => L (g.re z (unitVec E i)) + ii * L (g.im z (unitVec E i)))
    (fun δ => get E i ∘ y δ) ω

def rea (A B : Amp J E) : Amp J G :=
  fun p => g.re (p.x,N • p.η) (A p) - g.im (p.x,N • p.η) (B p)

def ima (A B : Amp J E) : Amp J G :=
  fun p => g.re (p.x,N • p.η) (B p) + g.im (p.x,N • p.η) (A p)

omit [Freq] in
lemma prod (a b r s : ℝ) :
    (a + ii * b) * (r + ii * s) = ((r*a-s*b : ℝ) : ℂ) + ii * (s*a+r*b : ℝ) := by
  push_cast
  linear_combination (b*s) * Complex.I_mul_I

theorem slot_see (h : F.Ray y A B) (L : G →L[ℝ] ℝ) :
    F.See (g.slot c y L) (L ∘ g.rea A B) (L ∘ g.ima A B) := by
  let r (i) : Amp J ℝ := fun p =>
    get E i (A p) * L (g.re (p.x,N • p.η) (unitVec E i)) -
    get E i (B p) * L (g.im (p.x,N • p.η) (unitVec E i))
  let s (i) : Amp J ℝ := fun p =>
    get E i (B p) * L (g.re (p.x,N • p.η) (unitVec E i)) +
    get E i (A p) * L (g.im (p.x,N • p.η) (unitVec E i))
  refine (See.sum (t := .univ) fun i _ => (h (get E i)).emit
    (A' := r i) (B' := s i) (g.valid (unitVec E i) L)
    (.of_forall fun _ _ => prod ..)).congr
    (always fun _ _ => rfl) (.of_forall fun p _ => ?_)
  simp only [Finset.sum_apply, r, s, Function.comp_apply, rea, ima, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, map_add, map_sub]
  exact ⟨congrArg₂ _ (eval E _ (L.comp _)) (eval E _ (L.comp _)),
    congrArg₂ _ (eval E _ (L.comp _)) (eval E _ (L.comp _))⟩

variable [FiniteDimensional ℝ G]

def send (c : Codec S) (y : Shot E) : Shot G :=
  fun ω => ∑ i, put G i ∘ g.slot c y (get G i) ω

end Gate

variable [FiniteDimensional ℝ G]

theorem Ray.send (h : F.Ray y A B) (g : Gate E G) :
    F.Ray (g.send c y) (g.rea A B) (g.ima A B) := by
  refine (Ray.sum (t := .univ) fun i _ => (g.slot_see h (get G i)).ray.map
    (put G i)).congr (always fun _ _ => rfl) (.of_forall fun _ _ => ⟨?_,?_⟩)
  all_goals rw [Finset.sum_apply]; exact restore ..

end

/-! ## Principal covariance -/

section

omit [Freq] in
theorem fan_contract (w : Spot J → ℝ) (v : Spot J → I → ℂ)
    (x η : V 3) (m n : I → ℂ) :
    ∑ i, ∑ k, m i * fan w v x η i k * conj (n k) =
    cell * ∑ j, w ⟨x,η,j⟩ * ((m ⬝ᵥ v ⟨x,η,j⟩) * conj (n ⬝ᵥ v ⟨x,η,j⟩)) := by
  simp only [fan, Matrix.of_apply, dotProduct, map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

variable {K : Type}

omit [Freq] in
theorem fan_matrix (w : Spot J → ℝ) (v : Spot J → I → ℂ)
    (x η : V 3) (a : Matrix K I ℂ) (d : Spot J → K → ℂ)
    (h : ∀ k j, w ⟨x,η,j⟩ ≠ 0 → a k ⬝ᵥ v ⟨x,η,j⟩ = d ⟨x,η,j⟩ k) :
    a * fan w v x η * aᴴ = fan w d x η := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply (fan_contract w v x η (a k) (a l)).trans
  rw [fan, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : w ⟨x,η,j⟩ = 0
  · rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [h k j h0, h l j h0]

variable [Fintype K]

theorem Ray.ready {u : Shot (K → ℝ)} {A B : Amp J (K → ℝ)}
    (h : F.Ray u A B) :
    ∃ q' : Spect K,
      Ready S q' (fun ω => vanalyze (fun x k => u ω x k)) ∧
      Ev (∀ x η, q' (x,N • η) =
        fan F.w (fun p k => A p k + ii * B p k) x η) := by
  have hs (k) : F.See (fun ω => fun x => u ω x k)
      (fun p => A p k) (fun p => B p k) :=
    h (.proj k)
  choose m hm resp using hs
  let a : Hy (MSym 3 I K) := fun z => Matrix.of (fun k => m k z)
  refine ⟨_, F.rules.end_chart (a := a) hm, ?_⟩
  filter_upwards [eventually_all.mpr resp, F.spec] with _ hr he x η
  rw [he]
  exact fan_matrix _ _ _ _ _ _ fun k j => hr k ⟨x,η,j⟩

end

/-! ## Principal means -/

open MeasureTheory

def beam (w : Spot J → ℝ) (d : Spot J → E) (x η : V 3) : E :=
  ∑ j, w ⟨x,η,j⟩ • d ⟨x,η,j⟩

def pulse (F : Film c I J) (d : Amp J E) : Stage E :=
  fun x => ∫ η, beam F.w d x η

def Mass (F : Film c I J) (d : Amp J E) (m : Stage E) : Prop :=
  Ev (∀ x, Integrable (beam F.w d x) ∧ ∫ η, beam F.w d x η = m x)

namespace Mass

variable {m n : Stage E}

lemma pulse (h : F.Mass A m) : Ev (F.pulse A = m) :=
  h.mono fun h => funext fun x => (h x).2

lemma unique (h : F.Mass A m) (k : F.Mass A n) : Ev (m = n) := by
  filter_upwards [h.pulse,k.pulse] with _ h k using h.symm.trans k

lemma congr (h : F.Mass A m) (hd : Ev (∀ p, F.w p ≠ 0 → A p = B p))
    (hm : Ev (m = n)) : F.Mass B n := by
  filter_upwards [h,hd,hm] with _ h hd hm x
  have he : beam F.w B x = beam F.w A x := by
    refine funext fun η => Finset.sum_congr rfl fun j _ => ?_
    by_cases hw : F.w ⟨x,η,j⟩ = 0
    · rw [hw, zero_smul, zero_smul]
    · rw [hd _ hw]
  rw [he, ← hm]
  exact h x

lemma zero : F.Mass (E := E) 0 0 := .of_forall fun x => by unfold beam; simp

lemma add (h : F.Mass A m) (k : F.Mass B n) : F.Mass (A+B) (m+n) := by
  filter_upwards [h,k] with _ h k x
  have he : beam F.w (A+B) x = fun η => beam F.w A x η + beam F.w B x η := by
    ext η; simp only [beam, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  rw [he]
  exact ⟨(h x).1.add (k x).1,
    (integral_add (h x).1 (k x).1).trans (congrArg₂ _ (h x).2 (k x).2)⟩

lemma sum {ι : Type} {t : Finset ι} {As : ι → Amp J E} {ms : ι → Stage E}
    (h : ∀ i ∈ t, F.Mass (As i) (ms i)) : F.Mass (∑ i ∈ t, As i) (∑ i ∈ t, ms i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

lemma map (h : F.Mass A m) (L : Stage (E →L[ℝ] G)) :
    F.Mass (fun p => L p.x (A p)) (fun x => L x (m x)) := by
  filter_upwards [h] with _ h x
  have he : beam F.w (fun p => L p.x (A p)) x = fun η => L x (beam F.w A x η) := by
    ext η; simp only [beam, map_sum, map_smul]
  rw [he]
  exact ⟨(L x).integrable_comp (h x).1,
    ((L x).integral_comp_comm (h x).1).trans (congrArg _ (h x).2)⟩

lemma neg (h : F.Mass A m) : F.Mass (-A) (-m) :=
  h.map (fun _ => -(ContinuousLinearMap.id ℝ E))

lemma sub (h : F.Mass A m) (k : F.Mass B n) : F.Mass (A-B) (m-n) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma smul (h : F.Mass A m) (f : Stage ℝ) :
    F.Mass (fun p => f p.x • A p) (fun x => f x • m x) :=
  h.map (fun x => f x • ContinuousLinearMap.id ℝ E)

end Mass

omit [Freq] in
lemma integrate_scaled {f : V 3 → ℂ} (hf : Integrable f)
    {r : ℝ} (hr : 0 < r) :
    ∫ η, cell⁻¹ * (f (r • η)).re = ((2 * Real.pi * r)^3)⁻¹ * (∫ ξ, f ξ).re := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
    _ (fun ξ => (f ξ).re) r (hR := hr.le),
    Module.finrank_fin_fun]
  rw [show ∫ ξ, (f ξ).re = (∫ ξ, f ξ).re from integral_re hf]
  rw [cell, smul_eq_mul, mul_pow (_ * _), mul_inv, mul_assoc]

theorem See.mean {y z : Shot ℝ} {A B A' B' : Amp J ℝ}
    (h : F.See y A B) (k : F.See z A' B') :
    ∃ d : Stage ℝ, F.Mass (fun p => A p * A' p + B p * B' p) d ∧ Macro d 1 ∧
      c.Blur (fun ω => lighter (y ω * z ω - d)) := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,k⟩ := k
  refine ⟨_, ?_, F.rules.macro_tone (F.rules.valid hm) (F.rules.valid hn),
    F.rules.out_light hm hn⟩
  filter_upwards [h,k,F.spec,Freq.huge.one_lt,
    F.rules.integrable (F.rules.valid hm) (F.rules.valid hn)] with _ h k hs hN hi x
  have hpos : 0 < N := lt_trans zero_lt_one hN
  have eq : beam F.w (fun p => A p * A' p + B p * B' p) x =
      fun η => cell⁻¹ * (intensity F.tape.q m n (x,N • η)).re := by
    funext η
    have hc : cell ≠ 0 := by unfold cell; positivity
    have coe (r : ℝ) (z : ℂ) : (r * z).re = r * z.re := by simp
    rw [intensity, hs, fan_contract, coe, inv_mul_cancel_left₀ hc,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coe, smul_eq_mul]
    by_cases he : F.w ⟨x,η,j⟩ = 0
    · rw [he, zero_mul, zero_mul]
    rw [h _ he, k _ he]
    simp
  rw [eq]
  exact ⟨(((hi x).comp_smul hpos.ne').re).const_mul _, integrate_scaled (hi x) hpos⟩

end Film

end

/-!
# Adding independent white noise to a prepared tape (Rh)

For the weld we augment a tape by some independent fresh coordinates.
We only need to add white noise on a band `[N/2, 2N]`, e.g. with a
radial plateau (hence "white"). The added coordinates can later
be recolored at will using pseudodifferential operations. Here the
covariance is exact.

The noise slots are indexed by a bit and a natural in some interval;
bit true is for fresh noise. One such slot suffices per (Fourier mode in
the band, field coordinate). We use a constant two-by-two mixing
matrix against the noises at ± frequency, for reality.

For simplicity, we keep the field index set unchanged when adding;
in applications some slots are initially silent. Fresh noise can be
restricted to any set of slots. The other preparation respects noise
slot isolation as far as needed for incrementing the covariance and
insertion identities (no such condition on the whole open batch is
required).
-/

namespace White

open Classical

/-! ## A band-limited amplitude -/

structure Window (I : Type) where
  ρ : V 3 → I → ℝ
  even (ξ i) : ρ (-ξ) i = ρ ξ i
  band (ξ i) : ρ ξ i ≠ 0 → eucl ξ ∈ Set.Icc (1/2) 2
  size (ξ i) : |ρ ξ i| ≤ 1

variable {I : Type} (W : Window I)

def vol (r : ℝ) (ξ : V 3) := W.ρ (r⁻¹ • ξ)

def q (r : ℝ) : MSym 3 I I :=
  fun z => Matrix.of fun i j => if i = j then (vol W r z.2 i : ℂ)^2 else 0

def note (r : ℝ) (p : Port I) : ℝ :=
  baseFee r * vol W r (freq p.1) p.2

variable {W} {r : ℝ}

lemma vol_band (hr : 0 < r) {ξ : V 3} {i : I} (h : vol W r ξ i ≠ 0) :
    eucl ξ ∈ Set.Icc (r/2) (2*r) := by
  have ⟨h₁,h₂⟩ := W.band _ _ h
  rw [eucl_smul, abs_of_pos (inv_pos.mpr hr)] at h₁ h₂
  constructor
  · rw [div_eq_mul_one_div]
    exact (le_inv_mul_iff₀ hr).mp h₁
  · rw [mul_comm]; exact (inv_mul_le_iff₀ hr).mp h₂

lemma vol_neg (ξ : V 3) (i : I) : vol W r (-ξ) i = vol W r ξ i := by
  rw [vol, smul_neg, W.even]; rfl

lemma note_rev (p : Port I) : note W r (revFreq p) = note W r p := by
  simp only [note, revFreq, freq_neg, vol_neg]

lemma note_vol {p : Port I} (h : note W r p ≠ 0) :
    vol W r (freq p.1) p.2 ≠ 0 := right_ne_zero_of_mul h

lemma note_band (hr : 1 ≤ r) {p : Port I} (h : note W r p ≠ 0) :
    p ∈ ann 3 r := by
  obtain ⟨h₁,h₂⟩ := vol_band (one_pos.trans_le hr) (note_vol h)
  exact mem_ann.mpr
    ⟨le_trans (by rarith [hr]) (h₁.trans (eucl_le_brk _)),
      (brk_le_one_add_eucl _).trans (by rarith [h₂, hr])⟩

lemma fee_nn (hr : 0 ≤ r) : 0 ≤ baseFee r := Real.rpow_nonneg hr _

lemma note_bound (hr : 0 ≤ r) (p : Port I) : |note W r p| ≤ baseFee r := by
  rw [note, abs_mul, abs_of_nonneg (fee_nn hr)]
  exact mul_le_of_le_one_right (fee_nn hr) (W.size _ _)

lemma pow_fee_sq (hr : 0 < r) : r ^ 3 * baseFee r ^ 2 = 1 := by
  rw [baseFee, ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast, ← Real.rpow_add hr]
  norm_num

lemma hard (hr : 10 ≤ r) {ξ : V 3} (hξ : eucl ξ ≤ 4) (x : V 3) :
    q W r (x,ξ) = 0 := by
  ext i j
  simp only [q, Matrix.of_apply, Matrix.zero_apply]
  have : vol W r ξ i = 0 := by
    by_contra hv
    rarith [(vol_band (by rarith [hr]) hv).1, hξ, hr]
  simp [this]

lemma herm (z : PS 3) : (q W r z)ᴴ = q W r z := by
  ext i j
  by_cases h : i = j
  · subst j; simp [q]
  · simp [q, h, Ne.symm h]

lemma reality (x ξ : V 3) (i j : I) :
    q W r (x,-ξ) i j = conj (q W r (x,ξ) i j) := by
  simp only [q, Matrix.of_apply, vol_neg]
  split <;> simp

/-! ## Realization -/

def phase : ℂ := (1 + ii)/2

lemma phase_bound : ‖phase‖ ≤ 1 := by
  rw [phase, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (1 : ℂ) ii
  rw [norm_one, Complex.norm_I] at h
  rarith [h]

lemma phase_mix :
    phase * phase + conj phase * conj phase = 0 ∧
    phase * conj phase + conj phase * phase = 1 := by
  simp only [phase, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
  constructor
  · linear_combination Complex.I_mul_I / 2
  · linear_combination -Complex.I_mul_I / 2

variable (W) {K : Type}

def code (r : ℝ) (e : Port I → K) (κ : K) : FSeq 3 I :=
  fun p => note W r p *
    ((if κ = e p then phase else 0) +
     (if κ = e (revFreq p) then conj phase else 0))

def Encodes (r : ℝ) (e : Port I → K) : Prop :=
  Set.InjOn e {p | note W r p ≠ 0}

variable {W} {e : Port I → K}

lemma real (κ : K) : vflipConj (code W r e κ) = code W r e κ := by
  funext p
  rw [vflipConj_apply, show (-p.1,p.2) = revFreq p from rfl]
  simp only [code, note_rev, revFreq_twice, map_mul, Complex.conj_ofReal, map_add,
    apply_ite (conj), map_zero, starRingEnd_self_apply]
  rw [add_comm]

lemma muted {κ : K} (h : ∀ p, κ ≠ e p) : code W r e κ = 0 := by
  funext p; simp [code, h]

lemma off_note {p : Port I} (hp : note W r p = 0) (κ : K) :
    code W r e κ p = 0 := by rw [code, hp, Complex.ofReal_zero, zero_mul]

lemma supp (hr : 10 ≤ r) (κ : K) :
    Supported (fball (r^2/2)) (code W r e κ) := by
  intro p hp
  apply off_note
  by_contra hn
  apply hp
  exact mem_fball.mpr ((mem_ann.mp (note_band (by rarith [hr]) hn)).2.trans
    (by rarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ r by rarith [hr]), hr]))

lemma combine [Fintype K] (p : Port I) (f : K → ℂ) :
    ∑ κ, code W r e κ p * f κ =
      note W r p * (phase * f (e p) + conj phase * f (e (revFreq p))) := by
  simp only [code, mul_assoc, ← Finset.mul_sum]
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

lemma rev_eq (p t : Port I) : revFreq p = t ↔ p = revFreq t :=
  ⟨fun h => by rw [← h, revFreq_twice], fun h => by rw [h, revFreq_twice]⟩

lemma dot [Fintype K] (he : Encodes W r e) (p t : Port I) :
    ∑ κ, code W r e κ p * code W r e κ t =
      note W r p * (note W r t * (if p = revFreq t then 1 else 0) : ℂ) := by
  rw [combine]
  by_cases hp : note W r p = 0
  · rw [hp, Complex.ofReal_zero, zero_mul, zero_mul]
  apply congrArg (_ * ·)
  by_cases ht : note W r t = 0
  · simp [off_note ht, ht]
  have hp' : note W r (revFreq p) ≠ 0 := (note_rev p).trans_ne hp
  have ht' : note W r (revFreq t) ≠ 0 := (note_rev t).trans_ne ht
  change Set.InjOn _ _ at he
  rw [code, code, he.eq_iff hp ht, he.eq_iff hp ht', he.eq_iff hp' ht,
    he.eq_iff hp' ht', rev_eq, rev_eq, revFreq_twice]
  rw [mul_left_comm, mul_left_comm (conj phase), ← mul_add]
  apply congrArg (_ * ·)
  rw [mul_add, mul_add, add_comm ((conj phase) * _), add_add_add_comm]
  split_ifs <;> simp only [mul_zero, phase_mix.1, phase_mix.2, zero_add]

lemma pairing_apply {L J : Type} [Fintype K] (a : K → Arr L) (b : K → Arr J)
    (p : L × J) : pairing r a b p = (r^3 : ℝ) * ∑ κ, a κ p.1 * b κ p.2 := by
  simp only [pairing_def, Pi.smul_apply, Finset.sum_apply, outer_apply, smul_eq_mul]

lemma cov_eq [Fintype K] (he : Encodes W r e) (hr : 0 < r) (p t : Port I) :
    cov r (code W r e) (p, t) =
      if p = revFreq t then (vol W r (freq p.1) p.2 : ℂ)^2 else 0 := by
  rw [cov, pairing_apply]
  simp only [dot he]
  split
  · rename_i h
    rw [← (rev_eq p t).mpr h, note_rev, mul_one, ← sq, note, Complex.ofReal_mul,
        mul_pow, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, pow_fee_sq hr,
        Complex.ofReal_one, one_mul]
  · simp only [mul_zero]

/-- Two pieces of infrastructure used by the construction. -/
class Kit : Prop where
  analyze_constant (c : ℂ) (k : Λ 3) : analyze (fun _ => c) k = if k = 0 then c else 0
  fac_push {K X P : Type} (d : Bool) {f : P → Arr (K × X)} {g : K → Arr X} {s t : ℝ} :
    Fac (mask2 (!d) d) f s → Bd 1 1 (cols g) t →
    Fac (mask2 (!d) d) (fun p i => f p i + g i.1 i.2) (s+t)

section

variable [Kit] [Fintype I]

lemma mat_q (p t : Port I) :
    mat (qt 0 (q W r)) p t =
      if p = t then (vol W r (freq p.1) p.2 : ℂ)^2 else 0 := by
  obtain ⟨k,i⟩ := p
  obtain ⟨l,j⟩ := t
  rw [qt, LinearMap.comp_apply, mat_matK]
  change xhat (q W r) (k-l) (qtCenter 0 k l) i j = _
  simp only [xhat, manalyze_apply, qtCenter, zero_smul, add_zero, q, Matrix.of_apply,
    Kit.analyze_constant, sub_eq_zero, Prod.mk.injEq]
  by_cases h : k = l
  · subst l; simp
  · simp [h]

lemma covariance [Fintype K] (he : Encodes W r e) (hr : 10 ≤ r) :
    cov r (code W r e) = target r (q W r) := by
  have h₀ : 0 < r := by rarith [hr]
  funext ⟨p,t⟩
  rw [cov_eq he h₀, target_def, toPair_apply, lpLow, mat_diagOp_comp, mat_comp_diagOp, mat_q]
  dsimp only
  split
  · rename_i h
    rw [← h]
    by_cases hv : vol W r (freq p.1) p.2 = 0
    · simp [hv]
    rw [lpLowSym_eq_one (by positivity) ((vol_band h₀ hv).2.trans
      (by rarith [mul_le_mul_of_nonneg_right hr h₀.le, hr]))]
    simp only [Complex.ofReal_one, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

end

/-! ## Open price of adding the white coefficients -/

lemma sparse {s : ℝ} {x : Arr K} (hx : Ball 1 x s) (he : Encodes W r e) (hr : 0 ≤ r) :
    Ball 1 (fun p => note W r p * x (e p)) (baseFee r * s) := by
  refine ⟨mul_nonneg (fee_nn hr) hx.nonneg, fun t => ?_⟩
  simp only [Wt.one_apply, one_mul]
  let t' := t.filter fun p => note W r p ≠ 0
  rw [← Finset.sum_subset (show t' ⊆ t from Finset.filter_subset ..) (by
    intro p hp hn
    have : note W r p = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [this])]
  calc
    _ ≤ ∑ p ∈ t', (baseFee r * ‖x (e p)‖)^2 := Finset.sum_le_sum fun p _ => by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (note_bound hr p) (norm_nonneg _)
    _ = (baseFee r)^2 * ∑ p ∈ t', ‖x (e p)‖^2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have ht := hx.bound (t'.image e)
      have hin (p : Port I) (hp : p ∈ t') : note W r p ≠ 0 :=
        (Finset.mem_filter.mp hp).2
      rw [Finset.sum_image (show Set.InjOn e t' from
        fun p hp u hu => he (hin p hp) (hin u hu))] at ht
      simpa using ht

lemma cols_eval [Fintype K] {X : Type} (g : K → Arr X) (x : Arr K) (p : X) :
    cols g x p = ∑ κ, g κ p * x κ := by
  rw [cols_def]
  exact produces_liftK _ _ _ _ (hasSum_fintype _)

lemma bd [Fintype K] (he : Encodes W r e) (hr : 0 ≤ r) (b : ℝ) :
    Bd 1 1 (cols (fun κ => lpBand b (code W r e κ))) (2 * baseFee r) := by
  refine ⟨mul_nonneg (by norm_num) (fee_nn hr), ?_⟩
  intro x s hx
  let y : Arr (Port I) := fun p => note W r p * x (e p)
  have h : Ball 1 y (baseFee r * s) := sparse hx he hr
  have h' : Ball 1 (reindexOp revFreq y) (baseFee r * s) :=
    h.reindex (Function.LeftInverse.injective revFreq_twice)
  rw [mul_assoc, two_mul]
  apply ((((h.smul phase).mono (mul_le_of_le_one_left h.nonneg phase_bound)).add
    ((h'.smul (conj phase)).mono (mul_le_of_le_one_left h.nonneg
      (by simpa using phase_bound)))).dom)
  intro p
  simp only [cols_eval, lpBand_apply, mul_assoc, ← Finset.mul_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, y, reindexOp_apply, note_rev, Wt.one_apply, one_mul]
  rw [combine, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (lpBandSym_nonneg ..), mul_add, mul_left_comm _ phase,
    mul_left_comm _ (conj phase)]
  exact mul_le_of_le_one_left (norm_nonneg _) (lpBandSym_le_one ..)

lemma off_band (hr : 1 ≤ r) {b : ℝ} (hb : 1 ≤ b) (ho : b ∉ Set.Icc (r/9) (9*r)) (κ : K) :
    lpBand b (code W r e κ) = 0 := by
  funext p
  by_contra hn
  have hp : p ∈ ann 3 b := by
    by_contra h
    exact hn (supported_lpBand hb _ p h)
  rw [lpBand_apply, Pi.zero_apply] at hn
  have hq : note W r p ≠ 0 := fun h => right_ne_zero_of_mul hn (off_note h κ)
  obtain ⟨a,c⟩ := mem_ann.mp hp
  obtain ⟨d,f⟩ := mem_ann.mp (note_band hr hq)
  exact ho ⟨by rarith [d,c], by rarith [a,f]⟩

lemma bd_sharp [Fintype K] (he : Encodes W r e) (hr : 1 ≤ r) {b : ℝ}
    (hb : 1 ≤ b) (j : ℕ) :
    Bd 1 1 (cols (fun κ => lpBand b (code W r e κ)))
      ((2 * 18^j) * (baseFee r / wt r b ^ j)) := by
  have hr₀ : 0 < r := one_pos.trans_le hr
  have hb₀ : 0 < b := one_pos.trans_le hb
  have hw := wt_pos hr₀ hb₀
  have hf := fee_nn hr₀.le
  by_cases ha : b ∈ Set.Icc (r/9) (9*r)
  · have hw' : wt r b ≤ 18 := by
      have h₁ : b/r ≤ 9 := (div_le_iff₀ hr₀).mpr ha.2
      have h₂ : r/b ≤ 9 := (div_le_iff₀ hb₀).mpr (by rarith [ha.1])
      unfold wt; rarith [h₁,h₂]
    refine (bd he hr₀.le b).mono ?_
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hw _), mul_right_comm 2 (18 ^ j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hw' _) (by positivity)
  · have heq : (fun κ => lpBand b (code W r e κ)) = 0 :=
      funext (off_band hr hb ha)
    rw [heq, map_zero]
    exact Bd.zero.mono (by positivity)

/-! ## Adding the white packet -/

variable [Freq]

structure Packet (W : Window I) where
  slot : Family (Port I → NoiseSlot)
  enc : Ev (Encodes W N slot)
  fresh : Ev (∀ p, (slot p).1 = true)

lemma hasPacket [Fintype I] : Nonempty (Packet W) := by
  have h : Ev (∃ e : Port I → NoiseSlot, Encodes W N e ∧ ∀ p, (e p).1 = true) := by
    filter_upwards [Freq.huge.const_lt 3, Freq.huge.const_lt (Fintype.card I)] with _ hr hcard
    have hr₀ : 0 < N := by rarith [hr]
    let D := freqBall 3 (2*N)
    let d := ⌈N^12⌉₊ + 1
    have small : Fintype.card (↥D × I) ≤ Fintype.card (Fin d) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
      calc
        _ ≤ (2*N+1)^3 * N := mul_le_mul (card_freqBall_le (by positivity)) hcard.le
          (by positivity) (by positivity)
        _ ≤ (N^2)^3 * N := by
          gcongr
          rarith [mul_le_mul_of_nonneg_right hr.le hr₀.le, hr]
        _ ≤ N^12 := by
          rw [← pow_mul, ← pow_succ]
          exact pow_le_pow_right₀ (by rarith [hr]) (by decide)
        _ ≤ _ := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right ..))
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le small
    refine ⟨fun p => (true, if hp : p.1 ∈ D then enc (⟨p.1,hp⟩,p.2) else 0),
      ?_, fun _ => rfl⟩
    have incl (p) (hp : note W N p ≠ 0) : p.1 ∈ D :=
      mem_freqBall.mpr ((norm_le_eucl _).trans (vol_band hr₀ (note_vol hp)).2)
    intro p hp t ht he
    simp only [incl p hp, incl t ht, dite_eq_left, Prod.mk.injEq] at he
    exact congrArg (fun a : ↥D × I => ((a.1 : Λ 3), a.2)) (enc.injective he.2)
  obtain ⟨e,h⟩ := ev_exists'.mp h
  exact ⟨⟨e, h.mono And.left, h.mono And.right⟩⟩

namespace Packet

variable (w : Packet W)

def freshA : Family (NoiseSlot → FSeq 3 I) := code W N w.slot

def fill : Family (Blocks I NoiseSlot → Blocks I NoiseSlot) :=
  fun f => Blocks.mk (fun i => f .a i + w.freshA i) (f .z) (f .h1) (f .h3) (f .v1) (f .v3)
    (f .w1) (f .w3) (f .w5)

lemma fill_a [UIdx] (f) : w.fill f .a =
    f .a + (fun i : Grade.a.lbl NoiseSlot => w.freshA i) := rfl

lemma fill_ne [UIdx] (f) {b : Grade} (h : b ≠ .a) : w.fill f b = f b := by
  cases b <;> first | rfl | contradiction

variable [Kit] [Later] {P : Hy Type}

omit [Later] in
lemma sharper {f : Family (P → Blocks I NoiseSlot)} (hf : Seed f) :
    SharpProfile (fun u => w.fill (f u) .a) := by
  intro p hp x j
  obtain ⟨s,hFac,hcost⟩ := hf.sharpA p hp x j
  refine ⟨s + (2 * 18^j) * (baseFee N / wt N p ^ j), ?_, hcost.add ?_⟩
  · filter_upwards [hFac,w.enc,Freq.huge.one_lt,hp.one_le] with _ h he hN hp
    have k := Kit.fac_push x h (bd_sharp he hN.le hp j)
    simp only [fill_a, Pi.add_apply, map_add]
    exact k
  · fgrow []

omit [Kit] [Later] in
lemma off {p : Hy ℝ} (hp : Dyad p) (ha : ¬ Grade.a.ActiveDyad p) :
    Ev (∀ κ, lpBand p (w.freshA κ) = 0) := by
  have ho : Ev (p ∉ Set.Icc (N/9) (9*N)) := by
    apply ev_not.mpr
    intro h
    have h₁ := h.mono fun h => h.1
    have h₂ := h.mono fun h => h.2
    apply ha
    change N ≲ₛ p ∧ p ≲ₛ N
    constructor <;> fgrow [h₁,h₂]
  filter_upwards [ho,hp.one_le,Freq.huge.one_lt] with _ ho hp hN κ
  exact off_band hN.le hp ho κ

lemma softer {f : Family (P → Blocks I NoiseSlot)} (hf : Seed f) :
    SoftProfile .a (fun u => w.fill (f u) .a) where
  tail p hp ha u k := by
    apply ((hf.soft .a).tail p hp ha u k).congr
    filter_upwards [w.off hp ha] with _ ho
    rw [fill_a, Pi.add_apply, map_add, ho, add_zero]
  cost p m x hp hn := by
    change Bool at m
    change m ≠ x at hn
    have hm : m = !x := by cases m <;> cases x <;> first | rfl | contradiction
    subst m
    have h := GBound.mono (w.sharper hf p hp x 0) sharp_le
    simp only [pow_zero, div_one] at h
    exact h

theorem seed {f : Family (P → Blocks I NoiseSlot)} (hf : Seed f) :
    Seed (fun u => w.fill (f u)) where
  real := by
    filter_upwards [hf.real] with _ h u b
    by_cases hb : b = .a
    · subst b
      intro i
      rw [fill_a, Pi.add_apply, map_add, h]
      exact congrArg (_ + ·) (real i)
    rw [w.fill_ne _ hb]
    exact h u b
  supp := by
    filter_upwards [hf.supp,Freq.huge.const_lt 10] with _ h hr u b
    by_cases hb : b = .a
    · subst b
      intro i
      rw [fill_a, Pi.add_apply]
      exact (h u _ i).add (supp hr.le i)
    rw [w.fill_ne _ hb]
    exact h u b
  soft b := by
    by_cases hb : b = .a
    · subst b
      exact w.softer hf
    exact Eq.mp (congrArg (SoftProfile b)
      (funext fun _ => funext fun _ => (w.fill_ne _ hb).symm)) (hf.soft b)
  sharpA := w.sharper hf

def plus (b : Batch I) : Batch I where
  Param := b.Param
  test := b.test
  clips u := w.fill (b.clips u)
  seed := w.seed b.seed

end Packet

def Reserved (ω : Toss) (f : Clips I) : Prop :=
  Ev (∀ κ : NoiseSlot, κ.1 = true → f .a κ = 0 ∧ hSingle ω.dice f κ = 0)

namespace Packet

variable (w : Packet W)

/-- The two relevant second moment tensors behave exactly as in independent addition. -/
lemma split {ω : Toss} {f : Clips I} (h : Reserved ω f) :
    Ev (cov N (w.fill f .a) = cov N (f .a) + cov N w.freshA ∧
      crossCov N (w.fill f .a) (hSingle ω.dice (w.fill f)) =
        crossCov N (f .a) (hSingle ω.dice f)) := by
  filter_upwards [h,w.fresh] with _ h hw
  have cross (A : NoiseSlot → FSeq 3 I) (hA : ∀ κ, κ.1 = true → A κ = 0) :
      pairing N A w.freshA = 0 ∧ pairing N w.freshA A = 0 := by
    have cases' (κ : NoiseSlot) : A κ = 0 ∨ w.freshA κ = 0 := by
      by_cases hκ : κ.1 = true
      · exact .inl (hA κ hκ)
      · exact .inr (muted fun p he => hκ (he ▸ hw p))
    constructor <;> funext p <;>
      rw [pairing_apply, Finset.sum_eq_zero, mul_zero, Pi.zero_apply] <;>
      intro κ _ <;> rcases cases' κ with h|h <;> simp [h]
  obtain ⟨h₁,h₂⟩ := cross _ fun κ hk => (h κ hk).1
  obtain ⟨g₁,g₂⟩ := cross _ fun κ hk => (h κ hk).2
  rw [fill_a, show hSingle ω.dice (w.fill f) = hSingle ω.dice f from rfl]
  simp only [cov, crossCov, map_add, LinearMap.add_apply, h₁, h₂, g₁, g₂, zero_add, add_zero,
    and_self]

variable [Fintype I]

lemma admits [Kit] [Later] {ω : Toss} {f : Clips I} (hr : Reserved ω f)
    {Q : Spect I} {b : Batch I} (h : Admits b Q ω f) :
    Admits (w.plus b) (Q + q W N) ω (w.fill f) where
  performed := by
    obtain ⟨u,hu⟩ := h.performed
    exact ⟨u, hu.mono fun hu => congrArg w.fill hu⟩
  small := h.small
  cross := PairBall.congr h.cross ((w.split hr).mono fun h => h.2.symm)
  match_ := by
    have he : Ev (cov N (f .a) - target N Q =
        cov N (w.fill f .a) - target N (Q + q W N)) := by
      filter_upwards [w.split hr, w.enc, Freq.huge.const_lt 10] with _ hs he hN
      have hcov : cov N w.freshA = target N (q W N) := covariance he hN.le
      rw [hs.1, map_add, hcov, add_sub_add_right_eq_sub]
    exact ⟨PairBd.congr h.match_.close he, h.match_.cost.congr he⟩

lemma rapid_add {Q P : Spect I} (h : RapidSym 0 Q) (k : RapidSym 0 P) :
    RapidSym 0 (Q+P) := by
  intro d
  simp only [smul_add]
  constructor
  · intro ht
    filter_upwards [(h d).periodic ht, (k d).periodic ht] with _ h k ξ
    exact (h ξ).add (k ξ)
  · intro z hz j hj
    exact ((h d).jetAt z hz j hj).add ((k d).jetAt z hz j hj)

def over (T : Tape I) : Tape I where
  run ω := w.fill (T.run ω)
  q := T.q + q W N

theorem sound [Kit] [Later] {S : Session} {T : Tape I} (h : Sound S T)
    (hr : ∀ᶠ ω in S.hp, Reserved ω (T.run ω))
    (hq : RapidSym 0 (q W N)) :
    Sound S (w.over T) where
  rapid := rapid_add h.rapid hq
  hard := by
    filter_upwards [h.hard,Freq.huge.const_lt 10] with _ h hN x ξ hξ
    change T.q _ + q W N _ = 0
    rw [h x ξ hξ, zero_add]
    exact hard hN.le hξ x
  herm := by
    filter_upwards [h.herm] with _ h z
    change (T.q z + q W N z)ᴴ = T.q z + q W N z
    rw [Matrix.conjTranspose_add, h, herm]
  reality := by
    filter_upwards [h.reality] with _ h x ξ i j
    simp only [over, Pi.add_apply, Matrix.add_apply, map_add, h x ξ, reality]
  cert := by
    obtain ⟨b,hb⟩ := h.cert
    refine ⟨w.plus b, ?_⟩
    filter_upwards [hr,hb] with _ hr hb
    exact w.admits hr hb

end Packet

namespace Packet

variable (w : Packet W)

/-- Actual white tape component in Fourier space. -/
def song (ω : Toss) : Hy (FSeq 3 I) := wick1 ω.dice w.freshA

lemma value_fill [UIdx] (ω : Toss) (f : Blocks I NoiseSlot) :
    value ω.dice (w.fill f) = value ω.dice f + w.song ω := by
  rw [value_eq, value_eq, fill_a, map_add]
  -- Move the fresh contribution to the end
  rw [add_right_comm _ (wick1 _ w.freshA),
    add_right_comm _ (wick1 _ w.freshA), add_right_comm _ (wick1 _ w.freshA),
    add_right_comm _ (wick1 _ w.freshA)]
  rfl

lemma song_off [UIdx] (ω : Toss) (i : I) (h : ∀ η, W.ρ η i = 0) :
    pr i (w.song ω) = 0 := by
  have he : (fun κ => pr i (w.freshA κ)) = 0 := by
    funext κ k
    change code W N w.slot κ (k,i) = 0
    exact off_note (by simp [note, vol, h]) κ
  calc
    _ = wick1 ω.dice (fun κ => pr i (w.freshA κ)) :=
      map_wickEval ((pr i).restrictScalars ℝ) _ _ _
    _ = 0 := by rw [he, map_zero]

end Packet

end White

/-! ## Profiles on the combined tape

Our profile labels for the original tape will be a phase bit (for the
complex law and its conjugate) and a flavor label. `extend` adds a
leading bit marking the fresh profile (true); for this profile the phase
is false for a direct response, true for its mirrored conjugate.

In this construction the fresh slots come at the end of the tape,
two slots per flavor (we'll reserve these and give them zero response
in the original profiles).
-/

namespace Duet

open Classical White

variable {I K : Type}

abbrev Tags (K : Type) := Bool × Bool × K

/-- Appending two fresh slots per label. -/
abbrev Bank (I K : Type) := I ⊕ (Bool × K)

structure Mask where
  r : V 3 → ℝ
  even (ξ) : r (-ξ) = r ξ
  band (ξ) : r ξ ≠ 0 → eucl ξ ∈ Set.Icc (1/2) 2
  bounded (ξ) : |r ξ| ≤ 1

variable (D : Mask)

def window : Window (Bank I K) where
  ρ ξ := Sum.elim (fun _ => 0) (fun _ => D.r ξ)
  even ξ i := by
    cases i
    · rfl
    · exact D.even ξ
  band ξ i := by
    cases i
    · exact fun h => (h rfl).elim
    · exact D.band ξ
  size ξ i := by
    cases i
    · exact abs_zero.trans_le zero_le_one
    · exact D.bounded ξ

lemma window_old (ξ : V 3) (i : I) :
    (window (K := K) D).ρ ξ (.inl i) = 0 := rfl

/-- White profile weight `r²/(2 cell)`. -/
def weight (p : Spot (Bool × K)) : ℝ := D.r p.η ^ 2 / (2 * cell)

lemma band_of_weight {p : Spot (Bool × K)} (h : weight D p ≠ 0) :
    eucl p.η ∈ Set.Icc (1/2) 2 :=
  D.band _ fun he => h (by simp [weight, he])

/-- Empirical phase response; the first slot in a pair responds by 1,
the second by ±i. -/
def val (m t : Bool) : ℂ := if t then (if m then -ii else ii) else 1

lemma gram (s t : Bool) :
    ∑ m, val m s * conj (val m t) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> simp only [Fintype.sum_bool, val, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, map_one, map_neg, Complex.conj_I, neg_mul, mul_neg,
    Complex.I_mul_I, one_mul, mul_one, neg_neg, neg_add_cancel, add_neg_cancel,
    one_add_one_eq_two]

def voice (p : Spot (Bool × K)) : Bank I K → ℂ
  | .inl _ => 0
  | .inr (t,k) => if p.label.2 = k then val p.label.1 t else 0

lemma cell_ne : (cell : ℂ) ≠ 0 := by
  have h : cell ≠ 0 := by unfold cell; positivity
  exact_mod_cast h

lemma white_fan [Fintype K] (x η : V 3) {n : ℝ} (hn : n ≠ 0) :
    q (window (I := I) (K := K) D) n (x,n • η) = fan (weight D) voice x η := by
  ext i j
  simp only [q, vol, Matrix.of_apply, inv_smul_smul₀ hn, fan]
  rcases i with i|⟨s,k⟩
  · simp only [window_old, Complex.ofReal_zero, sq, voice, zero_mul,
      mul_zero, Finset.sum_const_zero, ite_self]
  rcases j with j|⟨t,l⟩
  · rw [ite_eq_right (by intro h; cases h)]
    simp only [voice, map_zero, mul_zero, Finset.sum_const_zero]
  rw [Fintype.sum_prod_type]
  simp only [voice, weight, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : k = l
  · subst l
    simp only [Sum.inr.injEq, Prod.mk.injEq, and_true, ↓reduceIte, ← Finset.mul_sum,
      gram, window, Sum.elim_inr]
    split
    · push_cast
      rw [mul_comm (_ / _), ← mul_assoc, mul_comm _ 2,
        mul_div_cancel₀ _ (mul_ne_zero (by norm_num) cell_ne)]
    · rw [mul_zero, mul_zero]
  · rw [ite_eq_right (by intro he; exact h (congrArg Prod.snd (Sum.inr.inj he)))]
    simp only [ite_eq_right h, map_zero, mul_zero, Finset.sum_const_zero]

/-- Function on a pair of groups of labels. -/
def join {E : Type} (f g : Spot (Bool × K) → E) : Spot (Tags K) → E
  | ⟨x,η,false,m,l⟩ => f ⟨x,η,m,l⟩
  | ⟨x,η,true,m,l⟩ => g ⟨x,η,m,l⟩

lemma fan_join [Fintype K] (x η : V 3) (w z : Spot (Bool × K) → ℝ)
    (a b : Spot (Bool × K) → I → ℂ) :
    fan (join w z) (join a b) x η = fan w a x η + fan z b x η := by
  ext i j
  simp only [fan, Matrix.of_apply, Matrix.add_apply, ← mul_add]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

section

variable [Fintype K] [Fintype I] [Freq] {S : Session} {c : Codec S}

/-- Use an original film, a fresh packet, and a proof that the combined tape
is sound (see `Packet.sound`), to define the combined film. -/
def extend (F : Film c (Bank I K) (Bool × K)) (w : Packet (window D))
    (h : Sound S (w.over F.tape)) :
    Film c (Bank I K) (Tags K) where
  tape := w.over F.tape
  good := h
  w := join F.w (weight D)
  v := join F.v voice
  const_macro := F.const_macro
  spec := by
    filter_upwards [F.spec, Freq.huge.one_lt] with _ hF hN x η
    simp only [Packet.over, Pi.add_apply, hF, fan_join,
      white_fan _ _ _ (one_pos.trans hN).ne']
  far := by
    filter_upwards [F.far, Freq.huge.const_lt 4] with _ hF hN ⟨x,η,b,m,l⟩
    cases b
    · exact hF ⟨x,η,m,l⟩
    intro hw
    have hη : 1/2 ≤ eucl η := (band_of_weight D (p := ⟨x,η,m,l⟩) hw).1
    constructor
    · intro he; rw [show η = 0 from he] at hη; norm_num [eucl] at hη
    · rw [eucl_smul, abs_of_pos (by rarith [hN])]
      exact le_trans (by norm_num) (mul_le_mul hN.le hη (by norm_num) (by rarith [hN]))

end

/-! ## Playing through the fresh coordinates

Here `notes` consists of the *signals* in the two fresh slots per flavor.
To be in tune on a given film means to read exactly the empirical phase
value `val` on the fresh profile, and zero on the other profiles. For
example, this is automatic taking the actual tape coordinates on an
`extend` where the added slots give zero response on original profiles.
We don't require `notes` to be this literally: in particular we want
to use the same notes across several films.
-/

/-- Evaluation probe. -/
def probe (l : K) (t : Bool) : Spot (Tags K) → ℂ :=
  join 0 fun p => if p.label.2 = l then val p.label.1 t else 0

variable [Freq] {S : Session} {c : Codec S} [Fintype I] [Fintype K]

def Tune (F : Film c I (Tags K)) (notes : K → Bool → Shot ℝ) : Prop :=
  ∀ l t, F.See (notes l t) (fun p => (probe l t p).re) (fun p => (probe l t p).im)

/-- Evaluate a symbol at actual frequency on the fresh direct profile;
on the fresh mirror profile return instead its conjugate at the mirror
frequency. Return zero on the original profiles. -/
def reply (d : Hy (K → Out)) : Amp (Tags K) ℂ :=
  join 0 fun p => if p.label.1 then conj (d p.label.2 (p.x,-(N • p.η)))
                  else d p.label.2 (p.x,N • p.η)

/-- Split a complex symbol into real-field-compatible symbols for the
two slots. -/
def split (d : Out) (t : Bool) : Out :=
  fun z => if t then ii / 2 * (conj (d (z.1,-z.2)) - d z)
           else (d z + conj (d (z.1,-z.2))) / 2

omit [Freq] in
lemma split_reality (d : Out) (t : Bool) (x ξ : V 3) :
    split d t (x,-ξ) = conj (split d t (x,ξ)) := by
  cases t <;> simp only [split, Bool.false_eq_true, ↓reduceIte,
    map_mul, map_div₀, map_add, map_sub, map_ofNat, Complex.conj_I,
    neg_neg, starRingEnd_self_apply]
  · rw [add_comm]
  · rw [neg_div, neg_mul, ← mul_neg, neg_sub]

omit [Freq] in
lemma split_replies (d : Out) (x ξ : V 3) (m : Bool) :
    ∑ t, split d t (x,ξ) * val m t =
      if m then conj (d (x,-ξ)) else d (x,ξ) := by
  cases m <;> simp only [Fintype.sum_bool, split, val, Bool.false_eq_true, ↓reduceIte]
  · linear_combination
      (conj (d (x,-ξ)) - d (x,ξ)) / 2 * Complex.I_mul_I
  · linear_combination
      (d (x,ξ) - conj (d (x,-ξ))) / 2 * Complex.I_mul_I

lemma sum_reply [UIdx] (d : Hy (K → Out)) (p : Spot (Tags K)) :
    ∑ l, ∑ t, split (d l) t (p.x,N • p.η) * probe l t p = reply d p := by
  rcases p with ⟨x,η,b,m,k⟩
  cases b
  · simp [probe, reply, join]
  rw [Finset.sum_comm]
  simp only [probe, reply, join, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  exact split_replies ..

def play (c : Codec S) (notes : K → Bool → Shot ℝ) (d : Hy (K → Out)) : Shot ℝ :=
  fun ω => ∑ l, ∑ t, c.emit (split (d l) t) (notes l t) ω

variable {F : Film c I (Tags K)} {notes : K → Bool → Shot ℝ}

omit [Freq] in
lemma reim (z : ℂ) : z.re + ii * z.im = z := by rw [mul_comm, Complex.re_add_im]

lemma Tune.play (h : Tune F notes) {d : Hy (K → Out)}
    (hd : ∀ l t, Symb sharp 1 0 0 (split (d l) t)) :
    F.See (Duet.play c notes d) (fun p => (reply d p).re) (fun p => (reply d p).im) := by
  let a (l) (t) : Amp (Tags K) ℂ := fun p => split (d l) t (p.x,N • p.η) * probe l t p
  have hp (l) (t) :
      F.See (c.emit (split (d l) t) (notes l t))
        (fun p => (a l t p).re) (fun p => (a l t p).im) :=
    (h l t).emit ⟨hd l t, .of_forall (split_reality _ _)⟩
      (.of_forall fun _ _ => by rw [reim, reim])
  refine (Film.See.sum (t := .univ) fun l _ =>
    Film.See.sum (t := .univ) fun t _ => hp l t).congr
    (always fun _ _ => rfl) (.of_forall fun p _ => ?_)
  simp only [← sum_reply, Complex.re_sum, Complex.im_sum, Finset.sum_apply, a, and_self]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Score (K E : Type) := Hy (K → PS 3 → E)

/-- Real part of the vector-valued response. -/
def direct (a : Score K E) : Amp (Tags K) E :=
  join 0 fun p => if p.label.1 then a p.label.2 (p.x,-(N • p.η))
                  else a p.label.2 (p.x,N • p.η)

/-- Imaginary part of the vector-valued response. -/
def echo (a : Score K E) : Amp (Tags K) E :=
  join 0 fun p => if p.label.1 then -a p.label.2 (p.x,-(N • p.η))
                  else a p.label.2 (p.x,N • p.η)

def note (a b : Score K E) (L : E →L[ℝ] ℝ) : Hy (K → Out) :=
  fun k z => L (a k z) + ii * L (b k z)

def Playable (a b : Score K E) : Prop :=
  ∀ L k t, Symb sharp 1 0 0 (split (note a b L k) t)

variable {a b : Score K E}

omit [Fintype K] in
lemma reply_note [UIdx] (L : E →L[ℝ] ℝ) (p : Spot (Tags K)) :
    (reply (note a b L) p).re = L (direct a p) ∧
      (reply (note a b L) p).im = L (echo b p) := by
  rcases p with ⟨x,η,f,m,l⟩
  cases f
  · simp [reply, direct, echo, join]
  cases m <;> simp [reply, direct, echo, join, note]

variable [FiniteDimensional ℝ E]

def perform (c : Codec S) (notes : K → Bool → Shot ℝ) (a b : Score K E) : Shot E :=
  fun ω => ∑ i, Film.put E i ∘ play c notes (note a b (Film.get E i)) ω

theorem Tune.perform (h : Tune F notes) (hd : Playable a b) :
    F.Ray (Duet.perform c notes a b) (direct a) (echo b) := by
  have hr (L : E →L[ℝ] ℝ) :
      F.Ray (Duet.play c notes (note a b L)) (L ∘ direct a) (L ∘ echo b) :=
    (h.play (hd L)).ray.change_amp (.of_forall fun p _ => reply_note L p)
  refine (Film.Ray.sum (t := .univ) fun i _ => (hr (Film.get E i)).map (Film.put E i)).congr
    (always fun _ _ => rfl) (.of_forall fun _ _ => ⟨?_,?_⟩)
  all_goals rw [Finset.sum_apply]; exact Film.restore ..

end

end Duet

/-!
# Smooth symbol assembly for profiles

For constructing operators (`Gate` and `Duet.perform`) acting by specific
profile formulas, all we really need are smooth bounds on frequency
rings away from zero, or even on the sphere for homogeneous formulas.
Here are techniques going from such formulas (built from smooth
operations and the macro fields) to usable symbols. All derivative
bounds are sharp.
-/

open scoped ContDiff

lemma rad_eq (ξ : V 3) : rad ξ = eucl ξ := by
  simp only [rad, dotProduct, eucl, sq]

abbrev Beat (E : Type) := Hy (PS 3 → E)

variable {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth through a frequency ring. -/
structure Drum (D : Set (V 3)) (a : Beat E) : Prop where
  per : Ev (∀ ξ ∈ D, TPer (fun x => a (x,ξ)))
  jet (z : Hy (PS 3)) : Ev (z.2 ∈ D) → AllJetAt sharp 1 a z

def rim : Set (V 3) := {ξ | rad ξ = 1}
def ring : Set (V 3) := {ξ | rad ξ ∈ Set.Icc (1/2) 2}

lemma compact_ring : IsCompact ring :=
  (isCompact_rad_le 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) fun _ h => h.2

lemma rim_sub : rim ⊆ ring := by
  intro ξ h
  change rad ξ = 1 at h
  exact ⟨by rarith [h], by rarith [h]⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Drum

variable {D D' : Set (V 3)} {a a' : Beat E} {b : Beat G}

lemma mono (h : Drum D a) (hm : D' ⊆ D) : Drum D' a where
  per := h.per.mono fun h _ hξ => h _ (hm hξ)
  jet z hz := h.jet z (hz.mono fun h => hm h)

lemma congr (h : Drum D a) (he : Ev (a = a')) : Drum D a' where
  per := by filter_upwards [h.per,he] with _ h he using he ▸ h
  jet z hz := (h.jet z hz).congr (he.mono fun he => he ▸ .refl _ _)

lemma zero : Drum (E := E) D 0 :=
  ⟨.of_forall fun _ _ _ _ => rfl, fun _ _ => .zero⟩

lemma const (e : E) : Drum D (fun _ => e) :=
  ⟨.of_forall fun _ _ _ _ => rfl, fun _ _ => .const (.const _)⟩

lemma add (h : Drum D a) (k : Drum D a') : Drum D (a+a') where
  per := by
    filter_upwards [h.per,k.per] with _ h k ξ hξ using (h ξ hξ).add (k ξ hξ)
  jet z hz := (h.jet z hz).add (k.jet z hz)

lemma prod (h : Drum D a) (k : Drum D b) : Drum D (fun z => (a z,b z)) where
  per := by
    filter_upwards [h.per,k.per] with _ h k ξ hξ x m using Prod.ext (h ξ hξ x m) (k ξ hξ x m)
  jet z hz := (h.jet z hz).prodMk (k.jet z hz)

lemma map (h : Drum D a) (L : E →L[ℝ] G) : Drum D (fun z => L (a z)) where
  per := h.per.mono fun h ξ hξ x m => congrArg _ (h ξ hξ x m)
  jet z hz := (h.jet z hz).map L

lemma clm {b : Beat (E →L[ℝ] G)} (k : Drum D b) (h : Drum D a) :
    Drum D (fun z => b z (a z)) where
  per := by
    filter_upwards [h.per,k.per] with _ h k ξ hξ x m
    dsimp only
    rw [show a (x + grid m,ξ) = _ from h ξ hξ x m,
      show b (x + grid m,ξ) = _ from k ξ hξ x m]
  jet z hz := by
    simpa only [mul_one] using (k.jet z hz).clm_apply (h.jet z hz)

lemma bilin (h : Drum D a) (k : Drum D b) (L : E →L[ℝ] G →L[ℝ] H) :
    Drum D (fun z => L (a z) (b z)) :=
  (h.map L).clm k

lemma then_jet (h : Drum D a) {f : Hy (E → G)}
    (hf : ∀ z : Hy (PS 3), Ev (z.2 ∈ D) → AllJetAt sharp 1 f (a z)) :
    Drum D (fun z => f (a z)) where
  per := h.per.mono fun h ξ hξ x m => congrArg _ (h ξ hξ x m)
  jet z hz := (h.jet z hz).comp_left (hf z hz)

lemma then_smooth (h : Drum D a) {s : Set E} {f : E → G}
    (hf : ∀ y ∈ s, ContDiffAt ℝ ∞ f y)
    (ha : ∀ z : Hy (PS 3), Ev (z.2 ∈ D) → Halo 2 s (a z)) :
    Drum D (fun z => f (a z)) :=
  h.then_jet (fun z hz => (ha z hz).allJetAt hf)

lemma smooth [FiniteDimensional ℝ E] (h : Drum D a) {f : E → G}
    (hf : ContDiff ℝ ∞ f) :
    Drum D (fun z => f (a z)) :=
  h.then_smooth (fun _ _ => hf.contDiffAt) (fun z hz => Halo.univ_of_norm (h.jet z hz).val)

/-- Identity variation is anchored with jet size 1. -/
lemma id_inc (x : Hy E) : AllJetAt sharp 1 (fun y => y - x) x :=
  (AllJetAt.comp_add_left (-x) (.id (by
    simp only [neg_add_cancel, norm_zero]; exact .const _))).congr
      (.of_forall (.of_forall fun _ => by dsimp only; rw [sub_eq_add_neg, add_comm]))

lemma preLIN {L : E →L[ℝ] G} {f : Hy (G → H)} {x : Hy E}
    (h : AllJetAt sharp 1 f (L x)) :
    AllJetAt sharp 1 (fun y => f (L y)) x :=
  h.comp_centered (((id_inc x).map L).congr
    (.of_forall (.of_forall fun _ => (map_sub L _ _).symm)))

lemma inSpace {u : Stage E} (hp : Ev (TPer u)) (h : ∀ x : Hy (V 3), AllJetAt sharp 1 u x) :
    Drum D (fun z => u z.1) where
  per := hp.mono fun h _ _ => h
  jet z _ := preLIN (x := z) (L := .fst ℝ (V 3) (V 3)) (f := u) (h _)

lemma inFreq {u : Stage E}
    (h : ∀ ξ : Hy (V 3), Ev (ξ ∈ D) → AllJetAt sharp 1 u ξ) :
    Drum D (fun z => u z.2) where
  per := .of_forall fun _ _ _ _ => rfl
  jet z hz := preLIN (x := z) (L := .snd ℝ (V 3) (V 3)) (f := u) (h _ hz)

lemma freq (hD : IsCompact D) {f : V 3 → E} (hf : ∀ ξ ∈ D, ContDiffAt ℝ ∞ f ξ) :
    Drum D (fun z => f z.2) :=
  inFreq fun _ hz => (Halo.of_isCompact hD hz).allJetAt hf

lemma snd (hD : IsCompact D) : Drum D (fun z => z.2) :=
  freq (f := id) hD fun _ _ => contDiffAt_id

lemma reverse (h : Drum ring a) : Drum ring (fun z => a (z.1,-z.2)) := by
  have hr {ξ} (hξ : ξ ∈ ring) : -ξ ∈ ring := by
    change rad (-ξ) ∈ Set.Icc (1/2) 2
    rw [rad_neg]
    exact hξ
  constructor
  · exact h.per.mono fun h _ hξ => h _ (hr hξ)
  · intro z hz
    let L : PS 3 →L[ℝ] PS 3 :=
      (ContinuousLinearMap.fst ℝ (V 3) (V 3)).prod (-.snd ℝ (V 3) (V 3))
    exact preLIN (x := z) (L := L) (f := a) (h.jet (L z) (hz.mono fun h => hr h))

lemma preFreq (h : Drum D a) {f : Stage (V 3)} (hf : Drum D' (fun z => f z.2))
    (hm : Ev (Set.MapsTo f D' D)) :
    Drum D' (fun z => a (z.1,f z.2)) where
  per := by filter_upwards [h.per,hm] with _ h hm _ hξ using h _ (hm hξ)
  jet z hz := by
    refine (h.jet (z.1,f z.2) (by
      filter_upwards [hz,hm] with _ hz hm using hm hz)).comp_centered
        (f := fun z : PS 3 => (z.1,f z.2)) ?_
    have hj := hf.jet z hz
    exact (id_inc z).fst.prodMk (hj.sub (.const hj.val))

lemma ring_ne {ξ} (hξ : ξ ∈ ring) : ξ ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hξ.1)

lemma circle (h : Drum rim a) : Drum ring (fun z => a (z.1,dir z.2)) :=
  h.preFreq (f := dir)
    (freq compact_ring fun _ hξ => contDiffAt_dir (ring_ne hξ))
    (.of_forall fun hξ => rad_dir (ring_ne hξ))

end Drum

/-! ## Symbol supported on a ring -/

structure Barrel (a : Beat E) : Prop extends Drum ring a where
  off : Ev (∀ x ξ, ξ ∉ ring → a (x,ξ) = 0)

namespace Barrel

variable {a : Beat E}

lemma zero : Barrel (E := E) 0 :=
  ⟨.zero, .of_forall fun _ _ _ => rfl⟩

lemma prod {b : Beat G} (h : Barrel a) (k : Barrel b) :
    Barrel (fun z => (a z,b z)) where
  toDrum := h.toDrum.prod k.toDrum
  off := by
    filter_upwards [h.off,k.off] with _ h k x ξ hξ using Prod.ext (h x ξ hξ) (k x ξ hξ)

lemma map (h : Barrel a) (L : E →L[ℝ] G) : Barrel (fun z => L (a z)) where
  toDrum := h.toDrum.map L
  off := by filter_upwards [h.off] with _ h x ξ hξ; rw [h x ξ hξ, map_zero]

lemma smooth [FiniteDimensional ℝ E] (h : Barrel a) {f : E → G}
    (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) : Barrel (fun z => f (a z)) where
  toDrum := h.toDrum.smooth hf
  off := by filter_upwards [h.off] with _ h x ξ hξ; rw [h x ξ hξ, hz]

lemma reverse (h : Barrel a) : Barrel (fun z => a (z.1,-z.2)) where
  toDrum := h.toDrum.reverse
  off := by
    filter_upwards [h.off] with _ h x ξ hξ
    refine h x (-ξ) ?_
    change rad (-ξ) ∉ Set.Icc (1/2) 2
    rw [rad_neg]
    exact hξ

lemma smul {b : Beat ℝ} (h : Barrel b) (k : Drum ring a) :
    Barrel (fun z => b z • a z) where
  toDrum := h.toDrum.bilin k (ContinuousLinearMap.lsmul ℝ ℝ)
  off := by filter_upwards [h.off] with _ h x ξ hξ; rw [h x ξ hξ, zero_smul]

lemma full (h : Barrel a) : Drum Set.univ a where
  per := by
    filter_upwards [h.per,h.off] with _ hp ho ξ _
    by_cases hξ : ξ ∈ ring
    · exact hp ξ hξ
    · intro x m; dsimp only; rw [ho _ _ hξ, ho _ _ hξ]
  jet z _ := by
    by_cases hz : Ev (z.2 ∈ ring)
    · exact h.jet z hz
    refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hz,h.off] with _ hz h
    exact Filter.Eventually.mono (p := fun y : PS 3 => y.2 ∈ ringᶜ) ((continuous_snd.tendsto z)
      (compact_ring.isClosed.isOpen_compl.mem_nhds hz)) fun y hy => h y.1 y.2 hy

end Barrel

lemma zoom_zero (z : PS 3) : symZoom 1 0 z 0 = z := by
  simp only [symZoom, zoom, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]

lemma zoom_cont (z : PS 3) : Continuous (symZoom 1 0 z) := by
  unfold symZoom zoom
  fun_prop

def tune (r : ℝ) (z : PS 3) : PS 3 := (z.1, r • z.2)

lemma zoom_tune {a : Beat E} {r : Hy ℝ} {z : Hy (PS 3)}
    (hr : r * brk z.2 ≲[sharp] 1)
    (h : AllJetAt sharp 1 a (tune r z)) :
    AllJetAt sharp 1 (fun y => a (tune r (symZoom 1 0 z y))) 0 := by
  refine (h.congr_point (.of_forall ?_)).comp_centered
    (f := fun y => tune r (symZoom 1 0 z y)) ?_
  · intro; rw [zoom_zero]
  have hi : AllJetAt sharp 1 (fun y : PS 3 => y) 0 := .id (.const _)
  have hs := hi.snd.const_smul hr
  simp only [one_mul] at hs
  refine (hi.fst.prodMk hs).congr (.of_forall (.of_forall fun y => ?_))
  dsimp only
  rw [zoom_zero]
  simp only [symZoom, zoom, tune, neg_zero, Real.rpow_zero, one_smul,
    Real.rpow_one, Prod.mk_sub_mk, add_sub_cancel_left, smul_add, smul_smul]

section
variable [Freq]

lemma tuned_ring {ξ : Hy (V 3)} (hξ : Ev (N⁻¹ • ξ ∈ ring)) (d : ℝ) :
    (N⁻¹ * brk ξ ≲[sharp] 1) ∧ N ^ d ≲[sharp] brk ξ ^ d := by
  have h : Ev (N * (1/2) ≤ brk ξ ∧ brk ξ ≤ N * 3) := by
    filter_upwards [hξ,Freq.huge.one_lt] with _ hξ hN
    have hh : 0 < N := one_pos.trans hN
    change rad _ ∈ Set.Icc (1/2) 2 at hξ
    rw [rad_smul, rad_eq, abs_of_pos (inv_pos.mpr hh)] at hξ
    refine ⟨((le_inv_mul_iff₀ hh).mp hξ.1).trans (eucl_le_brk _),
      (brk_le_one_add_eucl _).trans ?_⟩
    rarith [hN,(inv_mul_le_iff₀ hh).mp hξ.2]
  have h₁ := h.mono And.left
  have h₂ := h.mono And.right
  have hp : Ev (0 < brk ξ) := .of_forall (brk_pos _)
  constructor
  · fgrow [h₁,h₂,hp]
  · have hn : N ≐[sharp] brk ξ := by fgrow [h₁,h₂,hp]
    exact (hn.rpow sharp_powers (.const d) Freq.huge.pos hp).1

def scaled (a : Beat E) : Beat E := fun z => a (tune N⁻¹ z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma scaled_eq {a : Beat E} :
    Ev (∀ x η, scaled a (x,N • η) = a (x,η)) :=
  Freq.huge.pos.mono fun h x η => by rw [scaled,tune]; dsimp only; rw [inv_smul_smul₀ h.ne']

lemma Barrel.rapid {a : Beat E} (h : Barrel a) :
    RapidSym 0 (scaled a) := by
  intro d
  simp only [zero_add]
  constructor
  · intro _
    filter_upwards [h.full.per] with _ hp ξ x k
    exact congrArg ((N ^ d : ℝ) • ·) (hp (N⁻¹ • ξ) trivial x k)
  · intro z _ j _
    by_cases hz : Ev (N⁻¹ • z.2 ∈ ring)
    · obtain ⟨hc,hb⟩ := tuned_ring hz d
      have hj := (zoom_tune hc (h.jet (tune N⁻¹ z) hz)).const_smul hb
      simp only [mul_one] at hj
      exact hj j
    refine JetAt.zero.congr ?_
    filter_upwards [h.off,ev_not.mpr hz] with _ ho hz
    have hnear : ∀ᶠ y in 𝓝 0, N⁻¹ • (symZoom 1 0 z y).2 ∉ ring := by
      refine (((zoom_cont z).snd.const_smul (N⁻¹)).tendsto 0).eventually
        (p := fun ξ => ξ ∉ ring) ?_
      apply compact_ring.isClosed.isOpen_compl.mem_nhds
      rw [Pi.smul_apply,zoom_zero]
      exact hz
    filter_upwards [hnear] with y hy
    simp only [Pi.smul_apply, scaled, tune, ho _ _ hy, smul_zero]

lemma Barrel.symbol {a : Beat E} (h : Barrel a) :
    Symb sharp 1 0 0 (scaled a) := by
  simpa only [zero_add, Real.rpow_zero, one_smul] using h.rapid 0

end

/-! ### White packet spectrum -/

open Duet White

theorem white_rapid [Freq] {I K : Type} [Fintype I] [Fintype K] {D : Duet.Mask}
    (h : Drum ring (fun z => D.r z.2)) :
    RapidSym 0 (q (window (I := I) (K := K) D) N) := by
  classical
  have hb : Barrel (fun z => D.r z.2) :=
    ⟨h, .of_forall fun _ ξ hξ => by
      by_contra he
      apply hξ
      change rad ξ ∈ Set.Icc (1/2) 2
      rw [rad_eq]
      exact D.band ξ he⟩
  let proj : Matrix (Bank I K) (Bank I K) ℂ := Matrix.of fun i j =>
    if i = j then i.elim (fun _ => 0) (fun _ => 1) else 0
  let L : ℝ →L[ℝ] Matrix (Bank I K) (Bank I K) ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight proj
  convert ((hb.smul h).map L).rapid using 1
  funext _ z i j
  change _ = (D.r (N⁻¹ • z.2) * D.r (N⁻¹ • z.2)) • proj i j
  simp only [q, vol, proj, Matrix.of_apply, Complex.real_smul]
  split
  · cases i <;> simp only [window, Sum.elim_inl, Sum.elim_inr, Complex.ofReal_zero,
      Complex.ofReal_mul, sq, mul_zero, mul_one]
  · exact (mul_zero _).symm

/-! ### Playing through the white spectrum -/

namespace Duet

variable [Freq] {K : Type}

/-- A score with formulas given on scaled frequencies. -/
def up (a : Score K E) : Score K E :=
  fun k z => a k (tune N⁻¹ z)

omit [Freq] in
lemma barrel_note {a b : Score K E} {k : K}
    (ha : Barrel (a k)) (hb : Barrel (b k)) (L : E →L[ℝ] ℝ) :
    Barrel (note a b L k) := by
  let L₀ := Complex.ofRealCLM.comp L
  let L₁ := ii • L₀
  exact (ha.prod hb).map (L₀.coprod L₁)

omit [Freq] in
lemma barrel_split {d : Hy Out} (h : Barrel d) (t : Bool) :
    Barrel (split d t) := by
  let g : ℂ × ℂ → ℂ := fun z =>
    if t then ii / 2 * (conj z.2 - z.1) else (z.1 + conj z.2) / 2
  refine (h.prod h.reverse).smooth (f := g) ?_ ?_
  · cases t
    · exact (contDiff_fst.add (Complex.conjCLE.contDiff.comp contDiff_snd)).div_const _
    · exact contDiff_const.mul ((Complex.conjCLE.contDiff.comp contDiff_snd).sub contDiff_fst)
  · cases t <;> simp [g]

lemma playable_up {a b : Score K E} (ha : ∀ k, Barrel (a k)) (hb : ∀ k, Barrel (b k)) :
    Playable (up a) (up b) := by
  intro L k t
  convert (barrel_split (barrel_note (ha k) (hb k) L) t).symbol using 1
  funext _ z
  simp only [scaled, split, note, up, tune, smul_neg]

/-- Response with reflected frequency. -/
def again (neg : Bool) (a : Score K E) : Amp (Tags K) E :=
  join 0 fun p =>
    if p.label.1 then
      let v := a p.label.2 (p.x,-p.η)
      if neg then -v else v
    else a p.label.2 (p.x,p.η)

variable {S : Session} {c : Codec S} {I : Type} [Fintype I] [Fintype K]
  {F : Film c I (Tags K)} {notes : K → Bool → Shot ℝ}
  [FiniteDimensional ℝ E]

lemma Tune.ring {a b : Score K E} (h : Tune F notes)
    (ha : ∀ k, Barrel (a k)) (hb : ∀ k, Barrel (b k)) :
    F.Ray (Duet.perform c notes (up a) (up b)) (again false a) (again true b) := by
  refine (h.perform (playable_up ha hb)).change_amp ?_
  filter_upwards [Freq.huge.pos] with _ hN ⟨x,η,f,m,l⟩ _
  cases f
  · exact ⟨rfl,rfl⟩
  · cases m <;>
      simp only [direct, echo, up, tune, again, join, Bool.false_eq_true, ↓reduceIte,
        smul_neg, inv_smul_smul₀ hN.ne', and_self]

end Duet

/-! ## Homogeneous symbols -/

def bell (a : PS 3 → E) (z : PS 3) : E :=
  Real.smoothTransition (rad z.2 - 1) • a (z.1,dir z.2)

lemma bell_zero (a : PS 3 → E) (z : PS 3) (hz : rad z.2 ≤ 1) :
    bell a z = 0 := by
  rw [bell, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz), zero_smul]

lemma bell_top (a : PS 3 → E) (z : PS 3) (hz : 2 ≤ rad z.2) :
    bell a z = a (z.1,dir z.2) := by
  rw [bell, Real.smoothTransition.one_of_one_le (by rarith [hz]), one_smul]

namespace Drum

variable {a : Beat E} {z : Hy (PS 3)}

lemma bell_per (h : Drum rim a) : Ev (∀ ξ, TPer fun x => bell a (x,ξ)) := by
  filter_upwards [h.per] with _ h ξ x k
  dsimp only
  by_cases hξ : rad ξ ≤ 1
  · exact (bell_zero _ _ hξ).trans (bell_zero _ _ hξ).symm
  · have hξ' : ξ ≠ 0 := rad_pos_iff.mp (one_pos.trans (not_le.mp hξ))
    exact congrArg (_ • ·) (h _ (rad_dir hξ') x k)

lemma bell_ring (h : Drum rim a) : Drum ring (bell a) := by
  have hf : Drum ring (fun z => Real.smoothTransition (rad z.2 - 1)) :=
    freq compact_ring fun _ hξ => Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_rad (ring_ne hξ)).sub contDiffAt_const)
  exact hf.bilin h.circle (ContinuousLinearMap.lsmul ℝ ℝ)

lemma bell_jet (h : Drum rim a) :
    AllJetAt sharp 1 (fun y => bell a (symZoom 1 0 z y)) 0 := by
  have cht [UIdx] :
      Tendsto (fun y => rad (symZoom 1 0 z y).2) (𝓝 0) (𝓝 (rad z.2)) := by
    simpa only [Function.comp_def, zoom_zero] using
      (continuous_rad.comp (zoom_cont z).snd).tendsto 0
  by_cases hz : Ev (1 ≤ rad z.2)
  swap
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hz] with _ hz
    filter_upwards [cht.eventually (gt_mem_nhds (not_le.mp hz))] with y hy
    exact bell_zero _ _ hy.le
  have hbr : Ev (brk z.2 ≤ 1 + eucl z.2) := .of_forall (brk_le_one_add_eucl _)
  have hp : Ev (0 < brk z.2) := .of_forall (brk_pos _)
  by_cases hn : Ev (rad z.2 ≤ 2)
  · have hr : Ev ((tune 1 z).2 ∈ ring) := by
      simp only [tune, one_smul]
      filter_upwards [hz,hn] with _ hz hn using ⟨by rarith [hz],hn⟩
    have hb : 1 * brk z.2 ≲[sharp] 1 := by
      simp only [rad_eq] at hn hz
      fgrow [hn,hz,hbr,hp]
    simpa only [tune, one_smul, Prod.mk.eta] using
      zoom_tune hb (h.bell_ring.jet _ hr)
  let r : Hy ℝ := (rad z.2)⁻¹
  have hr : Ev ((tune r z).2 ∈ ring) := hz.mono fun hz =>
    rim_sub (rad_dir (rad_pos_iff.mp (one_pos.trans_le hz)))
  have hb : r * brk z.2 ≲[sharp] 1 := by
    dsimp only [r]
    simp only [← rad_eq] at hbr
    fgrow [hz,hbr,hp]
  refine (zoom_tune hb (h.circle.jet _ hr)).congr ?_
  filter_upwards [hz,ev_not.mpr hn] with _ hz hn
  have rp : 0 < r := inv_pos.mpr (one_pos.trans_le hz)
  filter_upwards [cht.eventually (lt_mem_nhds (not_le.mp hn))] with y hy
  dsimp only [tune]
  rw [dir_smul rp, bell_top _ _ hy.le]

lemma bell_symbol (h : Drum rim a) : Symb sharp 1 0 0 (bell a) where
  periodic _ := h.bell_per
  jetAt z _ j _ := by
    simpa only [Real.rpow_zero] using h.bell_jet (z := z) j

end Drum

/-! ### Operator-valued gates -/

namespace Film

/-- A two-channel symbol on the sphere. -/
structure Portal (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] where
  a : Beat (E →L[ℝ] G)
  b : Beat (E →L[ℝ] G)
  ha : Drum rim a
  hb : Drum rim b
  even : Ev (∀ x ξ, ξ ∈ rim → a (x,-ξ) = a (x,ξ))
  odd : Ev (∀ x ξ, ξ ∈ rim → b (x,-ξ) = -b (x,ξ))

namespace Portal

variable (P : Portal E G)

lemma bell_sign :
    Ev (∀ x ξ, bell P.a (x,-ξ) = bell P.a (x,ξ) ∧
      bell P.b (x,-ξ) = -bell P.b (x,ξ)) := by
  filter_upwards [P.even,P.odd] with _ he ho x ξ
  by_cases hξ : ξ = 0
  · subst ξ
    rw [neg_zero, bell_zero P.b _ (by simp), neg_zero]
    exact ⟨rfl,rfl⟩
  have hd : dir ξ ∈ rim := rad_dir hξ
  simp only [bell, rad_neg, dir_neg, he _ _ hd, ho _ _ hd, smul_neg, and_self]

def gate : Gate E G where
  re := bell P.a
  im := bell P.b
  valid v L := by
    constructor
    · let M := Complex.ofRealCLM.comp (L.comp (ContinuousLinearMap.apply ℝ G v))
      have h := (P.ha.prod P.hb).map (M.coprod (ii • M))
      convert! h.bell_symbol using 1
      funext _ z
      exact (M.coprod (ii • M)).map_smul _ (P.a (z.1,dir z.2),P.b (z.1,dir z.2))
    · filter_upwards [P.bell_sign] with _ h x ξ
      simp only [(h x ξ).1,(h x ξ).2, neg_apply, map_neg,
        Complex.ofReal_neg, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_neg, neg_mul]

end Portal

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {S : Session} {c : Codec S}
  {F : Film c I J} [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]

/-- Send through a portal. -/
lemma Ray.portal {y : Shot E} {A B : Amp J E} (h : F.Ray y A B) (P : Portal E G) :
    F.Ray (P.gate.send c y)
      (fun p => P.a (p.x,dir p.η) (A p) - P.b (p.x,dir p.η) (B p))
      (fun p => P.a (p.x,dir p.η) (B p) + P.b (p.x,dir p.η) (A p)) := by
  refine (h.send P.gate).change_amp ?_
  filter_upwards [F.far, Freq.huge.pos] with _ hf hN p hp
  have hz : 2 ≤ rad (N • p.η) := by rw [rad_eq]; exact (hf p hp).2
  simp only [Gate.rea, Gate.ima, Portal.gate, bell_top _ (p.x,N • p.η) hz, dir_smul hN, and_self]

end Film

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
