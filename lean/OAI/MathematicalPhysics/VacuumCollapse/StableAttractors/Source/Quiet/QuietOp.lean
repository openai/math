module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Songline
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The wave operator in comoving form [V] F3

Write the Taylor-weighted terms with spatial derivatives on the outside.
In particular the mixed term differentiates through the transport,
paying one derivative of the dilator.

`op_sum` writes the wave operator in comoving form (`travel` operators).
`Represents.trip` computes those operators directly on a word representation
(e.g., the emission). Carrying a note along affects only its coefficient;
spatial differentiation affects only the word; the spatial Taylor monomials
also just extend the word. Thus `expansion` reads off the new words in the
output of the wave operator, before any cancellations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Est

open Cyl ER Filter Topology Kernel Wave

def act : Mixer →ₗ[ℝ] Ten ℝ →ₗ[ℝ] Ten ℝ :=
  ((Matrix.ofLinearEquiv ℝ).trans Matrix.toLin').toLinearMap

lemma act_diag (a : ℝ) (v : Ten ℝ) : act (diag a) v = a • v := by
  change mixVector (diag a) v = a • v
  ext; simp [mixVector, diag]

lemma act_col (a : Mixer) (p : Column) (x : X 2) :
    act a (col p x) = col (mix a p) x := (col_post (act a) p x).symm

lemma sum_op {E : Type} [AddCommMonoid E] (F : Op → E) :
    ∑ o, F o = F .time2 + (∑ i, F (.mixed i)) + (∑ i, ∑ j, F (.space2 i j)) +
      F .time + (∑ i, F (.space i)) + F .value := by
  rw [← Equiv.sum_comp (proxy_equiv% Op) F]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, add_assoc]
  rfl

def transports : Op → ℕ
  | .time2 => 2
  | .mixed _ | .time => 1
  | _ => 0

section
open scoped PD
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Rates) {x : X 4} {f : X 4 → E}

def travel (o : Op) (f : X 4 → E) : X 4 → E :=
  pds (o.dx.map Fin.succ) ((carry v)^[transports o] f)

local notation "V" => dilator v (X.tail x)
local notation "B" => X.cons v.κ v.b
local notation "M" => fun i => pds [Fin.succ i, 0] f x

lemma pd_t (hf : CAt 2 f x) :
    pd 0 (carry v f) x = pds [0, 0] f x + ∑ i, V i • M i := by
  unfold carry dilator
  pdiff
  simp [X.tail, pds_cons, pd_comm 0 _ hf]

local notation "Y" => fun i j => pds [Fin.succ i, Fin.succ j] f x

lemma pd_x (hf : CAt 2 f x) (i : Fin 3) :
    pd i.succ (carry v f) x = M i + (B i • pd i.succ f x + ∑ j, V j • Y i j) := by
  unfold carry dilator; pdiff
  simp [Finset.sum_add_distrib, X.tail, pds_cons]

variable (p : WP)
local notation "D" => p.d

lemma principal (hf : CAt 2 f x) :
    carry v (carry v f) x +
      (∑ i, (-2*(D i + V i)) • pd i.succ (carry v f) x) +
      (∑ i, ∑ j, (-p.c i j + D i * V j + D j * V i + V i * V j) • Y i j) +
      (∑ i, ((2*D i + V i)*B i) • pd i.succ f x) =
    pds [0, 0] f x - p.vel f (pd 0 f) x := by
  -- Symmetrize to collect by row i
  have flip : (∑ i, ∑ j, (D j * V i) • Y i j) = ∑ i, ∑ j, (D i * V j) • Y i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (_ • ·) (pd_comm _ _ hf)
  simp only [add_smul, neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, flip]
  simp only [mul_smul (p.d _), mul_smul (dilator v _ _), ← Finset.smul_sum]
  rw [carry, pd_t v hf, WP.vel, sub_eq_add_neg]
  simp only [neg_add_rev, ← Finset.sum_neg_distrib, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [pd_x _ hf]
  simp only [pds_cons, pds_nil]
  module

end

section
variable {x : X 4} {f : TenF}

lemma lower (a : Coeff IdS) (z : Option (Fin 4) → Ten ℝ) :
    a.lower z = ∑ k, act (a.low k) (z k) := by
  funext i
  rw [Finset.sum_apply]; rfl

lemma lower_jet (a : Coeff IdS) (f : TenF) (x : X 4) (v : Rates) :
    -a.lower (jet f (pd 0 f) x) =
      -act (a.low (some 0)) (carry v f x) +
      (∑ i, (dilator v (X.tail x) i • act (a.low (some 0)) (pd i.succ f x) -
        act (a.low (some i.succ)) (pd i.succ f x))) - act (a.low none) (f x) := by
  rw [lower, Fintype.sum_option, Fin.sum_univ_succ]
  simp only [jet, Fin.cases_zero, Fin.cases_succ, carry, map_add, map_sum, map_smul,
    Finset.sum_sub_distrib]
  abel

lemma op_sum (A : LinearEq IdS) (v : Rates) (hf : CAt 2 f x) :
    op A f x =
      ∑ o, act (weightMatrix (A x) v (X.tail x) o) (travel v o f x) := by
  unfold op Coeff.acc Coeff.vel
  rw [sum_op, sub_add_eq_sub_sub, ← principal v _ hf, sub_eq_add_neg, lower_jet _ _ _ v]
  unfold weightMatrix travel
  simp only [act_diag, map_add, map_neg, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    transports, Op.dx, List.map_cons, List.map_nil,
    Function.iterate_succ_apply, Function.iterate_zero_apply,
    pds_cons, pds_nil, one_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end

/-! Transport through a word representation. -/
variable {c : Config} {v : Rates} {x : X 4} {f : Signal}

def shift (v : Rates) (w : Word) (p : Column) : Column :=
  fun i => col p (gen v (w.gain v) (Pi.single i 1))

/-- Transport a column, taking the evolution of the word's signal into account. -/
def beat (v : Rates) (w : Word) (p : ℝ → Column) (t : ℝ) : Column :=
  deriv p t + shift v w (p t)

lemma beat_reg {k : ℕ∞} (v : Rates) (w : Word) {p : ℝ → Column} {t : ℝ}
    (hp : CAt (k+1) p t) : CAt k (beat v w p) t := by
  change CAt k (fun u => _ + (fun i => applyCol (p u) (gen v (w.gain v) (Pi.single i 1)))) t
  unfold applyCol; est
  change CAt k (fun u => fderiv ℝ p u 1) t
  est

def note (p : ℝ → Column) (F : X 4 → X 2) (x : X 4) : Ten ℝ := col (p (x 0)) (F x)

lemma note_reg {k : ℕ∞} {p : ℝ → Column} (hp : CAt k p (x 0))
    {F : X 4 → X 2} (hF : CAt k F x) : CAt k (note p F) x := by
  change CAt k (fun y => applyCol (p (y 0)) (F y)) x
  unfold applyCol; est

lemma carry_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : X 4 → E) :
    carry v F x = fderiv ℝ F x (X.cons 1 (dilator v (X.tail x))) := by
  simp [carry, fderiv_eq_sum, Fin.sum_univ_succ]

/-- The germ is a sum over nodes of word signals multiplied by
columns (which can vary with time). -/
structure Represents (c : Config) (v : Rates) (f : Signal) (x : X 4)
    (w : Node c → Word) (p : Node c → ℝ → Column) (u : TenF) : Prop where
  signal : ∀ᶠ y in 𝓝 x, Signal.Law c v f y
  small : ∀ n, (w n).Small c
  eqn : u =ᶠ[𝓝 x] fun y => ∑ n, note (p n) (f (w n)) y

namespace Represents
open scoped EO
variable {w : Node c → Word} {p : Node c → ℝ → Column} {u : TenF}
    (h : Represents c v f x w p u)
include h

lemma law : Signal.Law c v f x := h.signal.self_of_nhds

lemma reg (hp : ∀ n, CAt 2 (p n) (x 0)) : CAt 2 u x := by
  have ha (n) := note_reg (hp n) (h.law.reg (h.small n))
  have hb : CAt 2 (fun y => ∑ n, note (p n) (f (w n)) y) x := by est
  exact hb.congr_of_eventuallyEq h.eqn

lemma derivative (hp : ∀ n, CAt 1 (p n) (x 0)) :
    ∀ᶠ y in 𝓝 x, ∀ z, fderiv ℝ u y z = ∑ n,
      (col (fderiv ℝ (p n) (y 0) (z 0)) (f (w n) y) +
        col (p n (y 0)) (fderiv ℝ (f (w n)) y z)) := by
  filter_upwards [h.signal, h.eqn.eventually_nhds,
    (continuous_apply (0 : Fin 4)).continuousAt.eventually (eventually_all.mpr fun n =>
      (hp n).ev (by simp))] with y hy he hp z
  have hf (n) := (hy.reg (h.small n)).lower (l := 1) (by enat_omega)
  have hd (n) := (note_reg (hp n) (hf n)).diff1
  rw [EventuallyEq.fderiv_eq he, fderiv_fun_sum (fun n _ => hd n), sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hx := Run.line y z
  have hm := run_col ((hx.eval 0).map (hp n).diff1).der (hx.map (hf n).diff1).der
  simpa only [zero_smul, add_zero] using! (hx.map (hd n)).der.unique hm

lemma space (hp : ∀ n, CAt 1 (p n) (x 0)) (i : Fin 3)
    (hs : ∀ n, Word.Small (.diff i :: w n) c) :
    Represents c v f x (fun n => .diff i :: w n) p (pd i.succ u) := by
  refine ⟨h.signal, hs, ?_⟩
  filter_upwards [h.signal, h.derivative hp] with y hy he
  rw [pd, he]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [note, ← hy.diff i (hs n)]
  simp [pd, Ne.symm (Fin.succ_ne_zero i)]

lemma time (hp : ∀ n, CAt 1 (p n) (x 0)) :
    Represents c v f x w (fun n => beat v (w n) (p n)) (carry v u) := by
  refine ⟨h.signal, h.small, ?_⟩
  filter_upwards [h.signal, h.derivative hp] with y hy he
  rw [carry_eq, he]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he (x) : col (shift v (w n) (p n (y 0))) x =
      col (p n (y 0)) (gen v ((w n).gain v) x) :=
    col_pre _ (genL ..) _
  rw [note, beat, map_add, LinearMap.add_apply, he, ← hy.transport (h.small n), carry_eq,
    X.cons_zero]
  rfl

lemma trip (hp : ∀ n, CAt 2 (p n) (x 0))
    (hs : ∀ o : Op, ∀ n, Word.Small (o.dx.map Letter.diff ++ w n) c) (o : Op) :
    Represents c v f x (fun n => o.dx.map Letter.diff ++ w n)
      (fun n => (beat v (w n))^[transports o] (p n))
      (travel v o u) := by
  have h₁ (n) := (hp n).lower (l := 1) (by enat_omega)
  have ht := h.time h₁
  have h₂ (n) := beat_reg (k := 1) v (w n) (hp n)
  have hx (i) := h.space h₁ i (hs (.space i))
  cases o with
  | time2 => exact ht.time h₂
  | mixed i => exact ht.space h₂ i (hs (.mixed i))
  | space2 i j => exact (hx j).space h₁ i (hs (.space2 i j))
  | time => exact ht
  | space i => exact hx i
  | value => exact h

end Represents

/-! Taylor expansion including the spatial multipliers in the words. -/

lemma tape_eval {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E] {D : ℕ}
    (T : Tape ι E D) (z : ι → ℝ) :
    T.eval z = ∑ w, (w.val.map z).prod • ((w.val.length.factorial : ℝ)⁻¹ • T w) := by
  let idx : (Σ k : Fin (D+1), Fin k.val → ι) → TapeIdx ι D :=
    fun ⟨k, a⟩ => ⟨List.ofFn a, by simp; omega⟩
  have h : Function.Bijective idx := by
    constructor
    · rintro ⟨k, a⟩ ⟨j, b⟩ e
      have hl : List.ofFn a = List.ofFn b := congrArg TapeIdx.val e
      obtain rfl : k = j := Fin.ext (by simpa using congrArg List.length hl)
      obtain rfl := List.ofFn_injective hl
      rfl
    · rintro ⟨w, hw⟩
      exact ⟨⟨⟨w.length, by omega⟩, w.get⟩, TapeIdx.ext (List.ofFn_get w)⟩
  unfold Tape.eval HTape.eval
  simp only [Finset.smul_sum]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_bijective idx h _ _ ?_
  rintro ⟨k, a⟩
  simp only [idx, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
  exact smul_comm _ _ _

def segmentWeight (A : LinearEq IdS) (v : Rates) (t : ℝ) (o : Op) (y : X 3) :=
  weightMatrix (A (X.cons t y)) v y o

def rem (c : Config) (A : LinearEq IdS) (v : Rates) (x : X 4) (o : Op) : Mixer :=
  segmentWeight A v (x 0) o (X.tail x) -
  (tape c.D (segmentWeight A v (x 0) o) focus).evalAt focus (X.tail x)

def piece (A : LinearEq IdS) (v : Rates) (t : ℝ) (i : Term c) :=
  taylorMatrix (slice A t) v i

lemma expand (c : Config) (A : LinearEq IdS) (v : Rates) (x : X 4) (o : Op) :
    weightMatrix (A x) v (X.tail x) o =
      rem c A v x o + ∑ w : TapeIdx (Fin 3) c.D,
        (w.val.map (X.tail x - focus)).prod • piece A v (x 0) (o, w) := by
  rw [rem, Tape.evalAt, tape_eval]
  unfold segmentWeight
  rw [X.cons_tail]
  exact (sub_add_cancel _ _).symm

def strike (o : Op) (n : Node c) : Word := o.dx.map Letter.diff ++ n.word
def ringOut (i : Term c) (n : Node c) : Word := i.word ++ n.word

lemma ring_eq (i : Term c) (n : Node c) :
    ringOut i n = i.vars.map Letter.mul ++ strike i.1 n := List.append_assoc ..

lemma cost_le (w : Word) : w.cost ≤ w.length := by
  have hi (l : Letter) : l.cost ≤ 1 := by cases l <;> simp [Letter.cost, apply_ite (· ≤ 1)]
  simpa [Word.cost] using List.sum_le_sum (l := w) (fun l _ => hi l)

lemma ring_small (hv : Good c v) (i : Term c) (n : Node c) :
    (ringOut i n).Small c := by
  have hD : 2 ≤ c.D := by have := hv.deep; have := hv.many; omega
  have hw : i.word.length ≤ c.D + 2 := by
    simpa only [Term.word, List.length_append, List.length_map] using
      add_le_add (show i.vars.length ≤ c.D from i.2.property) i.1.dx_length
  simp only [Word.Small, ringOut, Word.cost, Word.order, List.map_append, List.sum_append]
  exact ⟨(add_le_add ((cost_le _).trans hw) n.cost).trans (by omega),
    (add_le_add i.order n.order).trans (by omega)⟩

lemma strike_small (hv : Good c v) (o : Op) (n : Node c) :
    (strike o n).Small c :=
  ring_small hv (o, ⟨[], by simp⟩) n

lemma read_mul (hf : Signal.Law c v f x) (w : List (Fin 3)) (u : Word)
    (hs : Word.Small (w.map Letter.mul ++ u) c) :
    f (w.map Letter.mul ++ u) x = (w.map (X.tail x - focus)).prod • f u x := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.cons_append] at hs ⊢
    rw [hf.mul _ hs, ih, List.prod_cons, mul_smul]
    unfold Word.Small Word.cost Word.order at hs ⊢
    simp only [List.map_cons, List.sum_cons] at hs; omega

abbrev Setters (c : Config) := Node c → ℝ → Column

def hit (v : Rates) (p : Setters c) (o : Op) (n : Node c) : ℝ → Column :=
  (beat v n.word)^[transports o] (p n)

/-- Taylor remainder term (no echo on the tree). -/
def dry (A : LinearEq IdS) (v : Rates) (p : Setters c) (f : Signal)
    (x : X 4) (o : Op) (n : Node c) :=
  act (rem c A v x o) (col (hit v p o n (x 0)) (f (strike o n) x))

/-- Taylor polynomial term; may cancel with terms on other nodes. -/
def wet (A : LinearEq IdS) (v : Rates) (p : Setters c) (f : Signal)
    (x : X 4) (i : Term c) (n : Node c) :=
  act (piece A v (x 0) i) (col (hit v p i.1 n (x 0)) (f (ringOut i n) x))

lemma expansion {p : Setters c} {u : TenF}
    (h : Represents c v f x Node.word p u)
    (hp : ∀ n, CAt 2 (p n) (x 0)) (hv : Good c v) (A : LinearEq IdS) :
    op A u x =
      (∑ o, ∑ n, dry A v p f x o n) + (∑ n, ∑ i, wet A v p f x i n) := by
  have he (o : Op) : travel v o u x = ∑ n, col (hit v p o n (x 0)) (f (strike o n) x) :=
    (h.trip hp (strike_small hv) o).eqn.self_of_nhds
  rw [op_sum A v (h.reg hp)]
  simp_rw [he, map_sum, Fintype.sum_prod_type]
  conv => rhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun n _ => ?_
  rw [expand c, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, dry]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hs := ring_small hv (o, w) n
  rw [ring_eq] at hs
  rw [wet, ring_eq, read_mul h.law _ _ hs, map_smul, map_smul, map_smul]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Quiet
