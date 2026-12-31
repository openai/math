module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym

/-!
# The finite-box product in beam calculus

The generator composition in the beam stamp calculation.

* First, in namespace `Voices`: `chime`, the underlying operation
  at a pair of polar indices. Prove stability against errors and a
  local symbol formula to second order (`consistency`).
  Proof via decomposition into spatial Fourier modes (`overtone`),
  Taylor expansion and rapid decay (symbol vanishes near box edge).
* Then, for a pair of generating symbols (`Drum`), the demodulated
  product with generator scaled by `−i*ε` (`Drum.respond`). Express this in
  terms of `chime`.
* `Trio`: expansions through second order in `−i*ε` with error budget τ.
  This is a three-term approximation; depending on the budget we don't
  necessarily discriminate all three terms.
* `Guide`: hypotheses on an ideal generator and a perturbation.
  `stable` and `series` are the perturbative stability and consistency
  applied to `respond`.

Estimates are on demodulated symbols, at unit cost, i.e. every fixed
derivative controlled (up to subpower losses).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open scoped Dominance StableAttractors.Price

open Filter Topology
open scoped Accelerate FastAdditive
set_option synthInstance.maxSize 512 -- products of normed spaces

attribute [local instance] Run.curr
open Gauge Torus
open scoped ComplexConjugate
local notation "ii" => Deck.spiral

section
variable [Run] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {x : ℋ P} {r : ℋ ℝ} {f : ℋ (P → E)}

variable [Fintype ι]

omit [Run] in
private lemma eval_two (f : P → E) (y v : P) :
    (tape 2 f y).evalAt y (y+v) =
      f y + (∑ i, Axes.coord i v • pd i f y) +
      ∑ i, ∑ j, (Axes.coord i v * Axes.coord j v / 2) • pd i (pd j f) y := by
  rw [Tape.evalAt, add_sub_cancel_left, Tape.eval, Fin.sum_univ_three]
  let t := tape 2 f y
  change (t.part (show 0 ≤ 2 by decide)).eval _ + (t.part (show 1 ≤ 2 by decide)).eval _ +
    (t.part (show 2 ≤ 2 by decide)).eval _ = _
  simp only [HTape.eval_succ (n := 0), HTape.eval_succ (n := 1),
    HTape.eval_zero_degree _ _ Fin.elim0, Nat.cast_zero,
    zero_add, inv_one, one_mul, Nat.cast_one, one_add_one_eq_two, Finset.smul_sum,
    smul_smul, div_eq_inv_mul]
  rfl

/-- Taylor in a shift, with symbol estimate on the remainder. -/
lemma air_two {v : ℋ P} {a : ℋ ℝ}
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc 0 1) → Air (x+t • v) r f)
    (hv : N.g.Dom v a) :
    Air x (a^3*r) (fun y => f (y+v) -
      (f y + (∑ i, Axes.coord i v • pd i f y) +
      ∑ i, ∑ j, (Axes.coord i v * Axes.coord j v / 2) • pd i (pd j f) y)) := by
  simp only [← eval_two]
  exact sym_taylor (n := 2) (f := fun _ => f)
    (fun t ht k _ => ((hf t ht).uc k le_top).mono fun h =>
      h.chain (x := (x, x+t • v)) (f := Prod.snd) contDiffAt_snd)
    (UCAt.of_ev (Ev.all contDiffAt_id)) (Sym.const hv)
    (fun t ht w _ => ((hf t ht).word w).translate)

end

/-! ## Scalar generator formula -/

lemma spiral_dom [Run] (ε : ℋ ℝ) : N.g.Dom (ii ε) ε := by
  unfold Deck.spiral
  dominance

namespace Voices
abbrev Lat := Z 3
abbrev J := Fin 3
abbrev Box (M : ℕ) := {k // k ∈ box M}

def tail4 (d : Lat) := (wt d ^ 4)⁻¹

lemma tail_sum [Run] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι : Type} [Axes P ι] [Fintype ι]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Lat → P → E)} {x : ℋ P} {r : ℋ ℝ} (t : ℋ (Finset Lat))
    (hf : ∀ d : ℋ Lat, Ev (d ∈ t) → Air x (r * tail4 d) (f d)) :
    Air x r (fun y => ∑ d ∈ t, f d y) := by
  have hs : Summable tail4 := by
    refine (summable_wt (s := -(4 : ℝ)) (by norm_num)).congr fun d => ?_
    norm_num [tail4, Real.rpow_neg (wt_nonneg d)]
  have ht : N.g.SumDom (fun d => r * tail4 d) r := by
    constructor
    · exact Ev.all (hs.mul_left r).norm
    · simp only [norm_mul, tsum_mul_left]
      dominance only
  exact sym_finsetSum_of_sumDom (f := fun y d => f d y) t ht hf

/-! ### Overtones -/

abbrev Echo := Phase → ℂ
abbrev Row (M : ℕ) (E : Type) := Box M → X 4 → E

def horizontal (p : Phase) (y : X 3) : Phase :=
  (X.cons (p.1 0) y, p.2)

/-- The spatial Fourier mode `d`, including phase. -/
def overtone (l : Echo) (d : Lat) (p : Phase) : ℂ :=
  wave (lat d) p.1.tail * fc (fun y => l (horizontal p y)) d

def rings (l : Echo) := ∀ p, Per (fun y => l (horizontal p y))

/-- Periodic symbol of size `r`. -/
structure Rings [Run] (r : ℋ ℝ) (l : ℋ Echo) : Prop where
  per : Ev (rings l)
  air (p : ℋ Phase) : Air p r l

def test (l : Echo) (z : Phase × X 3) : ℂ :=
  l (horizontal z.1 (z.2 + z.1.1.tail))

namespace rings

lemma am {l : Echo} (h : rings l) (p : Phase) (d : Lat) :
    fc (fun y => test l (p, y)) d = overtone l d p :=
  congrFun (fc_translate (h p) p.1.tail) d

lemma test_per {l : Echo} (h : rings l) (p : Phase) : Per (fun y => test l (p, y)) := by
  intro x k
  dsimp only [test]
  rw [add_right_comm]
  exact h p _ _

lemma test_zero (l : Echo) (p : Phase) : test l (p, 0) = l p := by
  simp [test, horizontal]

end rings

namespace Rings

variable [Run] {r : ℋ ℝ} {l : ℋ Echo} (h : Rings r l)
include h

lemma test_air (z : ℋ (Phase × X 3)) :
    Air z r (test l) := by
  let L : Phase × X 3 →ₗ[ℝ] Phase :=
    { toFun := fun z => horizontal z.1 (z.2 + z.1.1.tail)
      map_add' := by intros; simp [horizontal, add_add_add_comm _ _ (X.tail _), X.cons_add]
      map_smul' := by intros; simp [horizontal, ← smul_add, X.cons_smul] }
  exact (h.air _).comp (x := z) (f := L) (Drift.id.clm L.toContinuousLinearMap).fits_one

abbrev Ax := Fin 4 ⊕ Fin 3

lemma test_air' (p : ℋ Phase) (x : ℋ (X 3)) :
    N.g.Sym ⊤ (test l) (p, x) (Sum.elim (fun _ => 1) (fun _ => 1)) r
      ((⊤ : Mask Ax).left) := by
  rw [show Sum.elim (fun _ : Ax => (1 : ℝ)) (fun _ : Fin 3 => 1) = fun _ => 1 from
    funext fun i => by cases i <;> rfl]
  exact h.test_air _

lemma test_per (p : ℋ Phase) : Ev (∀ᶠ q in 𝓝 p, Per (fun x => test l (q, x))) :=
  h.per.mono fun h => Eventually.of_forall h.test_per

lemma over (d : ℋ Lat) (n : ℕ) (p : ℋ Phase) :
    Air p (r * (wt d ^ n)⁻¹) (overtone l d) := by
  have hs := sym_param_fc 1 (Ev.all fun _ => zero_lt_one) (h.test_per p) (h.test_air' p) d n
  simp only [div_one] at hs
  exact hs.congr (h.per.mono fun h => Eventually.of_forall fun _ => (h.am _ d).symm)

lemma partial_sum (p : ℋ Phase) {t : ℋ (Finset Lat)} {b : ℋ ℝ} (hb : Ev (0 < b))
    (ht : Ev (∀ d, ‖d‖ ≤ b → d ∈ t)) :
    Air p (r * (b ^ 3)⁻¹) (fun x => l x - ∑ d ∈ t, overtone l d x) := by
  have hs := sym_partial_series 1 (Ev.all le_rfl) (h.test_per p) (h.test_air' p)
    t hb (by simpa) 0 3
  simp only [one_pow, mul_one] at hs
  change N.g.Sym _ _ _ _ _ ⊤ at hs
  have hi := hs.comp (m := ⊤) (x := p) (f := fun x => (x, 0))
    (Fits.id.prodMk (.const (d := fun _ => 1) _))
  apply hi.congr
  evt [h.per] with h
  exact Eventually.of_forall fun x => by simp [rings.test_zero, h.am]

end Rings

/-! ### Paired row -/

def shifts (M : ℕ) (k : Lat) : Finset Lat :=
  (box M).image (· - k)

lemma shift_sum {M : ℕ} {E : Type} [AddCommMonoid E] (f : Lat → E) (k : Lat) :
    ∑ d ∈ shifts M k, f d = ∑ j : Box M, f (j.val - k) := by
  rw [shifts, Finset.sum_image (fun i _ j _ hij => sub_left_inj.mp hij)]
  exact (Finset.sum_attach (box M) (fun j => f (j-k))).symm

variable {M : ℕ}

def move (k : Box M) (d : Lat) : Box M :=
  if hd : d + k.val ∈ box M then ⟨_, hd⟩ else k

lemma move_diff (k j : Box M) : move k (j.val - k.val) = j := by simp [move]

lemma diff_move {k : Box M} {d : Lat} (hd : d ∈ shifts M k) : (move k d).val - k.val = d := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  simp [move, hj]

def v (ε : ℝ) (k : Lat) := ε • lat k

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The pair of left and right samples, symmetrized. -/
def couple (ε : ℝ) (l n : Echo) (k j : Lat) (z : X 4) : ℂ :=
  (overtone l (j-k) (z, v ε k) + overtone n (j-k) (z, v ε j)) / 2

/-- Product of a row with an average of left and right spatial quantizations,
phases removed. -/
def chime (ε : ℝ) (l n : Echo) (y : Row M E) (k : Box M) (z : X 4) : E :=
  ∑ j : Box M, couple ε l n k j z • y j z

section
variable [Run]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma slice {f : ℋ (Phase → E)} {z : ℋ (X 4)} {v : ℋ (X 3)} {r : ℋ ℝ}
    (hf : Air (z, v) r f) : Air z r (fun x => f (x, v)) :=
  hf.comp (x := z) (f := fun x => (x, v)) (Drift.id.prodMk (.const v)).fits_one

lemma couple_air {l n : ℋ Echo} {r : ℋ ℝ}
    (ε : ℋ ℝ) (hl : Rings r l) (hn : Rings r n) (k j : ℋ Lat) (z : ℋ (X 4)) :
    Air z (r * tail4 (j-k)) (couple ε l n k j) := by
  have h := (slice (hl.over (j-k) 4 (z, v ε k))).add (slice (hn.over (j-k) 4 (z, v ε j)))
  exact h.clm ((ContinuousLinearMap.mul ℝ ℂ).flip (2:ℂ)⁻¹)

/-- Stability for `chime` (including derivatives). -/
lemma stability {M : ℋ ℕ} {l n : ℋ Echo} {r a : ℋ ℝ} {z : ℋ (X 4)}
    (ε : ℋ ℝ) (hl : Rings r l) (hn : Rings r n)
    {y : ℋ (Row M E)} (hy : ∀ j : ℋ (Box M), Air z a (y j)) (k : ℋ (Box M)) :
    Air z (r*a) (chime ε l n y k) := by
  have hd (d : ℋ Lat) (hd : Ev (d ∈ shifts M k)) :
      Air z (r*a*tail4 d) (fun x => couple ε l n k (move k d) x • y (move k d) x) := by
    exact ((couple_air ε hl hn k (move k d) z).smul (hy (move k d))).mono
      (Dom.of_le (by evt [hd]; rw [diff_move hd, mul_right_comm, Real.norm_eq_abs]))
  apply (tail_sum _ (f := fun d x => couple ε l n k (move k d) x • y (move k d) x) hd).repl
  evt []
  funext x
  simp only [shift_sum, move_diff, chime]

end

/-! ### Formula for the pair -/

/-- Local symbol formula for `chime` with both symbol arguments equal to `l`
(i.e., both quantizations of the same `l`), applied to a row with symbol `f`. -/
def model (ε : ℝ) (l : Echo) (f : Phase → E) (p : Phase) : E :=
  l p • f p + ii ε • m₁ l f p + (ii ε ^ 2) • m₂ l f p

section
omit [IsScalarTower ℝ ℂ E]
lemma model_add (ε : ℝ) (f : Phase → E) {p : Phase} {l m : Echo}
    (hl : CAt 4 l p) (hm : CAt 4 m p) :
    model ε (fun x => l x + m x) f p = model ε l f p + model ε m f p := by
  have h (w : List Rings.Ax) (hw : w.length ≤ 4) :
      pds w (fun x => l x + m x) p = pds w l p + pds w m p :=
    pds_add w (hl.lower (by exact_mod_cast hw)) (hm.lower (by exact_mod_cast hw))
  have cc (i) (l : Echo) : pd i l = pds [i] l := rfl
  simp (disch := simp) only [model, m₁, m₂, px, pv, cc, ← pds_append, List.cons_append,
    List.nil_append, h, add_smul, add_div, Finset.sum_add_distrib, smul_add]
  abel

lemma model_tail (ε : ℝ) (f : Phase → E) {p : Phase} {l : Echo} {v : Lat → Echo} (t : Finset Lat)
    (hl : CAt 4 l p) (hv : ∀ d, CAt 4 (v d) p) :
    model ε (fun x => l x - ∑ d ∈ t, v d x) f p +
      (∑ d ∈ t, model ε (v d) f p) = model ε l f p := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert d t hd ih =>
    rw [Finset.sum_insert hd, ← add_assoc, ← model_add ε f
      (hl.sub (ContDiffAt.sum fun d _ => hv d)) (hv d)]
    simpa only [Finset.sum_insert hd, add_comm (v d _), ← sub_sub, sub_add_cancel] using ih

end

section
open scoped Est
variable [Run] {p : ℋ Phase} {l : ℋ Echo} {f : ℋ (Phase → E)} {r ε : ℋ ℝ}

open scoped EstAuto

lemma m_air (hl : Air p r l) (hf : Air p 1 f) :
    Air p r (m₁ l f) ∧ Air p r (m₂ l f) := by
  unfold Air at *
  unfold m₁ m₂ px pv
  constructor <;> est

lemma model_air (he : N.g.Dom ε 1) (hl : Air p r l) (hf : Air p 1 f) :
    Air p r (model ε l f) := by
  obtain ⟨h1, h2⟩ := m_air hl hf
  have hs := (spiral_dom ε).trans he
  unfold Air at *
  unfold model
  est

end

/-! ### A single overtone

Algebra: `model` applied to a harmonic in space equals the pair after
replacing the velocity shifts by their Taylor coefficients.
-/

def harm (d : Lat) (l : Echo) : Prop :=
  ∀ i, px i l = fun p => (Complex.I * lat d i) * l p

lemma overtone_harm {d : Lat} {l : Echo}
    (hf : Differentiable ℝ (overtone l d)) : harm d (overtone l d) := by
  intro i
  funext p
  let L : X 3 →L[ℝ] Phase :=
    ((X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp (.inr ℝ ℝ (X 3))).prod 0
  have ax : L (axis (X 3) i) = axis Phase (.inl i.succ) := by
    refine Prod.ext (funext fun j => ?_) rfl
    change X.cons 0 _ j = axis (X 4) i.succ j
    induction j using Fin.cases <;> simp [X.cons, (Fin.succ_ne_zero i).symm]
  have pc : px i (overtone l d) p = pd i (fun x => overtone l d (L x + p)) 0 := by
    rw [pd_chain i (hf _) (L.differentiableAt.add_const _)]
    unfold px pd
    rw [fderiv_add_const, L.fderiv, ax, map_zero, zero_add]
  have eq (x : X 3) : overtone l d (L x + p) = wave (lat d) x * overtone l d p := by
    change overtone l d ((X.cons 0 x, 0) + p) = _
    simp [overtone, wave_add, horizontal, mul_assoc]
  rw [pc]
  simp_rw [eq]
  rw [pd_mul i ((contDiff_wave_right (k := 1) _).differentiable (by simp) _)
    (differentiableAt_const _), pd_wave]
  simp

abbrev Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (f : Phase → E) := ∀ p, CAt k f p

variable {d : Lat} {l : Echo}

lemma harm.deriv (h : harm d l) (hl : Regular 2 l) (j : Rings.Ax) :
    harm d (pd j l) := by
  intro i
  funext p
  rw [px, pd_comm _ _ (hl p), ← px, h i, pd_mul j (differentiableAt_const _)
    ((hl p).diff (by decide))]
  simp

lemma harm.hit (h : harm d l) (ε : ℝ) (i : J) (p : Phase) :
    ii ε * px i l p = v ε d i * l p := by
  rw [h i]
  simp only [v, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Deck.spiral]
  linear_combination (-(ε * (lat d i : ℂ) * l p)) * Complex.I_sq

lemma harm.hit₂ (h : harm d l) (hl : Regular 2 l)
    (ε : ℝ) (i j : J) (p : Phase) :
    ii ε ^ 2 * px i (px j l) p = (v ε d i : ℂ) * v ε d j * l p := by
  have hh : harm d (px j l) := h.deriv hl _
  rw [pow_two, mul_assoc, hh.hit, mul_left_comm, h.hit, mul_assoc]

/-- Second-order Taylor approximation to a shift by `u` in normalized frequency. -/
def walk (u : X 3) (f : Phase → E) (p : Phase) : E :=
  f p + (∑ i, (u i : ℂ) • pv i f p) +
    (∑ i, ∑ j, ((u i : ℂ) * u j / 2) • pv i (pv j f) p)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma next_reg {f : Phase → E} {k : ℕ∞} (hf : Regular (k+1) f) (i : J) :
    Regular k (pv i f) :=
  fun p => (hf p).pd _ le_rfl

lemma harm.model_eval (h : harm d l) (hl : Regular 4 l)
    {f : Phase → E} (hf : Regular 2 f)
    (ε : ℝ) (p : Phase) :
    model ε l f p = (2 : ℂ)⁻¹ •
      (l p • walk (v ε d) f p + walk (v ε d) (fun x => l x • f x) p) := by
  have h₀ : Regular 2 l := fun x => (hl x).lower (by decide)
  have h₁ (i) : Regular 3 (pv i l) := next_reg hl i
  have h₂ (i) : Regular 2 (pv i l) := fun x => (h₁ i x).lower (by decide)
  have h₃ (i j) : Regular 2 (pv i (pv j l)) := next_reg (h₁ j) i
  have hi (i) : harm d (pv i l) := h.deriv h₀ _
  have hij (i j) : harm d (pv i (pv j l)) := (hi j).deriv (h₂ j) _

  have ld (x) := (hl x).diff (by decide)
  have fd (x) := (hf x).diff (by decide)
  have step (j) : pv j (fun x => l x • f x) = _ :=
    funext fun x => pd_smul (Sum.inr j) (ld x) (fd x)
  unfold model walk
  rw [smul_add (l p), smul_add (l p), add_add_add_comm _ _ (_ + _) (_),
    add_add_add_comm (l p • _) _ (l p • _) _,
    smul_add, smul_add]
  congr 1
  · congr 1
    · module
    rw [m₁, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_add, smul_smul, smul_smul, ← mul_div_assoc, h.hit, (hi i).hit, step]
    unfold pv
    module
  · simp only [m₂, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_lhs =>
      simp only [smul_add, smul_smul, ← mul_div_assoc, h.hit₂ h₀,
        (hi i).hit₂ (h₂ i), (hi j).hit₂ (h₂ j), (hij i j).hit₂ (h₃ i j)]
    have dl : DifferentiableAt ℝ (pd (Sum.inr j) l) p := (h₂ j p).diff (by decide)
    have df : DifferentiableAt ℝ (pd (Sum.inr j) f) p :=
      (next_reg (k := 1) hf j p).diff le_rfl
    rw [step]
    unfold pv
    rw [pd_add _ (dl.fun_smul (fd p)) ((ld p).fun_smul df),
      pd_smul _ dl (fd p), pd_smul _ (ld p) df]
    module

lemma walk_air [Run] {f : ℋ (Phase → E)} {r : ℋ ℝ} (hf : ∀ p : ℋ Phase, Air p r f)
    (ε : ℋ ℝ) (d : ℋ Lat) (p : ℋ Phase) :
    Air p ((ε * wt d)^3 * r)
      (fun x => f (x+(0, v ε d)) - walk (v ε d) f x) := by
  have hv : N.g.Dom ((0 : X 4), v ε d) (ε * wt d) := by
    apply Dom.of_le
    evt []
    simpa [Prod.norm_def, v, norm_smul, norm_lat, abs_mul,
      abs_of_nonneg (wt_nonneg d), mul_nonneg (abs_nonneg ε) (wt_nonneg d)] using
      mul_le_mul_of_nonneg_left (norm_le_wt d) (abs_nonneg ε)
  apply (air_two (fun _ _ => hf _) hv).repl
  evt []
  funext x
  have h (a : ℝ) (x : E) : (a : ℂ) • x = a • x :=
    IsScalarTower.algebraMap_smul ℂ a x
  have h' (a b : ℝ) (x : E) : ((a : ℂ) * b / 2) • x = (a*b/2) • x := by
    rw [← h (a*b/2) x]
    push_cast
    rfl
  simp [Fintype.sum_sum_type, walk, pv, h, h']

/-! ### Consistency -/

/-- The term with shift `d`, with `l` denoting the corresponding spatial mode. -/
def strike (ε : ℝ) (d : Lat) (l : Echo) (f : Phase → E) (p : Phase) : E :=
  ((l p + l (p+(0, v ε d))) / 2) • f (p+(0, v ε d))

variable [Run]
variable {g : ℋ Echo} {f : ℋ (Phase → E)}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma ev_regular {r : ℋ ℝ} (hf : ∀ p : ℋ Phase, Air p r f) (n : ℕ) :
    Ev (Regular n f) :=
  Ev.forall_iff.mpr fun p => (hf p).uc n le_top

lemma strike_air (hg : Rings 1 g) (hf : ∀ p : ℋ Phase, Air p 1 f)
    (ε : ℋ ℝ) (d : ℋ Lat) (p : ℋ Phase) :
    Air p (ε^3 * tail4 d)
      (strike ε d (overtone g d) f - model ε (overtone g d) f) := by
  have hl := hg.over d 7
  have h1 := (hl p).smul (walk_air hf ε d p)
  have h2 := walk_air (f := fun x => overtone g d x • f x)
    (fun p => (hl p).smul (hf p)) ε d p
  have k := (h1.mono (t := ε^3 * tail4 d) (by unfold tail4; dominance only)).add
    (h2.mono (by unfold tail4; dominance only))
  have ht := (Sym.fixed (2:ℂ)⁻¹).smul k
  simp only [one_mul] at ht
  apply ht.congr
  evt [ev_regular hl 4, ev_regular hf 2] with hl hf
  have hh := overtone_harm (fun x => (hl x).diff (by norm_num))
  exact Eventually.of_forall fun x => by
    rw [Pi.sub_apply, hh.model_eval hl hf, strike]
    module

/-- Width condition at a specific slot. -/
def Fills (ε : ℝ) {M : ℕ} (k : Box M) (l : Echo) : Prop :=
  (∀ d, ‖d‖ ≤ ε⁻¹ → d ∈ shifts M k) ∨
  (∀ᶠ u in 𝓝 (v ε k), ∀ z, l (z, u) = 0)

variable {ε : ℋ ℝ} {M : ℋ ℕ} {k : ℋ (Box M)}

lemma Rings.boundary (hg : Rings 1 g) (he : Ev (0 < ε)) (hk : Ev (Fills ε k g))
    (z : ℋ (X 4)) :
    Air (z, v ε k) (ε^3) (fun p => g p - ∑ d ∈ shifts M k, overtone g d p) := by
  rcases Ev.or_iff.mp hk with hd | hd
  · simpa using hg.partial_sum (z, v ε k) (he.mono fun h => inv_pos.mpr h) hd
  apply Sym.zero.congr
  evt [hd]
  filter_upwards [continuous_snd.continuousAt.eventually hd] with ⟨x, w⟩ hw
  simp [hw, overtone, horizontal, fc]

def sample (ε : ℝ) (f : Phase → E) {M : ℕ} : Row M E := fun k z => f (z, v ε k)

/-- Error of the local symbol formula, including the effect of box truncation. -/
theorem consistency (hg : Rings 1 g) (hf : ∀ p : ℋ Phase, Air p 1 f)
    (he : Ev (0 < ε)) (hs : N.g.Dom ε 1) (hk : Ev (Fills ε k g))
    (z : ℋ (X 4)) :
    Air z (ε^3) (chime ε g g (sample ε f) k - sample ε (model ε g f) k) := by
  have hsum := tail_sum (shifts M k)
    (f := fun d => strike ε d (overtone g d) f - model ε (overtone g d) f)
    (fun d _ => strike_air hg hf ε d (z, v ε k))
  have htail := model_air hs (hg.boundary he hk z) (hf _)
  apply (slice (hsum.sub htail)).repl
  have hr : Ev (∀ d, Regular 4 (overtone g d)) :=
    Ev.forall_iff.mpr fun d => ev_regular (hg.over d 0) 4
  evt [hr, ev_regular hg.air 4] with hr hg
  funext x
  let p := (x, v ε k)
  change _ = _ - model ε g f p
  rw [← model_tail ε f (shifts M k) (hg p) (fun d => hr d p)]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  rw [sub_right_comm, ← sub_add_eq_sub_sub, shift_sum]
  rw [sub_left_inj, chime]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : p + (0, v ε (j.val - k.val)) = (x, v ε j) := by
    simp [p, v, lat_sub, smul_sub]
  rw [strike]
  change ((_ + overtone _ _ (p + _)) / _) • f (p+_) = _
  rw [eq]
  rfl

end Voices

/-! ## Polarization-valued generator

### Reduction to `chime`
-/

open Voices

/-- The two generating symbols `(Hamiltonian, spin)`. -/
abbrev Drum := Phase → ℝ × Spin
abbrev Choir (M : ℕ) (E : Type) := Slot M → X 4 → E

namespace Drum

abbrev h (A : Drum) (p : Phase) := (A p).1
abbrev r (A : Drum) (p : Phase) := (A p).2
abbrev H (A : Drum) : Echo := fun p => A.h p
abbrev K (A : Drum) (i j : Polar) : Echo := fun p => A.r p i j

variable {M : ℕ}

def drive (A : Drum) (ε : ℝ) : Gen M := gen ε A.h A.r

def ratio (A : Drum) (ε : ℝ) (i j : Slot M) (z : X 4) : ℂ :=
  ii ε * (conj (phase i z) * phase j z) * A.drive ε (z 0) i j

/-- Demodulated product with generator, scaled by ii ε. -/
def respond (A : Drum) (ε : ℝ) {E : Type} [AddCommMonoid E] [Module ℂ E]
    (y : Choir M E) : Choir M E := fun i z =>
  ∑ j : Slot M, A.ratio ε i j z • y j z

variable {A B : Drum}

def drumRaw (A : Drum) (ε : ℝ) (i j : Polar) : Echo := fun p =>
  raw ε A.h A.r p i j

def pre (A : Drum) (ε : ℝ) : Gen M :=
  spatial (row ε (raw ε A.h A.r))

lemma pre_expr (ε : ℝ) (i j : Slot M) (z : X 4) :
    conj (phase i z) * phase j z * A.pre ε (z 0) i j =
    overtone (A.drumRaw ε i.2 j.2) (k j - k i) (z, η ε i) := by
  have hx (x : X 3) : phase i (X.cons (z 0) x) = wave (lat (k i)) x := by
    simp [phase]
  dsimp only [pre, spatial, row, Pi.smul_apply, smul_eq_mul]
  simp_rw [hx, fc_wave_mul]
  rw [phase, phase, conj_wave, ← wave_add_left, overtone, lat_sub, sub_eq_add_neg (lat _),
    add_comm (lat _)]
  rfl

lemma test_cont (p : Phase) : Continuous (horizontal p) :=
  (X.continuous_cons.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const

lemma contH (ha : Continuous A) : Continuous A.H :=
  Complex.continuous_ofReal.comp ha.fst

lemma contK (ha : Continuous A) (i j) : Continuous (A.K i j) :=
  Complex.continuous_ofReal.comp
    ((continuous_apply j).comp ((continuous_apply i).comp ha.snd))

lemma raw_expr (ε : ℝ) (i j : Polar) :
    A.drumRaw ε i j = fun p =>
      (if i = j then -Complex.I / (ε : ℂ) else 0) * A.H p + A.K i j p := by
  funext p
  dsimp only [drumRaw, raw]
  split
  · rfl
  · rw [zero_mul]

lemma contRaw (ha : Continuous A) (ε : ℝ) (i j : Polar) :
    Continuous (A.drumRaw ε i j) := by
  rw [raw_expr]
  exact (continuous_const.mul (contH ha)).add (contK ha i j)

lemma over_add {l n : Echo} (hl : Continuous l) (hn : Continuous n) (d : Lat) (p : Phase) :
    overtone (fun x => l x + n x) d p = overtone l d p + overtone n d p := by
  unfold overtone
  rw [fc_add (integrable_μ (hl.comp' (test_cont p)))
    (integrable_μ (hn.comp' (test_cont p))), Pi.add_apply, mul_add]

lemma over_mul (a : ℂ) (l : Echo) (d : Lat) (p : Phase) :
    overtone (fun x => a * l x) d p = a * overtone l d p := by
  simp only [overtone, fc_const_mul, Pi.smul_apply, smul_eq_mul]
  ring

lemma over_conj {l : Echo} (hl : ∀ p, conj (l p) = l p) (k m : Lat) (p : Phase) :
    conj (overtone l (m-k) p) = overtone l (k-m) p := by
  have h := congrFun (fc_conj (fun y => l (horizontal p y))) (k-m)
  simp only [hl, conjD, neg_sub] at h
  rw [overtone, overtone, map_mul, conj_wave, ← lat_neg, neg_sub, h]

lemma over_neg (l : Echo) (d : Lat) (p : Phase) :
    overtone (-l) d p = -overtone l d p := by simp [overtone, fc_neg]

lemma spiral_conj (ε : ℝ) : conj (ii ε) = -ii ε := by simp [Deck.spiral]

def left (A : Drum) (ε : ℝ) (i j : Slot M) (z : X 4) :=
  ii ε * overtone (A.drumRaw ε i.2 j.2) (k j - k i) (z, η ε i)

lemma split (ε : ℝ) (i j : Slot M) (z : X 4) :
    A.ratio ε i j z = (A.left ε i j z + conj (A.left ε j i z)) / 2 := by
  rw [ratio, left, left, ← pre_expr, ← pre_expr]
  change ii ε * _ * ((A.pre ε (z 0) i j - conj (A.pre ε (z 0) j i))/2) = _
  simp only [map_mul, spiral_conj, starRingEnd_self_apply]
  ring

lemma left_expr (ha : Continuous A) {ε : ℝ} (he : ε ≠ 0)
    (i j : Slot M) (z : X 4) :
    A.left ε i j z =
      (if i.2 = j.2 then -overtone A.H (k j - k i) (z, η ε i) else 0) +
      ii ε * overtone (A.K i.2 j.2) (k j - k i) (z, η ε i) := by
  have hc (c : ℂ) : Continuous (fun p => c * A.H p) := continuous_const.mul (contH ha)
  rw [left, raw_expr, over_add (hc _) (contK ha _ _),
    over_mul, mul_add, ← mul_assoc]
  have h : ii ε * (-Complex.I / ε) = -1 := by
    unfold Deck.spiral
    field_simp [Complex.ofReal_ne_zero.mpr he]
    exact Complex.I_sq
  split <;> simp [h]

lemma ratio_expr (ha : Continuous A) {ε : ℝ} (he : ε ≠ 0)
    (i j : Slot M) (z : X 4) :
    A.ratio ε i j z =
      (if i.2 = j.2 then -couple ε A.H A.H (k i) (k j) z else 0) +
      ii ε * couple ε (A.K i.2 j.2) (-A.K j.2 i.2) (k i) (k j) z := by
  rw [split, left_expr ha he, left_expr ha he]
  simp only [eq_comm (a := j.2) (b := i.2)]
  have hh : ∀ p, conj (A.H p) = A.H p := by simp [H]
  have hk : ∀ p, conj (A.K j.2 i.2 p) = A.K j.2 i.2 p := by simp [K]
  split <;>
    simp only [map_add, map_neg, map_mul, map_zero, spiral_conj,
      over_conj hh, over_conj hk, couple, over_neg, η, v] <;>
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ E] in
lemma respond_expr (ha : Continuous A) {ε : ℝ} (he : ε ≠ 0)
    (y : Choir M E) (i : Slot M) (z : X 4) :
    A.respond ε y i z =
      -chime ε A.H A.H (fun j => y (j, i.2)) i.1 z +
      ii ε • ∑ j, chime ε (A.K i.2 j) (-A.K j i.2) (fun k => y (k, j)) i.1 z := by
  simp only [respond, ratio_expr ha he, k, add_smul, Finset.sum_add_distrib]
  apply congrArg₂ (·+·)
  · rw [Fintype.sum_prod_type]
    simp only [chime, ite_smul, neg_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [chime, Finset.smul_sum, smul_smul]

lemma left_add (ha : Continuous A) (hb : Continuous B) (ε : ℝ)
    (i j : Slot M) (z : X 4) :
    (A+B).left ε i j z = A.left ε i j z + B.left ε i j z := by
  have h : (A+B).drumRaw ε i.2 j.2 = fun p =>
      A.drumRaw ε i.2 j.2 p + B.drumRaw ε i.2 j.2 p := by
    rw [raw_expr, raw_expr, raw_expr]
    funext p
    simp [H, h, K, r, mul_add]
    ring
  unfold left
  rw [h, over_add (contRaw ha ..) (contRaw hb ..), mul_add]

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ E]

lemma respond_plus (ha : Continuous A) (hb : Continuous B) (ε : ℝ)
    (y : Choir M E) (i : Slot M) (z : X 4) :
    (A+B).respond ε y i z = A.respond ε y i z + B.respond ε y i z := by
  rw [respond, respond, respond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul]
  congr 1
  simp only [split, left_add ha hb, map_add]
  ring

lemma respond_add (ε : ℝ) (x y : Choir M E) (i : Slot M) (z : X 4) :
    A.respond ε (x+y) i z = A.respond ε x i z + A.respond ε y i z := by
  simp only [respond, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma respond_mul (ε : ℝ) (c : ℂ) (x : Choir M E) (i : Slot M) (z : X 4) :
    A.respond ε (c • x) i z = c • A.respond ε x i z := by
  rw [respond, respond, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

end Drum

/-! ### Truncated expansions w.r.t. −i ε -/

variable [Run]

/-- Order budget. -/
structure Tempo (ε τ : ℋ ℝ) : Prop where
  pos : Ev (0 < ε)
  small : N.g.Dom ε 1
  tail : N.g.Dom (ε^3) τ
  cost : N.g.Dom τ (ε^2)

lemma Tempo.spiral {ε τ : ℋ ℝ} (t : Tempo ε τ) : N.g.Dom (ii ε) 1 :=
  (spiral_dom ε).trans t.small

lemma Tempo.τ_soft {ε τ : ℋ ℝ} (t : Tempo ε τ) : N.g.Dom τ 1 := by
  dominance only [t.small, t.cost]

def hum {E : Type} [AddCommMonoid E] [Module ℂ E] (ε : ℝ) (a b c : E) :=
  a + ii ε • b + ii ε ^ 2 • c

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Expansion through second order in `−i*ε`: coefficients have unit-size
estimates; remainder has size `τ`. -/
structure Trio (x : ℋ P) (ε τ : ℋ ℝ) (f a b c : ℋ (P → E)) : Prop where
  ha : Air x 1 a
  hb : Air x 1 b
  hc : Air x 1 c
  err : Air x τ (fun y => f y - hum ε (a y) (b y) (c y))

namespace Trio
variable {x : ℋ P} {ε τ : ℋ ℝ} {f a b c f' a' b' c' : ℋ (P → E)}

section
omit [IsScalarTower ℝ ℂ E]

lemma germ (h : Trio x ε τ f a b c)
    (he : Ev (∀ᶠ y in 𝓝 x, f' y = f y ∧ a' y = a y ∧ b' y = b y ∧ c' y = c y)) :
    Trio x ε τ f' a' b' c' :=
  ⟨h.ha.congr (he.mono fun h => h.mono fun _ h => h.2.1),
   h.hb.congr (he.mono fun h => h.mono fun _ h => h.2.2.1),
   h.hc.congr (he.mono fun h => h.mono fun _ h => h.2.2.2),
   h.err.congr (he.mono fun h => h.mono fun y h =>
    show f' y - _ = _ by rw [h.1, h.2.1, h.2.2.1, h.2.2.2])⟩

lemma rel (h : Trio x ε τ f a b c)
    (he : Ev (∀ y, f' y = f y ∧ a' y = a y ∧ b' y = b y ∧ c' y = c y)) :
    Trio x ε τ f' a' b' c' := h.germ (he.mono fun h => Eventually.of_forall h)

lemma approx (h : Trio x ε τ f a b c) (he : Air x τ (fun y => f' y - f y)) :
    Trio x ε τ f' a b c :=
  ⟨h.ha, h.hb, h.hc, (he.add h.err).congr (Ev.all (Eventually.of_forall fun _ =>
    (sub_add_sub_cancel _ _ _).symm))⟩

lemma of_air (ha : Air x 1 a) : Trio x ε τ a a 0 0 :=
  ⟨ha, Sym.zero, Sym.zero, by
    simp only [hum, Pi.zero_apply, smul_zero, add_zero, sub_self]
    exact Sym.zero⟩

lemma add (h : Trio x ε τ f a b c) (h' : Trio x ε τ f' a' b' c') :
    Trio x ε τ (fun y => f y + f' y) (fun y => a y + a' y)
      (fun y => b y + b' y) (fun y => c y + c' y) := by
  refine ⟨h.ha.add h'.ha, h.hb.add h'.hb, h.hc.add h'.hc, (h.err.add h'.err).congr ?_⟩
  evt []
  exact Eventually.of_forall fun y => by simp only [hum, smul_add]; abel

lemma neg (h : Trio x ε τ f a b c) :
    Trio x ε τ (fun y => -f y) (fun y => -a y) (fun y => -b y) (fun y => -c y) := by
  refine ⟨h.ha.neg, h.hb.neg, h.hc.neg, h.err.neg.congr ?_⟩
  evt []
  exact Eventually.of_forall fun y => by simp only [hum, smul_neg]; abel

lemma sum {J : Type} [Fintype J] {f a b c : J → ℋ (P → E)}
    (h : ∀ j : J, Trio x ε τ (f j) (a j) (b j) (c j)) :
    Trio x ε τ (fun y => ∑ j, f j y) (fun y => ∑ j, a j y)
      (fun y => ∑ j, b j y) (fun y => ∑ j, c j y) := by
  refine ⟨Sym.sum _ (fun j _ => (h j).ha),
    Sym.sum _ (fun j _ => (h j).hb),
    Sym.sum _ (fun j _ => (h j).hc), ?_⟩
  simp only [hum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Sym.sum _ (fun j _ => (h j).err)

end

lemma mul {r : ℋ (P → ℂ)} (h : Trio x ε τ f a b c) (hr : Air x 1 r) :
    Trio x ε τ (fun y => r y • f y) (fun y => r y • a y)
      (fun y => r y • b y) (fun y => r y • c y) := by
  refine ⟨Fresh.csmul hr h.ha, Fresh.csmul hr h.hb, Fresh.csmul hr h.hc, ?_⟩
  have hs := hr.smul h.err
  simp only [one_mul] at hs
  apply hs.congr
  evt []
  exact Eventually.of_forall fun _ => by dsimp [hum]; module

lemma shift (h : Trio x ε τ f a b c) (t : Tempo ε τ) :
    Trio x ε τ (fun y => ii ε • f y) 0 a b := by
  have k := (h.mul (Sym.const t.spiral)).err
  have l := (Sym.const (((spiral_dom ε).pow 3).trans t.tail)).smul h.hc
  simp only [mul_one] at l
  refine ⟨Sym.zero, h.ha, h.hb, (k.add l).congr ?_⟩
  evt []
  exact Eventually.of_forall fun _ => by dsimp [hum]; module

lemma second (h : Trio x ε τ f a b c) (t : Tempo ε τ) :
    Air x (ε^2) (fun y => f y - (a y + ii ε • b y)) := by
  have hc := (Sym.const ((spiral_dom ε).pow 2)).smul h.hc
  simp only [mul_one] at hc
  simpa only [hum, ← sub_sub, sub_add_cancel] using! (h.err.mono t.cost).add hc

lemma first (h : Trio x ε τ f a b c) (t : Tempo ε τ) :
    Air x ε (fun y => f y - a y) := by
  have hb := (Sym.const (spiral_dom ε)).smul h.hb
  simp only [mul_one] at hb
  simpa only [← sub_sub, sub_add_cancel] using!
    ((h.second t).mono (by dominance only [t.small])).add hb

lemma whole (h : Trio x ε τ f a b c) (t : Tempo ε τ) : Air x 1 f :=
  Air.of_sub ((h.first t).mono t.small) h.ha

end Trio

end

/-! ### Generation estimates -/

/-- Spatially periodic generating symbols of size `r`. -/
def GoodDrum (r : ℋ ℝ) (A : ℋ Drum) : Prop :=
  Ev (∀ p, Per (fun x => A (horizontal p x))) ∧
  ∀ p : ℋ Phase, Air p r A

namespace GoodDrum

variable {r : ℋ ℝ} {A : ℋ Drum} (h : GoodDrum r A)
include h

lemma cont : Ev (Continuous A) := by
  evt [ev_regular h.2 0] with hh
  exact continuous_iff_continuousAt.mpr fun p => (hh p).continuousAt

lemma ham : Rings r A.H where
  per := h.1.mono fun hp p x k => congrArg (fun y => (y.1 : ℂ)) (hp p x k)
  air p := (h.2 p).fst.clm Complex.ofRealCLM

lemma spin (i j : ℋ Polar) : Rings r (A.K i j) where
  per := h.1.mono fun hp p x k => congrArg (fun y => (y.2 i j : ℂ)) (hp p x k)
  air p := ((Air.choose (h.2 p).snd i).choose j).clm Complex.ofRealCLM

lemma minus (i j : ℋ Polar) : Rings r (- A.K i j) :=
  ⟨(h.spin i j).per.mono fun h p x k => congrArg Neg.neg (h p x k),
    fun p => ((h.spin i j).air p).neg⟩

end GoodDrum

variable {M : ℋ ℕ} {ε τ : ℋ ℝ}

lemma stable_resp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {A : ℋ Drum} {r a : ℋ ℝ} {z : ℋ (X 4)} {y : ℋ (Choir M E)}
    (t : Tempo ε τ) (ha : GoodDrum r A)
    (hy : ∀ j : ℋ (Slot M), Air z a (y j)) (i : ℋ (Slot M)) :
    Air z (r*a) (A.respond ε y i) := by
  have hh := stability ε ha.ham ha.ham (y := fun k => y (k, i.2)) (fun k => hy _) i.1
  have hk := Sym.sum Finset.univ fun (j : Polar) _ =>
    stability ε (ha.spin i.2 j) (ha.minus j i.2) (y := fun k => y (k, j)) (fun k => hy _) i.1
  have hs := (Sym.const t.spiral).smul hk
  simp only [one_mul] at hs
  apply (hh.neg.add hs).congr
  evt [ha.cont, t.pos] with ha he
  exact Eventually.of_forall fun x => Drum.respond_expr ha he.ne' ..

omit [Run] in
lemma box_iff (k : Lat) (m : ℕ) : k ∈ box m ↔ ‖k‖ ≤ (m : ℝ) := by
  rw [box, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs]
  exact_mod_cast Iff.rfl

/-- Buffer from box edge. -/
def Hushed (ε : ℝ) (m : ℕ) {E : Type} [Zero E] (a : Phase → E) : Prop :=
  ∀ u : X 3, ε * m < ‖u‖+1 → ∀ z, a (z, u) = 0

omit [Run] in
lemma Hushed.fills {ε : ℝ} {m : ℕ} {g : Echo} (hg : Hushed ε m g) (he : 0 < ε)
    (k : Box m) : Fills ε k g := by
  by_cases h : ε * m < ‖v ε k‖ + 1
  · have hc : Continuous (fun w : X 3 => ‖w‖ + 1) := continuous_norm.add continuous_const
    exact .inr ((hc.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hw => hg _ hw)
  left
  intro d hd
  refine Finset.mem_image.mpr ⟨d + k.val, (box_iff _ _).mpr
    ((norm_add_le ..).trans ?_), add_sub_cancel_right _ _⟩
  rw [v, norm_smul, norm_lat, Real.norm_of_nonneg he.le] at h
  price only [he, h, hd]

def Mirror (A : Drum) := ∀ i j, -A.K j i = A.K i j

/-- Ideal generator and perturbation. -/
structure Guide (M : ℋ ℕ) (ε τ : ℋ ℝ) (A B : ℋ Drum) : Prop where
  tempo : Tempo ε τ
  ideal : GoodDrum 1 A
  skew : Ev (Mirror A)
  hush : Ev (Hushed ε M A)
  perturb : GoodDrum τ (B - A)

/-- Evaluation without phases. -/
def notes {E : Type} (ε : ℝ) (f : Polar → Phase → E) {M : ℕ} : Choir M E :=
  fun i z => f i.2 (z, η ε i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

namespace Drum
variable (A : Drum) (f : Polar → Phase → E)

/-! Coefficients in the local product formula. -/

def v0 (i : Polar) (p : Phase) : E :=
  -(A.H p • f i p)

def v1 (i : Polar) (p : Phase) : E :=
  -m₁ A.H (f i) p + ∑ j, A.K i j p • f j p

def v2 (i : Polar) (p : Phase) : E :=
  -m₂ A.H (f i) p + ∑ j, m₁ (A.K i j) (f j) p

end Drum

lemma trio_consistency (t : Tempo ε τ) {g : ℋ Echo}
    (hg : Rings 1 g) (hs : Ev (Hushed ε M g))
    {f : ℋ (Phase → E)} (hf : ∀ p : ℋ Phase, Air p 1 f)
    (z : ℋ (X 4)) (k : ℋ (Box M)) :
    Trio z ε τ (chime ε g g (sample ε f) k)
      (sample ε (fun p => g p • f p) k)
      (sample ε (m₁ g f) k) (sample ε (m₂ g f) k) := by
  have hh := hg.air (z, v ε k)
  obtain ⟨h1, h2⟩ := m_air hh (hf _)
  exact ⟨slice ((hh.smul (hf _)).mono (by dominance)), slice h1, slice h2,
    (consistency hg hf t.pos t.small
      ((hs.and t.pos).mono fun h => h.1.fills h.2 k) z).mono t.tail⟩

namespace Guide

variable {A B : ℋ Drum} (g : Guide M ε τ A B)
include g

lemma both : GoodDrum 1 B := by
  have h : GoodDrum 1 ((B - A) + A) := by
    constructor
    · evt [g.perturb.1, g.ideal.1] with ha hb
      exact fun p x k => congrArg₂ (·+·) (ha p x k) (hb p x k)
    · exact fun p => ((g.perturb.2 p).mono g.tempo.τ_soft).add (g.ideal.2 p)
  simpa using h

/-- Perturbed generator product is stable. -/
lemma stable {z : ℋ (X 4)} {y : ℋ (Choir M E)} {a : ℋ ℝ}
    (hy : ∀ j : ℋ (Slot M), Air z a (y j)) (i : ℋ (Slot M)) :
    Air z a (B.respond ε y i) :=
  (stable_resp g.tempo g.both hy i).mono (by dominance)

/-- Perturbed generator product tracks the ideal local formula through order two. -/
lemma series {f : ℋ (Polar → Phase → E)}
    (hf : ∀ (j : ℋ Polar) (p : ℋ Phase), Air p 1 (f j))
    (i : ℋ (Slot M)) (z : ℋ (X 4)) :
    Trio z ε τ (B.respond ε (notes ε f) i)
      (notes ε (A.v0 f) i) (notes ε (A.v1 f) i) (notes ε (A.v2 f) i) := by
  have hh : Ev (Hushed ε M A.H) := by
    evt [g.hush] with h
    exact fun u hu z => by simp [Drum.H, Drum.h, h u hu z]
  have hk (j : Polar) : Ev (Hushed ε M (A.K i.2 j)) := by
    evt [g.hush] with h
    exact fun u hu z => by simp [Drum.K, Drum.r, h u hu z]
  have th := trio_consistency g.tempo g.ideal.ham hh (hf i.2) z i.1
  have tk := Trio.sum fun (j : Polar) => trio_consistency g.tempo (g.ideal.spin i.2 j)
    (hk j) (hf j) z i.1
  apply Trio.approx (f := A.respond ε (notes ε f) i)
  · apply (th.neg.add (tk.shift g.tempo)).rel
    evt [g.ideal.cont, g.tempo.pos, g.skew] with ha he hs
    intro x
    rw [Drum.respond_expr ha he.ne', Pi.zero_apply, add_zero]
    unfold Mirror at hs
    simp_rw [hs]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have hr := stable_resp g.tempo g.perturb (y := notes ε f) (z := z)
      (fun j => slice (hf j.2 (z, _))) i
    simp only [mul_one] at hr
    apply Air.repl hr
    evt [g.ideal.cont, g.perturb.cont] with ha hb
    funext x
    have h := Drum.respond_plus hb ha ε (notes ε f) i x
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm

end Guide

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
