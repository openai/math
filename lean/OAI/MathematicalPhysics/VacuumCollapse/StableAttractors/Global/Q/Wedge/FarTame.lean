module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarModel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Wedge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQCharBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Twin
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Scale

/-!
# The far system in logarithmic variables

For [V] Q7.1–2. We introduce log coordinates and length-rescale
at the covering scale. To get equations satisfying the tame-bounds
template for large wedges, we additionally weight by powers of Y.
Then we take differences from a reference solution at the critical
decay; construct the perturbed solution (throughout the regular
region, up to but not including Scri; uniform bounds).

Main result: `evolve`. The `Pack` estimates, the low-field profiles
(`basic_profile`, `rate_profile`) and the equation itself will imply
metric estimates in the next file (Stable).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter Topology
open DN

@[expose] public section

abbrev Smooth {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  ContDiff ℝ (⊤ : ℕ∞) (E := E) (F := H)

/-! ## Weights

Powers of h = Y^(1/8). On top of Y for first Bianchi pair
as in [V], we put a half Y-power for incoming fields (make the
system symmetric in log coordinates). For two of the incoming
Schouten components we can put even less; this will give a further
gain on certain quadratic terms.
-/

def a : ix → ℤ
  | .sLL => 4
  | .sL _ => 2
  | .ss _ => 1
  | .d i _ => if i = 0 then 12 else 4

def z : iz → ℤ
  | .d i _ => if i = 0 then 8 else 0
  | _ => 0

lemma a_pos (i) : 0 < a i := by
  cases i <;> simp only [a] <;> (try split) <;> decide

lemma z_nn (j) : 0 ≤ z j := by
  cases j <;> simp only [z] <;> (try split) <;> decide

def factor (h : ℝ) : State := (fun i => h ^ a i, fun j => h ^ z j)
def compress (h : ℝ) (s : State) := factor h * s
def expand (h : ℝ) (s : State) := compress h⁻¹ s

lemma expandA (h s i) : (expand h s).1 i = h ^ (-a i) * s.1 i := by
  simp [expand, compress, factor]

lemma expandB (h s j) : (expand h s).2 j = h ^ (-z j) * s.2 j := by
  simp [expand, compress, factor]

lemma expand_compress {h : ℝ} (hh : h ≠ 0) (s) : expand h (compress h s) = s := by
  ext <;> simp [expand, compress, factor, ← mul_assoc, zpow_ne_zero _ hh]

lemma compress_expand {h : ℝ} (hh : h ≠ 0) (s) : compress h (expand h s) = s := by
  simpa [expand] using expand_compress (inv_ne_zero hh) s

lemma smooth_zpow {k : WithTop ℕ∞} {r : ℤ} (hr : 0 ≤ r) :
    ContDiff ℝ k (fun x : ℝ => x ^ r) := by
  rw [← Int.toNat_of_nonneg hr]; simp only [zpow_natCast]; fun_prop

lemma smooth_factor {k : WithTop ℕ∞} : ContDiff ℝ k factor := by
  unfold factor
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i
  · exact smooth_zpow (a_pos i).le
  · exact smooth_zpow (z_nn i)

lemma smooth_compress : Smooth (fun x : ℝ × State => compress x.1 x.2) :=
  (smooth_factor.comp contDiff_fst).mul contDiff_snd

def low : iz → Bool
  | .d .. => false
  | _ => true

/-- Projection to low outgoing fields (all but Weyl). -/
def basic (s : State) : State :=
  (0, fun j => if low j then s.2 j else 0)

/-- Pair `k, q` formed from incoming fields. -/
def rateK (y : ℝ) (s : State) : ℝ × X 2 := (k y s, q y s)

end -- public

lemma expand_low (r s) :
    b (expand r s) = b s ∧ f (expand r s) = f s ∧ cross (expand r s) = cross s := by
  refine ⟨?_, ?_, ?_⟩
  · funext; simp [b, expandB, z]
  · simp [f, F, expandB, z]
  · funext i j k; cases j <;> cases k <;> simp [cross, E, expandB, z]

/-! ## Gain on the algebraic sources after weighting

For `send` this includes the transport coefficients times an unweighted Jet input.
-/

abbrev Jet := Fin 3 → State

/-- (h, weighted state, unweighted angular derivative). -/
abbrev Ticket := ℝ × State × Jet

def localCoeff (h : ℝ) (s : State) : Char.Coeff ix iz :=
  coeff (((-1, h^8), 0), s)

/-- Multiply right sides by the state weights and log-coordinate factors. -/
def boost (h : ℝ) (s : State) : State :=
  ((2 : ℝ) • (compress h s).1, (2 * h^8) • (compress h s).2)

lemma boost_sub (h s t) : boost h (s-t) = boost h s - boost h t := by
  simp [boost, compress, mul_sub, smul_sub]

/-- Boosted right side; `d` is an unweighted angular derivative input. -/
def send (h : ℝ) (r : State) (d : Jet) :=
  boost h ((localCoeff h (expand h r)).rhs d)

namespace Gain
section

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]

/-- Valuation ≥ k: factor out h^k with globally smooth remainder. -/
def Val (k : ℤ) (φ : Ticket → U) : Prop :=
  ∃ g, Smooth g ∧ ∀ x : Ticket, 0 < x.1 → φ x = x.1 ^ k • g x

variable {k l : ℤ} {φ ψ : Ticket → U}

lemma val (h : Smooth φ) : Val 0 φ := ⟨φ, h, by simp⟩

lemma c (x : U) : Val 0 (fun _ => x) := val contDiff_const

lemma zero (k) : Val k (fun _ => (0 : U)) := ⟨_, contDiff_const (c := 0), by simp⟩

lemma Val.to (l) (h : Val k φ) (e : l ≤ k := by decide) : Val l φ := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨fun x => x.1 ^ (k-l) • g x,
    ((smooth_zpow (sub_nonneg.mpr e)).comp contDiff_fst).smul hg, fun x hx => ?_⟩
  rw [he x hx, smul_smul, ← zpow_add₀ hx.ne', add_sub_cancel]

lemma Val.add (h : Val k φ) (g : Val k ψ) : Val k (fun x => φ x + ψ x) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, d, e⟩ := g
  exact ⟨_, a.add d, fun x hx => by beta_reduce; rw [b x hx, e x hx, smul_add]⟩

lemma Val.neg (h : Val k φ) : Val k (fun x => -φ x) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, a.neg, fun x hx => by beta_reduce; rw [b x hx, smul_neg]⟩

lemma Val.sub (h : Val k φ) (g : Val k ψ) : Val k (fun x => φ x - ψ x) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma Val.mul {p q : Ticket → K} (h : Val k p) (g : Val l q) :
    Val (k+l) (fun x => p x * q x) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, d, e⟩ := g
  refine ⟨_, a.mul d, fun x hx => ?_⟩
  beta_reduce
  rw [b x hx, e x hx, zpow_add₀ hx.ne', smul_mul_assoc, mul_smul_comm, smul_smul]

lemma Val.div {p : Ticket → K} (h : Val k p) (s : K) : Val k (fun x => p x / s) := by
  simpa only [div_eq_mul_inv, add_zero] using h.mul (c s⁻¹)

lemma Val.map (h : Val k φ) (L : U →L[ℝ] V) : Val k (fun x => L (φ x)) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, L.contDiff.comp a, fun x hx => by simp only [b x hx, map_smul, Function.comp_apply]⟩

variable {p : Ticket → ℝ} {q : Ticket → ℂ}

lemma Val.ofReal (h : Val k p) : Val k (fun x => (p x : ℂ)) := h.map Complex.ofRealCLM
lemma Val.re (h : Val k q) : Val k (fun x => (q x).re) := h.map Complex.reCLM
lemma Val.im (h : Val k q) : Val k (fun x => (q x).im) := h.map Complex.imCLM
lemma Val.conj (h : Val k q) : Val k (fun x => (starRingEnd ℂ) (q x)) :=
  h.map Complex.conjCLE.toContinuousLinearMap

lemma Val.part (h : Val k q) (i) : Val k (fun x => part (q x) i) := by
  unfold DN.part; split
  · exact h.re
  · exact h.im

lemma Val.stf (h : Val k q) (i) : Val k (fun x => stf (q x) i) := by
  cases i
  · exact h.re
  · exact h.im
  · exact h.re.neg

variable {ι : Type} [Fintype ι]

lemma Val.pi {w : Ticket → ι → U} (h : ∀ i, Val k (fun x => w x i)) : Val k w := by
  choose g a b using h
  exact ⟨fun x i => g i x, contDiff_pi.mpr a, fun x hx => funext fun i => b i x hx⟩

lemma Val.prod {w : Ticket → V} (h : Val k φ) (g : Val k w) :
    Val k (fun x => (φ x, w x)) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, d, e⟩ := g
  exact ⟨_, a.prodMk d, fun x hx => Prod.ext (b x hx) (e x hx)⟩

lemma sum {f : ι → Ticket → U} (h : ∀ i, Val k (f i)) :
    Val k (fun x => ∑ i, f i x) := by
  choose g a b using h
  refine ⟨fun x => ∑ i, g i x, ContDiff.sum (fun i _ => a i), fun x hx => ?_⟩
  simp only [fun i => b i x hx, Finset.smul_sum]

lemma pow (k : ℤ) : Val k (fun x => x.1 ^ k) :=
  ⟨_, contDiff_const (c := 1), by simp⟩

lemma complex {w : Ticket → X 2} (h : ∀ i, Val k (fun x => w x i)) :
    Val k (fun x => cplx (w x)) := by
  simp only [cplx, Complex.mk_eq_add_mul_I]
  exact (h 0).ofReal.add (by simpa only [add_zero] using (h 1).ofReal.mul (c Complex.I))

end

/-! ### Component weights

For the raw state S, expressed in terms of weighted input.
-/

def S (x : Ticket) := expand x.1 x.2.1
def y (x : Ticket) := x.1 ^ 8

lemma A0 (i) : Val (-a i) (fun x => (S x).1 i) :=
  ⟨fun x => x.2.1.1 i, by unfold Smooth; fun_prop, fun _ _ => expandA ..⟩
lemma B0 (i) : Val (-z i) (fun x => (S x).2 i) :=
  ⟨fun x => x.2.1.2 i, by unfold Smooth; fun_prop, fun _ _ => expandB ..⟩

lemma ll : Val (-4) (fun x => sLL (S x)) := A0 _
lemma ll1 (i) : Val (-2) (fun x => sL (S x) i) := A0 _
lemma ll2 (i j) : Val (-1) (fun x => ss (S x) i j) := A0 _

lemma yy : Val 8 y := by unfold y; simpa only [zpow_natCast] using! pow (8 : ℕ)

lemma kk : Val 4 (fun x => k (y x) (S x)) := yy.neg.mul ll
lemma qq (i) : Val 6 (fun x => q (y x) (S x) i) := yy.neg.mul (ll1 i)
lemma mm (i j) : Val 7 (fun x => mu (y x) (S x) i j) := yy.neg.mul (ll2 i j)
lemma pp (i) : Val 0 (fun x => P (S x) i) := B0 _
lemma cc (i j) : Val 0 (fun x => chi (S x) i j) := B0 _
lemma ee (i j) : Val 0 (fun x => E (S x) i j) := B0 _

lemma ff : Val 0 (fun x => f (S x)) := by
  simp only [S, (expand_low ..).2.1]
  apply val; unfold Smooth f F; fun_prop

lemma w0 : Val (-12) (fun x => DN.weyl (S x) 0) :=
  complex (w := fun x i => (S x).1 (.d 0 i)) (fun _ => A0 _)

lemma w2 (i) : Val 0 (fun x => DN.weyl (S x) (i+2)) := by
  match i with
  | 0 => exact complex (w := fun x i => (S x).2 (.d 1 i)) (fun _ => B0 _)
  | 1 => exact complex (w := fun x i => (S x).2 (.d 2 i)) (fun _ => B0 _)
  | 2 => exact complex (w := fun x i => (S x).2 (.d 3 i)) (fun _ => B0 _)
  | _+3 => exact zero _

lemma w1 (i) : Val (-4) (fun x => DN.weyl (S x) (i+1)) := by
  cases i with
  | zero => exact complex (w := fun x i => (S x).1 (.d 1 i)) (fun _ => A0 _)
  | succ i => exact (w2 i).to _

lemma wa (i) : Val (-12) (fun x => DN.weyl (S x) i) := by
  cases i with
  | zero => exact w0
  | succ i => exact (w1 i).to _

/-! ### Weyl connections -/

lemma con (i : ℕ) (t : Ticket → ℝ) (w v : Ticket → X 2)
    {m n p a b c' k : ℤ}
    (ht : Val m t) (hw : ∀ j, Val n (fun x => w x j)) (hv : ∀ j, Val p (fun x => v x j))
    (ha : Val a (fun x => DN.weyl (S x) i))
    (hb : Val b (fun x => DN.weyl (S x) (i+1)))
    (hc : Val c' (fun x => DN.weyl (S x) (i-1)))
    (e : k ≤ m+a ∧ k ≤ n+b ∧ k ≤ p+c' := by decide) :
    Val k (fun x => conn (S x) (t x) (w x) (v x) i) :=
  (((((c _).mul ht.ofReal).mul ha).to k (by omega)).add
    ((((c _).mul (complex hw)).mul hb).to k (by omega))).add
      ((((c _).mul (complex hv).conj).mul hc).to k (by omega))

lemma cl (i) : Val (-6) (fun x => connL (y x) (S x) (i+1)) :=
  con _ _ (fun _ => 0) _ kk (fun _ => zero 0) qq (w1 i) (w2 i) (wa i)
lemma cn (i) : Val (-4) (fun x => connN (S x) i) :=
  con _ _ _ (fun _ => 0) (zero 12) pp (fun _ => zero 12) (wa _) (w1 i) (wa _)
lemma cn' (i) : Val 0 (fun x => connN (S x) (i+1)) :=
  con _ _ _ (fun _ => 0) (zero 12) pp (fun _ => zero 12) (wa _) (w2 i) (wa _)

lemma ce (j i) : Val (-6) (fun x => connE (y x) (S x) j i) :=
  con _ _ _ _ (qq j) (cc j) (mm j) (wa _) (w1 i) (wa _)
lemma ce' (j i) : Val 0 (fun x => connE (y x) (S x) j (i+2)) :=
  con _ _ _ _ (qq j) (cc j) (mm j) (w1 (i+1)) (w2 (i+1)) (w1 i)

/-! ### Algebraic sources in each block -/

lemma n (i) : Val (1-a i) (fun x => rhsN (y x) (S x) i) := by
  cases i with
  | sLL =>
    simp only [rhsN, a, pow_two]
    apply Val.add
    · apply Val.add
      · exact (w2 0).re.to _
      · exact (yy.mul (sum fun i => (ll1 i).mul (ll1 i))).to _
    · exact ((c _).mul (sum fun i => (pp i).mul (ll1 i))).to _
  | sL i =>
    simp only [rhsN, a]
    apply Val.add
    · apply Val.add
      · exact (((w2 1).conj.part i).div _).to _
      · exact (yy.mul (sum fun j => (ll1 j).mul (ll2 i j))).to _
    · exact sum fun j => (pp j).mul (ll2 i j)
  | ss ij =>
    simp only [rhsN, a]
    apply Val.add
    · exact ((w2 2).conj.stf ij).div _
    · exact (yy.mul (sum fun j => (ll2 _ j).mul (ll2 _ j))).to _
  | d i b =>
    cases i using Fin.cases with
    | zero =>
      simp only [rhsN, a, ite_true, Fin.val_zero]
      apply Val.part
      apply Val.sub ((cn 0).to _)
      exact (((ce 0 1).add ((c _).mul (ce 1 1))).div _).to _
    | succ i =>
      simp only [rhsN, a, ite_eq_right (Fin.succ_ne_zero i), Fin.val_succ]
      apply Val.part
      apply Val.sub ((cn' i.val).to _)
      exact (((ce' 0 i.val).add ((c _).mul (ce' 1 i.val))).div _).to _

lemma cln : Val 0 (fun x => cLN (y x) (S x)) := by
  unfold cLN
  exact ((yy.mul (w2 0).im).to 0).sub ((((qq 0).mul (pp 1)).sub ((qq 1).mul (pp 0))).to _)

lemma cle (i) : Val (-2) (fun x => cLE (y x) (S x) i) := by
  unfold cLE
  apply Val.sub
  · split
    · exact ((yy.mul (w1 0).im).to (-2)).sub (ll1 1)
    · exact ((yy.neg.mul (w1 0).re).to (-2)).add (ll1 0)
  exact (((qq 0).mul (cc i 1)).sub ((qq 1).mul (cc i 0))).to _

lemma l_low (j) (hj : low j) : Val (-4) (fun x => rhsL (y x) (S x) j) := by
  cases j with
  | F => exact kk.to _
  | b j =>
    apply Val.to _ (k := 0)
    simp only [rhsL]
    apply Val.mul (l := 0) ff
    apply Val.add
    · exact sum fun i => (((qq i).to 0).sub (pp i)).mul (ee i j)
    · split
      · exact cln
      · exact zero _
  | E i j =>
    simp only [rhsL]
    apply Val.add
    · exact (sum fun t => (cc i t).mul (ee t j)).neg.to _
    · split
      · exact (cle i).to _
      · exact zero _
  | chi ij =>
    simp only [rhsL]
    apply Val.sub
    · apply Val.sub
      · exact ((kk.mul (cc ij.fst ij.snd)).to (-4)).sub
          ((sum fun t => (cc ij.fst t).mul (cc t ij.snd)).to (-4))
      · exact (yy.mul (w0.stf ij)).to _
    · split
      · exact ll.to _
      · exact zero _
  | P i =>
    simp only [rhsL]
    apply Val.add
    · exact ((yy.neg.mul ((w1 0).part i)).to (-4)).sub ((ll1 i).to (-4))
    · exact (sum fun j => (cc i j).mul (((qq j).to 0).sub (pp j))).to _
  | d => simp [low] at hj

lemma l (j) : Val (-6) (fun x => rhsL (y x) (S x) j) := by
  by_cases hj : low j
  · exact (l_low j hj).to _
  cases j <;> try simp [low] at hj
  case d i b =>
    simp only [rhsL]
    exact (((cl i).sub (ce 0 i)).add ((c _).mul (ce 1 i))).part b

/-! ### Including derivative input -/

lemma crossVal (r i j) : Val 0 (fun x => cross (S x) r i j) := by
  simp only [S, (expand_low ..).2.2]
  exact val ((DN.contDiff_cross_entry ..).comp (contDiff_fst.comp contDiff_snd))

def R (x : Ticket) := (localCoeff x.1 (S x)).rhs x.2.2

lemma dA (r i) : Val 0 (fun x => (x.2.2 r).1 i) := val (by unfold Smooth; fun_prop)
lemma dB (r j) : Val 0 (fun x => (x.2.2 r).2 j) := val (by unfold Smooth; fun_prop)

lemma ra (i) : Val (1-a i) (fun x => (R x).1 i) := by
  simp only [R, localCoeff, coeff, Char.Coeff.rhs, Char.Coeff.src, Char.Coeff.shift,
    Char.Coeff.cross, Char.Coeff.f, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  apply Val.add ((ff.mul (n i)).to _ (by omega))
  refine Val.to _ (k := 0) ?_ (by have := a_pos i; omega)
  have t (r) : Val 0 (fun x => b (S x) r) := B0 _
  exact sum fun r =>
    ((t r).neg.mul (dA r i)).add
      ((ff.div _).mul (sum fun j => (crossVal r i j).mul (dB r j)))

lemma rb (j) : Val (-6) (fun x => (R x).2 j) := by
  simp only [R, localCoeff, coeff, Char.Coeff.rhs, Char.Coeff.src, Char.Coeff.cross]
  exact (l j).add ((sum fun r => sum fun i => (crossVal r i j).mul (dA r i)).to _)

lemma sendVal : Val 1 (fun x => send x.1 x.2.1 x.2.2) := by
  change Val 1 (fun x => boost x.1 (R x))
  unfold boost compress factor
  apply Val.prod
  · apply Val.pi; intro i
    exact ((c 2).mul ((pow (a i)).mul (ra i))).to _ (by omega)
  · apply Val.pi; intro j
    exact (((c 2).mul yy).mul ((pow (z j)).mul (rb j))).to _ (by have := z_nn j; omega)

lemma basicVal : Val (-4) (fun x => basic (0, rhsL (y x) (S x))) := by
  unfold basic
  dsimp
  apply Val.prod (zero _)
  apply Val.pi; intro j
  split
  · exact l_low j ‹_›
  exact zero _

lemma rateVal : Val 4 (fun x => rateK (y x) (S x)) :=
  kk.prod (Val.pi (fun i => (qq i).to _))

lemma profile {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (ψ : ℝ → State → U) (k : ℤ)
    (h : Val k (fun x => ψ (y x) (S x))) :
    ∃ g, Smooth g ∧ ∀ m : ℝ, 0 < m → ∀ s, ψ (m^8) s = m^k • g (m, compress m s) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, hg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := 0)))),
    fun m hm s => ?_⟩
  simpa [y, S, expand_compress hm.ne'] using! e (m, compress m s, 0) hm

end Gain

/-- For basic fields the outgoing right side costs only m⁻⁴ with m = y^(1/8). -/
public lemma basic_profile :
    ∃ g, Smooth g ∧ ∀ m : ℝ, 0 < m → ∀ s,
      basic (0, rhsL (m^8) s) = (m^4)⁻¹ • g (m, compress m s) := by
  simpa only [zpow_neg, zpow_ofNat] using! Gain.profile (fun y s => basic (0, rhsL y s)) (-4) Gain.basicVal

/-- Rate inputs gain m⁴. -/
public lemma rate_profile :
    ∃ g, Smooth g ∧ ∀ m : ℝ, 0 < m → ∀ s,
      rateK (m^8) s = m^4 • g (m, compress m s) := by
  simpa only [zpow_ofNat] using! Gain.profile rateK 4 Gain.rateVal

/-- Full sources gain h. -/
lemma send_smooth :
    ∃ f, Smooth f ∧ ∀ h, 0 < h → ∀ s d, send h s d = h • f (h, s, d) := by
  obtain ⟨f, hf, e⟩ := Gain.sendVal
  exact ⟨f, hf, fun h hh s d => by simpa only [zpow_one] using e (h, s, d) hh⟩

/-! ## Coordinates and critical weight -/

section Change

@[expose] public section

def D (x : Shell) := Real.exp (-2*x.1.1)
def w (x : Shell) := Real.exp (3*x.1.1)

variable (G : ℝ)

def h (x : Shell) := Real.exp ((G-2*x.1.1-2*x.1.2)/8)

/-- Map from log coordinates (p,q) with spin to raw (u,y) with spin. -/
def point (x : Shell) : Shell :=
  ((-D x, Real.exp (G-2*x.1.2)), x.2)

def coord (s : Shell) : Shell :=
  ((Real.log (-s.1.1) / (-2), (G - Real.log s.1.2) / 2), s.2)

lemma D_pos (x) : 0 < D x := Real.exp_pos _
lemma w_pos (x) : 0 < w x := Real.exp_pos _
lemma h_pos (x) : 0 < h G x := Real.exp_pos _

lemma h_pow (x) : h G x ^ 8 = D x * (point G x).1.2 := by
  unfold h point D
  dsimp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

lemma coord_point (x) : coord G (point G x) = x := by
  simp [point, coord, D]

lemma point_coord {s : Shell} (hu : s.1.1 < 0) (hy : 0 < s.1.2) :
    point G (coord G s) = s := by
  simp only [point, coord, D]
  rw [show ∀ t : ℝ, -2 * (t / -2) = t by intro; ring,
    show ∀ t : ℝ, G - 2 * ((G-t) / 2) = t by intro; ring,
    Real.exp_log (neg_pos.mpr hu), Real.exp_log hy, neg_neg]

lemma exp_zpow (x : ℝ) (k : ℤ) : Real.exp x ^ k = Real.exp ((k : ℝ)*x) := by
  apply Real.log_injOn_pos (zpow_pos (Real.exp_pos _) _) (Real.exp_pos _)
  simp

variable {n : WithTop ℕ∞}

lemma smooth_scale : ContDiff ℝ n (fun x : ℝ × State => scale (Real.exp x.1) x.2) := by
  simp only [scale, exp_zpow]
  fun_prop

lemma smooth_D : ContDiff ℝ n D := by unfold D; fun_prop
lemma smooth_w : ContDiff ℝ n w := by unfold w; fun_prop
lemma smooth_h : ContDiff ℝ n (h G) := by unfold h; fun_prop
lemma smooth_point : ContDiff ℝ n (point G) := by unfold point D; fun_prop

lemma smooth_coord {s : Shell} (hu : s.1.1 < 0) (hy : 0 < s.1.2) :
    ContDiffAt ℝ n (coord G) s := by
  unfold coord
  fun_prop (disch := first | exact (neg_pos.mpr hu).ne' | exact hy.ne')

/-- Cylindrical variable. -/
def cyl (v : DN.Field) : DN.Field := fun x => scale (D x) (v (point G x))

/-- Weighted cylindrical variable. -/
def field (v : DN.Field) : DN.Field := fun x => compress (h G x) (cyl G v x)

end -- public

variable (G : ℝ) {n : WithTop ℕ∞}

def recover (f : DN.Field) : DN.Field := fun s =>
  let x := coord G s
  scale (D x)⁻¹ (expand (h G x) (f x))

lemma field_recover (f : DN.Field) : field G (recover G f) = f := by
  funext x
  rw [field, cyl, recover, coord_point]
  rw [scale_mul, mul_inv_cancel₀ (D_pos _).ne', scale_one, compress_expand (h_pos ..).ne']

lemma field_inj (v v' : DN.Field) (x) :
    field G v x = field G v' x ↔ v (point G x) = v' (point G x) := by
  rw [field, field, cyl, cyl]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have b := congrArg (expand (h G x)) e
  simp only [expand_compress (h_pos ..).ne'] at b
  have a := congrArg (scale (D x)⁻¹) b
  simpa only [scale_mul, inv_mul_cancel₀ (D_pos _).ne', scale_one] using a

lemma reg_cyl {x : Shell} {v} (hv : ContDiffAt ℝ n v (point G x)) :
    ContDiffAt ℝ n (cyl G v) x :=
  smooth_scale.contDiffAt.comp x
    ((contDiffAt_const (c := (-2 : ℝ)) |>.mul contDiffAt_fst.fst).prodMk
      (hv.comp x (smooth_point G).contDiffAt))

lemma reg_field {x : Shell} {v} (hv : ContDiffAt ℝ n v (point G x)) :
    ContDiffAt ℝ n (field G v) x :=
  ((smooth_factor.comp (smooth_h G)).contDiffAt).mul (reg_cyl G hv)

lemma reg_recover {s : Shell} {f} (hu : s.1.1 < 0) (hy : 0 < s.1.2)
    (hf : ContDiffAt ℝ n f (coord G s)) : ContDiffAt ℝ n (recover G f) s := by
  have hh : ContDiffAt ℝ n (fun x => expand (h G x) (f x)) (coord G s) :=
    (smooth_factor.contDiffAt.comp _ ((smooth_h G).contDiffAt.inv (h_pos ..).ne')).mul hf
  have hr : ContDiffAt ℝ n (fun x => scale (D x)⁻¹ (expand (h G x) (f x))) (coord G s) := by
    simp only [D, ← Real.exp_neg]
    exact smooth_scale.contDiffAt.comp _
      (((contDiffAt_const (c := (-2 : ℝ)) |>.mul contDiffAt_fst.fst).neg).prodMk hh)
  exact hr.comp _ (smooth_coord G hu hy)

/-! ### Frozen scale

At fixed argument x freeze scale D x. Here D(x+t) becomes D(t),
y becomes h(G,x)^8 times eD(t₂). Also need comparison points
with smaller y at this scale; `atY` uses a variable in place of h^8.
-/

def eD (p : ℝ) := Real.exp (-2*p)

def atY (x : Shell) (p : Shell × ℝ) : Shell :=
  ((-D p.1, p.2 * eD p.1.1.2), x.2 + p.1.2)

lemma atY_zero (x s) : atY x (0, s) = ((-1, s), x.2) := by
  simp [atY, D, eD]

def here (x t : Shell) : Shell :=
  atY x (t, h G x ^ 8)

lemma here_zero (x) : here G x 0 = ((-1, h G x ^ 8), x.2) := atY_zero ..

lemma D_add (x t) : D (x+t) = D t * D x := by
  simp only [D, Prod.fst_add, mul_add, Real.exp_add]
  rw [mul_comm]

lemma h_add (x t) : h G (x+t) = h G x * h 0 t := by
  simp only [h, Prod.fst_add, Prod.snd_add]
  rw [← Real.exp_add]; congr 1; ring

lemma w_add (x t) : w (x+t) = w x * w t := by
  simp [w, mul_add, Real.exp_add]

lemma point_add (x t) : point G (x+t) = zoomShell (D x) (here G x t) := by
  rw [here, h_pow]
  simp only [atY, point, D_add, zoomShell, zoomPlane, eD, Prod.fst_add, Prod.snd_add]
  congr 2
  · ring
  · rw [mul_assoc, mul_div_cancel_left₀ _ (D_pos _).ne', ← Real.exp_add]
    congr 1; ring

lemma point_here (x) : point G x = zoomShell (D x) (here G x 0) := by rw [← point_add, add_zero]

lemma cyl_add (v x t) :
    cyl G v (x+t) = scale (D t) (rescale (D x) v (here G x t)) := by
  rw [cyl, D_add, point_add, rescale, scale_mul]

lemma cyl_here (v x) : cyl G v x = rescale (D x) v (here G x 0) := by
  rw [cyl, rescale, ← point_here]

/-! ## Transformed equation -/

def reaction : State :=
  (fun i => 2*i.p - a i / 4, fun j => - z j / 4)

/-- Negative of the reaction for fields further divided by the critical weight w. -/
def damp : State := ((fun _ => 3), 0) - reaction

lemma damp_pos : 0 ≤ damp := by
  constructor
  · intro i; change (0 : ℝ) ≤ 3 - (2*i.p - a i /4)
    cases i with
    | d i _ => fin_cases i <;> norm_num [ix.p, a]
    | _ => norm_num [ix.p, a]
  intro j
  have : (0 : ℝ) ≤ z j := by exact_mod_cast z_nn j
  change (0 : ℝ) ≤ 0 - (-z j / 4)
  linarith

def tr (f : DN.Field) (x : Shell) : State :=
  ((du f x).1, (dy f x).2)

def jet (f : DN.Field) (x : Shell) : Jet := fun i => dang i f x

def openJet (r : ℝ) (d : Jet) : Jet := fun i => expand r (d i)

def Equation (f : DN.Field) (x : Shell) : Prop :=
  tr f x = reaction * f x + send (h G x) (f x) (openJet (h G x) (jet f x))

end Change

section Equations

lemma line {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → H} {x} (hf : CAt 1 f x) (u) :
    HasDerivAt (fun t : ℝ => f (x+t • u)) (fderiv ℝ f x u) 0 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt u

/-! Linear growth rates from varying both D and h. -/

def rate (p k : ℤ) (u : Shell) : ℝ :=
  2 * p * u.1.1 - k * (u.1.1 + u.1.2)/4

def growth (u : Shell) : State :=
  (fun i => rate i.p (a i) u, fun j => rate j.p (z j) u)

def multiplier (u : Shell) (t : ℝ) : State :=
  (fun i => Real.exp (t * rate i.p (a i) u), fun j => Real.exp (t * rate j.p (z j) u))

lemma mult_zero (u) : multiplier u 0 = 1 := by ext <;> simp [multiplier]

lemma mult_deriv (u) : HasDerivAt (multiplier u) (growth u) 0 := by
  have aux (c : ℝ) : HasDerivAt (fun t => Real.exp (t * c)) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).exp
  unfold multiplier growth
  apply HasDerivAt.prodMk
  · exact hasDerivAt_pi.mpr fun _ => aux _
  · exact hasDerivAt_pi.mpr fun _ => aux _

lemma mult_eq (p k : ℤ) (u : Shell) (t : ℝ) :
    Real.exp (t * rate p k u) = h 0 (t • u) ^ k * D (t • u) ^ (-p) := by
  simp only [rate, h, D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, exp_zpow]
  rw [← Real.exp_add, Int.cast_neg]
  congr 1; ring

variable (G : ℝ)

lemma field_curve (v x u) (t : ℝ) : field G v (x+t • u) =
    multiplier u t * compress (h G x) (rescale (D x) v (here G x (t • u))) := by
  rw [field, cyl_add, h_add]
  ext <;> simp [compress, factor, scale, multiplier, mult_eq, mul_zpow] <;> ring

def hereVec (x u : Shell) : Shell :=
  ((2*u.1.1, -(2*h G x ^ 8)*u.1.2), u.2)

lemma here_deriv (x u) :
    HasDerivAt (fun t : ℝ => here G x (t • u)) (hereVec G x u) 0 := by
  have c := hasDerivAt_id' (0 : ℝ)
  apply HasDerivAt.prodMk
  · apply HasDerivAt.prodMk
    · simpa [D] using! (((c.mul_const u.1.1).const_mul (-2)).exp.neg)
    · have t := ((c.mul_const u.1.2).const_mul (-2)).exp.const_mul (h G x ^ 8)
      convert! t using 1
      simp only [zero_mul, Real.exp_zero, mul_zero, one_mul]; ring
  · simpa using (c.smul_const u.2).const_add x.2

variable {G} {v : DN.Field} {x : Shell}

lemma frozen_reg (hv : CAt 1 v (point G x)) :
    CAt 1 (rescale (D x) v) (here G x 0) :=
  cAt_rescale (by rwa [← point_here])

lemma frozen_deriv (hv : CAt 1 v (point G x)) (u) :
    HasDerivAt (fun t : ℝ => rescale (D x) v (here G x (t • u)))
      (fderiv ℝ (rescale (D x) v) (here G x 0) (hereVec G x u)) 0 := by
  have d := ((frozen_reg hv).differentiableAt (by simp)).hasFDerivAt
  exact d.comp_hasDerivAt_of_eq 0 (here_deriv G x u) (by rw [zero_smul])

lemma grad_field (hv : CAt 1 v (point G x)) (u) :
    fderiv ℝ (field G v) x u = growth u * field G v x +
      compress (h G x) (fderiv ℝ (rescale (D x) v) (here G x 0) (hereVec G x u)) := by
  have c := line (reg_field G hv) u
  simp only [field_curve, compress] at c
  have d := c.unique ((mult_deriv u).mul ((frozen_deriv hv u).const_mul _))
  simpa only [mult_zero, one_mul, zero_smul, field, cyl_here, compress] using d

lemma growth_u : (growth ((1, 0), 0)).1 = reaction.1 := by
  funext; simp [growth, rate, reaction]

lemma growth_y : (growth ((0, 1), 0)).2 = reaction.2 := by
  funext; simp [growth, rate, reaction]; ring

def rawTr (v : DN.Field) (x : Shell) : State := ((du v x).1, -(dy v x).2)

lemma tr_field (hv : CAt 1 v (point G x)) :
    tr (field G v) x =
      reaction * field G v x + boost (h G x) (rawTr (rescale (D x) v) (here G x 0)) := by
  apply Prod.ext
  · change (fderiv ℝ (field G v) x ((1, 0), 0)).1 = _
    have e : hereVec G x ((1, 0), 0) = (2 : ℝ) • (((1, 0), 0) : Shell) := by
      simp [hereVec, Prod.smul_mk, smul_eq_mul]
    rw [grad_field hv, e, map_smul]
    simp only [Prod.fst_add, Prod.fst_mul, compress, boost, growth_u, rawTr, du,
      Prod.smul_fst, mul_smul_comm]
  · change (fderiv ℝ (field G v) x ((0, 1), 0)).2 = _
    have e : hereVec G x ((0, 1), 0) = (-(2*h G x^8)) • (((0, 1), 0) : Shell) := by
      simp [hereVec, Prod.smul_mk, smul_eq_mul]
    rw [grad_field hv, e, map_smul]
    simp only [Prod.snd_add, Prod.snd_mul, compress, boost, growth_y, rawTr, dy,
      Prod.snd_neg, Prod.smul_snd, mul_smul_comm, neg_smul, mul_neg, smul_neg]

def ang (x : Shell) (i : Fin 3) : Shell := (0, angular x.2 i)

lemma here_ang (G x i) : hereVec G x (ang x i) = ang (here G x 0) i := by
  simp [hereVec, here_zero, ang]

lemma growth_ang (x i) : growth (ang x i) = 0 := by
  ext <;> simp [growth, ang, rate]

lemma jet_field (hv : CAt 1 v (point G x)) :
    openJet (h G x) (jet (field G v) x) = jet (rescale (D x) v) (here G x 0) := by
  funext i
  change expand _ (fderiv ℝ _ _ (ang x i)) = fderiv ℝ _ _ (ang (here G x 0) i)
  rw [grad_field hv, growth_ang, here_ang, zero_mul, zero_add, expand_compress (h_pos ..).ne']

lemma jet_cyl (hv : CAt 1 v (point G x)) :
    openJet (h G x) (jet (field G v) x) = jet (cyl G v) x := by
  rw [jet_field hv]
  funext i
  have t := line (reg_cyl G hv) (ang x i)
  have d (r : ℝ) : D (r • ang x i) = 1 := by simp [D, ang]
  simp only [cyl_add, d, scale_one] at t
  have a := (frozen_deriv hv (ang x i)).unique t
  rw [here_ang] at a
  exact a

lemma boost_inj {r : ℝ} (hr : 0 < r) : Function.Injective (boost r) := by
  intro s t e
  simp only [boost, Prod.mk.injEq] at e
  have a : compress r s = compress r t :=
    Prod.ext (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) e.1)
      (smul_right_injective _ (by positivity : 2 * r^8 ≠ 0) e.2)
  rw [← expand_compress hr.ne' s, a, expand_compress hr.ne']

lemma rawTr_iff (v x) : rawTr v x = (coeff (x, v x)).rhs (jet v x) ↔ Sat v x := by
  rw [Prod.ext_iff, Sat, Char.PDEAt, Char.Coeff.yEq, neg_one_smul]
  rfl

/-- Change to weighted cylindrical fields preserves the system. -/
lemma equation_iff (hv : CAt 1 v (point G x)) :
    Equation G (field G v) x ↔ Sat v (point G x) := by
  have hf := h_pos G x
  rw [Equation, tr_field hv, add_right_inj, jet_field hv, send, (boost_inj hf).eq_iff,
    field, cyl_here, expand_compress hf.ne']
  have e (s) : localCoeff (h G x) s = coeff (here G x 0, s) := by rw [here_zero]; rfl
  rw [e, rawTr_iff]
  rw [point_here] at hv ⊢
  exact sat_rescale_iff (D_pos x) hv

/-! ### Angular principal part -/

def row (r : ℝ) (s src : State) : Char.Coeff ix iz :=
  (src, (-2 : ℝ) • b s, (2*r^4) • cross s, f s / 2)

def principal (r : ℝ) (s : State) := (row r s 0).rhs

lemma row_rhs (r s src d) : (row r s src).rhs d = src + principal r s d := by
  simp only [principal, row, Char.Coeff.rhs, Char.Coeff.src, Char.Coeff.shift, Char.Coeff.f,
    Char.Coeff.cross, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_add]
  rfl

lemma cross_weight (s r i j) : cross s r i j = 0 ∨ a i - z j = 4 := by
  cases i <;> cases j <;> simp only [cross] <;> try exact .inl trivial
  rename_i i _ j _
  by_cases d : i = j
  · subst j; right; simp only [a, z]; split <;> decide
  · left; rw [ite_eq_left d]

/-- Angular principal part of the weighted equations, written in symmetric form. -/
lemma send_jet {r : ℝ} (hr : 0 < r) (s : State) (d e : Jet) (t : ℝ) :
    send r s (d + t • openJet r e) = send r s d + t • principal r s e := by
  rw [← sub_eq_iff_eq_add', send, send, ← boost_sub]
  obtain ⟨hb, hf, hc⟩ := expand_low r s
  ext i <;>
    simp only [boost, compress, factor, principal, localCoeff, coeff, row, Char.Coeff.rhs,
      Char.Coeff.src, Char.Coeff.shift, Char.Coeff.cross, Char.Coeff.f, hb, hf, hc,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_mul, Prod.snd_mul, Pi.sub_apply,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, add_sub_add_comm, ← mul_sub,
      Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Pi.mul_apply, smul_eq_mul, add_sub_cancel_left, openJet, expandA, expandB, Pi.neg_apply,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_add]

  -- Reduce to pairwise comparison of coefficients
  all_goals
    simp only [Finset.mul_sum, mul_add]
    refine Finset.sum_congr rfl fun x _ => ?_
  · apply congrArg₂ (·+·)
    · have : r ^ a i * r ^ (-a i) = 1 := by rw [← zpow_add₀ hr.ne', add_neg_cancel, zpow_zero]
      linear_combination -2*b s x*t*((e x).1 i)*this
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases cross_weight s x i j with h | h
    · simp [h]
    have : r ^ a i * r ^ (-z j) = r^4 := by
      rw [← zpow_add₀ hr.ne', ← sub_eq_add_neg, h]; norm_cast
    linear_combination f s * cross s x i j * t * ((e x).2 j) * this
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases cross_weight s x j i with h | h
  · simp [h]
  have : r^8 * r ^ z i * r ^ (-a j) = r^4 := by
    rw [← zpow_natCast r 8, ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne', ← zpow_natCast r 4]
    congr 1; omega
  linear_combination 2 * cross s x j i * t * ((e x).1 j) * this

/-! ## Reference and difference equations

Unknown `u`: actual weighted field = `field G v` of reference
plus w times u.
-/

def plus (f u : DN.Field) : DN.Field := fun x => f x + w x • u x

lemma reg_plus {n : WithTop ℕ∞} {x : Shell} {f u : DN.Field}
    (hf : ContDiffAt ℝ n f x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (plus f u) x :=
  hf.add (smooth_w.contDiffAt.smul hu)

/-- Divided source increment with the angular derivatives of the reference. -/
def diff (r : ℝ) (s : State) (d : Jet) (t : ℝ) (u : State) :=
  t⁻¹ • (send r (s + t • u) d - send r s d)

def actual (G : ℝ) (v : DN.Field) (p : Shell × State) :=
  field G v p.1 + w p.1 • p.2

/-- Wedge equation for perturbations of reference raw v. -/
def system (G : ℝ) (v : DN.Field) (p : Shell × State) :=
  row (h G p.1) (actual G v p)
    (diff (h G p.1) (field G v p.1) (jet (cyl G v) p.1) (w p.1) p.2 - damp * p.2)

lemma w_curve (x q) :
    HasDerivAt (fun t : ℝ => w (x+t • q)) (w x * (3*q.1.1)) 0 := by
  simp only [w_add]
  simp only [w, Prod.smul_fst, smul_eq_mul]
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const q.1.1).const_mul 3).exp.const_mul
    (Real.exp (3*x.1.1))

variable {f u : DN.Field}

lemma grad_plus (hf : CAt 1 f x) (hu : CAt 1 u x) (q) :
    fderiv ℝ (plus f u) x q =
      fderiv ℝ f x q + w x • (fderiv ℝ u x q + (3*q.1.1) • u x) := by
  have a := (line (reg_plus hf hu) q).unique
    ((line hf q).add ((w_curve x q).smul (line hu q)))
  simpa only [zero_smul, add_zero, smul_add, smul_smul] using a

lemma tr_plus (hf : CAt 1 f x) (hu : CAt 1 u x) :
    tr (plus f u) x =
      tr f x + w x • (tr u x + (reaction + damp) * u x) := by
  rw [damp, add_sub_cancel]
  apply Prod.ext
  · funext i
    change (fderiv ℝ (plus f u) x ((1, 0), 0)).1 i = _
    rw [grad_plus hf hu]
    simp [tr, du]
  · change (fderiv ℝ (plus f u) x ((0, 1), 0)).2 = _
    rw [grad_plus hf hu]
    simp [tr, dy]

lemma open_plus (hf : CAt 1 f x) (hu : CAt 1 u x) (r) :
    openJet r (jet (plus f u) x) = openJet r (jet f x) + w x • openJet r (jet u x) := by
  funext i
  change expand _ (fderiv ℝ (plus f u) x (ang x i)) =
    expand r (fderiv ℝ f x (ang x i)) + w x • expand r (fderiv ℝ u x (ang x i))
  rw [grad_plus hf hu]
  simp [ang, expand, compress, mul_add]

lemma tr_system (he : Char.PDEAt 1 (system G v) u x) :
    tr u x = (system G v (x, u x)).rhs (jet u x) :=
  Prod.ext he.1 ((one_smul ℝ _).symm.trans he.2)

/-- Reduction to the perturbation system. -/
lemma equation_plus (hv : CAt 1 v (point G x)) (hu : CAt 1 u x)
    (hs : Sat v (point G x)) (he : Char.PDEAt 1 (system G v) u x) :
    Equation G (plus (field G v) u) x := by
  have ref := (equation_iff hv).mpr hs
  rw [Equation, jet_cyl hv] at ref
  have hf := reg_field G hv
  rw [Equation, tr_plus hf hu, ref, tr_system he,
    open_plus hf hu, send_jet (h_pos ..), jet_cyl hv, plus, system, actual, row_rhs, diff]
  simp only [add_mul, mul_add, mul_smul_comm, smul_add, smul_sub,
    smul_smul, mul_inv_cancel₀ (w_pos x).ne', one_smul]
  abel

end Equations

/-! ## Uniform construction in the logarithmic wedge -/

@[expose] public section

open Exterior

/-- Raw region. -/
def strip (G d : ℝ) : Set Plane :=
  {p | p.1 ≤ -1 + d ∧ 0 < p.2 ∧ (-p.1)*p.2 ≤ Real.exp G}

abbrev lip (G d : ℝ) := gateCurve (Real.exp G) d

/-- Keep the weighted perturbation estimate off the reference solution,
for roundness of sections on Scri. -/
structure Tracks (G d : ℝ) (v : DN.Field) (e : Exterior) (r u : DN.Field) : Prop where
  model : Model e r
  plus (x) : field G v x = field G r x + w x • u x
  ob (x : ℋ Shell) : Ev (point G x ∈ tube (strip G d)) → OB 100 u x 1

/-- The solution in the regular region with uniform conormal bounds. -/
structure Pack (G d : ℝ) (v : DN.Field) : Prop where
  margin : 0 < d ∧ d < 1/2
  sol : Sol 100 v (strip G d)
  det : ∃ a : ℝ, 0 < a ∧ ∀ x ∈ tube (strip G d), a ≤ det (v x)
  lapse : ∃ c : ℝ, ∀ x ∈ tube (strip G d), c ≤ F (v x)
  ob (x : ℋ Shell) : Ev (point G x ∈ tube (strip G d)) → OB 100 (field G v) x 1
  tracks : ∃ e r u, Tracks G d v e r u

lemma lip_strip {G d} (hd : d < 1/2) : lip G d ⊆ strip G d := by
  rintro p ⟨hu, hy⟩
  exact ⟨hu, pos_of_mul_pos_right (hy.symm ▸ Real.exp_pos _) (by linarith), hy.le⟩

end -- public

open Exterior
open Q.Char (wtA wtB)
open StableAttractors.Gauge (Sym Dom Drift)
local infix:50 " ≪ " => ordinary.Dom

/-! ### Coordinate region -/

def pm (d : ℝ) := Real.log (1-d) / (-2)
abbrev W (d) := tube (Char.wedge (pm d))

lemma pm_le {d} (hd : d < 1/2) : pm d ≤ 2 := by
  have : Real.exp (-4) < 1 - d := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀' (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp 4]
  unfold pm
  linarith [(Real.lt_log_iff_exp_lt (by linarith : 0 < 1-d)).mpr this]

lemma gateY (G x) : (-(point G x).1.1)*(point G x).1.2 =
    Real.exp (G - 2*(x.1.1+x.1.2)) := by
  unfold point D
  simp only [neg_neg, ← Real.exp_add]
  ring_nf

lemma point_mem {d} (hd : d < 1/2) (G x) :
    point G x ∈ tube (strip G d) ↔ x ∈ W d := by
  have h' : -(D x) ≤ -1 + d ↔ x.1.1 ≤ pm d := by
    rw [neg_le, show -(-1+d) = 1-d by ring, D, ← Real.log_le_iff_le_exp (by linarith : 0 < 1-d)]
    unfold pm
    constructor <;> intro <;> linarith
  simp only [W, tube, strip, Char.wedge, mem_ofPred, gateY, Real.exp_le_exp]
  simp only [point, h', Real.exp_pos, true_and]
  exact and_congr (and_congr Iff.rfl (by constructor <;> intro <;> linarith)) Iff.rfl

lemma represent {G d} (hd : d < 1/2) {s} (hs : s ∈ tube (strip G d)) :
    ∃ x ∈ W d, point G x = s := by
  have hi := point_coord G (by linarith [hs.1.1] : s.1.1 < 0) hs.1.2.1
  exact ⟨_, (point_mem hd G _).mp (hi.symm ▸ hs), hi⟩

lemma point_lip {d x} (hd : d < 1/2) (hx : x ∈ W d) (G) :
    point G x ∈ tube (lip G d) ↔ x.1.1 + x.1.2 = 0 := by
  have hp := (point_mem hd G x).mpr hx
  simp only [tube, lip, gateCurve, mem_ofPred, hp.1.1, gateY, hp.2, true_and, and_true,
    Real.exp_injective.eq_iff]
  constructor <;> intro <;> linarith

/-! ### Derivative estimates -/

variable {α β ι : Type}
  [NormedAddCommGroup α] [NormedSpace ℝ α] [Axes α ι]
  [NormedAddCommGroup β] [NormedSpace ℝ β]
  {n : ℕ∞}

lemma drift (x : ℋ α) (n : ℕ∞) :
    ordinary.Drift n (fun y => y) x (fun _ => 1) 1 :=
  Drift.id

lemma offset [Fintype ι] {x : ℋ α} {r : ℋ ℝ} {f : ℋ (α → β)}
    (h : OB n (fun t => f (x+t)) 0 r) :
    OB n f x r := by
  have := (drift x n).center.qthen (g := fun t => f (x+t)) (by simpa using h)
  simpa using this

lemma left {γ κ : Type} [NormedAddCommGroup γ] [NormedSpace ℝ γ] [Axes γ κ]
    [Fintype ι] {x : ℋ α} {f : ℋ (α → β)} {r : ℋ ℝ}
    (h : OB n f x r) (y : ℋ γ) :
    OB n (fun z => f z.1) (x, y) r := by
  exact Sym.comp (f := Prod.fst) (x := (x, y)) h (drift (x, y) n).fst.fits_one

public lemma smul_left {x : ℋ α} {r : ℋ ℝ} {f : ℋ (α → ℝ)} {g : ℋ (α → β)}
    {c : ℋ (ι → ℝ)} (hf : ordinary.Sym n f x c r) (hg : ordinary.Sym n g x c 1) :
    ordinary.Sym n (fun y => f y • g y) x c r := by
  simpa only [mul_one] using hf.smul hg

lemma id_zero (n) : OB n (fun x : Shell => x) 0 1 := Char.ob_id _ Dom.zero

lemma w_ob (n) (x : ℋ Shell) : OB n w x (w x) := by
  apply offset
  simp_rw [w_add]
  exact smul_left (Sym.const Dom.refl) ((id_zero n).qpost smooth_w)

lemma h_ob (G n) (x : ℋ Shell) : OB n (h G) x (h G x) := by
  apply offset
  simp_rw [h_add]
  exact smul_left (Sym.const Dom.refl) ((id_zero n).qpost (smooth_h 0))

/-! ### Reference bounds -/

structure Base (e : Exterior) (v : DN.Field) (G : ℝ) (d : ℋ ℝ) : Prop where
  hv : Model e v
  hg : Real.exp G < e.width
  hd : Ev (0 < d ∧ d < e.width)

structure At (e : Exterior) (v : DN.Field) (G : ℝ) (d : ℋ ℝ) (x : ℋ Shell) : Prop
    extends Base e v G d where
  hx : Ev (x ∈ W d)

variable {e : Exterior} {v : DN.Field} {G : ℝ} {d : ℋ ℝ} {x : ℋ Shell}

lemma Base.half (H : Base e v G d) : Ev (d < 1/2) :=
  H.hd.mono fun h => h.2.trans H.hv.width_lt

lemma via {r s : ℋ ℝ} (c : ℝ) (h : Ev (0 ≤ r ∧ r ≤ c * s)) : r ≪ s :=
  (Dom.refl.const_mul c).mono_left (by
    evt [h]
    simpa [abs_of_nonneg h.1] using h.2.trans (le_abs_self _))

lemma smaller {r s : ℋ ℝ} (h : Ev (0 ≤ r ∧ r ≤ s)) : r ≪ s :=
  via 1 (by simpa using h)

lemma ba (x : ℋ Shell) : wtB x ≪ wtA x :=
  smaller (Ev.all ⟨(Real.exp_pos _).le, le_add_of_nonneg_right (Real.exp_pos _).le⟩)

lemma hb (G : ℝ) (x : ℋ Shell) : h G x ≪ wtB x :=
  via (Real.exp (G/8)) (by
    evt []
    refine ⟨(h_pos G x).le, ?_⟩
    rw [wtB, ← Real.exp_add, h, Real.exp_le_exp]
    linarith)

namespace At

variable (H : At e v G d x)
include H

lemma mem : Ev (point G x ∈ tube (strip G d)) := by
  evt [H.hx, H.half] with hx hd
  exact (point_mem hd G x).mpr hx

lemma p : Ev (x.1.1 ≤ 2) := by
  evt [H.hx, H.half] with hx hd
  exact hx.1.1.trans (pm_le hd)

lemma sph : x.2 ≪ 1 := Dom.of_le (H.hx.mono fun hx => by rw [hx.2, abs_one])

lemma h_le : Ev (h G x ^ 8 ≤ Real.exp G) := H.mem.mono fun hx => by
  simpa only [point, neg_neg, h_pow] using hx.1.2.2

lemma D_ge : Ev (1/2 ≤ D x) := by
  evt [H.mem, H.half] with hx hd
  linarith [show -D x ≤ _ from hx.1.1]

lemma h1 : h G x ≪ 1 := via (Real.exp (G/8)) (by
  evt [H.hx] with hx
  rw [mul_one, h, Real.exp_le_exp]
  exact ⟨(Real.exp_pos _).le, by linarith [hx.1.2]⟩)

lemma yb : (h G x ^ 8) ≪ wtB x := by
  simpa only [one_pow, one_mul, ← pow_succ] using (H.h1.pow 7).mul_real (hb G x)

lemma w1 : w x ≪ 1 := via (Real.exp 6) (by
  evt [H.p] with hp
  rw [mul_one, w, Real.exp_le_exp]
  exact ⟨(Real.exp_pos _).le, by linarith⟩)

lemma wa : w x ≪ wtA x := via (Real.exp 3) (by
  evt [H.p] with hp
  refine ⟨(w_pos x).le, le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos 3).le)⟩
  rw [← Real.exp_add, w, Real.exp_le_exp]
  linarith)

end At

/-! Compare reference field to its value on Scri by varying the frozen Y. -/

def drop (v : DN.Field) : DN.Field := fun s => v ((s.1.1, 0), s.2)

lemma atY_ob (n) {p : ℋ (Shell × ℝ)} (hx : x.2 ≪ 1) (hp : p ≪ 1) :
    OB n (atY x) p 1 := by
  have hi := Char.ob_id n hp
  exact ((hi.fst.qpost smooth_D).neg.prodMk
    (hi.snd.qsmul (hi.fst.fst.snd.qpost (p := eD) (by unfold eD; fun_prop)))).prodMk
      ((Sym.const hx).add hi.fst.snd)

def arc (v : DN.Field) (x : Shell) (p : Shell × ℝ) :=
  scale (D p.1) (rescale (D x) v (atY x p))

lemma arc0 (v x t) :
    arc v x (t, 0) = cyl G (drop v) (x+t) := by
  rw [cyl_add]
  simp [arc, drop, rescale, zoomShell, zoomPlane, atY, here]

lemma arc1 (v x t) :
    arc v x (t, h G x ^ 8) = cyl G v (x+t) :=
  (cyl_add ..).symm

lemma mem_shape {s : Shell} (hu : s.1.1 ≤ -1 + e.width)
    (hy : (-s.1.1)*s.1.2 ∈ Icc 0 e.width) (hn : ‖s.2‖ = 1) :
    s ∈ tube e.shape := ⟨Or.inl (Or.inr ⟨hu, hy⟩), hn⟩

namespace At

variable (H : At e v G d x)
include H

lemma D_strict : Ev (-D x < -1 + e.width) := by
  evt [H.mem, H.hd] with hx hd
  linarith [show -D x ≤ _ from hx.1.1, hd.2]

lemma y1 : (h G x ^ 8) ≪ 1 := by simpa only [one_pow] using H.h1.pow 8

lemma arc_ob (p : ℋ (Shell × ℝ)) (hp : Ev (p ∈ segment ℝ (0, 0) (0, h G x ^ 8))) :
    OB 3000 (arc v x) p 1 := by
  have hp' : Ev (p ∈ ({0} : Set Shell) ×ˢ Icc 0 (h G x ^ 8)) := hp.mono fun hp => by
    have hn : 0 ≤ h G x ^ 8 := by positivity
    refine ((convex_singleton _).prod (convex_Icc ..)).segment_subset ?_ ?_ hp
    · exact ⟨rfl, le_rfl, hn⟩
    · exact ⟨rfl, hn, le_rfl⟩
  have hp1 : p.1 ≪ 1 := Dom.zero.congr (hp'.mono fun h => h.1.symm)
  have hp2 := (smaller (hp'.mono fun h => h.2)).trans H.y1
  have hbound : p ≪ 1 := hp1.prodMk hp2
  have hg := H.hg
  have hb := H.hv.bounds (D := D x) (x := atY x p) (by
    evt [H.mem, H.D_ge, H.D_strict, hp', H.h_le] with hx ge lt hp hy
    have hs := hp.2
    rw [show p = (0, p.2) from Prod.ext hp.1 rfl]
    simp only [atY_zero]
    refine ⟨ge, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [zoomShell, zoomPlane, mul_neg_one]
    refine mem_shape lt.le ?_ hx.2
    simp only [neg_neg, mul_div_cancel₀ _ (D_pos x).ne']
    exact ⟨hs.1, hs.2.trans (hy.trans hg.le)⟩)

  have hi := Char.ob_id 3000 hbound
  exact (((Sym.fixed (-2 : ℝ)).qsmul hi.fst.fst.fst).prodMk
    ((atY_ob _ H.sph hbound).qthen hb.1)).qpost smooth_scale

lemma cyl_ob : OB 3000 (cyl G v) x 1 := by
  apply offset
  simp_rw [← @arc1 G]
  exact ((id_zero 3000).prodMk (Sym.const H.y1)).qthen
    (H.arc_ob _ (Ev.all (right_mem_segment ..)))

lemma field_ob : OB 3000 (field G v) x 1 :=
  (((h_ob G _ x).mono H.h1).prodMk H.cyl_ob).qpost
    (smooth_compress.of_le (by norm_cast))

lemma jet_ob : OB 2999 (jet (cyl G v)) x 1 :=
  Sym.pi fun i => H.cyl_ob.qdir_one ((Sym.fixed 0).prodMk
    (((drift x 2999).snd.sym H.sph).qpost (contDiff_angular i))) (by decide)

lemma drop_ob : OB 2999 (fun y => cyl G v y - cyl G (drop v) y) x (wtB x) := by
  apply offset
  simp_rw [← @arc0 G, ← @arc1 G]
  refine Sym.comp_sub_one ?_
    ((drift 0 2999).prodMk (.const (h G x ^ 8))) ((drift 0 2999).prodMk (.const 0))
    (fun p hp => (H.arc_ob p hp).drift)
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  exact Sym.const (Dom.zero.prodMk H.yb)

lemma b_drop : Ev (∀ᶠ y in 𝓝 x, b (cyl G (drop v) y) = 0) := by
  have hv := H.hv
  evt [H.D_strict, H.mem] with hd hx
  have hs : x.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖x.2‖ = 1 from hx.2]; norm_num)
  filter_upwards [((smooth_D (n := 0)).continuous.neg.continuousAt.eventually
    (gt_mem_nhds hd)), continuous_snd.continuousAt.eventually (eventually_ne_nhds hs)]
    with y hy hs
  let s : Shell := ((-D y, 0), y.2)
  have hu : rad s ∈ tube e.shape := by
    refine mem_shape hy.le ?_ ?_
    · simp [s, rad, hv.width_pos.le]
    · simp [s, rad, norm_smul, hs]
  have hz := (hv.normalized (rad s) hu rfl).1
  rw [show v (rad s) = v s from congrFun hv.rad s] at hz
  funext j
  change D y ^ _ * b (v s) j = 0
  rw [hz, Pi.zero_apply, mul_zero]

lemma b_ob : OB 2999 (fun y => b (field G v y)) x (wtB x) := by
  refine Sym.pi (fun j => (H.drop_ob.snd.apply (.b j)).congr ?_)
  evt [H.b_drop] with h
  filter_upwards [h] with y hy
  have hz : (cyl G (drop v) y).2 (.b j) = 0 := congrFun hy j
  simp [field, b, compress, factor, z, hz]

end At

/-! ### Uniform coefficient bounds -/

lemma smooth_F : ContDiff ℝ n F := by unfold F; fun_prop

public lemma det_cont : Continuous det := by unfold det E; fun_prop

/-- Symmetrizer f/2, at actual input. -/
def lapse (G : ℝ) (v : DN.Field) (p : Shell × State) :=
  f (actual G v p) / 2

def delta (G : ℝ) (v : DN.Field) (x : Shell) :=
  F (cyl G v x) - F (cyl G (drop v) x)

lemma lapse_grad {x u} (hl : CAt 1 (lapse G v) (x, u)) (hd : CAt 1 (delta G v) x)
    (r : State) :
    fderiv ℝ (lapse G v) (x, u) (((0, 1), 0), r) =
      lapse G v (x, u) * (dy (delta G v) x + w x * F r) := by
  let ey : Shell := ((0, 1), 0)
  have eq (t : ℝ) :
      F (actual G v ((x, u) + t • (ey, r))) =
      delta G v (x + t • ey) +
        (F (cyl G (drop v) x) + w x * F u) + t * (w x * F r) := by
    have eq : cyl G (drop v) (x+t • ey) = cyl G (drop v) x := by
      simp [cyl, drop, D, point, ey]
    simp [actual, F, delta, field, compress, factor, z, eq,
      show w (x+t • ey) = w x by simp [w, ey]]
    ring
  have hf : HasDerivAt (fun t : ℝ => F (actual G v ((x, u) + t • (ey, r))))
      (dy (delta G v) x + w x * F r) 0 := by
    simp_rw [eq]
    exact ((line hd ey).add_const _).add (by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (w x * F r))
  simpa only [zero_smul, add_zero, lapse, f, div_mul_eq_mul_div] using
    (line hl (ey, r)).unique (hf.exp.div_const 2)

/-- Divide the difference using slope at fixed reference angular derivative. -/
lemma smooth_diff (n : ℕ∞) :
    ∃ f : Ticket × ℝ × State → State, ContDiff ℝ n f ∧
      ∀ r s d t u, 0 < r → 0 < t → diff r s d t u = r • f ((r, s, d), t, u) := by
  obtain ⟨g, hg, eq⟩ := send_smooth
  refine ⟨fun x => slopeMap g (x.1, x.2.1 • (0, x.2.2, 0)) (0, x.2.2, 0), ?_, ?_⟩
  · have h : ContDiff ℝ n (slopeMap g) := contDiff_slopeMap (hg.of_le (by norm_cast; exact le_top))
    fun_prop
  · intro r s d t u hr ht
    let x : Ticket := (r, s, d)
    let y : Ticket := (0, u, 0)
    have h : g (r, s+t • u, d) - g x = t • slopeMap g (x, t • y) y := by
      rw [← map_smul, slopeMap_apply]
      · simp [x, y]
      · exact fun _ _ => (hg.of_le (by simp)).contDiffAt
    rw [diff, eq r hr, eq r hr, ← smul_sub, h, smul_comm, inv_smul_smul₀ ht.ne']

abbrev K : ℕ := Char.order 100

lemma state_ob {u : ℋ State} (hu : u ≪ 1) :
    OB K Prod.snd (x, u) 1 := (drift (x, u) K).snd.sym hu

namespace At

variable (H : At e v G d x) {u : ℋ State}

lemma added (hu : u ≪ 1) :
    OB K (fun p => w p.1 • p.2) (x, u) (w x) :=
  smul_left (left (w_ob K x) u) (state_ob hu)

include H

lemma bg : OB K (fun p => field G v p.1) (x, u) 1 :=
  left (H.field_ob.lower (by decide)) u

lemma inp (hu : u ≪ 1) : OB K (actual G v) (x, u) 1 :=
  H.bg.add ((added hu).mono H.w1)

lemma lapse_ob (hu : u ≪ 1) : OB K (lapse G v) (x, u) 1 :=
  (H.inp hu).qpost (smooth_F.exp.div_const 2)

lemma shift_ob (hu : u ≪ 1) :
    OB K (fun p => (system G v p).shift) (x, u) (wtA x) := by
  have hi := (left H.b_ob u).mono (ba x) |>.lower (show (K : ℕ∞) ≤ _ by decide)
  have hd := (added (x := x) hu).mono H.wa
  exact Sym.pi fun j => (Sym.fixed (-2 : ℝ)).qsmul ((hi.apply j).add (hd.snd.apply _))

lemma cross_ob (hu : u ≪ 1) :
    OB K (fun p => (system G v p).cross) (x, u) (wtB x) := by
  have hi := left (h_ob G K x) u
  have h3 := (hi.mono H.h1).qpost (p := fun r => r ^ 3) (by fun_prop)
  have h4 : OB K (fun p => h G p.1 ^ 4) (x, u) (wtB x) := by
    simp_rw [show 4 = 3+1 from rfl, pow_succ]
    exact h3.qsmul (hi.mono (hb G x))
  exact smul_left ((Sym.fixed (2 : ℝ)).qsmul h4) ((H.inp hu).qpost DN.contDiff_cross)

lemma src_ob (hu : u ≪ 1) :
    OB K (fun p => (system G v p).src + damp * p.2) (x, u) (wtB x) := by
  obtain ⟨g, hg, eq⟩ := smooth_diff K
  have hh := left (h_ob G K x) u
  have hw := left (w_ob K x) u
  have ht := (hh.mono H.h1).prodMk (H.bg.prodMk ((left H.jet_ob u).lower (by decide)))
  have hi := (ht.prodMk ((hw.mono H.w1).prodMk (state_ob hu))).qpost hg
  refine (smul_left (hh.mono (hb G x)) hi).congr (Ev.all (Eventually.of_forall fun p => ?_))
  change diff _ _ _ _ _ - _ + _ = _
  rw [sub_add_cancel, eq _ _ _ _ _ (h_pos _ _) (w_pos _)]

lemma lapse_pos (hu : u ≪ 1) : ∃ a : ℝ, 0 < a ∧ Ev (a ≤ lapse G v (x, u)) := by
  obtain ⟨b, hb⟩ := ((H.inp hu).qpost smooth_F).val.exists_cv
  exact ⟨Real.exp (b-1) / 2, by positivity,
    (hb.ev (lt_mem_nhds (show b-1 < b by linarith))).mono fun h =>
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h.le) (by norm_num)⟩

/-- The extra hypothesis on lapse for the energy estimate. -/
lemma f_y (hu : u ≪ 1) {r : ℋ State} (hr : (r.2 + damp.2 * u.2) ≪ wtB x) :
    fderiv ℝ (lapse G v) (x, u) (((0, 1), 0), r) ≪ wtB x := by
  have hf : F r ≪ wtB x := by
    simpa [F, damp, reaction, z] using (hr.clm (ContinuousLinearMap.proj iz.F))

  have hd : OB 1 (delta G v) x (wtB x) :=
    (H.drop_ob.snd.apply iz.F).lower (by decide)
  have hl := H.lapse_ob hu
  have hw : (w x * F r) ≪ wtB x := by simpa only [one_mul] using H.w1.mul_real hf
  have hb := hl.val.mul_real (((hd.qdy (l := 0) (by decide)).val).add hw)
  simp only [one_mul] at hb
  refine hb.congr ?_
  evt [hl.uc 1 (by decide), hd.uc 1 le_rfl] with hl hd
  exact (lapse_grad hl hd r).symm

end At

lemma src_zero (G v x) : (system G v (x, 0)).src = 0 := by
  change diff _ _ _ _ 0 - damp * 0 = 0
  simp [diff]

lemma tame (B : Base e v G d) (δ : ℋ ℝ) :
    Char.Tame K (system G v) (Char.wedge (pm d)) damp δ 1 where
  radius := zero_lt_one
  d_nonneg := damp_pos
  bounds x hx u hu := by
    have H : At e v G d x := ⟨B, hx⟩
    have hu : u ≪ 1 := Dom.of_le (by simpa using hu)
    exact ⟨H.shift_ob hu, H.cross_ob hu, (H.src_ob hu).fst.mono (ba x), (H.src_ob hu).snd,
      H.lapse_ob hu, H.lapse_pos hu⟩
  small _ _ := by
    simp_rw [src_zero]
    exact ⟨Sym.zero, Sym.zero⟩
  f_y x hx u hu r _ hr :=
    (show At e v G d x from ⟨B, hx⟩).f_y (Dom.of_le (by simpa using hu)) hr

/-! ### Construction -/

/-- Data for perturbation system, computed from gate state `g`. -/
def data (G : ℝ) (v g : DN.Field) : DN.Field :=
  fun x => (w x)⁻¹ • (field G g x - field G v x)

lemma scale_sub (d s t) :
    scale d s - scale d t = scale d 1 * (s-t) := by
  ext <;> simp [scale, mul_sub]

lemma pow_D (x) : D x ^ (-3/2 : ℝ) = w x := by
  rw [Real.rpow_def_of_pos (D_pos x), D, Real.log_exp, w]
  ring_nf

lemma At.here_ob (H : At e v G d x) : OB n (here G x) 0 1 :=
  ((id_zero n).prodMk (Sym.const H.y1)).qthen (atY_ob n H.sph (Dom.zero.prodMk H.y1))

variable {ε : ℋ ℝ} {γ : ℋ (X 4 → Mat 4)} {g : ℋ DN.Field}

lemma At.data_ob (H : At e v G d x) (hg : GateLift v (Real.exp G) d ε γ g)
    (hx : Ev (x.1.1 + x.1.2 = 0)) :
    OB K (data G v g) x ε := by
  have hb := hg.close (D := D x) (x := here G x 0) (by
    evt [H.D_ge, H.half, H.hx, hx] with ge hd hx eq
    rw [← point_here]
    exact ⟨ge, by rw [here_zero]; norm_num, (point_lip hd hx G).mpr eq⟩)
  simp only [pow_D] at hb
  have hc : OB K (fun y => cyl G g y - cyl G v y) x (ε * w x) := by
    apply offset
    simp_rw [cyl_add, scale_sub]
    have hs : OB K (fun t => scale (D t) 1) 0 1 :=
      (((Sym.fixed (-2 : ℝ)).qsmul (id_zero K).fst.fst).prodMk (Sym.fixed 1)).qpost smooth_scale
    simpa only [one_mul, Pi.sub_apply] using
      hs.mul (H.here_ob.qthen (hb.lower (by decide)))
  have hf : OB K (fun y => field G g y - field G v y) x (ε * w x) := by
    simpa only [field, compress, mul_sub, one_mul] using
      (((h_ob G K x).mono H.h1).qpost smooth_factor).mul hc
  have wi : OB K (fun y => (w y)⁻¹) x (w x)⁻¹ := by
    apply offset
    simp_rw [w_add, mul_inv]
    exact smul_left (Sym.const Dom.refl) ((id_zero K).qpost (smooth_w.inv (fun y => (w_pos y).ne')))
  apply (wi.smul hf).mono
  refine Dom.of_le ?_
  evt []
  rw [mul_comm ε, inv_mul_cancel_left₀ (w_pos x).ne', Real.norm_eq_abs]

def build (G : ℝ) (v u : DN.Field) : DN.Field :=
  recover G (plus (field G v) u)

lemma built (G v u) : field G (build G v u) = plus (field G v) u :=
  field_recover ..

lemma wider {d} (hG : Real.exp G < e.width) (hd : d < e.width) (half : d < 1/2)
    {x} (hx : x ∈ W d) : point G x ∈ tube e.shape := by
  obtain ⟨⟨hu, hy, hz⟩, hs⟩ := (point_mem half G x).mpr hx
  exact mem_shape (by linarith) ⟨mul_nonneg (by linarith) hy.le, hz.trans hG.le⟩ hs

/-- Recover raw solution and propagate physical constraints from the gate. -/
lemma sol_build {g u : DN.Field} {d : ℝ} {s : Set Plane}
    (hv : Model e v) (hG : Real.exp G < e.width) (hd : d < e.width)
    (hs : IsOpen s) (hs' : lip G d ⊆ s) (hg : Sol 4 g s)
    (hr : COn 100 u (W d))
    (hu : ∀ x ∈ W d, Char.PDEAt 1 (system G v) u x ∧
      (x.1.1 + x.1.2 = 0 → u x = data G v g x)) :
    Sol 100 (build G v u) (strip G d) ∧ EqOn (build G v u) g (tube (lip G d)) := by
  have half := hd.trans hv.width_lt
  have hv' (x) (hx : x ∈ W d) := hv.sol.smooth _ (wider hG hd half hx)
  have reg : COn 100 (build G v u) (tube (strip G d)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := represent half hy
    refine reg_recover G (by linarith [hy.1.1]) hy.1.2.1 ?_
    rw [coord_point]
    exact reg_plus (reg_field G ((hv' x hx).lower (by decide))) (hr x hx)
  have sat (y) (hy : y ∈ tube (strip G d)) : Sat (build G v u) y := by
    obtain ⟨x, hx, rfl⟩ := represent half hy
    rw [← equation_iff ((reg _ hy).lower (by decide)), built]
    exact equation_plus ((hv' x hx).lower (by decide)) ((hr x hx).lower (by decide))
      (hv.sol.perfect _ (wider hG hd half hx)).sat (hu x hx).1
  have gate : EqOn (build G v u) g (tube (lip G d)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := represent half ⟨lip_strip half hy.1, hy.2⟩
    rw [← field_inj, built, plus, (hu x hx).2 ((point_lip half hx G).mp hy),
      data, smul_inv_smul₀ (w_pos x).ne']
    abel
  have incl : tube (lip G d) ⊆ tube s := fun _ h => ⟨hs' h.1, h.2⟩
  refine ⟨⟨reg, perfect_wedge (c := -1+d) (by linarith) (Real.exp_pos G) rfl rfl
    (reg.lower (by decide)) sat (fun _ hx => (hg.smooth _ (incl hx)).lower (by decide))
    (fun _ hx => ⟨hg.perfect _ (incl hx), hg.jet_agree (by decide) ?_ (incl hx)⟩) gate⟩, gate⟩
  rw [hs.interior_eq]
  exact subset_closure

/-! ### Transfer uniform estimates to each solution. -/

omit [NormedSpace ℝ α] in
lemma bounded {τ : Type} [Norm τ] {s : ℋ (Set α)} {f : ℋ (α → τ)}
    (h : ∀ x : ℋ α, Ev (x ∈ s) → f x ≪ 1) :
    Ev (∃ c : ℝ, ∀ x ∈ s, ‖f x‖ ≤ c) := by
  obtain ⟨c, _, hc⟩ := Dom.uniform (p := fun x => x ∈ s) (x := f) (a := fun _ => 1) h
  evt [hc]
  exact ⟨_, hc.2⟩

def Uniform (k : ℕ) (f : α → β) (s : Set α) :=
  ∀ x : ℋ α, Ev (x ∈ s) → OB k f x 1

lemma uniform_aux {k : ℕ} {f : α → β} {s : Set α}
    (hr : COn k f s)
    (hb : ∀ w : List ι, w.length ≤ k → ∃ c : ℝ, ∀ x ∈ s, ‖pds w f x‖ ≤ c) :
    Uniform k f s := by
  intro x hx
  refine OB.intro (hx.mono fun h => hr _ h) (fun w hw => ?_)
  obtain ⟨c, hc⟩ := hb w hw
  exact (Dom.const c).mono_left (hx.mono fun hx => (hc _ hx).trans (le_abs_self _))

lemma uniform [Finite ι] {k : ℕ} {s : ℋ (Set α)} {f : ℋ (α → β)}
    (h : ∀ x : ℋ α, Ev (x ∈ s) → OB k f x 1) : Ev (Uniform k f s) := by
  have hr : Ev (COn k f s) :=
    Ev.forall_imp.mpr fun x hx => (h x hx).uc k le_rfl
  have hb : Ev (∀ w : List ι, w.length ≤ k → ∃ c : ℝ, ∀ x ∈ s, ‖pds w f x‖ ≤ c) :=
    Ev.forall_words fun w hw => bounded fun x hx => (h x hx).jet _ (by exact_mod_cast hw)
  evt [hr, hb]
  exact uniform_aux hr hb

lemma det_field (G v x) : det (field G v x) = det (v (point G x)) := by
  simp [field, det, E, compress, factor, z, cyl, scale, iz.p]

lemma F_field (G v x) : F (field G v x) = F (v (point G x)) := by
  simp [field, F, compress, factor, z, cyl, scale, iz.p]

lemma At.det_bg (H : At e v G d x) :
    ∃ a > 0, Ev (a ≤ det (field G v x)) := by
  have hg := H.hg
  have eq (x : Shell) : det (field G v x) = det (cyl G v x) := by
    simp [field, det, E, compress, factor, z]
  simp_rw [eq, cyl_here]
  refine (H.hv.bounds ?_).2
  evt [H.D_ge, H.hd, H.half, H.hx] with ge hd half hx
  rw [← point_here]
  exact ⟨ge, by rw [here_zero]; norm_num, wider hg hd.2 half hx⟩

lemma At.est (H : At e v G d x) {u : ℋ DN.Field} (hu : OB 100 u x ε) (he : Cv ε 0) :
    OB 100 (field G (build G v u)) x 1 ∧
      ∃ a > 0, Ev (a ≤ det (field G (build G v u) x)) := by
  simp_rw [built]
  have h := ((w_ob 100 x).mono H.w1).qsmul hu
  refine ⟨(H.field_ob.lower (by decide)).add (h.mono he.dom), ?_⟩
  obtain ⟨s, hs⟩ := H.field_ob.val.exists_cv
  have hp : Cv (plus (field G v) u x) s := by
    simpa only [add_zero] using! hs.add (h.val.cv_zero he)

  obtain ⟨a, ha, hx⟩ := H.det_bg
  have hd : ContinuousAt det s := det_cont.continuousAt
  have hle := ge_of_tendsto (hs.post hd) hx
  exact ⟨a/2, by positivity, ((hp.post hd).ev (lt_mem_nhds ((half_lt_self ha).trans_le hle))).mono
    (fun h => h.le)⟩

lemma pack_of {d} {v : DN.Field} (hd : 0 < d ∧ d < 1/2) (hs : Sol 100 v (strip G d))
    (hb : Uniform 100 (field G v) (W d))
    (hf : ∃ c : ℝ, ∀ x ∈ W d, ‖F (field G v x)‖ ≤ c)
    (hl : ∃ a > 0, ∀ x ∈ W d, a ≤ det (field G v x))
    (hist : ∃ e r u, Tracks G d v e r u) :
    Pack G d v := by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨a, ha, hl⟩ := hl
  refine ⟨hd, hs, ⟨a, ha, fun y hy => ?_⟩, ⟨-c, fun y hy => ?_⟩,
    fun x hx => hb x (hx.mono fun hx => (point_mem hd.2 G x).mp hx), hist⟩
  · obtain ⟨x, hx, rfl⟩ := represent hd.2 hy
    simpa only [det_field] using hl x hx
  · obtain ⟨x, hx, rfl⟩ := represent hd.2 hy
    rw [← F_field]
    exact (abs_le.mp (hf x hx)).1

/-- Produce (eventually, for close data) the raw solution with control through the wedge. -/
public lemma evolve (hv : Model e v) (hc : e.GateClose (Real.exp G) d ε γ)
    (hg : GateLift v (Real.exp G) d ε γ g) :
    Ev (∃ f, Pack G d f ∧ EqOn f g (tube (lip G d))) := by
  have hG := hc.gate_lt
  have b : Base e v G d := ⟨hv, hG, hc.margin⟩
  have he := hc.tol_small
  have hs : Char.Small ε := ⟨hc.tol_pos, fun a ha => he.ev (gt_mem_nhds ha)⟩
  obtain ⟨u, hu, ho⟩ := Char.exists_on_wedge (k := 100) (by decide)
    (b.half.mono fun hd => pm_le hd) hs (tame b ε) (g := data G v g) (fun x hx => by
      have H : At e v G d x := ⟨b, hx.mono And.left⟩
      exact H.data_ob hg (hx.mono And.right))
  have reg : Ev (COn 100 u (W d)) :=
    Ev.forall_imp.mpr fun x hx => (ho x hx).uc _ le_rfl
  have est (x : ℋ Shell) (hx : Ev (x ∈ W d)) :=
    (show At e v G d x from ⟨b, hx⟩).est (ho x hx) he
  have hb := uniform (s := W d) (k := 100) (fun x hx => (est x hx).1)
  have hf := bounded (s := W d) (f := fun x => F (field G (build G v u) x))
    (fun x hx => ((est x hx).1.qpost smooth_F).val)
  -- Only need positivity with some lower bound for each solution; ε itself will do.
  have hl : Ev (∀ x ∈ W d, ε ≤ det (field G (build G v u) x)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨a, ha, hl⟩ := (est x hx).2
    evt [he.ev (gt_mem_nhds ha), hl] with he hl
    exact he.le.trans hl

  have hj := uniform (s := W d) (k := 100) (f := u) (fun x hx => (ho x hx).mono he.dom)
  evt [hu, reg, hb, hj, hf, hl, hc.tol_pos, hg.sol, b.hd, b.half] with
    hu reg hb hj hf hl pos hg hd half
  obtain ⟨_, hs, hs', hg, _⟩ := hg
  obtain ⟨sol, eq⟩ := sol_build hv hG hd.2 hs hs' hg reg hu.2
  refine ⟨_, pack_of ⟨hd.1, half⟩ sol hb hf ⟨_, pos, hl⟩ ⟨e, v, u, hv, congrFun (built ..), ?_⟩, eq⟩
  exact fun x hx => hj x (hx.mono fun hx => (point_mem half G x).mp hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge
