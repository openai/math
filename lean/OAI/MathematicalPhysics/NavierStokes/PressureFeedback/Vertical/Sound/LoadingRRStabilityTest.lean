module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Sound
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WrapperRoute
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Loading the RR stability test

Fix mode, carrier and label point. Pick rates and the encounter slot;
charge each detail on its own frequency scale after averaging out
faster angles. Level 0 is reserved for the passive probe angle,
including its (fixed) mode frequency in the carrier.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Sound

open Analysis.AsymptoticField Set PressureFeedback Principal Relay Wrapper
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

set_option autoImplicit false

variable [Scale]

section

/-- Travel settings: discount kernel and price weight on the virtual span. -/
structure Trip (g : Deck) where
  δ : Discount
  w : 𝓡 → ℝ
  start : g.start ∈ g.span
  short (t) : t ∈ g.span → ‖t - g.start‖ ≤ 1
  pos (t) : t ∈ g.span → 0 < w t
  mono : MonotoneOn w g.span
  δ_ni : NearlyInternalOn (Function.uncurry δ) {z | z.2 ≤ z.1}
  cost {t s} : s ≤ t → ‖δ t s‖ ≤ 1
  chain {t s r} : s ≤ t → r ≤ s → δ t s * δ s r = δ t r

variable {g : Deck} (d : Trip g)

open Classical in
def Trip.clip (t : 𝓡) : g.span :=
  if h : t ∈ g.span then ⟨t, h⟩ else ⟨_, d.start⟩

lemma Trip.coe_clip {t} (ht : t ∈ g.span) : (d.clip t : 𝓡) = t := by
  rw [Trip.clip, dite_eq_left ht]

@[simp] lemma Trip.clip_coe (t : g.span) : d.clip t = t :=
  Subtype.ext (d.coe_clip t.2)

def Trip.tube : Tube g.span where
  I := g.span
  o := g.start
  path := d.clip
  start := d.start
  interval _ ht := ⟨ht.1, Icc_subset_Icc_right ht.2⟩
  length := d.short
  speed := fun _ => 1
  speed_ni := NearlyInternalOn.const _
  speed_le _ _ := norm_one.le
  δ t s := d.δ t s
  δ_ni t _ := (d.δ_ni.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id)
    (fun _ h => h.2)).ofReal
  δ_le _ _ _ hs := by simpa using d.cost hs.2
  chain _ _ _ hs _ hr := by rw [← map_mul, d.chain hs.2 hr.2]

def Trip.weight : d.tube.Weight where
  w := d.w
  pos := d.pos
  mono := d.mono

section
omit [Scale]

def level (i : Index) := if i = probe then 0 else (FinalInsertion.Master.slot i).val + 2

lemma level_probe : level probe = 0 := ite_eq_left rfl

lemma real_level {i : Index} (h : i ≠ probe) :
    level i = (FinalInsertion.Master.slot i).val + 2 := ite_eq_right h

lemma level_lt (i) : level i < 19 := by
  by_cases e : i = probe
  · rw [e, level_probe]; decide
  rw [real_level e]
  exact Nat.add_lt_add_right (FinalInsertion.Master.slot i).isLt 2

end

variable [p : Params]

structure Rates (r : ℕ → ℝ) : Prop where
  one (q) : 1 ≤ r q
  high (i) : exp (Deck.angleRate i) ≤ r (level i)

lemma Rates.subset {r} (h : Rates r) (x y) :
    Principal.dirs level r ⊆ {v | (0, 0, v) ∈ Deck.cap x y} := by
  intro v hv
  refine ⟨?_, fun i => (hv i).trans ?_⟩
  · simp [Relay.dirs, Real.exp_nonneg]
  · rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (h.high i)

/-- Symbol at the given angle rates. -/
structure Eligible (g : Deck) (r : ℕ → ℝ) (a : 𝓡 → Ang → 𝓒) : Prop where
  ni : NearlyInternalOn (Function.uncurry a) (g.span ×ˢ univ)
  reg : ∀ t ∈ g.span, Regular (a t)
  jet : ∃ C, ∀ t ∈ g.span, ∀ θ, JetBound (Principal.dirs level r) (a t) θ C
  periodic : ∀ t ∈ g.span, ∀ i, Function.Periodic (a t) (axis i)

structure Terrain (r : ℕ → ℝ) (R : Realm g.span Index) : Prop where
  n : R.n = 19
  lev : R.lev = level
  tube : R.tubes = {d.tube}
  rates : Rates r
  rate : R.rate = r
  write (a) : Eligible g r a →
    ∃ b, ∀ t ∈ g.span, ∀ θ, R.eval (d.clip t) θ b = a t θ

/-- The frequency includes the probe. -/
def radial (e : Ship) (x : AsymptoticVector3) (m ξ : 𝓡) : Vec 𝓒 :=
  cVec (ξ • asymptoticUnitVec 2 + (2 * cpi * m) • e.reed.grad probe x)

variable {R : Realm g.span Index}

structure Loaded (e : Ship) (x : AsymptoticVector3) (m ξ : 𝓡) (floor : ℝ)
    (c : Chart R) (s : Stack R) : Prop where
  ready : c.Ready
  cost : c.E = ShearAmplifier.cap 811.9
  floor_le : max floor ‖ξ‖ ≤ c.ν
  shift (t θ) : R.ve t θ c.ζ = radial e x m ξ
  normal (i) (hi : i ≠ probe) (t θ) :
    R.ve t θ (c.k i) = c.length (R.lev i) • cVec (e.reed.grad i x)
  /-- Price of all wavelength errors not neutralized by averaging out faster angles.
  The probe wavelength error is included except on mode zero, where we can
  neutralize it too. -/
  mist {q} (hq : q ∈ c.active) (i) (hi : R.lev i ≤ q) (hm : i ≠ probe ∨ m ≠ 0) :
    0 < ‖FinalInsertion.Master.pitch i‖ ∧ ‖FinalInsertion.Master.pitch i‖⁻¹ ≤ c.freq q * c.E ^ 25
  stage : c.p.Stage s
  rr : c.p.RR s d.weight
  near (t) (ht : t ∈ g.span) (θ) :
    let n := s.N R.n
    let F := g.F (t, x, fix θ)
    ‖cMat (Fᵀ * F) - R.me (d.clip t) θ n.G‖ ≤ (ShearAmplifier.cap 812)⁻¹ ∧
    ‖cMat (g.B (t, x, fix θ)) - R.me (d.clip t) θ n.B‖ ≤ (ShearAmplifier.cap 812)⁻¹

/-- Off-lane case meets no oscillation. -/
structure Blank (g : Deck) (x : AsymptoticVector3) : Prop where
  off : x ∉ g.lanes
  frame : ∀ t ∈ g.span, ∀ θ,
    let F := g.F (t, x, θ)
    let B := g.B (t, x, θ)
    F.det = 1 ∧ ‖F‖ ≤ ShearAmplifier.cap 811.8 ∧ Bᵀ = -B ∧
    ‖B‖ ≤ ShearAmplifier.cap 811.8 ∧ ‖B 0 1‖ ≤ (ShearAmplifier.cap 813)⁻¹

end

/-!
## Building the stability realm

Paper III. The real-time RR realm: eligibility just means the full space
of symbols at prescribed angular rates, periodic, jointly near-internal.
Mixed time-space derivatives are deliberately not priced. A uniform
jet bound (at an arbitrary scale of values) suffices; for closures,
upgrade this to a sharp one from values by interpolation.
-/

open scoped Topology

variable [param : Params] {g : Deck} {r : ℕ → ℝ}
  {f k : 𝓡 → Ang → 𝓒}

private lemma near (h : Rates r) : Principal.dirs level r ∈ 𝓝 0 :=
  Filter.eventually_all.mpr fun i =>
    (continuous_apply i).norm.continuousAt.eventually
      (ge_mem_nhds (by simpa using lt_of_lt_of_le zero_lt_one (h.one (level i))))

namespace Eligible
section
omit param

private lemma congr (h : Eligible g r f) (e : EqOn f k g.span) : Eligible g r k := by
  obtain ⟨C, j⟩ := h.jet
  refine ⟨h.ni.congr (fun _ hp => congrFun (e hp.1).symm _), ?_, ⟨C, ?_⟩, ?_⟩ <;>
    intro t ht <;> rw [← e ht]
  · exact h.reg t ht
  · exact j t ht
  · exact h.periodic t ht

private lemma const (c : 𝓒) : Eligible g r (fun _ _ => c) :=
  ⟨.const _, fun _ _ => .const _, ⟨_, fun _ _ _ => .const _⟩, fun _ _ _ _ => rfl⟩

private lemma add (h : Eligible g r f) (h' : Eligible g r k) :
    Eligible g r (fun t θ => f t θ + k t θ) := by
  obtain ⟨_, j⟩ := h.jet; obtain ⟨_, j'⟩ := h'.jet
  exact ⟨h.ni.add h'.ni, fun _ ht => (h.reg _ ht).add (h'.reg _ ht),
    ⟨_, fun _ ht _ => (j _ ht _).add (j' _ ht _)⟩,
    fun _ ht i => (h.periodic _ ht i).add (h'.periodic _ ht i)⟩

private lemma mul (h : Eligible g r f) (h' : Eligible g r k) :
    Eligible g r (fun t θ => f t θ * k t θ) := by
  obtain ⟨_, j⟩ := h.jet; obtain ⟨_, j'⟩ := h'.jet
  exact ⟨h.ni.mul h'.ni, fun _ ht => (h.reg _ ht).mul (h'.reg _ ht),
    ⟨_, fun _ ht _ => (j _ ht _).mul (j' _ ht _)⟩,
    fun _ ht i => (h.periodic _ ht i).mul (h'.periodic _ ht i)⟩

private lemma shift (h : Eligible g r f) (v : Ang) :
    Eligible g r (fun t θ => f t (θ + v)) := by
  obtain ⟨C, j⟩ := h.jet
  simp only [add_comm _ v]
  have u (t) (ht : t ∈ g.span) : Regular (fun θ => f t (v + θ)) :=
    (h.reg t ht).comp ((RegularOn.const _).add .id) (mapsTo_univ ..)
  refine ⟨h.ni.comp (.prod NearlyInternalOn.id.fst (.add (.const v) NearlyInternalOn.id.snd))
    (fun _ hp => ⟨hp.1, trivial⟩), u, ⟨C, ?_⟩, ?_⟩
  · intro t ht θ
    exact (j _ ht _).comp_affine v (ContinuousLinearMap.id ..) (mapsTo_id _)
  · intro t ht i θ
    dsimp only
    rw [← add_assoc, h.periodic _ ht i]

private lemma at_value (h : Eligible g r f) {t} (ht : t ∈ g.span) {B}
    (b : ∀ θ, ‖f t θ‖ ≤ B) (θ) : JetBound (Principal.dirs level r) (f t) θ B := by
  obtain ⟨_, j⟩ := h.jet
  exact (h.reg t ht).interp isOpen_univ subset_rfl JetThick.univ.step
    (fun _ _ => j _ ht _) (fun _ _ => b _) θ trivial

end

private lemma derivative (hr : Rates r) (h : Eligible g r f) (v : Ang) :
    Eligible g r (fun t => dirDerivWithin univ v (f t)) := by
  obtain ⟨ε, he, e⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (near hr)
  obtain ⟨_, j⟩ := h.jet
  refine ⟨?_, fun t ht => (h.reg t ht).cd uniqueDiffOn_univ v,
    ⟨_, fun t ht θ => (j t ht θ).dirDerivWithin_of_ball_subset he e v⟩, ?_⟩
  · exact (h.ni.swapPair.cds_cjet (g := fun θ t => f t θ) h.reg isOpen_univ (near hr)
      JetThick.univ (fun t ht _ _ => j t ht _) [v]).swapPair
  · intro t ht i θ
    rw [← dirDerivWithin_comp_add_right, funext (h.periodic t ht i)]

private lemma collect (hr : Rates r)
    {u : 𝓡 → 𝓡 → Ang → 𝓒} {a : 𝓡} {b : 𝓡 → 𝓡} {B : ℝ}
    (bn : NearlyInternalOn b g.span) (short : ∀ t ∈ g.span, ‖b t - a‖ ≤ 1)
    (n : NearlyInternalOn (fun p : (𝓡 × Ang) × 𝓡 => u p.1.1 p.2 p.1.2)
      {p | p.1.1 ∈ g.span ∧ p.2 ∈ uIcc a (b p.1.1)})
    (h : ∀ t ∈ g.span, ∀ s ∈ uIcc a (b t), Regular (u t s) ∧
      (∀ θ, JetBound (Principal.dirs level r) (u t s) θ B) ∧
      (∀ i, Function.Periodic (u t s) (axis i))) :
    Eligible g r (fun t θ => intervalIntegral a (b t) (fun s => u t s θ)) := by
  have at_t t (ht : t ∈ g.span) :=
    regularOn_intervalIntegral_cjet (f := fun θ s => u t s θ)
      (n.comp (.prod
        ((NearlyInternalOn.const t).prod NearlyInternalOn.id.fst) NearlyInternalOn.id.snd)
        (fun _ hp => ⟨ht, hp.2⟩))
      (fun s hs => (h t ht s hs).1) (near hr) JetThick.univ
      (fun s hs θ _ => (h t ht s hs).2.1 θ)
  refine ⟨?_, fun t ht => (at_t t ht).1, ⟨B, ?_⟩, ?_⟩
  · apply NearlyInternalOn.ci _ (.const _) (bn.comp NearlyInternalOn.id.fst (fun _ hp => hp.1))
    exact n.mono fun _ hp => ⟨hp.1.1, hp.2⟩
  · intro t ht θ
    exact ((at_t t ht).2.1 θ trivial).mono (mul_le_of_le_one_left
      ((h t ht _ left_mem_uIcc).2.1 θ).nonneg (short t ht))
  · exact fun t ht i θ => intervalIntegral_congr fun s hs => (h t ht s hs).2.2 i θ

private lemma prim (d : Trip g) (hr : Rates r) (h : Eligible g r f) :
    Eligible g r (fun t θ => d.tube.prim (fun s => f s θ) t) := by
  simp only [Tube.prim, Trip.tube, mul_one]
  have mem {t} (ht : t ∈ g.span) {s} (hs : s ∈ uIcc g.start t) :
      s ∈ g.span ∧ s ≤ t := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨⟨hs.1, hs.2.trans ht.2⟩, hs.2⟩
  obtain ⟨B, j⟩ := h.jet
  refine collect hr (B := B) .id d.short ?_ ?_
  · exact ((d.δ_ni.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
      (fun _ hp => (mem hp.1 hp.2).2)).ofReal).mul
      (h.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
        (fun _ hp => ⟨(mem hp.1 hp.2).1, trivial⟩))
  · intro t ht s hs
    obtain ⟨ms, le⟩ := mem ht hs
    exact ⟨(RegularOn.const _).mul (h.reg s ms), fun θ =>
      ((JetBound.const _).mul (j s ms θ)).mono
        (mul_le_of_le_one_left (j s ms θ).nonneg (by simpa using d.cost le)),
      fun i θ => congrArg (_ * ·) (h.periodic s ms i θ)⟩

end Eligible

namespace Trip

variable (d : Trip g)

section

omit param

private def alg (r : ℕ → ℝ) : Subalgebra 𝓒 (g.span → Ang → 𝓒) where
  carrier := {a | Eligible g r (fun t => a (d.clip t))}
  add_mem' := Eligible.add
  mul_mem' := Eligible.mul
  algebraMap_mem' c := Eligible.const c

private lemma mem_alg {a} (h : Eligible g r a) :
    (fun t : g.span => a t) ∈ d.alg r :=
  h.congr (fun _ ht => congrArg a (d.coe_clip ht).symm)

private lemma tests : Tests (d.alg r) d.clip g.span :=
  fun _ h => Eligible.ni h

end

private lemma integral (hr : Rates r) {u : 𝓡 → g.span → Ang → 𝓒}
    (e : ∀ s ∈ Icc 0 1, u s ∈ d.alg r)
    (b : ∃ B, ∀ s ∈ Icc 0 1, ∀ x θ, ‖u s x θ‖ ≤ B)
    (j : Joint (d.alg r) u (Icc 0 1)) :
    (fun x θ => intervalIntegral 0 1 (fun s => u s x θ)) ∈ d.alg r := by
  obtain ⟨B, b⟩ := b
  refine Eligible.collect hr (u := fun t s => u s (d.clip t)) (B := B)
    (.const _) (by simp) ?_ ?_
  · exact (j (tests d)).comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      fun _ hp => ⟨by simpa using hp.2, hp.1, trivial⟩
  · intro t ht s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact ⟨Eligible.reg (e s hs) t ht, Eligible.at_value (e s hs) ht (b s hs _),
      Eligible.periodic (e s hs) t ht⟩

private def realm (hr : Rates r) : Realm g.span Index where
  n := 19
  lev := level
  lt := level_lt
  rate := r
  one_le_rate := hr.one
  alg := d.alg r
  reg _ h x := by simpa using Eligible.reg h x x.2
  periodic _ h x := by simpa using Eligible.periodic h x x.2
  jet _ h := by
    obtain ⟨B, j⟩ := Eligible.jet h
    exact ⟨B, fun x => by simpa using j x x.2⟩
  closed_dirDerivWithin _ h i := Eligible.derivative hr h (axis i)
  closed_shift _ h i _ t := Eligible.shift h (t • axis i)
  closed_intervalIntegral _ := integral d hr
  tubes := {d.tube}
  tests := by rintro _ rfl; exact tests d
  cover x := ⟨_, rfl, x, x.2, d.clip_coe x⟩
  primitive _ h := by
    refine ⟨_, mem_alg d (Eligible.prim d hr h), ?_⟩
    rintro _ rfl
    exact fun t ht θ => congrArg (d.tube.prim _) (d.coe_clip ht)

lemma terrain (hr : Rates r) : ∃ R, Terrain d r R :=
  ⟨realm d hr, rfl, rfl, rfl, hr, rfl, fun a h =>
    ⟨Realm.pack _ (mem_alg d h), fun _ ht θ =>
      (Realm.eval_pack ..).trans (congrFun (congrArg a (d.coe_clip ht)) θ)⟩⟩

end Trip

/-! ## Reading tests in the realm -/

variable {R : Realm g.span Index} {d : Trip g}
    {e : Ship} {x : AsymptoticVector3} {m ξ : 𝓡} {a : Sheet} {v : Vec R.A}

def Reports (d : Trip g) (v : Vec R.A) (a : Sheet) : Prop :=
  ∀ t ∈ g.span, ∀ θ, R.ve (d.clip t) θ v = a t θ

lemma Signal.reports (s : Signal g x m a) (tr : Terrain d r R) :
    ∃ v : Vec R.A, Reports d v a := by
  have coord j : Eligible g r (fun t θ => a t θ j) := by
    obtain ⟨_, k⟩ := s.jet
    exact ⟨s.ni.apply j, fun t ht => (s.reg t ht).apply j,
      ⟨_, fun t ht θ => ((k t ht θ).mono_set (tr.rates.subset ..)).apply j⟩,
      fun t ht i θ => congrFun (s.periodic i t ht θ) j⟩
  choose v h using fun j => tr.write _ (coord j)
  exact ⟨v, fun t ht θ => funext fun j => h j t ht θ⟩

namespace Reports
variable (rep : Reports d v a)
include rep

omit param in
lemma cost {X} : d.weight.Cost v X ↔ Soft g d.w a X :=
  forall₂_congr fun t ht => forall_congr' fun θ => by
    change (‖R.ve (d.clip t) θ v‖ ≤ _) ↔ _
    rw [rep t ht]; rfl

variable (sig : Signal g x m a) {t : 𝓡} (ht : t ∈ g.span)

include sig ht

private lemma dp (θ) (k) :
    R.eval (d.clip t) θ (R.d probe (v k)) = cfreq 1 m * a t θ k := by
  have eq : (fun z => R.eval (d.clip t) (θ + z • axis probe) (v k)) =
      fun z : 𝓡 => cchar 1 m z * a t θ k := by
    funext z
    rw [← Realm.ve_apply, rep t ht, axis, ← Pi.single_smul, smul_eq_mul, mul_one, sig.mode t ht]
    rfl
  have j := R.deriv_axis probe (d.clip t) θ (v k) 0
  rw [zero_smul, add_zero, eq] at j
  simpa only [cchar_zero, mul_one] using j.unique ((hasDerivAt_cchar ..).mul_const _)

omit rep sig ht in
private lemma radial_work (e : Ship) (x : AsymptoticVector3) (m ξ : 𝓡) (j : Fin 3) (z : 𝓒) :
    cI * (radial e x m ξ j * z) =
      (cI * ((ξ * asymptoticUnitVec 2 j : 𝓡) : 𝓒)) * z +
      e.reed.grad probe x j • (cfreq 1 m * z) := by
  change cI * (((ξ * asymptoticUnitVec 2 j + (2 * cpi * m) * e.reed.grad probe x j : 𝓡) : 𝓒) * z) = _
  rw [cfreq, div_one, map_add, map_mul (y := e.reed.grad probe x j)]
  simp only [Algebra.smul_def]
  ring

lemma derivative (tr : Terrain d r R) {c : Chart R} {s} {floor}
    (h : Loaded d e x m ξ floor c s) (θ) (j k : Fin 3) :
    R.eval (d.clip t) θ (c.D j (v k)) = D e x ξ j (a t) θ k := by
  have deriv (i) :
      R.eval (d.clip t) θ (R.d i (v k)) =
      dirDerivWithin univ (Pi.single i 1) (a t) θ k := by
    rw [R.eval_d]
    simp only [← Realm.ve_apply, rep t ht]
    exact ((sig.reg t ht).cdr uniqueDiffOn_univ (mem_univ _)).dirDerivWithin_apply _ _
  have filt : Finset.univ.filter (1 ≤ R.lev ·) = Finset.univ.erase probe := by
    ext i
    by_cases p : i = probe
    · simp [p, tr.lev, level_probe]
    · simp [p, tr.lev, real_level p]

  rw [Chart.D_apply, map_add, map_sum, filt, D, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ probe), ← add_assoc]
  congr 1
  · rw [map_smul, map_mul, ← Realm.ve_apply, h.shift, ← Realm.ve_apply, rep t ht,
      Pi.smul_apply, ← deriv, dp rep sig ht]
    exact radial_work ..
  · refine Finset.sum_congr rfl fun i hi => ?_
    have ne := (Finset.mem_erase.mp hi).1
    have lo : 1 ≤ R.lev i := by rw [tr.lev, real_level ne]; omega
    have len := h.ready.length_ne ⟨lo, (R.lt i).trans_eq h.ready.end_eq⟩
    rw [map_smul, map_mul, deriv, ← Realm.ve_apply, h.normal i ne,
      Pi.smul_apply, smul_mul_assoc, inv_smul_smul₀ len, Pi.smul_apply, Algebra.smul_def]
    rfl

end Reports

lemma Signal.D_probe (sig : Signal g x m a) (hm : m = 0)
    {t : 𝓡} (ht : t ∈ g.span) (θ) (z) (j) :
    D e x ξ j (a t) (θ + Pi.single probe z) = D e x ξ j (a t) θ := by
  have flat u : a t (u + Pi.single probe z) = a t u := by
    rw [sig.mode t ht, hm, cchar_zero_left, one_smul]
  simp only [D, flat θ, ← dirDerivWithin_comp_add_right, funext flat]

end PressureFeedback.Vertical.Sound

end

end OAI.MathematicalPhysics.NavierStokes
