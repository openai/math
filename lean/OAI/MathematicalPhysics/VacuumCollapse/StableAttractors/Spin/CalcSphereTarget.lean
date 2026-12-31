module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereModeDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereMode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmonic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Harm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity -- internal
import Mathlib.Analysis.Calculus.Deriv.Polynomial -- internal
import Mathlib.RingTheory.Finiteness.Bilinear

-- internal

/-!
# High angular targets

Implements the construction of C7.5. We do the finite-dimensional
obstruction removal directly with polynomial data (and more generally,
locally finite translates). This keeps spectra finite, so eliminates
a final smooth approximation step.

Given a cutoff L we want fields in `high L` (finite sums of modes of
indices ≥ L) with prescribed behavior:

* `high_poles`, `high_value`: pole jets; value at any point.
* `high_witness`: a north-south field with Lyapunov witness.

Here a field is a scalar plus tangent vector on the two-sphere
(`IsField`, with a fixed radial extension), and modes refer to
the co-rotated action (`Mode`).

Proof steps:

* A field is `Nice` if smooth at the sphere with translates spanning
  a finite-dimensional space; we show this class contains both polynomial data
  (then we can take the fixed radial extension) and low mode sums.
  `high_of_nice`: such a field orthogonal to low modes is high,
  by completeness on Spin. Indeed convolution against *any* Spin
  eigenfunction produces a high field (`moment_pure`, `high_of_pure`);
  test against linear forms killing all high fields.
* Thus, to make such a field high by an admissible correction, we only
  have finitely many linear conditions to satisfy. `correct` implements
  this: a dual test for existence, ensuring corrections preserve pole jets.
* Finally `Shape.obstruction` checks that test in the tricky case: when
  we need to preserve the dynamics (increase along a Lyapunov function).
  The Lyapunov function itself (`shape_exists`) is rigged via the
  low-mode detection set from `samples_R`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin

set_option autoImplicit false

open scoped Accelerate FastAdditive

-- begin internal

namespace Target
open Extensions

open MeasureTheory _root_.Filter Topology

/-! ### Locally finite angular functions -/

section Nice

variable {A B C : Type} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]

/-- On the Spin shell the values lie in a finite-dimensional space. -/
def SmallSpan (a : X 4 → A) : Prop :=
  ∃ S : Submodule ℝ A, FiniteDimensional ℝ S ∧ ∀ p ∈ shell 4, a p ∈ S

lemma SmallSpan.const (a : A) : SmallSpan (fun _ => a) :=
  ⟨Submodule.span ℝ {a}, inferInstance, fun _ _ => Submodule.mem_span_singleton_self _⟩

lemma SmallSpan.any [FiniteDimensional ℝ A] (a : X 4 → A) : SmallSpan a :=
  ⟨⊤, inferInstance, fun _ _ => trivial⟩

lemma SmallSpan.congr {a a' : X 4 → A} (ha : SmallSpan a) (h : Set.EqOn a a' (shell 4)) :
    SmallSpan a' := by
  obtain ⟨S, hs, hS⟩ := ha
  exact ⟨S, hs, fun p hp => h hp ▸ hS p hp⟩

lemma SmallSpan.map {a : X 4 → A} (ha : SmallSpan a) (L : A →ₗ[ℝ] B) :
    SmallSpan (fun p => L (a p)) := by
  obtain ⟨S, hs, hS⟩ := ha
  exact ⟨S.map L, inferInstance, fun p hp => ⟨_, hS p hp, rfl⟩⟩

lemma SmallSpan.add {a b : X 4 → A} (ha : SmallSpan a) (hb : SmallSpan b) :
    SmallSpan (fun p => a p + b p) := by
  obtain ⟨S, hs, hS⟩ := ha
  obtain ⟨T, ht, hT⟩ := hb
  exact ⟨S ⊔ T, inferInstance, fun p hp => Submodule.add_mem_sup (hS p hp) (hT p hp)⟩

lemma SmallSpan.map₂ {a : X 4 → A} {b : X 4 → B} (ha : SmallSpan a) (hb : SmallSpan b)
    (L : A →ₗ[ℝ] B →ₗ[ℝ] C) : SmallSpan (fun p => L (a p) (b p)) := by
  obtain ⟨S, hs, hS⟩ := ha
  obtain ⟨T, ht, hT⟩ := hb
  exact ⟨Submodule.map₂ L S T, Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp hs).map₂ _ (Module.Finite.iff_fg.mp ht)),
    fun p hp => Submodule.apply_mem_map₂ L (hS p hp) (hT p hp)⟩

lemma SmallSpan.actT {a : X 4 → X 3 → X 4} (ha : SmallSpan a) (b : X 4 → X 4) :
    SmallSpan (fun p x => actT (b p) (a p x)) := by
  let L : (X 4 →L[ℝ] X 4) →ₗ[ℝ] (X 3 → X 4) →ₗ[ℝ] (X 3 → X 4) :=
    LinearMap.mk₂ ℝ (fun T f x => T (f x)) (by intros; rfl) (by intros; rfl)
      (by intros; funext x; simp) (by intros; funext x; simp)
  exact (any (fun p => actTL (b p))).map₂ ha L

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Regular at the sphere, with rotations spanning a finite-dimensional
space (as functions on ambient three-space). Includes polynomials.
Closed under linear maps and products, by the basic `SmallSpan` lemmas. -/
structure Nice (f : X 3 → E) : Prop where
  reg : COn ⊤ f (shell 3)
  span : SmallSpan (fun p x => f (act p x))

namespace Nice

variable {f g : X 3 → E} {a b : X 3 → ℝ}

lemma const (v : E) : Nice (fun _ => v) :=
  ⟨fun _ _ => .const _, .const _⟩

lemma self : Nice (fun x => x) := by
  let L : (X 3 →L[ℝ] X 3) →ₗ[ℝ] (X 3 → X 3) := ⟨⟨fun T => T, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact ⟨fun _ _ => contDiffAt_id, (SmallSpan.any actL).map L⟩

lemma add (hf : Nice f) (hg : Nice g) : Nice (fun x => f x + g x) :=
  ⟨fun x h => (hf.reg x h).add (hg.reg x h), hf.span.add hg.span⟩

lemma map (hf : Nice f) (T : E →L[ℝ] F) : Nice (fun x => T (f x)) :=
  ⟨fun x h => (hf.reg x h).clm T, hf.span.map (T.toLinearMap.compLeft _)⟩

lemma neg (hf : Nice f) : Nice (fun x => -f x) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

lemma sub (hf : Nice f) (hg : Nice g) : Nice (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma smul (ha : Nice a) (hf : Nice f) : Nice (fun x => a x • f x) := by
  let L : (X 3 → ℝ) →ₗ[ℝ] (X 3 → E) →ₗ[ℝ] (X 3 → E) :=
    LinearMap.mk₂ ℝ (fun a f x => a x • f x)
      (fun _ _ _ => funext fun _ => add_smul ..)
      (fun _ _ _ => funext fun _ => mul_smul ..)
      (fun _ _ _ => funext fun _ => smul_add ..)
      (fun _ _ _ => funext fun _ => smul_comm _ _ _)
  exact ⟨fun x h => (ha.reg x h).smul (hf.reg x h), ha.span.map₂ hf.span L⟩

lemma mul (ha : Nice a) (hb : Nice b) : Nice (fun x => a x * b x) := ha.smul hb

lemma sum {ι : Type} {s : Finset ι} {f : ι → X 3 → E} (h : ∀ i, Nice (f i)) :
    Nice (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable {d : ℕ} {u v : X 3 → X d}

lemma coord (hu : Nice u) (i) : Nice (fun x => u x i) :=
  hu.map (ContinuousLinearMap.proj i)

lemma dot (hu : Nice u) (hv : Nice v) : Nice (fun x => u x ⬝ᵥ v x) :=
  sum (fun i => (hu.coord i).mul (hv.coord i))

lemma pi (h : ∀ i, Nice (fun x => u x i)) : Nice u := by
  simpa only [X.sum_axis] using
    sum (s := Finset.univ) (fun i => (h i).smul (const (axis (X d) i)))

lemma cons (ha : Nice a) (hu : Nice u) : Nice (fun x => X.cons (a x) (u x)) := by
  apply pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hu.coord i

lemma tail {w : X 3 → X (d+1)} (hw : Nice w) : Nice (fun x => X.tail (w x)) :=
  hw.map (X.tailL d)

lemma pow (ha : Nice a) (n : ℕ) : Nice (fun x => a x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul ha

lemma poly (ha : Nice a) (p : Polynomial ℝ) : Nice (fun x => p.eval (a x)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih ij => simp only [Polynomial.eval_add]; exact ih.add ij
  | monomial n c => simp only [Polynomial.eval_monomial]; exact (const c).mul (ha.pow n)

end Nice
end Nice

/-! ### A finite-spectrum criterion -/

local notation "V" => (X 3 → X 4)

def pair (f g : V) := ∫ x, f x ⬝ᵥ g x ∂(area 3)

variable {f g h : V} {L : ℕ}

lemma pair_comm (f g) : pair f g = pair g f := by
  simp only [pair, dotProduct_comm (f _)]

lemma cont_dot (hf : ContinuousOn f (shell 3)) (hg : ContinuousOn g (shell 3)) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) (shell 3) := by unfold dotProduct; fun_prop

lemma pair_add (hf : ContinuousOn f (shell 3)) (hg : ContinuousOn g (shell 3))
    (hh : ContinuousOn h (shell 3)) : pair (f+g) h = pair f h + pair g h := by
  simp only [pair, Pi.add_apply, add_dotProduct]
  exact integral_add (integrable_area (cont_dot hf hh)) (integrable_area (cont_dot hg hh))

lemma pair_smul (c : ℝ) (f g) : pair (c • f) g = c • pair f g := by
  simp only [pair, Pi.smul_apply, smul_dotProduct, integral_smul]

lemma area_zero {a : X 3 → ℝ} (ha : ContinuousOn a (shell 3))
    (hp : ∀ x ∈ shell 3, 0 ≤ a x) (hz : ∫ x, a x ∂(area 3) = 0) :
    Set.EqOn a (fun _ => 0) (shell 3) :=
  eqOn_of_ae_area ha continuousOn_const
    ((integral_eq_zero_iff_of_nonneg_ae ((ae_area _).mono hp) (integrable_area ha)).mp hz)

lemma field_zero (hf : IsField f) (h : ∀ x ∈ shell 3, f x ⬝ᵥ f x = 0) : f = 0 := by
  funext x
  by_cases hx : x = 0
  · exact hx ▸ hf.at_zero
  · rw [← hf.radial x, Pi.zero_apply, ← len_eq_zero, ← sq_eq_zero_iff, len_sq_dot]
    exact h _ (ang_mem hx)

def low (L : ℕ) : Submodule ℝ V := ⨆ i : Fin L, modes i

local instance (L) : FiniteDimensional ℝ (low L) := by unfold low; infer_instance

lemma low_field (hf : f ∈ low L) : IsField f :=
  (show low L ≤ fields from iSup_le fun _ _ h => (mem_modes.mp h).toIsField) hf

lemma low_orbit (hf : f ∈ low L) {p} (hp : p ∈ shell 4) : orbit p f ∈ low L :=
  (show low L ≤ (low L).comap (orbitL p) from iSup_le fun i _ h =>
    (show modes i ≤ low L from le_iSup (fun i : Fin L => modes i) i)
      ((mem_modes.mp h).orbit hp)) hf

lemma low_cont (hf : f ∈ low L) : COn ⊤ f (shell 3) :=
  Submodule.iSup_induction _ (motive := fun f => COn ⊤ f (shell 3)) hf
    (fun _ _ h => (mem_modes.mp h).smoothOn)
    (fun _ _ => .const _) fun _ _ a b x h => (a x h).add (b x h)

lemma low_nice (hf : f ∈ low L) : Nice f := by
  have : SmallSpan (fun p => orbit p f) := ⟨low L, inferInstance, fun _ => low_orbit hf⟩
  refine ⟨low_cont hf, (this.actT id).congr fun p hp => ?_⟩
  funext x
  simp only [id, orbit, ← actT_mul, mul_conj_of_mem hp, actT_one]

def Orth (L : ℕ) (f) := ∀ g ∈ low L, pair f g = 0

/-- Orthogonal continuous fields. -/
def orthSpace (L : ℕ) : Submodule ℝ V where
  carrier := {f | IsField f ∧ ContinuousOn f (shell 3) ∧ Orth L f}
  zero_mem' := ⟨.zero, continuousOn_const, fun _ _ => by simp [pair]⟩
  add_mem' := by
    rintro f g ⟨hf, cf, pf⟩ ⟨hg, cg, pg⟩
    exact ⟨hf.add hg, cf.add cg, fun v hv => by
      rw [pair_add cf cg (low_cont hv).continuousOn, pf v hv, pg v hv, add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, cf, pf⟩
    exact ⟨hf.smul _, continuousOn_const.smul cf, fun v hv => by rw [pair_smul, pf v hv, smul_zero]⟩

lemma cont_orbit (hf : IsField f) (hc : ContinuousOn f (shell 3)) :
    ContinuousOn (fun p => orbit p f) (shell 4) := by
  apply continuousOn_pi.mpr
  intro x
  by_cases hx : x = 0
  · simp [hx, orbit, hf.at_zero, continuousOn_const]
  have c := hc.comp (show ContinuousOn (fun p => act p (ang x)) (shell 4) by fun_prop)
    (fun _ hp => act_mem hp (ang_mem hx))
  refine (continuous_actT.comp_continuousOn
    ((conjL.continuous.continuousOn).prodMk c)).congr ?_
  exact fun p hp => ((hf.orbit hp).radial x).symm

lemma orthSpace_orbit (hf : f ∈ orthSpace L) {p} (hp : p ∈ shell 4) :
    orbit p f ∈ orthSpace L := by
  obtain ⟨hf, hc, o⟩ := hf
  refine ⟨hf.orbit hp, (actTL (conj p)).continuous.comp_continuousOn
    (hc.comp ((actL p).continuous.continuousOn) (fun _ => act_mem hp)), fun g hg => ?_⟩
  have e : pair (orbit p f) (orbit p (orbit (conj p) g)) = pair f (orbit (conj p) g) :=
    integral_orbit_dot hp _ _
  rwa [← orbit_mul, conj_mul_of_mem hp, orbit_one,
    o _ (low_orbit hg (conj_mem hp))] at e

lemma high_of_pure (hf : f ∈ orthSpace L) {k : ℕ}
    (hk : IsHarm k (fun p => orbit p f)) : f ∈ high L := by
  obtain ⟨hf, hc, o⟩ := hf
  rcases Nat.even_or_odd k with ⟨i, rfl⟩ | odd
  · rw [← two_mul] at hk
    have hi : f ∈ modes i := mem_modes.mpr ⟨hf, hk⟩
    rcases lt_or_ge i L with h | h
    · have h0 := o f ((show modes i ≤ low L from le_iSup (fun i : Fin L => modes i) ⟨i, h⟩) hi)
      have e := area_zero (cont_dot hc hc) (fun x _ => by rw [← len_sq_dot]; positivity) h0
      rw [field_zero hf (fun _ hx => e hx)]
      exact Submodule.zero_mem _
    · exact (show modes i ≤ high L from le_iSup₂_of_le i h le_rfl) hi
  · have : f = 0 := by
      funext x
      have e := (isHarm_pi.mp hk x).parity (by decide) one_mem
      rw [odd.neg_one_pow, neg_one_smul, orbit_one, orbit,
        show conj (-one) = -conj one from map_neg conjL _,
        actT_neg_left, act_neg_left, conj_one', act_one, actT_one] at e
      exact neg_eq_self.mp e.symm
    rw [this]
    exact Submodule.zero_mem _

/- Integration in a finite-dimensional subspace via coordinates. -/

lemma moments {U : Submodule ℝ V} [FiniteDimensional ℝ U] {a : X 4 → V}
    (hc : ContinuousOn a (shell 4)) (ha : ∀ p ∈ shell 4, a p ∈ U) :
    (∀ l : Module.Dual ℝ V, ContinuousOn (fun p => l (a p)) (shell 4)) ∧
    (∀ w : X 4 → ℝ, ContinuousOn w (shell 4) →
      ∃ b ∈ U, ∀ l : Module.Dual ℝ V, l b = ∫ p, w p • l (a p) ∂(area 4)) := by
  classical
  let a' (p) : U := if hp : p ∈ shell 4 then ⟨a p, ha p hp⟩ else 0
  have e (p) (hp : p ∈ shell 4) : (a' p).1 = a p := by simp [a', hp]
  have c : ContinuousOn a' (shell 4) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hc.congr e)
  constructor
  · intro l
    exact ((l.comp U.subtype).continuous_of_finiteDimensional.comp_continuousOn c).congr
      fun p hp => congrArg l (e p hp).symm
  intro w cw
  let T := (Module.finBasis ℝ U).equivFun
  let z p := w p • T (a' p)
  have cz : ContinuousOn z (shell 4) :=
    cw.smul (T.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn c)
  let b := T.symm (∫ p, z p ∂(area 4))
  refine ⟨b, b.2, fun l => ?_⟩
  let F := ((l.comp U.subtype).comp T.symm.toLinearMap).toContinuousLinearMap
  refine (F.integral_comp_comm (integrable_area cz)).symm.trans (integral_congr_ae ?_)
  filter_upwards [ae_area 4] with p hp
  dsimp only [z]
  rw [map_smul]
  change _ • l (T.symm (T (a' p))) = _
  rw [T.symm_apply_apply, e p hp]

lemma dual_test {E : Type} [AddCommGroup E] [Module ℝ E] {U : Submodule ℝ E} {x : E}
    (h : ∀ l : Module.Dual ℝ E, (∀ y ∈ U, l y = 0) → l x = 0) : x ∈ U := by
  apply (Submodule.Quotient.mk_eq_zero U).mp
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp (fun f => h (f.comp U.mkQ) ?_)
  intro y hy
  simp [(Submodule.Quotient.mk_eq_zero U).mpr hy]

/-- Integrating rotations against a degree-k Spin harmonic weight produces
a field whose orbit is harmonic of degree k: on rotating the result,
change variables to rotate the weight. As in `moments` we represent
the field integral by duality. -/
lemma moment_pure {k : ℕ} {w : X 4 → ℝ} (hw : IsAngEig k w)
    (hc : ∀ l : Module.Dual ℝ V, ContinuousOn (fun p => l (orbit p f)) (shell 4))
    (e : ∀ l : Module.Dual ℝ V, l g = ∫ q, w q • l (orbit q f) ∂(area 4)) :
    IsHarm k (fun p => orbit p g) := by
  intro ι s p c hp h
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  have ee (r) (hr : r ∈ shell 4) :
      HasIntegral (area 4) (fun q => w (mul q (conj r)) • l (orbit q f)) (l (orbit r g)) := by
    refine ⟨integrable_area ((hw.comp_map _ (len_rightL (conj_mem hr))).continuousOn.smul
      (hc l)), ?_⟩
    symm
    refine (e (l.comp (orbitL r))).trans ?_
    rw [← integral_area_comp (rightL (conj r)) (len_rightL (conj_mem hr))]
    simp only [LinearMap.comp_apply, orbitL_apply, rightL_apply, ← orbit_mul, mul_assoc',
      conj_mul_of_mem hr, mul_one']
  simp only [map_sum, map_smul]
  refine (HasIntegral.sum (fun i hi => (ee _ (hp i hi)).smul (c i))).unique
    (HasIntegral.zero.congr ?_)
  filter_upwards [ae_area 4] with q hq
  have hz := h (fun r => w (mul q (conj r)))
    ((hw.comp_map (leftL q) (len_leftL hq)).comp_map conjL len_conj)
  simp only [← smul_assoc, ← Finset.sum_smul, hz, zero_smul]

/-- A locally finite field is a sum of modes. Here we state the
consequence needed: if orthogonal to low modes, a sum of high modes. -/
lemma high_of_nice (hf : IsField f) (hn : Nice f) (ho : Orth L f) : f ∈ high L := by
  obtain ⟨U, hU, h⟩ := hn.span.actT conj
  let S := U ⊓ orthSpace L
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.of_injective (Submodule.inclusion (show S ≤ U from inf_le_left))
      (Submodule.inclusion_injective _)
  obtain ⟨hc, hm⟩ := moments (U := S) (cont_orbit hf hn.reg.continuousOn)
    (fun p hp => ⟨h p hp, orthSpace_orbit ⟨hf, hn.reg.continuousOn, ho⟩ hp⟩)
  apply dual_test
  intro l hl
  rw [← orbit_one f]
  refine Harm.zero_of_orthogonal (by decide) (hc l) ?_ one_mem
  intro k w hw
  obtain ⟨g, hg, e⟩ := hm w hw.continuousOn
  rw [← e l]
  exact hl g (high_of_pure hg.2 (moment_pure hw hc e))

/-! ### Removing finitely many moments -/

/-- Ambient representatives before radial extension. -/
def raw : Submodule ℝ V where
  carrier := {f | Nice f ∧ ∀ x ∈ shell 3, x ⬝ᵥ X.tail (f x) = 0}
  zero_mem' := ⟨.const _, by simp⟩
  add_mem' := by
    rintro f g ⟨cf, tf⟩ ⟨cg, tg⟩
    exact ⟨cf.add cg, fun x h => by rw [Pi.add_apply, X.tail_add, dotProduct_add, tf x h, tg x h,
      add_zero]⟩
  smul_mem' := by
    rintro c f ⟨cf, tf⟩
    exact ⟨(Nice.const _).smul cf, fun x h => by rw [Pi.smul_apply, X.tail_smul, dotProduct_smul,
      tf x h, smul_zero]⟩

lemma raw_cont (hf : f ∈ raw) : ContinuousOn f (shell 3) := hf.1.reg.continuousOn

open Classical in
def radial : V →ₗ[ℝ] V where
  toFun f x := if x = 0 then 0 else f (ang x)
  map_add' := by intros; funext; simp; split <;> simp
  map_smul' := by intros; funext; simp; split <;> simp

lemma radial_nonzero (f : V) {x} (hx : x ≠ 0) : radial f x = f (ang x) := ite_eq_right hx

lemma radial_eq (f : V) : Set.EqOn (radial f) f (shell 3) :=
  fun _ h => by rw [radial_nonzero _ (ne_zero_of_mem_shell h), ang_of_mem h]

lemma radial_nice (hf : Nice f) : Nice (radial f) := by
  constructor
  · intro x hx
    have h := ne_zero_of_mem_shell hx
    exact ((hf.reg _ (ang_mem h)).chain (f := ang) (contDiffAt_ang h)).congr_of_eventuallyEq
      ((eventually_ne_nhds h).mono fun y hy => radial_nonzero f hy)
  · refine (hf.span.map radial).congr fun p hp => ?_
    funext x
    by_cases hx : x = 0
    · rw [hx, act_zero]; simp [radial]
    have h : act p x ≠ 0 := len_eq_zero.not.mp (by rwa [len_act_of_mem hp, len_eq_zero])
    dsimp only
    rw [radial_nonzero _ hx, radial_nonzero _ h]
    rw [ang, ang, act_smul, len_act_of_mem hp]

lemma radial_high (hf : f ∈ raw) (o : Orth L f) : radial f ∈ high L := by
  refine high_of_nice ⟨ite_eq_left rfl, ?_, ?_⟩ (radial_nice hf.1) ?_
  · intro x
    by_cases hx : x = 0
    · rw [hx, ang_zero]
    · rw [radial_eq _ (ang_mem hx), radial_nonzero f hx]
  · intro x h; rw [radial_eq _ h, hf.2 x h]
  · intro g hg
    rw [← o g hg]
    refine integral_congr_ae ?_
    filter_upwards [ae_area 3] with x hx
    rw [radial_eq _ hx]

def varc (x : X 3) := 1 - x 0 ^ 2
lemma varc_nice : Nice varc := (Nice.const _).sub ((Nice.self.coord _).pow _)

def damp : V →ₗ[ℝ] V where
  toFun f x := varc x • f x
  map_add' f g := by funext x; exact smul_add _ (f x) (g x)
  map_smul' c f := by funext x; exact smul_comm _ c (f x)

lemma damp_apply (f x) : damp f x = varc x • f x := rfl
lemma damp_raw (hf : f ∈ raw) : damp f ∈ raw :=
  ⟨varc_nice.smul hf.1, fun x h => by rw [damp_apply, X.tail_smul, dotProduct_smul,
    hf.2 x h, smul_zero]⟩

def obs (L : ℕ) : raw →ₗ[ℝ] Module.Dual ℝ (low L) where
  toFun f := {
    toFun := fun g => pair f g
    map_add' := by
      intro a b
      rw [pair_comm, Submodule.coe_add, pair_add (low_cont a.2).continuousOn
        (low_cont b.2).continuousOn (raw_cont f.2), pair_comm a, pair_comm b]
    map_smul' := by
      intro c a
      rw [pair_comm, Submodule.coe_smul_of_tower, pair_smul, pair_comm a]; rfl
  }
  map_add' f g := LinearMap.ext fun h =>
    pair_add (raw_cont f.2) (raw_cont g.2) (low_cont h.2).continuousOn
  map_smul' c f := LinearMap.ext fun _ => pair_smul c _ _

lemma Nice.diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : X 3 → E}
    (hv : Nice v) {x} (hx : x ∈ shell 3) : DifferentiableAt ℝ v x :=
  (hv.reg x hx).diff le_top

lemma height_pd {w : ℝ → ℝ} (hw : Differentiable ℝ w) (x : X 3) (i : Fin 2) :
    pd i.succ (fun y => w (y 0)) x = 0 := by
  let T : X 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ (fun x => w (T x)) x _ = 0
  rw [fderiv_comp_clm T (hw _)]
  simp [T, Ne.symm (Fin.succ_ne_zero i)]

/-- If the allowed corrections span the required moments (dual test),
one may subtract a correction to reach high modes, preserving pole jets. -/
lemma correct (hf : f ∈ raw) {S : Submodule ℝ V} (hs : S ≤ raw)
    (H : ∀ g ∈ low L, (∀ v ∈ S, pair (damp v) g = 0) → pair f g = 0) :
    ∃ h ∈ high L, (∀ b, h (stereoPole b) = f (stereoPole b)) ∧
      (∀ b (i : Fin 2), pd i.succ h (stereoPole b) = pd i.succ f (stereoPole b)) ∧
      ∃ v ∈ S, Set.EqOn h (f - damp v) (shell 3) := by
  -- Seek a correction with matching low moments (obs); test range dually.
  let p := (obs L).comp
    ((damp.comp S.subtype).codRestrict raw fun v => damp_raw (hs v.2))
  have : obs L ⟨f, hf⟩ ∈ p.range := by
    apply dual_test
    intro l hl
    obtain ⟨g, rfl⟩ := (Module.evalEquiv _ _).surjective l
    exact H g g.2 (fun v hv => hl (p ⟨v, hv⟩) ⟨_, rfl⟩)
  obtain ⟨⟨v, hv⟩, e⟩ := this
  have dv := damp_raw (hs hv)
  have z := raw.sub_mem hf dv
  have o : obs L (⟨f, hf⟩ - ⟨damp v, dv⟩) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr e.symm
  have orth : Orth L (f - damp v) :=
    fun g hg => DFunLike.congr_fun o ⟨g, hg⟩
  -- Pole jets are unchanged by damping such a correction and subtracting it.
  have zp (b) : varc (stereoPole b) = 0 := by simp [varc]
  refine ⟨_, radial_high z orth, fun b => ?_, fun b i => ?_, v, hv, radial_eq _⟩
  · rw [radial_eq _ (stereoPole_mem b), Pi.sub_apply, damp_apply, zp, zero_smul, sub_zero]
  · have h : stereoPole b ∈ shell 3 := stereoPole_mem b
    have dt : pd i.succ (damp v) (stereoPole b) = 0 := by
      have d0 : pd i.succ varc (stereoPole b) = 0 :=
        height_pd (w := fun t => 1 - t^2) (by fun_prop) _ _
      exact (pd_smul _ (varc_nice.diff h) ((hs hv).1.diff h)).trans
        (by rw [d0, zp]; simp)
    refine Eq.trans (b := pd i.succ (f - damp v) (stereoPole b)) ?_ ?_
    · exact shell_fderiv_congr h ((radial_nice z.1).diff h)
        (z.1.diff h) (eventually_nhdsWithin_of_forall fun _ h => radial_eq _ h)
        (by rw [dot_axis]; exact congrFun (stereoPole_tail b) i)
    · exact (pd_sub _ (hf.1.diff h) (dv.1.diff h)).trans
        (by rw [dt, sub_zero])

lemma coord_avoids (i : Fin 3) (c : ℝ) : ∀ᵐ x ∂(area 3), x i ≠ c := by
  have h := measurePreserving_height (axis_mem_shell i)
  simp only [axis_dot] at h
  refine h.quasiMeasurePreserving.ae (p := (· ≠ c)) ?_
  simp [ae_iff]

lemma varc_nonneg {x} (h : x ∈ shell 3) : 0 ≤ varc x := by
  unfold varc
  rw [sub_nonneg, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le_one_of_mem_shell h 0)

lemma varc_ne : ∀ᵐ x ∂(area 3), varc x ≠ 0 := by
  filter_upwards [coord_avoids 0 1, coord_avoids 0 (-1)] with x h h'
  simpa [varc, sub_eq_zero, eq_comm (a := (1 : ℝ)), sq_eq_one_iff] using And.intro h h'

lemma damp_test {v} (hv : v ∈ raw) (hg : g ∈ low L) (e : pair (damp v) g = 0)
    (hp : ∀ x ∈ shell 3, 0 ≤ v x ⬝ᵥ g x) : ∀ x ∈ shell 3, v x ⬝ᵥ g x = 0 := by
  have c := cont_dot (raw_cont hv) (low_cont hg).continuousOn
  have z : ∫ x, varc x * (v x ⬝ᵥ g x) ∂(area 3) = 0 := by
    simpa only [pair, damp_apply, smul_dotProduct, smul_eq_mul] using e
  have zz := area_zero (varc_nice.reg.continuousOn.mul c)
    (fun _ h => mul_nonneg (varc_nonneg h) (hp _ h)) z
  refine fun x hx => eqOn_of_ae_area c continuousOn_const ?_ hx
  filter_upwards [ae_area 3, varc_ne] with y hy h
  exact (mul_eq_zero.mp (zz hy)).resolve_left h

lemma correct_all (L : ℕ) (hf : f ∈ raw) :
    ∃ h ∈ high L, (∀ b, h (stereoPole b) = f (stereoPole b)) ∧
      ∀ b (i : Fin 2), pd i.succ h (stereoPole b) = pd i.succ f (stereoPole b) := by
  have H (g) (hg : g ∈ low L) (e : ∀ v ∈ raw, pair (damp v) g = 0) : pair f g = 0 := by
    have hr : g ∈ raw := ⟨low_nice hg, (low_field hg).tan⟩
    have z := damp_test hr hg (e g hr) (by intros; rw [← len_sq_dot]; positivity)
    simp [field_zero (low_field hg) z, pair]
  obtain ⟨h, hh, eh, dh, _⟩ := correct hf le_rfl H
  exact ⟨h, hh, eh, dh⟩

/-! ### Pole jets -/

lemma interp (v : Bool → X 4) (A : Bool → Fin 2 → X 4) :
    ∃ f : V, Nice f ∧ (∀ b, f (stereoPole b) = v b) ∧
      ∀ b i, pd i.succ f (stereoPole b) = A b i := by
  let T b : X 3 →L[ℝ] X 4 := ∑ i, (ContinuousLinearMap.proj i.succ).smulRight (A b i)
  let w b (x : X 3) := 1/2 + x 0 * (poleSign b / 2)
  let a b x := v b + T b x
  have nw b : Nice (w b) := (Nice.const _).add ((Nice.self.coord _).mul (.const _))
  have na b : Nice (a b) := (Nice.const _).add (Nice.self.map _)
  have n b := (nw b).smul (na b)
  have ew b c : w b (stereoPole c) = if b = c then 1 else 0 := by
    cases b <;> cases c <;> norm_num [w, poleSign]
  have select c (z : Bool → X 4) : ∑ b, w b (stereoPole c) • z b = z c := by
    simp only [ew, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨fun x => ∑ b, w b x • a b x, .sum n, ?_, ?_⟩
  · intro c
    have h (i : Fin 2) : stereoPole c i.succ = 0 := congrFun (stereoPole_tail c) i
    have : T c (stereoPole c) = 0 := by simp [T, h, -Fin.sum_univ_two]
    refine (select c (fun b => a b (stereoPole c))).trans ?_
    simp only [a, this, add_zero]
  · intro c i
    have hx := stereoPole_mem (d := 2) c
    have da b : pd i.succ (a b) (stereoPole c) = A b i := by
      rw [pd, ((T b).hasFDerivAt.const_add _).fderiv]
      simp [T, -Fin.sum_univ_two]
    have dw b : pd i.succ (w b) (stereoPole c) = 0 :=
      height_pd (w := fun t => 1/2 + t * (poleSign b/2)) (by fun_prop) _ _
    rw [pd_sum _ (fun b _ => (n b).diff hx)]
    simp only [pd_smul i.succ ((nw _).diff hx) ((na _).diff hx), dw, da, zero_smul, zero_add]
    exact select c (fun b => A b i)

/-! ### North-south dynamics

Take height field B and azimuthal R. Perturb the negative height to
a polynomial φ so that a polynomial field J tangential to the levels
detects the required low modes. Arrange J parallel R at selected points
and with a B-component on a dense set; then orthogonality to J forces
orthogonality to both R and B.
-/

def B (x : X 3) := x 0 • x - axis (X 3) 0
def R (x : X 3) := x 2 • axis (X 3) 1 - x 1 • axis (X 3) 2

lemma nice_B : Nice B := ((Nice.self.coord _).smul Nice.self).sub (.const _)
lemma nice_R : Nice R := ((Nice.self.coord _).smul (.const _)).sub
  ((Nice.self.coord _).smul (.const _))

lemma tan_B {x} (hx : x ∈ shell 3) : x ⬝ᵥ B x = 0 := by
  simp [B, dotProduct_sub, dotProduct_smul, dot_of_mem_shell hx, dot_axis]
lemma tan_R (x) : x ⬝ᵥ R x = 0 := by
  simp [R, dotProduct_sub, dotProduct_smul, dot_axis, mul_comm]

lemma B_pole (b) : B (stereoPole b) = 0 := by
  funext i
  cases i using Fin.cases with
  | zero => simp [B, ← sq]
  | succ i =>
    have : stereoPole b i.succ = 0 := congrFun (stereoPole_tail b) i
    simp [B, this]

lemma B_pd (b) (i : Fin 2) :
    pd i.succ B (stereoPole b) = poleSign b • axis (X 3) i.succ := by
  have h := stereoPole_mem (d := 2) b
  unfold B
  rw [pd_sub _ (((Nice.self.coord 0).smul Nice.self).diff h) (differentiableAt_const _),
    pd_smul _ ((Nice.self.coord 0).diff h) (Nice.self.diff h), pd_id]
  have e : pd i.succ (fun x : X 3 => x 0) (stereoPole b) = 0 :=
    height_pd differentiable_id _ _
  simp [e]

/-- The samples detect R·g for g low. -/
lemma samples_R (L) :
    ∃ s : Finset (shell 3), ∀ g ∈ low L,
      (∀ x ∈ s, R x ⬝ᵥ X.tail (g x) = 0) → ∀ x ∈ shell 3, R x ⬝ᵥ X.tail (g x) = 0 := by
  let v (x : shell 3) : Module.Dual ℝ (low L) := {
    toFun := fun g => R x ⬝ᵥ X.tail (g.val x)
    map_add' := by simp [dotProduct_add]
    map_smul' := by simp [dotProduct_smul]
  }
  obtain ⟨s, hs⟩ := Harm.finite_tests v
  exact ⟨s, fun g hg h x hx => hs ⟨g, hg⟩ h ⟨x, hx⟩⟩

lemma sample_poly (s : Finset (shell 3)) :
    ∃ p : Polynomial ℝ, (∀ᵐ x ∂(area 3), p.eval (x 0) ≠ 0) ∧
      ∀ x ∈ s, p.eval (x.val 0) = 0 := by
  refine ⟨∏ x ∈ s, (Polynomial.X - Polynomial.C (x.val 0)), ?_, fun x hx => ?_⟩
  · have h : ∀ᵐ x ∂(area 3), ∀ y ∈ s, x 0 ≠ y.val 0 :=
      (eventually_all_finset _).mpr fun _ _ => coord_avoids _ _
    filter_upwards [h] with x hx
    simpa [Polynomial.eval_prod, Finset.prod_ne_zero_iff, sub_eq_zero] using hx
  · rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx (by simp)

/-- Witness for north-south dynamics, with angular derivatives factored. -/
structure Shape (s : Finset (shell 3)) where
  φ : X 3 → ℝ
  u : X 3 → ℝ
  v : X 3 → ℝ
  climb : φ (stereoPole true) < φ (stereoPole false)
  reg : COn ⊤ φ (shell 3)
  crit : ∀ b, fderiv ℝ φ (stereoPole b) = 0
  dB : ∀ x ∈ shell 3, fderiv ℝ φ x (B x) = varc x * u x
  dR : ∀ x ∈ shell 3, fderiv ℝ φ x (R x) = varc x * v x
  nu : Nice u
  nv : Nice v
  pos : ∀ x ∈ shell 3, 1/2 ≤ u x
  rv : ∀ᵐ x ∂(area 3), v x ≠ 0
  vs : ∀ x ∈ s, v x = 0

lemma height_deriv (ε : ℝ) (q : Polynomial ℝ) (x y : X 3) :
    fderiv ℝ (fun x : X 3 => -x 0 + ε * (q.eval (x 0) * x 1)) x y =
      -y 0 + ε * ((q.derivative.eval (x 0) * y 0) * x 1 + q.eval (x 0) * y 1) := by
  let P (i : Fin 3) : X 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have d i := (P i).hasFDerivAt (x := x)
  have e := ((q.hasDerivAt _).hasFDerivAt.comp x (d 0)).mul (d 1)
  refine (((d 0).neg.add (e.const_mul ε)).fderiv_apply y).trans ?_
  simp [P]
  ring

lemma shape_exists (s : Finset (shell 3)) : Nonempty (Shape s) := by
  obtain ⟨p, hp, es⟩ := sample_poly s
  let q := (1 - Polynomial.X ^ 2) * p
  let a (x : X 3) := (p.eval (x 0) * x 0 - q.derivative.eval (x 0)) * x 1
  have eq (x : X 3) : q.eval (x 0) = varc x * p.eval (x 0) := by simp [q, varc]
  have c := Nice.self.coord
  have np := (c 0).poly p
  have na : Nice a := ((np.mul (c 0)).sub ((c 0).poly _)).mul (c 1)
  obtain ⟨C, hC⟩ := (isCompact_shell 3).exists_bound_of_continuousOn na.reg.continuousOn
  let ε := (2 * (|C|+1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  let Ψ (x : X 3) := -x 0 + ε * (q.eval (x 0) * x 1)
  have nΨ : Nice Ψ := (c 0).neg.add ((Nice.const _).mul (((c 0).poly q).mul (c 1)))
  refine ⟨{
    φ := Ψ ∘ ang
    u x := 1 + ε * a x
    v x := ε * (p.eval (x 0) * x 2)
    climb := by
      have h (b : Bool) : (Ψ ∘ ang) (stereoPole b) = -poleSign b := by
        simp [ang_of_mem (stereoPole_mem b), Ψ, eq, varc]
      rw [h, h]
      norm_num [poleSign]
    reg := fun x h => ?_
    crit := ?_
    dB := fun x h => ?_
    dR := fun x h => ?_
    nu := (Nice.const _).add ((Nice.const _).mul na)
    nv := (Nice.const _).mul (np.mul (c 2))
    pos := fun x h => ?_
    rv := ?_
    vs := ?_
  }⟩
  · have hx := ne_zero_of_mem_shell h
    exact (nΨ.reg _ (ang_mem hx)).chain (f := ang) (contDiffAt_ang hx)
  · intro b
    apply ContinuousLinearMap.ext
    intro y
    have h := stereoPole_mem (d := 2) b
    have hx := ne_zero_of_mem_shell h
    have t : tanPart (stereoPole b) y 0 = 0 := by
      have d := dot_tanPart h y
      rw [dotProduct_comm, dot_stereoPole] at d
      exact (mul_eq_zero.mp d).resolve_left (by cases b <;> simp)
    rw [fderiv_comp _ (nΨ.diff (ang_mem hx)) (differentiableAt_ang hx),
      ContinuousLinearMap.comp_apply, ang_of_mem h, fderiv_ang_of_mem h,
      height_deriv, t, eq]
    simp [varc]
  · rw [fderiv_comp_ang h (nΨ.diff h) (tan_B h), height_deriv, eq]
    simp [B, varc, a]
    ring
  · rw [fderiv_comp_ang h (nΨ.diff h) (tan_R _), height_deriv, eq]
    simp [R]
    ring
  · have : |a x| ≤ |C| := (hC x h).trans (le_abs_self _)
    unfold ε
    field_simp
    linarith only [this, neg_le_abs (a x)]
  · filter_upwards [hp, coord_avoids 2 0] with x h₁ h₂
    exact mul_ne_zero hε.ne' (mul_ne_zero h₁ h₂)
  · intro x hx; rw [es x hx]; simp

namespace Shape

variable {s : Finset (shell 3)} (S : Shape s)

def J (x : X 3) : X 4 := X.cons 0 (S.u x • R x - S.v x • B x)

/-- Corrections tangent to the levels. -/
def allowed : Submodule ℝ V where
  carrier := {f | f ∈ raw ∧ ∀ x ∈ shell 3, fderiv ℝ S.φ x (X.tail (f x)) = 0}
  zero_mem' := ⟨raw.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨rf, hf⟩ ⟨rg, hg⟩
    refine ⟨raw.add_mem rf rg, fun x h => ?_⟩
    simp [hf x h, hg x h]
  smul_mem' := by
    rintro c f ⟨rf, hf⟩
    refine ⟨raw.smul_mem _ rf, fun x h => ?_⟩
    simp [hf x h]

lemma nice_J : Nice S.J :=
  (Nice.const _).cons ((S.nu.smul nice_R).sub (S.nv.smul nice_B))

lemma allowed_J {a : X 3 → ℝ} (ha : Nice a) : (fun x => a x • S.J x) ∈ S.allowed := by
  refine ⟨⟨ha.smul S.nice_J, fun x h => ?_⟩, fun x h => ?_⟩
  · simp [J, dotProduct_sub, dotProduct_smul, tan_B h, tan_R]
  · simp only [J, X.tail_smul, X.tail_cons, map_smul, map_sub, S.dB x h, S.dR x h, smul_eq_mul]
    ring

lemma obstruction (sample : ∀ g ∈ low L,
      (∀ x ∈ s, R x ⬝ᵥ X.tail (g x) = 0) → ∀ x ∈ shell 3, R x ⬝ᵥ X.tail (g x) = 0)
    (g) (hg : g ∈ low L) (e : ∀ w ∈ S.allowed, pair (damp w) g = 0) :
    pair (fun x => X.cons 0 (B x)) g = 0 := by
  have hw := S.allowed_J (S.nice_J.dot (low_nice hg))
  have z := damp_test hw.1 hg (e _ hw) (by
    intro x _
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_self_nonneg _)
  have rel (x) (h : x ∈ shell 3) :
      S.u x * (R x ⬝ᵥ X.tail (g x)) = S.v x * (B x ⬝ᵥ X.tail (g x)) := by
    have j := z x h
    rw [smul_dotProduct, smul_eq_mul, mul_self_eq_zero, X.dot_tail] at j
    simpa [J, sub_dotProduct, smul_dotProduct, sub_eq_zero] using j
  have zeroR := sample g hg (fun x hx => by
    have j := rel x x.2
    rw [S.vs x hx, zero_mul] at j
    exact (mul_eq_zero.mp j).resolve_left ((show 0 < (1 : ℝ)/2 by norm_num).trans_le
      (S.pos x x.2)).ne')
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ae_area 3, S.rv] with x hx hv
  have j := (rel x hx).symm
  rw [zeroR x hx, mul_zero] at j
  rw [X.dot_tail]
  simp [(mul_eq_zero.mp j).resolve_left hv]

end Shape

end Target
open Target

-- end internal

/-! ### API -/

public section

/-- Arbitrary pole values (subject to tangency), and arbitrary
derivative matrices of the tangential components there. -/
theorem high_poles (L : ℕ) (v : Bool → X 4) (A : Bool → Fin 2 → X 2)
    (hv : ∀ b, X.tail (v b) 0 = 0) :
    ∃ f ∈ high L, (∀ b, f (stereoPole b) = v b) ∧
      (∀ b (i : Fin 2), X.tail (X.tail (pd i.succ f (stereoPole b))) = A b i) := /-impl-/ by
  obtain ⟨g, ng, eg, dg⟩ := interp v (fun b i => X.cons 0 (X.cons 0 (A b i)))
  let u x := x ⬝ᵥ X.tail (g x)
  let z (x : X 3) := X.cons 0 x
  have nu : Nice u := Nice.self.dot ng.tail
  have nz : Nice z := (Nice.const _).cons Nice.self
  have eu b : u (stereoPole b) = 0 := by simp [u, eg, X.dot_tail, hv]
  have hr : (fun x => g x - u x • z x) ∈ raw := by
    refine ⟨ng.sub (nu.smul nz), fun x h => ?_⟩
    simp [u, z, dotProduct_sub, dotProduct_smul, dot_of_mem_shell h]
  obtain ⟨f, hf, e, d⟩ := correct_all L hr
  refine ⟨f, hf, fun b => by rw [e, eg, eu, zero_smul, sub_zero], fun b i => ?_⟩
  have h := stereoPole_mem (d := 2) b
  rw [d, pd_sub _ (ng.diff h) ((nu.smul nz).diff h), pd_smul _ (nu.diff h) (nz.diff h), dg, eu]
  simp [z]

theorem high_value (L : ℕ) {x : X 3} (hx : x ∈ shell 3) (v : X 4)
    (hv : x ⬝ᵥ X.tail v = 0) :
    ∃ f ∈ high L, f x = v := /-impl-/ by
  obtain ⟨p, hp, e⟩ := act_transitive hx (stereoPole_mem true)
  have w : X.tail (actT p v) 0 = 0 := by
    rw [← dot_act_of_mem hp, e, ← actT_tail, X.dot_tail] at hv
    simpa [poleSign] using hv
  obtain ⟨f, hf, z, _⟩ := high_poles L (fun _ => actT p v) 0 (fun _ => w)
  have le : high L ≤ (high L).comap (orbitL p) :=
    iSup_le fun i => iSup_le fun h _ hg =>
      (show modes i ≤ high L from le_iSup₂_of_le i h le_rfl) ((mem_modes.mp hg).orbit hp)
  exact ⟨orbit p f, le hf, by rw [orbit, e, z, ← actT_mul, conj_mul_of_mem hp, actT_one]⟩

/-- A high mode sum with a source and sink, with Lyapunov witness.
The witness may depend on the cutoff. -/
theorem high_witness (L : ℕ) :
    ∃ f ∈ high L, ∃ φ : X 3 → ℝ,
      (∀ b, f (stereoPole b) = 0) ∧
      (∀ b (i : Fin 2),
        X.tail (pd i.succ f (stereoPole b)) = poleSign b • axis (X 3) i.succ) ∧
      φ (stereoPole true) < φ (stereoPole false) ∧
      COn ⊤ φ (shell 3) ∧
      (∀ b, fderiv ℝ φ (stereoPole b) = 0) ∧
      (∀ x ∈ shell 3, (1 - x 0 ^ 2) / 2 ≤ fderiv ℝ φ x (X.tail (f x))) := /-impl-/ by
  obtain ⟨s, hs⟩ := samples_R L
  obtain ⟨S⟩ := shape_exists s
  let g x := X.cons 0 (B x)
  have hg : g ∈ raw :=
    ⟨(Nice.const _).cons nice_B, fun x h => by simp [g, tan_B h]⟩
  obtain ⟨f, hf, p, d, v, hv, e⟩ :=
    correct hg (show S.allowed ≤ raw from fun _ h => h.1) (S.obstruction hs)
  refine ⟨f, hf, S.φ, ?_, ?_, S.climb, S.reg, S.crit, fun x h => ?_⟩
  · intro b; rw [p]; simp [g, B_pole]
  · intro b i
    have dd := pd_clm i.succ (X.tailL 3) (hg.1.diff (stereoPole_mem b))
    rw [show (fun x => X.tailL 3 (g x)) = B from funext fun x => X.tail_cons 0 (B x), B_pd] at dd
    rw [d]; exact dd.symm
  · rw [e h, Pi.sub_apply, damp_apply, X.tail_sub, X.tail_smul, map_sub, map_smul, hv.2 x h]
    simp only [g, X.tail_cons, S.dB x h, smul_zero, sub_zero]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (S.pos x h) (varc_nonneg h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin
