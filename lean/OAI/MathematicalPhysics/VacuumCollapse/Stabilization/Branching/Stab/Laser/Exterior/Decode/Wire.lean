module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decoder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Repeats
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.StabPlayTailTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode

/-!
# Decoder tests and wires

We construct a slow decoder `Organ`. We want to control *families* through
the decoder on the level of size, resembling nonlinear symbol estimates.
We want both such estimates and exact facts. For example, to align to
the modulation equations we make a correction. This correction should
land us in the exact solution set, and be zero when already aligned.
We also need a variation of this construction, tangent to that solution set
and fixing relevant tangent vectors.

Here's some organization for doing this piece by piece. There is a class of
tests (`Test`) of variable shape (choice of finite-dimensional parameter space,
etc.). Each test is a jointly controlled family with variation, as in the
decoder criteria. We use two notions of generality in the form of filters:

* `sized`, for estimates of the family of a given shape, both "high" and "low"
  as in the screens (see also the twin criteria `Hums` and `HumsPair`);
* `seen`, for internal facts holding at individual inputs to the decoder.

This lets us systematically promote size estimates to ordinary facts
(e.g. smoothness), via the low test. Moreover by *radial amplification*
on the high test we can get internal compactness or smallness.

Some tests are marked *active*: we are also testing the line-differentiation property.
Our smooth operations are built as wires (see `Wire` below).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf} {B : Board θ}

local notation "H" => (θ.prominence : ℝ)

/-- Input and variation. -/
structure Probe (θ : Turf) where
  s : Slow θ
  z : ℂ
  v : Duo (Slow θ)
  active : Bool

structure Shape (θ : Turf) where
  X : Type
  [add : NormedAddCommGroup X]
  [ns : NormedSpace ℝ X]
  [fd : FiniteDimensional ℝ X]
  U : Set X
  isOpen : IsOpen U
  region : Wedge.ParamRegion .base U
  pin : Bool
  d : ℝ
  hd : d = (θ.prominence : ℝ) ∨ d = (θ.prominence : ℝ) + 4

attribute [instance] Shape.add Shape.ns Shape.fd

structure Family (S : Shape θ) where
  s : S.X → Slow θ
  z : ℂ
  v : S.X → Duo (Slow θ)
  active : Bool

variable {S : Shape θ}

def Family.probe (F : Family S) (p : S.X) : Probe θ :=
  ⟨F.s p, F.z, F.v p, F.active⟩

abbrev real (pin : Bool) {d : ℝ} (hd : d = H ∨ d = H + 4) : Shape θ :=
  ⟨ℝ, Metric.ball 0 1, Metric.isOpen_ball, .ball_const _ _ zero_lt_one, pin, d, hd⟩

abbrev radial (θ : Turf) := real false (Or.inr (Eq.refl ((θ.prominence : ℝ) + 4)))

def Probe.step (q : Probe θ) (i : Bool) : Family (radial θ) :=
  ⟨fun y : ℝ => q.s + y • q.v i, 1, 0, false⟩

variable (B)

def minimum := min 1 (Real.exp (-2 * B.τ.γ * B.P))

lemma minimum_pos : 0 < minimum B :=
  lt_min zero_lt_one (Real.exp_pos _)

structure Permit (pin : Bool) (z : Hy ℂ) : Prop where
  unit : pin = false → Ev (‖z‖ = 1)
  limited : ‖z‖ ≲ 1
  lower : Ev (minimum B ≤ ‖z‖)

lemma permit {pin : Bool} {z : Hy ℂ} (hz : B.Allowed pin z) : Permit B pin z :=
  ⟨hz.unit, hz.limited, hz.lower.mono fun h => min_le_of_right_le h⟩

lemma permit_one (pin : Bool) : Permit B pin 1 :=
  ⟨fun _ => .of_forall norm_one, .const _, .of_forall (min_le_of_left_le norm_one.ge)⟩

def baseScreen := B.slowPair false 1 (H + 4)

lemma baseValid : (baseScreen B).Valid := B.slowPair_valid ..

structure Good (F : Hy (Family S)) : Prop where
  hz : Permit B S.pin F.z
  hs : ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧
    (baseScreen B).FamilyOk .base ε S.U (fun p _ => F.s p)
  hv : (B.slowPair S.pin F.z S.d).FamilyOk .base 1 S.U F.v

/-- Family tested. If active, the twist is trivial and we can test
the line through every family member. -/
structure Test (F : Hy (Family S)) : Prop extends Good B F where
  step (ha : Ev (F.active = true)) :
    Ev (F.z = 1) ∧ ∀ p : Hy S.X, Ev (p ∈ S.U) → ∀ i : Bool, Good B ((F.probe p).step i)

abbrev ordinary {A : Type} (p : Hy A → Prop) (x : A) := p x

/-- Filter for family size estimates. For every test we want the estimate
itself ("high") *and* the eventual ordinary version ("low"). -/
def sized (S : Shape θ) : Filter (Hy (Family S)) where
  sets := {p | ∀ F : Hy (Family S), Test B F → p F ∧ Ev (ordinary p F)}
  univ_sets := fun _ _ => ⟨trivial, .of_forall trivial⟩
  sets_of_superset hp h _ ht := ⟨h (hp _ ht).1, (hp _ ht).2.mono fun a => h a⟩
  inter_sets hp hq _ ht := ⟨⟨(hp _ ht).1, (hq _ ht).1⟩, (hp _ ht).2.and (hq _ ht).2⟩

/-- Internal facts seen by all the tests. -/
def seen : Filter (Probe θ) where
  sets := {q | ∀ (S : Shape θ) (F : Hy (Family S)), Test B F →
    ∀ p : Hy S.X, Ev (p ∈ S.U) → Ev (F.probe p ∈ q)}
  univ_sets := fun _ _ _ _ _ => .of_forall trivial
  sets_of_superset hp h _ _ ht _ hu := (hp _ _ ht _ hu).mono fun a => h a
  inter_sets hp hq _ _ ht _ hu := (hp _ _ ht _ hu).and (hq _ _ ht _ hu)

variable {B} {F : Hy (Family S)}

lemma Good.test (h : Good B F) (ha : Ev (F.active = false)) : Test B F :=
  ⟨h, fun h' => by
    obtain ⟨_, e, e'⟩ := (ha.and h').exists
    cases e.symm.trans e'⟩

lemma sized_iff {P : Hy (Family S) → Prop} :
    (∀ᶠ F in sized B S, P @F) ↔
      ∀ F : Hy (Family S), Test B F → P F ∧ Ev (ordinary P F) :=
  Iff.rfl

lemma Test.hi (h : Test B F) {P : Hy (Family S) → Prop}
    (hP : ∀ᶠ F in sized B S, P @F) : P F :=
  (sized_iff.mp hP _ h).1

lemma Test.lo (h : Test B F) {P : Hy (Family S) → Prop}
    (hP : ∀ᶠ F in sized B S, P @F) : Ev (ordinary P F) :=
  (sized_iff.mp hP _ h).2

lemma seen_iff {Q : Probe θ → Prop} :
    (∀ᶠ q in seen B, Q q) ↔
      ∀ (S : Shape θ) (F : Hy (Family S)), Test B F →
      ∀ p : Hy S.X, Ev (p ∈ S.U) → Ev (Q (F.probe p)) :=
  Iff.rfl

lemma Test.sees (h : Test B F) {Q : Probe θ → Prop} (hQ : ∀ᶠ q in seen B, Q q)
    {p : Hy S.X} (hp : Ev (p ∈ S.U)) : Ev (Q (F.probe p)) :=
  seen_iff.mp hQ _ _ h _ hp

lemma sized_of_seen (S : Shape θ) {Q : Probe θ → Prop} (hQ : ∀ᶠ q in seen B, Q q) :
    ∀ᶠ F in sized B S, Ev (∀ p ∈ S.U, Q (F.probe p)) :=
  sized_iff.mpr fun F h => by
    have hq : Ev (∀ p ∈ S.U, Q (F.probe p)) :=
      ev_forall.mpr fun _ => ev_imp.mpr (h.sees hQ)
    exact ⟨hq, hq.mono fun a => .of_forall a⟩

lemma seen_low {P : (S : Shape θ) → Hy (Family S) → Prop} {Q : Probe θ → Prop}
    (hP : ∀ S, ∀ᶠ F in sized B S, P S @F)
    (hQ : ∀ S F, ordinary (P S) F → ∀ p ∈ S.U, Q (F.probe p)) :
    ∀ᶠ q in seen B, Q q :=
  seen_iff.mpr fun S _ h _ hp => ((h.lo (hP S)).and hp).mono fun a => hQ _ _ a.1 _ a.2

lemma step_low {P : Hy (Family (radial θ)) → Prop}
    (hP : ∀ᶠ F in sized B (radial θ), P @F) (i : Bool) :
    ∀ᶠ q in seen B, q.active = true → ordinary P (q.step i) :=
  seen_iff.mpr fun _ _ h _ hp => ev_imp.mpr fun ha =>
    (((h.step ha).2 _ hp i).test (.of_forall rfl)).lo hP

lemma seen_active (B : Board θ) : ∀ᶠ q in seen B, q.active = true → q.z = 1 :=
  seen_iff.mpr fun _ _ h _ _ => ev_imp.mpr fun ha => (h.step ha).1

lemma step_seen {Q : Probe θ → Prop} (hQ : ∀ᶠ q in seen B, Q q) (i : Bool) :
    ∀ᶠ q in seen B, q.active = true →
      ∀ y ∈ Metric.ball (0 : ℝ) 1, Q ((q.step i).probe y) :=
  (step_low (sized_of_seen _ hQ) i).mono fun _ h ha => ev_const.mp (h ha)

/-! ## Basic size facts -/

structure InputSize (B : Board θ) (F : Hy (Family S)) : Prop where
  hz : Permit B S.pin F.z
  hs : (baseScreen B).family .base 1 S.U (fun p _ => F.s p)
  hv : (B.slowPair S.pin F.z S.d).family .base 1 S.U F.v

theorem sized_input (B : Board θ) (S : Shape θ) :
    ∀ᶠ F in sized B S, InputSize B F := by
  refine sized_iff.mpr fun F h => ?_
  obtain ⟨ε, -, he, hs⟩ := h.hs
  refine ⟨⟨h.hz, ((baseValid B).fmono hs le_rfl (Budget.bound_base.mpr he.bound)).hi, h.hv.hi⟩, ?_⟩
  have hut : Ev (S.pin = false → ‖F.z‖ = 1) :=
    ev_imp.mpr fun hpin => h.hz.unit (ev_const.mp hpin)
  filter_upwards [hut, h.hz.lower, hs.lo, h.hv.lo] with _ hu hl hs hv
  exact ⟨⟨fun hp => .of_forall (hu hp), .const _, .of_forall hl⟩, hs, hv⟩

lemma Permit.unit_size {pin : Bool} {z : Hy ℂ} (hz : Permit B pin z) : ‖z‖ ≐ 1 := by
  refine ⟨hz.limited, Bound.trans ?_ (.of_le (.of_forall (minimum_pos B).le) hz.lower)⟩
  refine .of_at (minimum B)⁻¹ (.of_forall ?_)
  intro
  rw [abs_of_pos (minimum_pos B), inv_mul_cancel₀ (minimum_pos B).ne', abs_one]

structure InputJets (B : Board θ) (pin : Bool) (z : Hy ℂ) (d : ℝ)
    (s : Hy (S.X → Slow θ)) : Prop where
  field : B.SoftOn .base 1 z S.U d (fun p => (s p).field) (fun p => (s p).shadow)
  shadow : B.All .base 1 z S.U (fun p => (s p).shadow)
  frame : B.Times .base 1 z S.U (fun p => (s p).frame)
  pages : B.Notes .base 1 z S.U (fun p => (s p).pages)
  tag : Ev (∀ p ∈ S.U, B.Tagged pin (s p).pages)

private lemma input_jets {pin : Bool} {z : Hy ℂ} {d : ℝ} {v : Hy (S.X → Duo (Slow θ))}
    (hv : (B.slowPair pin z d).family .base 1 S.U v) (i : Bool) :
    InputJets (S := S) B pin z d (fun p => v p i) := by
  obtain ⟨h, k, b, l⟩ := (B.soft_family (f := fun p => (v p i).1)).mp (hv.1.1 i)
  exact ⟨⟨h, b, l⟩, fun p hp x => k p hp x (.of_forall trivial),
    Board.timesScreen_family.mp (hv.2.1.1 i),
    Board.notesScreen_family.mp (hv.2.2.1 i).1, (hv.2.2.1 i).2⟩

lemma InputSize.base (h : InputSize B F) : InputJets B false 1 (H + 4) F.s :=
  input_jets h.hs false

lemma InputSize.var (h : InputSize B F) (i : Bool) :
    InputJets B S.pin F.z S.d (fun p => F.v p i) :=
  input_jets h.hv i

structure InputEcho (B : Board θ) (z : ℂ) (v : Duo (Slow θ)) : Prop where
  field : Repeats z (tx B.P 0) B.E (fun i => (v i).field)
  shadow : Repeats z (tx B.P 0) Set.univ (fun i => (v i).shadow)
  frame : Repeats z B.P Set.univ (fun i => (v i).frame)
  pages : Repeats z 1 Set.univ (fun i => (v i).pages)
  box (i j) : Function.support ((v i).pages j) ⊆ Page.box B.venue
  pin : ‖z‖ = 1 ∨ (fun i => (v i).pages) = 0

private lemma input_echo {pin : Bool} {z : ℂ} {d : ℝ} {v : S.X → Duo (Slow θ)}
    (hz : Permit B pin z) (hv : (B.slowPair pin z d).family .base 1 S.U v)
    {p : S.X} (hp : p ∈ S.U) : InputEcho B z (v p) := by
  have hf := hv.1.2.exists.choose_spec
  have hr := hv.2.1.2.exists.choose_spec
  have hs := hv.2.2.2.exists.choose_spec
  have ht i := (hv.2.2.1 i).2.exists.choose_spec p hp
  refine ⟨(hf p hp).1, (hf p hp).2, hr p hp, hs p hp, fun i => (ht i).1, ?_⟩
  cases pin
  · exact .inl (ev_const.mp (hz.unit rfl))
  · exact .inr (funext fun i => (ht i).2 rfl)

lemma seen_echo (B : Board θ) :
    ∀ᶠ q in seen B, InputEcho B 1 (fun _ => q.s) ∧ InputEcho B q.z q.v :=
  seen_low (sized_input B) fun _ _ h _ hp =>
    ⟨input_echo (permit_one B _) h.hs hp, input_echo h.hz h.hv hp⟩

lemma seen_minimum (B : Board θ) : ∀ᶠ q in seen B, minimum B ≤ ‖q.z‖ :=
  seen_iff.mpr fun _ _ h _ _ => h.hz.lower

/-! ## Testing at the root -/

lemma test_root {pin : Bool} {z : Hy ℂ} {d : ℝ} (hd : d = H ∨ d = H + 4)
    {v : Hy (Duo (Slow θ))} (hz : Permit B pin z)
    (hv : (B.slowPair pin z d).Ok .base 1 v) :
    Test (S := real pin hd) B ⟨0, z, fun _ => v, false⟩ := by
  obtain ⟨ε, he, hpos⟩ := Budget.exists_eps .base
  refine Good.test ⟨hz, ⟨ε, hpos, Budget.strict_base.mp he, (baseValid B).fzero⟩, ?_⟩
    (.of_forall rfl)
  exact (B.slowPair_valid ..).family hv

abbrev RootOK (B : Board θ) (pin : Bool) (z : ℂ) (d : ℝ) (v : Duo (Slow θ)) :=
  (B.slowPair pin z d).test .base 1 v

lemma seen_root {pin : Bool} {z : ℂ} {d : ℝ} {v : Duo (Slow θ)}
    {Q : Probe θ → Prop} (hd : d = H ∨ d = H + 4) (hz : Permit B pin z)
    (hv : RootOK B pin z d v) (hQ : ∀ᶠ q in seen B, Q q) :
    Q ⟨0, z, v, false⟩ := by
  have h := test_root hd hz (v := v) ⟨hv, .of_forall hv⟩
  exact ev_const.mp <| h.sees hQ (p := 0) (.of_forall (Metric.mem_ball_self zero_lt_one))

lemma seen_insert {pin : Bool} {z : Hy ℂ} {d : ℝ} {β : Budget}
    {v : Hy (Duo (Slow θ))} {Q : Probe θ → Prop} (hd : d = H ∨ d = H + 4)
    (hz : Permit B pin z) (hv : (B.slowPair pin z d).Ok β 1 v)
    (hQ : ∀ᶠ q in seen B, Q q) :
    Ev (Q ⟨0, z, v, false⟩) := by
  have hut : Ev (pin = false → ‖z‖ = 1) :=
    ev_imp.mpr fun hp => hz.unit (ev_const.mp hp)
  filter_upwards [hut, hz.lower, show Ev (RootOK B pin z d v) from hv.lo] with _ hu hl hv
  exact seen_root hd ⟨fun hp => .of_forall (hu hp), .const _, .of_forall hl⟩ hv hQ

def origin (θ : Turf) : Probe θ := ⟨0, 1, 0, false⟩

lemma test_origin (B : Board θ) : Test (S := radial θ) B ⟨0, 1, 0, false⟩ :=
  test_root _ (permit_one B _) (B.slowPair_valid ..).zero

lemma seen_origin {Q : Probe θ → Prop} (hQ : ∀ᶠ q in seen B, Q q) : Q (origin θ) :=
  seen_root (.inr rfl) (permit_one B false) (B.slowPair_valid ..).zero.hi hQ

/-! ## Line tests -/

open SmoothBranching.Stab.Laser.Exterior.Screen in
private lemma channel {β : Budget} {a : Hy ℝ} {v : Hy (Duo (Slow θ))}
    (hv : (baseScreen B).Ok β a v) (i : Bool) :
    (baseScreen B).Ok β a (fun _ => v i) := by
  simp only [baseScreen, Board.slowPair, Board.softPair, Board.timesPair,
    Board.pagesPair, ok_and, ok_pull, ok_tup, ok_require] at hv ⊢
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩,⟨k,hk⟩⟩ := hv
  refine ⟨⟨fun _ => f i, hf.mono ?_⟩, ⟨fun _ => g i, hg.mono ?_⟩,
    ⟨fun _ => k i, hk.mono ?_⟩⟩
  · exact fun h =>
      ⟨repeats_one_diag.mpr fun x hx => repeats_one.mp h.1 x hx i,
       repeats_one_diag.mpr fun x hx => repeats_one.mp h.2 x hx i⟩
  · exact fun h => repeats_one_diag.mpr fun x hx => repeats_one.mp h x hx i
  · exact fun h => repeats_one_diag.mpr fun x hx => repeats_one.mp h x hx i

private lemma id_test : Twin (.unit (Metric.ball (0 : ℝ) 1)) .base 1 id := by
  have t : Tests (.unit (Metric.ball (0 : ℝ) 1)) .base 1 id :=
    tests_unit.mpr fun _ h => AllJetAt.id <|
      .of_le (.of_forall (norm_nonneg _)) (h.mono fun hx => (mem_ball_zero_iff.mp hx).le)
  exact ⟨t, .of_forall t⟩

def spoke (s : Slow θ) : Family (radial θ) :=
  ⟨fun y : ℝ => y • s, 1, 0, false⟩

lemma spoke_test {ε : Hy ℝ} (hpos : Ev (0 < ε)) (he : ε ≺ 1) {s : Hy (Slow θ)}
    (hs : (baseScreen B).Ok .base ε (fun _ => s)) :
    Test B (spoke s) := by
  refine Good.test ⟨permit_one B _, ⟨ε, hpos, he, ?_⟩, (B.slowPair_valid ..).fzero⟩
    (.of_forall rfl)
  simpa only [one_mul] using! (baseValid B).fsmul ((baseValid B).family hs) id_test

lemma seen_line {ε : Hy ℝ} (hpos : Ev (0 < ε)) (he : ε ≺ 1) {v : Hy (Duo (Slow θ))}
    (hv : (baseScreen B).Ok .base ε v)
    {Q : Probe θ → Prop} (hQ : ∀ᶠ q in seen B, Q q) :
    Ev (Q ⟨0, 1, v, true⟩) := by
  have h : Test (S := radial θ) B ⟨0, 1, fun _ => v, true⟩ := by
    refine ⟨⟨permit_one B _, ⟨ε, hpos, he, (baseValid B).fzero⟩, ?_⟩, ?_⟩
    · exact (baseValid B).family ((baseValid B).mono hv le_rfl (Budget.bound_base.mpr he.bound))
    · refine fun _ => ⟨.of_forall rfl, fun p _ i => ?_⟩
      simp only [Probe.step, Family.probe, Pi.zero_apply, zero_add]
      exact (spoke_test hpos he (channel hv i)).toGood
  exact h.sees hQ (p := 0) (.of_forall (Metric.mem_ball_self zero_lt_one))

/-! ## Radial amplification

Given even one derivative bound on the family through the decoder, the
family values are infinitesimally close to root values. To see this, we can
grow the base perturbation artificially and still satisfy the criteria;
then the actual perturbation sits at infinitesimal radius on this amplified
spoke.
-/

lemma Test.amplify (h : Test B F) {p : Hy S.X} (hp : Ev (p ∈ S.U)) :
    ∃ (y : Hy ℝ) (s : Hy (Slow θ)), y ≺ 1 ∧ Ev (F.s p = y • s) ∧ Test B (spoke s) := by
  obtain ⟨ε, hpos, he, hs⟩ := h.hs
  let y : Hy ℝ := Real.sqrt ε
  have hpy : Ev (0 < y) := hpos.mono Real.sqrt_pos.mpr
  have hy : y ≺ 1 := near_zero_iff.mp (by
    simpa only [Real.sqrt_zero] using! (near_zero_iff.mpr he).tendsto.sqrt)
  let v := baseValid B
  refine ⟨y, y⁻¹ • F.s p, hy, hpy.mono fun h => (smul_inv_smul₀ h.ne' _).symm, ?_⟩
  refine spoke_test hpy hy (v.mono (v.smul (v.slice hs hp) (.refl y⁻¹)) le_rfl ?_)
  refine .of_ev_eq ?_
  filter_upwards [hpos, hpy] with _ h k
  exact (inv_mul_eq_iff_eq_mul₀ k.ne').mpr (Real.mul_self_sqrt h.le).symm

variable {X R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup R] [NormedSpace ℝ R]

def Lightly (B : Board θ) (f : Slow θ → X → R) (U : Set X) : Prop :=
  ∀ᶠ G in sized B (radial θ),
    ∀ y : Hy ℝ, Ev (y ∈ Metric.ball 0 1) → ∀ x : Hy X, Ev (x ∈ U) →
    JetAt .base 1 1 (fun a : ℝ × X => f (G.s a.1) a.2) (y, x)

namespace Lightly

variable {f : Slow θ → X → R} {U : Set X}

lemma close (hf : Lightly B f U) (h : Test B F)
    {p : Hy S.X} (hp : Ev (p ∈ S.U)) {x : Hy X} (hx : Ev (x ∈ U)) :
    dist (f (F.s p) x) (f 0 x) ≺ 1 := by
  obtain ⟨y, s, hy, e, hs⟩ := h.amplify hp
  have hball : Ev (y ∈ Metric.ball 0 1) :=
    (near_zero_iff.mpr hy).ev (Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun _ h => h⟩)
  have slip :
      ‖f (y • s) x - f ((0 : ℝ) • s) x‖ ≲ ‖(y, x) - (0, x)‖ := by
    rw [← Budget.bound_base]
    refine segment_lipschitz (f := fun a : ℝ × X => f (a.1 • s) a.2)
      (x := (y, x)) (y := (0, x)) fun z hz => ?_
    have hm : Ev (z ∈ Metric.ball 0 1 ×ˢ ({x} : Set X)) := by
      filter_upwards [hball, hz] with _ hb hz
      exact ((convex_ball ..).prod (convex_singleton _)).segment_subset (x := (y, x)) (y := (0, x))
        ⟨hb, rfl⟩ ⟨Metric.mem_ball_self zero_lt_one, rfl⟩ hz
    refine hs.hi hf z.1 (hm.mono fun h => h.1) z.2 ?_
    exact (hm.and hx).mono fun h => (Set.mem_singleton_iff.mp h.1.2).symm ▸ h.2
  simp only [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_mk, norm_zero,
    max_eq_left (abs_nonneg (_ : ℝ)), Real.norm_eq_abs,
    zero_smul] at slip
  refine Bound.trans_strict (.of_ev_eq ?_)
    (slip.trans_strict ((abs_same _).1.trans_strict hy))
  exact e.mono fun h => by rw [dist_eq_norm, h]

lemma near (hf : Lightly B f U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in seen B, ∀ x ∈ U, dist (f q.s x) (f 0 x) < δ :=
  seen_iff.mpr fun _ _ h _ hp => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    (near_zero_iff.mpr (hf.close h hp hx)).ev (gt_mem_nhds hδ)

lemma bounded (hf : Lightly B f U) :
    ∃ C : ℝ, ∀ x ∈ U, ‖f 0 x‖ ≤ C := by
  obtain ⟨C, -, hc⟩ := uniformizeBound (· ∈ U) (fun x => ‖f 0 x‖) (fun _ => 1)
    fun x hx => Budget.bound_base.mp
      ((test_origin B).hi hf 0 (.of_forall (Metric.mem_ball_self zero_lt_one)) x hx).val
  exact ⟨C, by simpa using ev_const.mp hc⟩

lemma safe [ProperSpace R] (hf : Lightly B f U) {K V : Set R}
    (hk : IsCompact K) (hv : IsOpen V) (hkv : K ⊆ V) (h : ∀ x ∈ U, f 0 x ∈ K) :
    ∃ K' : Set R, IsCompact K' ∧ K' ⊆ V ∧
      ∀ᶠ q in seen B, ∀ x ∈ U, f q.s x ∈ K' := by
  obtain ⟨_, hd, hs⟩ := hk.exists_cthickening_subset_open hv hkv
  refine ⟨_, hk.cthickening, hs, (hf.near hd).mono fun _ hx x hu => ?_⟩
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (h x hu) (hx x hu).le

lemma compact [ProperSpace R] (hf : Lightly B f U) :
    ∃ K : Set R, IsCompact K ∧ ∀ᶠ q in seen B, ∀ x ∈ U, f q.s x ∈ K := by
  obtain ⟨C, h⟩ := hf.bounded
  obtain ⟨K, hk, -, hv⟩ := hf.safe (isCompact_closedBall 0 C) isOpen_univ
    (Set.subset_univ _) (fun x hx => mem_closedBall_zero_iff.mpr (h x hx))
  exact ⟨K, hk, hv⟩

end Lightly

end

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

/-!
## Wires

Through the smooth inner part of the decoder, we use one protocol:
a signal with variation (a `Wire`), with regularity certificate
(`Smooth`). We can build wires compositionally. There are three components:

* A nonlinear readout.
* A variation, linear in the input variation. When the formula would only make
  sense under regularity assumptions we use a Hamel extension.
* A ray realizing the variation. For active inputs this should be the actual
  line through the decoder. For the rest, here is a model: on reaching a
  periodic ODE along the line, the inputs needn't remain periodic off zero.
  But if we already have a solution of the twisted tangent problem we can
  just take a straight ray. We use the rays so later operations really
  are differentiation along curves.

The certificate expresses exact periodicity (and twisted periodicity of
the variation), smoothness and correctness along the rays, and size through
all orders in families, allowing the appropriate exponential for the variation.
-/

open Function Filter Topology SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

structure Wire (θ : Turf) (X R : Type) [NormedAddCommGroup R] [NormedSpace ℝ R] where
  read : Slow θ → X → R
  linear : ℂ → Slow θ → Duo (Slow θ) →ₗ[ℝ] Duo (X → R)
  ray : Probe θ → Bool → ℝ → X → R

/-- The signal domain: time or spacetime. -/
class Axial (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  clock : X →L[ℝ] ℝ
  shift : ℝ → X

instance : Axial ℝ := ⟨ContinuousLinearMap.id ℝ ℝ, id⟩
instance : Axial (V 4) := ⟨ContinuousLinearMap.proj 0, fun t => tx t 0⟩

variable {θ : Turf} {S : Shape θ} {B : Board θ} {q : Probe θ}
variable {X Y R R' : Type}
variable [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup R'] [NormedSpace ℝ R']

def Wire.d (w : Wire θ X R) (q : Probe θ) : Duo (X → R) :=
  w.linear q.z q.s q.v

def Wire.family (w : Wire θ X R) (F : Family S) : S.X × X → R :=
  fun a => w.read (F.s a.1) a.2

def Wire.dFamily (w : Wire θ X R) (F : Family S) (i : Bool) : S.X × X → R :=
  fun a => w.d (F.probe a.1) i a.2

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Trace (w : Wire θ X R) (q : Probe θ) : Prop where
  zero (i) : w.ray q i 0 = w.read q.s
  cd (i x) : ContDiffAt ℝ ∞ (uncurry (w.ray q i)) (0, x)
  spec (i x) : HasDerivAt (fun y => w.ray q i y x) (w.d q i x) 0
  actual : q.active = true → ∀ i y, w.ray q i y = w.read ((q.step i).s y)

variable [Axial X] [Axial Y]

structure Echo (B : Board θ) (w : Wire θ X R) (q : Probe θ) : Prop where
  periodic : Periodic (w.read q.s) (Axial.shift B.P)
  repeats : Repeats q.z (Axial.shift B.P) Set.univ (w.d q)

structure Size (B : Board θ) (w : Wire θ X R) (F : Hy (Family S)) : Prop where
  base (p : Hy S.X) (hp : Ev (p ∈ S.U)) (x : Hy X) :
    AllJetAt .base 1 (w.family F) (p, x)
  var (p : Hy S.X) (hp : Ev (p ∈ S.U)) (x : Hy X) (i : Bool) :
    AllJetAt .base (fare B.P F.z (Axial.clock x)) (w.dFamily F i) (p, x)

def Regular (B : Board θ) (w : Wire θ X R) : Prop :=
  ∀ S, ∀ᶠ F in sized B S, Size B w F

structure Smooth (B : Board θ) (w : Wire θ X R) : Prop where
  reg : Regular B w
  trace : ∀ᶠ q in seen B, Trace w q
  echo : ∀ᶠ q in seen B, Echo B w q

variable {w : Wire θ X R}

namespace Regular

lemma lightly (h : Regular B w) : Lightly B w.read Set.univ :=
  (h _).mono fun _ h y hy x _ => h.base y hy x 1

lemma compact [ProperSpace R] (h : Regular B w) :
    ∃ K : Set R, IsCompact K ∧ ∀ᶠ q in seen B, ∀ x, w.read q.s x ∈ K := by
  obtain ⟨K, hk, hv⟩ := h.lightly.compact
  exact ⟨K, hk, hv.mono fun _ h x => h x trivial⟩

lemma near (h : Regular B w) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ q in seen B, ∀ x, dist (w.read q.s x) (w.read 0 x) < δ :=
  (h.lightly.near hd).mono fun _ h x => h x trivial

lemma safe [ProperSpace R] (h : Regular B w) {K V : Set R}
    (hk : IsCompact K) (hv : IsOpen V) (hkv : K ⊆ V) (h0 : ∀ x, w.read 0 x ∈ K) :
    ∃ K' : Set R, IsCompact K' ∧ K' ⊆ V ∧ ∀ᶠ q in seen B, ∀ x, w.read q.s x ∈ K' := by
  obtain ⟨K', hk, hs, he⟩ := h.lightly.safe hk hv hkv fun x _ => h0 x
  exact ⟨K', hk, hs, he.mono fun _ h x => h x trivial⟩

end Regular

omit [Axial X] in
lemma cd_of_size {f : X → R} {x : X} {a : Hy ℝ} (h : AllJetAt .base a f x) :
    ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ev_const.mp (h k).cd

lemma Regular.seen_cd (h : Regular B w) :
    ∀ᶠ q in seen B, ContDiff ℝ ∞ (w.read q.s) :=
  seen_low h fun _ _ h _ hp => contDiff_iff_contDiffAt.mpr fun x =>
    (cd_of_size (h.base _ (.of_forall hp) x)).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma Regular.seen_cd_d (h : Regular B w) :
    ∀ᶠ q in seen B, ∀ i, ContDiff ℝ ∞ (w.d q i) :=
  seen_low h fun _ _ h p hp i => contDiff_iff_contDiffAt.mpr fun x =>
    (cd_of_size (h.var p (.of_forall hp) x i)).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma Regular.seen_cd_step (h : Regular B w) :
    ∀ᶠ q in seen B, q.active = true → ∀ i, ∀ y ∈ Metric.ball (0 : ℝ) 1, ∀ x,
      ContDiffAt ℝ ∞ (w.family (q.step i)) (y, x) :=
  (eventually_all.mpr (step_low (h _))).mono fun _ h ha i y hy x =>
    cd_of_size ((h i ha).base y (.of_forall hy) x)

/-- A builder when readout and variation are directly given.
Realize by straight rays except in active probes. -/
def direct (f : Slow θ → X → R)
    (L : ℂ → Slow θ → Duo (Slow θ) →ₗ[ℝ] Duo (X → R)) :
    Wire θ X R where
  read := f
  linear := L
  ray q i y :=
    if q.active then f ((q.step i).s y)
    else f q.s + y • L q.z q.s q.v i

omit [Axial X] in
lemma Trace.straight (eq : w.ray q = fun i y => w.read q.s + y • w.d q i)
    (f : ContDiff ℝ ∞ (w.read q.s)) (g : ∀ i, ContDiff ℝ ∞ (w.d q i))
    (ha : q.active = true → ∀ i y, w.ray q i y = w.read ((q.step i).s y)) :
    Trace w q := by
  refine ⟨?_, ?_, ?_, ha⟩ <;> simp only [eq]
  · simp
  · exact fun i _ => (f.comp contDiff_snd).contDiffAt.add <|
      (contDiff_fst.smul ((g i).comp contDiff_snd)).contDiffAt
  · exact fun i x => by
      simpa only [zero_add, one_smul] using! (hasDerivAt_const (0 : ℝ) (w.read q.s x)).add
        ((hasDerivAt_id' 0).smul_const (w.d q i x))

lemma Regular.trace_direct (h : Regular B w)
    (he : w = direct w.read w.linear)
    (ha : ∀ᶠ q in seen B, q.active = true → ∀ i x,
        HasDerivAt (fun y => w.read ((q.step i).s y) x) (w.d q i x) 0) :
    ∀ᶠ q in seen B, Trace w q := by
  have eq : w.ray = fun q i y =>
      if q.active then w.read ((q.step i).s y)
      else w.read q.s + y • w.d q i :=
    congrArg Wire.ray he
  filter_upwards [h.seen_cd, h.seen_cd_d, h.seen_cd_step, ha] with q f g t l
  by_cases a : q.active
  · constructor <;> simp only [eq, ite_eq_left a]
    · simp [Probe.step]
    · exact fun i => t a i _ (Metric.mem_ball_self zero_lt_one)
    · exact l a
    · simp
  · exact .straight (funext fun i => funext fun y => by simp only [eq, ite_eq_right a]) f g
      (fun ha => (a ha).elim)

/-! ## Sources -/

def standing (f : X → R) : Wire θ X R :=
  ⟨fun _ => f, fun _ _ => 0, fun _ _ _ => f⟩

lemma smooth_standing (B : Board θ) {f : X → R}
    (hf : Periodic f (Axial.shift B.P))
    (hj : ∀ x : Hy X, AllJetAt .base 1 f x) :
    Smooth B (standing f) where
  reg _ := .of_forall fun _ => ⟨fun p _ x => jet_snd (hj x) p, fun _ _ _ _ => .zero⟩
  trace := .of_forall fun _ => {
    zero := fun _ => rfl
    cd := fun _ x => (cd_of_size (hj x)).comp _ contDiffAt_snd
    spec := fun _ _ => hasDerivAt_const ..
    actual := fun _ _ _ => rfl }
  echo := .of_forall fun _ => ⟨hf, .zero⟩

lemma smooth_const (B : Board θ) (c : R) : Smooth B (standing (X := X) fun _ => c) :=
  smooth_standing B (fun _ => rfl) (fun _ => .const (.const _))

def port (L : Slow θ →ₗ[ℝ] (X → R)) : Wire θ X R where
  read := L
  linear _ _ := LinearMap.pi fun i => L.comp (LinearMap.proj i)
  ray q i y := L q.s + y • L (q.v i)

lemma Regular.trace_port {L : Slow θ →ₗ[ℝ] (X → R)} (h : Regular B (port L)) :
    ∀ᶠ q in seen B, Trace (port L) q := by
  filter_upwards [h.seen_cd, h.seen_cd_d] with q f g
  refine .straight rfl f g (fun _ i y => ?_)
  change _ = L (q.s + y • q.v i)
  rw [map_add, map_smul]
  rfl

def shadow (θ : Turf) : Wire θ (V 4) (EAlg.Ten ℝ) :=
  port ⟨⟨Slow.shadow, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def motion (θ : Turf) : Wire θ ℝ (Frame.Slot θ.a) :=
  port ⟨⟨Slow.frame, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma smooth_shadow (B : Board θ) : Smooth B (shadow θ) := by
  have r : Regular B (shadow θ) := fun S => by
    filter_upwards [sized_input B S] with F h
    exact ⟨fun p hp x => by simpa only [one_mul, Board.fee, fare_one]
                              using! h.base.shadow p hp x,
      fun p hp x i => by simpa only [one_mul] using! (h.var i).shadow p hp x⟩
  exact ⟨r, Regular.trace_port r, (seen_echo B).mono fun _ h =>
    ⟨repeats_one_univ_diag.mp h.1.shadow, h.2.shadow⟩⟩

lemma smooth_motion (B : Board θ) : Smooth B (motion θ) := by
  have r : Regular B (motion θ) := fun S => by
    filter_upwards [sized_input B S] with F h
    exact ⟨fun p hp x => by simpa only [one_mul, fare_one] using! h.base.frame p hp x,
      fun p hp x i => by simpa only [one_mul] using! (h.var i).frame p hp x⟩
  exact ⟨r, Regular.trace_port r, (seen_echo B).mono fun _ h =>
    ⟨repeats_one_univ_diag.mp h.1.frame, h.2.frame⟩⟩

/-! ## Products and smooth pointwise operations -/

def Wire.prod (w : Wire θ X R) (v : Wire θ X R') : Wire θ X (R × R') where
  read s x := (w.read s x, v.read s x)
  linear z s :=
    { toFun := fun a i x => (w.linear z s a i x, v.linear z s a i x)
      map_add' := by intros; simp only [map_add]; rfl
      map_smul' := by intros; simp only [map_smul]; rfl }
  ray q i y x := (w.ray q i y x, v.ray q i y x)

lemma Smooth.prod {v : Wire θ X R'} (f : Smooth B w) (g : Smooth B v) :
    Smooth B (w.prod v) where
  reg S := by
    filter_upwards [f.reg S, g.reg S] with _ h k
    exact ⟨fun _ hp _ => (h.base _ hp _).prodMk (k.base _ hp _),
      fun _ hp _ _ => (h.var _ hp _ _).prodMk (k.var _ hp _ _)⟩
  trace := by
    filter_upwards [f.trace, g.trace] with _ h k
    exact {
      zero i := funext fun x => Prod.ext (congrFun (h.zero i) x) (congrFun (k.zero i) x)
      cd i x := (h.cd i x).prodMk (k.cd i x)
      spec i x := (h.spec i x).prodMk (k.spec i x)
      actual ha i y := funext fun x =>
        Prod.ext (congrFun (h.actual ha i y) x) (congrFun (k.actual ha i y) x) }
  echo := by
    filter_upwards [f.echo, g.echo] with _ h k
    exact ⟨fun x => Prod.ext (h.periodic x) (k.periodic x), h.repeats.prodMk k.repeats⟩

section
variable {ι : Type} [Fintype ι] {E : ι → Type}
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]

def Wire.pi (v : ∀ j, Wire θ X (E j)) : Wire θ X (∀ j, E j) where
  read s x j := (v j).read s x
  linear z s :=
    { toFun := fun a i x j => (v j).linear z s a i x
      map_add' := by intros; simp only [map_add]; rfl
      map_smul' := by intros; simp only [map_smul]; rfl }
  ray q i y x j := (v j).ray q i y x

lemma Smooth.pi {v : ∀ j, Wire θ X (E j)} (f : ∀ j, Smooth B (v j)) :
    Smooth B (Wire.pi v) where
  reg S := by
    filter_upwards [eventually_all.mpr (fun j => (f j).reg S)] with _ h
    exact ⟨fun _ hp _ => .pi fun j => (h j).base _ hp _,
      fun _ hp _ _ => .pi fun j => (h j).var _ hp _ _⟩
  trace := by
    filter_upwards [eventually_all.mpr (fun j => (f j).trace)] with _ h
    exact {
      zero i := funext fun x => funext fun j => congrFun ((h j).zero i) x
      cd i x := contDiffAt_pi.mpr fun j => (h j).cd i x
      spec i x := hasDerivAt_pi.mpr fun j => (h j).spec i x
      actual ha i y := funext fun x => funext fun j => congrFun ((h j).actual ha i y) x }
  echo := by
    filter_upwards [eventually_all.mpr (fun j => (f j).echo)] with _ h
    exact ⟨fun x => funext fun j => (h j).periodic x, .pi fun j => (h j).repeats⟩

end

def Wire.mapWith (w : Wire θ X R) (g : R → R') (L : R → R →L[ℝ] R') :
    Wire θ X R' where
  read s x := g (w.read s x)
  linear z s :=
    { toFun := fun a i x => L (w.read s x) (w.linear z s a i x)
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp }
  ray q i y x := g (w.ray q i y x)

def Wire.post (w : Wire θ X R) (g : R → R') := w.mapWith g (fderiv ℝ g)

def Wire.clm (w : Wire θ X R) (L : R →L[ℝ] R') := w.mapWith L (fun _ => L)

private lemma Smooth.mapWith (f : Smooth B w) (g : R → R') (L : R → R →L[ℝ] R')
    (hr : Regular B (w.mapWith g L))
    (hd : ∀ᶠ q in seen B, ∀ x, ContDiffAt ℝ ∞ g (w.read q.s x) ∧
      HasFDerivAt g (L (w.read q.s x)) (w.read q.s x)) :
    Smooth B (w.mapWith g L) where
  reg := hr
  echo := f.echo.mono fun _ h =>
    ⟨fun _ => congrArg g (h.periodic _),
      h.repeats.apply_clm (fun _ _ => congrArg L (h.periodic _))⟩
  trace := by
    filter_upwards [f.trace, hd] with q h d
    refine {
      zero i := funext fun x => congrArg g (congrFun (h.zero i) x)
      actual ha i y := funext fun x => congrArg g (congrFun (h.actual ha i y) x)
      cd i x := ?_
      spec i x := ?_ }
    · refine ContDiffAt.comp _ (g := g) ?_ (h.cd i x)
      exact (h.zero i).symm ▸ (d x).1
    · refine HasFDerivAt.comp_hasDerivAt (l := g) (l' := L (w.read q.s x)) _ ?_ (h.spec i x)
      rw [h.zero i]
      exact (d x).2

lemma Smooth.clm (f : Smooth B w) (L : R →L[ℝ] R') : Smooth B (w.clm L) :=
  f.mapWith _ _ (fun S => (f.reg S).mono fun _ h =>
    ⟨fun p hp x => (h.base p hp x).map L,
      fun p hp x i => (h.var p hp x i).map L⟩)
    (.of_forall fun _ _ => ⟨L.contDiff.contDiffAt, L.hasFDerivAt⟩)

lemma Smooth.post (f : Smooth B w) {K : Set R} (hk : IsCompact K)
    (hv : ∀ᶠ q in seen B, ∀ x, w.read q.s x ∈ K)
    {g : R → R'} (hg : ∀ r ∈ K, ContDiffAt ℝ ∞ g r) :
    Smooth B (w.post g) := by
  refine f.mapWith _ _ (fun S => ?_)
    (hv.mono fun _ h x => ⟨hg _ (h x), ((hg _ (h x)).differentiableAt (by simp)).hasFDerivAt⟩)
  filter_upwards [f.reg S, sized_of_seen S hv] with F h v
  have aux (p : Hy S.X) (hp : Ev (p ∈ S.U)) (x : Hy X) :
      AllJetAt .base 1 g (w.family F (p, x)) := by
    obtain ⟨_, kr, near⟩ := hk.exists_near (x := w.family F (p, x))
      ((v.and hp).mono fun h => h.1 _ h.2 _)
    exact .of_near (hg _ kr) near
  refine ⟨fun p hp x => (h.base p hp x).comp_left (aux p hp x), fun p hp x i => ?_⟩
  have l := (h.base p hp x).comp_left (aux p hp x).fderiv
  simpa only [one_mul] using! l.clm_apply (h.var p hp x i)

lemma Smooth.post_global [ProperSpace R] (f : Smooth B w) {g : R → R'} (hg : ContDiff ℝ ∞ g) :
    Smooth B (w.post g) := by
  obtain ⟨_, hk, hv⟩ := f.reg.compact
  exact f.post hk hv (fun _ _ => hg.contDiffAt)

def Wire.add (w v : Wire θ X R) :=
  (w.prod v).clm (ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..)

def Wire.sub (w v : Wire θ X R) :=
  (w.prod v).clm (ContinuousLinearMap.fst .. - ContinuousLinearMap.snd ..)

lemma Smooth.add {v : Wire θ X R} (f : Smooth B w) (g : Smooth B v) :
    Smooth B (w.add v) := (f.prod g).clm _

lemma Smooth.sub {v : Wire θ X R} (f : Smooth B w) (g : Smooth B v) :
    Smooth B (w.sub v) := (f.prod g).clm _

/-! ## Differentiation -/

def partials : (X → R) →ₗ[ℝ] (X → X →L[ℝ] R) :=
  Ha.total (Differentiable ℝ) (fderiv ℝ)

omit [Axial X] in
lemma partials_eq {f : X → R} (hf : Differentiable ℝ f) :
    partials f = fderiv ℝ f := by
  refine Ha.total_eq (D := Differentiable ℝ) (f := fderiv ℝ) ?_ ?_ hf
  · exact fun _ _ hx hy => ⟨hx.add hy, funext fun x => fderiv_add (hx x) (hy x)⟩
  · exact fun _ _ hx => ⟨hx.const_smul _, funext fun x => fderiv_const_smul (hx x) _⟩

def Wire.dx (w : Wire θ X R) : Wire θ X (X →L[ℝ] R) where
  read s := fderiv ℝ (w.read s)
  linear z s := .pi fun i => partials.comp ((LinearMap.proj i).comp (w.linear z s))
  ray q i y := fderiv ℝ (w.ray q i y)

omit [Axial X] [Axial Y] in
lemma jet_dx {β : Budget} {a : Hy ℝ} {f : Hy (Y × X → R)} {u : Hy (Y × X)}
    (hf : AllJetAt β a f u) :
    AllJetAt β a (fun v => fderiv ℝ (fun x => f (v.1, x)) v.2) u := by
  refine (hf.fderiv.map ((ContinuousLinearMap.compL ℝ X (Y × X) R).flip (.inr ..))).congr ?_
  refine (hf 1).cd.mono fun h => (h.eventually (by decide)).mono fun v hv => ?_
  exact ((hv.differentiableAt (by decide)).hasFDerivAt.comp v.2
    ((hasFDerivAt_const v.1 _).prodMk (hasFDerivAt_id _))).fderiv

lemma Regular.d_dx (h : Regular B w) :
    ∀ᶠ q in seen B, w.dx.d q = fun i => fderiv ℝ (w.d q i) :=
  h.seen_cd_d.mono fun _ h => funext fun i => partials_eq ((h i).differentiable (by simp))

lemma Regular.dx (h : Regular B w) : Regular B w.dx := fun S => by
  filter_upwards [h S, sized_of_seen S h.d_dx] with _ h e
  refine ⟨fun p hp x => jet_dx (h.base p hp x), fun p hp x i => ?_⟩
  refine (jet_dx (h.var p hp x i)).congr ?_
  filter_upwards [hp, e] with _ hp e
  exact (continuousAt_fst.eventually (S.isOpen.eventually_mem hp)).mono fun y hy =>
    congrFun (congrFun (e _ hy) i) y.2

open Branching.Wedge SmoothBranching.Wedge

omit [Axial X] in
lemma Trace.delta_eq (h : Trace w q) (i : Bool) : delta (w.ray q i) = w.d q i :=
  funext fun x => (h.spec i x).deriv

omit [Axial X] in
lemma Trace.dx (h : Trace w q) (e : w.dx.d q = fun i => fderiv ℝ (w.d q i)) :
    Trace w.dx q := by
  have hc i x : ContDiffAt ℝ ∞ (uncurry (w.dx.ray q i)) (0, x) :=
    cd_fderiv (h.cd i x) (by simp)
  refine ⟨fun i => congrArg (fderiv ℝ) (h.zero i), hc, fun i x => ?_,
    fun ha i y => congrArg (fderiv ℝ) (h.actual ha i y)⟩
  have a : delta (w.dx.ray q i) x = fderiv ℝ (w.d q i) x :=
    (h.delta_eq i) ▸ delta_fderiv ((h.cd _ _).of_le (by decide))
  simp only [e, ← a]
  exact hasDerivAt_delta ((hc _ _).differentiableAt (by simp))

lemma Smooth.dx (h : Smooth B w) : Smooth B w.dx where
  reg := h.reg.dx
  trace := h.trace.mp (h.reg.d_dx.mono fun _ e h => h.dx e)
  echo := by
    filter_upwards [h.echo, h.reg.d_dx, h.reg.seen_cd_d] with _ h e d
    refine ⟨fun x => fderiv_periodicOn isOpen_univ (fun x _ => h.periodic x) x trivial, ?_⟩
    rw [e]
    exact h.repeats.fderiv isOpen_univ (fun i x _ => (d i).differentiable (by simp) x)

/-! ## Composition with bounded drift -/

/-- Compose with an evaluation point consisting of a fixed linear part plus
a bounded drift. -/
def Wire.drift (w : Wire θ Y R) (L : X →L[ℝ] Y) (v : Wire θ X Y) : Wire θ X R where
  read s x := w.read s (L x + v.read s x)
  linear z s :=
    { toFun := fun a i x =>
        w.linear z s a i (L x + v.read s x) +
        fderiv ℝ (w.read s) (L x + v.read s x) (v.linear z s a i x)
      map_add' := fun a b => by ext; simp [add_add_add_comm]
      map_smul' := fun c a => by ext; simp [smul_add] }
  ray q i y x := w.ray q i y (L x + v.ray q i y x)

omit [Axial X] in
lemma Trace.apply (h : Trace w q) (i : Bool) {f : ℝ → X} {c : X}
    (hf : HasDerivAt f c 0) :
    HasDerivAt (fun y => w.ray q i y (f y))
      (w.d q i (f 0) + fderiv ℝ (w.read q.s) (f 0) c) 0 := by
  simpa only [h.delta_eq, h.zero, hf.deriv] using
    delta_apply ((h.cd i _).differentiableAt (by simp)) hf.differentiableAt

section
variable {u : Wire θ Y R} {v : Wire θ X Y}

omit [Axial X] [Axial Y] in
lemma Trace.drift (f : Trace u q) (L : X →L[ℝ] Y) (g : Trace v q) :
    Trace (u.drift L v) q where
  zero i := by simp only [Wire.drift, f.zero, g.zero]
  cd i x := (f.cd i _).comp (g := uncurry (u.ray q i)) (0, x) (contDiffAt_fst.prodMk
    ((L.contDiff.comp contDiff_snd).contDiffAt.add (g.cd i x)))
  spec i x := by
    simpa only [g.zero] using! f.apply i ((g.spec i x).const_add (L x))
  actual ha i y := by simp only [Wire.drift, f.actual ha, g.actual ha]

lemma Echo.drift (f : Echo B u q) {L : X →L[ℝ] Y}
    (hL : L (Axial.shift B.P) = Axial.shift B.P) (g : Echo B v q) :
    Echo B (u.drift L v) q := by
  let p x := L x + v.read q.s x
  have e x : p (x + Axial.shift B.P) = p x + Axial.shift B.P := by
    simp only [p, map_add, hL, g.periodic x, add_right_comm]
  refine ⟨fun x => (congrArg (u.read q.s) (e x)).trans (f.periodic _),
    (f.repeats.comp (e := p) (fun _ _ => trivial) (fun x _ => e x)).add
      (g.repeats.apply_clm (L := fderiv ℝ (u.read q.s) ∘ p) ?_)⟩
  intro x _
  simp only [comp_apply, e]
  exact fderiv_periodicOn isOpen_univ (fun x _ => f.periodic x) _ trivial

omit [Axial X] [Axial Y] in
lemma drift_center {β : Budget} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : X →L[ℝ] Y) {f : Hy (P × X → Y)} {a : Hy (P × X)}
    (hf : AllJetAt β 1 f a) :
    AllJetAt β 1 (fun s => (s.1, L s.2 + f s) - (a.1, L a.2 + f a)) a := by
  have i := Ride.centered_id (β := β) (x := a)
  simpa only [Prod.mk_sub_mk, add_sub_add_comm, ← map_sub] using!
    i.fst.prodMk ((i.snd.map L).add (hf.sub (.const hf.val)))

lemma Size.drift {F : Hy (Family S)} (f : Size B u F)
    {L : X →L[ℝ] Y} (hL : ∀ x, Axial.clock (L x) = Axial.clock x)
    (hz : ‖F.z‖ ≐ 1) (g : Size B v F) :
    Size B (u.drift L v) F := by
  let r : Hy (S.X × X → S.X × Y) := fun a => (a.1, L a.2 + v.family F a)
  constructor
  · intro p hp x
    exact AllJetAt.comp_centered (f := r) (g := u.family F) (f.base p hp _)
      (drift_center L (g.base p hp x))
  intro p hp x i
  let y : Hy Y := L x + v.family F (p, x)
  have cmp : fare B.P F.z (Axial.clock y) ≐ fare B.P F.z (Axial.clock x) := by
    refine fare_comparable _ hz ?_
    simp only [y, map_add, hL, add_sub_cancel_left]
    refine (abs_same _).2.trans ?_
    simpa only [Real.norm_eq_abs] using! (Budget.bound_base.mp ((g.base p hp x).map Axial.clock).val)

  have dr := drift_center L (g.base p hp x)
  have k := AllJetAt.comp_centered (f := r) (g := u.dx.family F)
    (jet_dx (f.base p hp y)) dr
  have a := AllJetAt.comp_centered (f := r) (g := u.dFamily F i)
    ((f.var p hp y i).mono (Budget.bound_base.mpr cmp.1)) dr
  have b := k.clm_apply (g.var p hp x i)
  simp only [one_mul] at b
  exact a.add b

lemma Smooth.drift (f : Smooth B u) (L : X →L[ℝ] Y)
    (hc : ∀ x, Axial.clock (L x) = Axial.clock x)
    (hs : L (Axial.shift B.P) = Axial.shift B.P)
    (g : Smooth B v) :
    Smooth B (u.drift L v) where
  reg S := by
    filter_upwards [f.reg S, g.reg S, sized_input B S] with _ f g h
    exact f.drift hc h.hz.unit_size g
  trace := (f.trace.and g.trace).mono fun _ h => h.1.drift L h.2
  echo := (f.echo.and g.echo).mono fun _ h => h.1.drift hs h.2

end

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [Axial X] in
lemma Wire.ext {w v : Wire θ X R} (hr : w.read = v.read)
    (hl : ∀ z s a i x, w.linear z s a i x = v.linear z s a i x)
    (hy : w.ray = v.ray) : w = v := by
  have : w.linear = v.linear := funext fun _ => funext fun _ =>
    LinearMap.ext fun _ => funext fun _ => funext fun _ => hl ..
  cases w; cases v; cases hr; cases this; cases hy; rfl

def Wire.pre (w : Wire θ Y R) (L : X →L[ℝ] Y) : Wire θ X R where
  read s x := w.read s (L x)
  linear z s :=
    { toFun := fun a i x => w.linear z s a i (L x)
      map_add' := by intros; simp only [map_add]; rfl
      map_smul' := by intros; simp only [map_smul]; rfl }
  ray q i y x := w.ray q i y (L x)

lemma Smooth.pre {w : Wire θ Y R} (f : Smooth B w) (L : X →L[ℝ] Y)
    (hc : ∀ x, Axial.clock (L x) = Axial.clock x)
    (hs : L (Axial.shift B.P) = Axial.shift B.P) : Smooth B (w.pre L) := by
  have e : w.pre L = w.drift L (standing 0) := by
    apply Wire.ext <;> simp [Wire.pre, Wire.drift, standing]
  rw [e]
  exact f.drift L hc hs (smooth_const B 0)

def Wire.onClock (w : Wire θ ℝ R) : Wire θ (V 4) R :=
  w.pre Axial.clock

lemma Smooth.onClock {w : Wire θ ℝ R} (f : Smooth B w) : Smooth B w.onClock :=
  f.pre _ (fun _ => rfl) rfl

def Wire.dt (w : Wire θ ℝ R) := w.dx.clm (ContinuousLinearMap.apply ℝ R 1)

lemma Smooth.dt {w : Wire θ ℝ R} (f : Smooth B w) : Smooth B w.dt :=
  f.dx.clm _

lemma Regular.d_dt {w : Wire θ ℝ R} (f : Regular B w) :
    ∀ᶠ q in seen B, w.dt.d q = fun i => deriv (w.d q i) :=
  f.d_dx.mono fun q h => by
    change (fun i t => w.dx.d q i t 1) = _
    rw [h]
    rfl

end

/-!
## Periodic Green wire

A scalar equation `(∂t + r)v = f` with a spectral gap. Use an explicit integral
for the solution and twisted variation; the denominator for the variation
is complex. We only need existence. This will be used in a frame-spin correction.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Turf} {B : Board θ}

namespace Green

open MeasureTheory Set

variable {P r : ℝ} {z : ℂ}

def K (r : ℝ) (t : ℝ) := Real.exp (r * t)

def J (P r : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ h in Icc 0 P, K r h * f (t + h)

def denom (P r : ℝ) (z : ℂ) : ℂ := K r P * z - 1

def solve (P r : ℝ) (f : ℝ → ℝ) :=
  J P r ((K r P - 1)⁻¹ • f)

/-- Total linear operator for the variation. -/
def int (P : ℝ) := Ha.total Continuous (fun f : ℝ → ℝ => ∫ h in Icc 0 P, f h)

def JL (P r : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f t := int P (fun h => K r h * f (t + h))
  map_add' f g := by funext t; rw [Pi.add_apply, ← map_add]; congr 1; ext; simp [mul_add]
  map_smul' c f := by
    funext t; rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1; ext; simp [mul_left_comm]

def twist (P r : ℝ) (z : ℂ) : Duo (ℝ → ℝ) →ₗ[ℝ] Duo (ℝ → ℝ) :=
  LinearMap.pi fun i =>
    let w := Duo.key i * (denom P r z)⁻¹
    (JL P r).comp (w.re • LinearMap.proj false - w.im • LinearMap.proj true)

variable {f : ℝ → ℝ} {d : Duo (ℝ → ℝ)}

lemma int_eq (P : ℝ) (h : Continuous f) : int P f = ∫ x in Icc 0 P, f x := by
  refine Ha.total_eq ?_ ?_ h
  · exact fun _ _ hx hy => ⟨hx.add hy, integral_add
      (hx.continuousOn.integrableOn_compact isCompact_Icc)
      (hy.continuousOn.integrableOn_compact isCompact_Icc)⟩
  · exact fun c x hx => ⟨hx.const_smul _, integral_smul c x⟩

lemma K_cd (r : ℝ) : ContDiff ℝ ∞ (K r) :=
  (contDiff_const.mul contDiff_id).exp

lemma twist_eq (P r : ℝ) (z : ℂ) (h : ∀ i, Continuous (d i)) (i : Bool) :
    twist P r z d i = J P r (zMix (denom P r z)⁻¹ i d) := by
  have hc : Continuous (zMix (denom P r z)⁻¹ i d) :=
    ((h _).const_smul _).sub ((h _).const_smul _)
  exact funext fun t => int_eq P <|
    (K_cd r).continuous.mul (hc.comp (continuous_const.add continuous_id))

lemma K_mul (r x y : ℝ) : K r x * K r y = K r (x+y) := by
  simp [K, mul_add, Real.exp_add]

private lemma sliding (r : ℝ) (hp : 0 ≤ P) (f : ℝ → ℝ) (t : ℝ) :
    J P r f t = K r (-t) * (∫ x in t..t+P, K r x * f x) := by
  simp only [J, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := P)
    (fun x => K r x * f x) t
  rw [add_zero] at h
  simp only [← h, ← intervalIntegral.integral_const_mul, ← mul_assoc, K_mul,
    neg_add_cancel_left]

private lemma sliding_deriv (P : ℝ) (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in u..u+P, f x) (f (t+P) - f t) t := by
  have k := intervalIntegral.integral_hasFDerivAt (h.intervalIntegrable t (t+P))
    (h.stronglyMeasurableAtFilter ..) (h.stronglyMeasurableAtFilter ..)
    h.continuousAt h.continuousAt
  simpa using! k.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const P))

lemma equation_J (r : ℝ) (hp : 0 ≤ P) (h : Continuous f) (t : ℝ) :
    deriv (J P r f) t + r * J P r f t = K r P * f (t+P) - f t := by
  rw [funext (sliding r hp f)]
  have a : HasDerivAt (fun x => K r (-x)) (K r (-t) * (-r)) t := by
    simpa [K] using ((hasDerivAt_id' t).neg.const_mul r).exp
  erw [(a.mul (sliding_deriv P ((K_cd r).continuous.mul h) t)).deriv]
  simp only [Pi.mul_apply]
  have u : K r (-t) * K r (t+P) = K r P := by rw [K_mul, neg_add_cancel_left]
  have v : K r (-t) * K r t = 1 := by rw [K_mul, neg_add_cancel]; simp [K]
  linear_combination f (t+P) * u - f t * v

lemma equation (hp : 0 ≤ P) (hr : K r P - 1 ≠ 0)
    (hf : Function.Periodic f P) (h : Continuous f) (t : ℝ) :
    deriv (solve P r f) t + r * solve P r f t = f t := by
  rw [solve, equation_J r hp (h.const_smul _)]
  simp only [Pi.smul_apply, hf t, smul_eq_mul]
  rw [← sub_one_mul, mul_inv_cancel_left₀ hr]

lemma equation_twist (hp : 0 ≤ P) (hz : denom P r z ≠ 0)
    (hd : Repeats z P univ d) (h : ∀ i, Continuous (d i)) (i : Bool) (t : ℝ) :
    deriv (twist P r z d i) t + r * twist P r z d i t = d i t := by
  let w := Duo.key i * (denom P r z)⁻¹
  have key : K r P • (w * z) - w = Duo.key i := by
    rw [Complex.real_smul, mul_left_comm, ← mul_sub_one]
    exact inv_mul_cancel_right₀ hz (Duo.key i)
  have eq : K r P • d.cx (w * z) - d.cx w = d i := by
    rw [← map_smul, ← map_sub, key, Duo.cx_key]
  have hc : Continuous (d.cx w) := ((h _).const_smul _).sub ((h _).const_smul _)
  rw [twist_eq P r z h, zMix, equation_J r hp hc, hd.probe w t trivial]
  exact congrFun eq t

lemma periodic (r : ℝ) (hf : Function.Periodic f P) :
    Function.Periodic (solve P r f) P := by
  intro t
  unfold solve J
  simp only [Pi.smul_apply, add_right_comm t P, hf _]

private lemma repeats_mix (hd : Repeats z P univ d) (w : ℂ) :
    Repeats z P univ (fun i => zMix w i d) := by
  have t : Turns w d (fun i => zMix w i d) := fun _ => rfl
  rw [repeats_univ]
  apply Turns.of_probe
  intro u
  rw [t.probe]
  funext x
  change Duo.cx (fun i => zMix w i d) u (x+P) = _
  rw [t.probe, hd.probe _ x trivial, mul_right_comm]

private lemma repeats_JL (r : ℝ) (hd : Repeats z P univ d) :
    Repeats z P univ (fun i => JL P r (d i)) := by
  rw [repeats_univ]
  refine ((repeats_univ.mp hd).map (JL P r)).congr (fun _ => rfl) ?_
  intro i
  funext t
  change int P _ = int P _
  simp only [add_right_comm t P]

lemma repeats (r : ℝ) (hd : Repeats z P univ d) :
    Repeats z P univ (twist P r z d) :=
  repeats_JL r (repeats_mix hd _)

lemma twist_one (P r : ℝ) (h : ∀ i, Continuous (d i)) (i : Bool) :
    twist P r 1 d i = solve P r (d i) := by
  have hw : Duo.key i * (denom P r 1)⁻¹ = (K r P - 1)⁻¹ • Duo.key i := by
    simp [denom, Complex.real_smul, mul_comm]
  rw [twist_eq P r 1 h, zMix, hw, map_smul, Duo.cx_key]
  rfl

lemma line (P r : ℝ) {g : ℝ → ℝ → ℝ}
    (h : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry g) (0,x))
    (d : ∀ x, HasDerivAt (fun y => g y x) (f x) 0)
    (t : ℝ) :
    HasDerivAt (fun y => solve P r (g y) t) (solve P r f t) 0 := by
  let c := (K r P - 1)⁻¹
  have hc : ∀ x ∈ Icc 0 P, ContDiffAt ℝ 1
      (fun a : ℝ × ℝ => K r a.2 * (c * g a.1 (t+a.2))) (0,x) := by
    intro x _
    refine ContDiffAt.of_le ?_ (show (1 : ℕ∞ω) ≤ ∞ by simp)
    exact ((K_cd r).comp contDiff_snd).contDiffAt.mul (contDiffAt_const.mul
      ((h _).comp (f := fun a : ℝ × ℝ => (a.1, t+a.2)) (0,x)
         (contDiffAt_fst.prodMk (contDiffAt_const.add contDiffAt_snd))))
  have hv x : deriv (fun y => K r x * (c * g y (t+x))) 0 = K r x * (c * f (t+x)) :=
    (((d _).const_mul _).const_mul _).deriv
  simpa only [hv] using! hasDerivAt_setIntegral_compact (μ := volume)
    (f := fun y x => K r x * (c * g y (t+x))) isCompact_Icc hc

lemma solve_zero (P r : ℝ) : solve P r 0 = 0 := by
  ext
  simp [solve, J]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma jet (P r : ℝ) {g : Hy (X × ℝ → ℝ)} {a t : Hy ℝ} {p : Hy X}
    (h : ∀ y : Hy ℝ, y - t ≲ 1 → AllJetAt .base a g (p, y)) :
    AllJetAt .base a (fun u => J P r (fun x => g (u.1, x)) u.2) (p, t) := by
  refine (AllJetAt.setIntegral_compact (A := a) (μ := volume)
    (K := Set.Icc 0 P) (f := fun (u : X × ℝ) x => K r x * g (u.1, u.2+x))
    (ev_const.mpr isCompact_Icc) ?_).mono (.mul_right .rfl (.const _))
  intro x hx
  obtain ⟨_, _, near⟩ := isCompact_Icc.exists_near hx
  have hy : (t + x) - t ≲ 1 := by
    simp only [add_sub_cancel_left]
    exact Bound.trans (.of_le (hx.mono fun h => h.1) (hx.mono fun h => h.2)) (.const P)
  have k : AllJetAt .base 1 (K r) x := .of_near (K_cd r).contDiffAt near
  have j : AllJetAt .base a (fun u => g (u.1.1, u.1.2+u.2)) ((p,t),x) := by
    refine AllJetAt.comp_centered (x := ((p,t),x))
      (f := fun u => (u.1.1, u.1.2+u.2)) (h _ hy) ?_
    have i := Ride.centered_id (β := .base) (x := ((p,t),x))
    simpa [add_sub_add_comm] using! i.fst.fst.prodMk (i.fst.snd.add i.snd)
  simpa using! (jet_snd k _).mul j

end Green

open Decode.Green SmoothBranching.Green

def Wire.green (w : Wire θ ℝ ℝ) (P r : ℝ) : Wire θ ℝ ℝ :=
  direct (fun s => solve P r (w.read s)) (fun z s => (twist P r z).comp (w.linear z s))

structure Gap (B : Board θ) (r : ℝ) : Prop where
  nonneg : 0 ≤ B.P
  gap : 1 < K r B.P * minimum B

variable {r : ℝ} {w : Wire θ ℝ ℝ}

lemma Gap.real (h : Gap B r) : K r B.P - 1 ≠ 0 :=
  sub_ne_zero.mpr (h.gap.trans_le <|
    mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left ..)).ne'

lemma Gap.lower {z : ℂ} (_h : Gap B r) (hz : minimum B ≤ ‖z‖) :
    K r B.P * minimum B - 1 ≤ ‖denom B.P r z‖ := by
  have k : 0 < K r B.P := Real.exp_pos _
  refine le_trans ?_ (norm_sub_norm_le ..)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg k.le, norm_one]
  gcongr

lemma Gap.seen (h : Gap B r) :
    ∀ᶠ q in Decode.seen B, denom B.P r q.z ≠ 0 :=
  seen_iff.mpr fun _ _ k _ _ => k.hz.lower.mono fun hz =>
    norm_pos_iff.mp ((sub_pos.mpr h.gap).trans_le (h.lower hz))

lemma Gap.limited {z : Hy ℂ} (h : Gap B r) (hz : Ev (minimum B ≤ ‖z‖)) :
    ‖(denom B.P r z)⁻¹‖ ≲[.base] 1 := by
  simp only [norm_inv]
  refine Budget.Bound.trans (.of_le ?_ (hz.mono fun hz =>
    inv_anti₀ (sub_pos.mpr h.gap) (h.lower hz))) (.const _)
  exact .of_forall (by intros; positivity)

lemma Regular.d_green (h : Regular B w) (r : ℝ) :
    ∀ᶠ q in seen B, ∀ i,
      (w.green B.P r).d q i = J B.P r (zMix (denom B.P r q.z)⁻¹ i (w.d q)) :=
  h.seen_cd_d.mono fun _ h => twist_eq _ _ _ (fun i => (h i).continuous)

lemma Regular.green (h : Regular B w) (g : Gap B r) : Regular B (w.green B.P r) := by
  intro S
  filter_upwards [h S, sized_input B S, sized_of_seen S (h.d_green r)] with F h inpt eq
  constructor
  · intro p hp t
    let c := (K r B.P - 1)⁻¹
    refine jet B.P r (g := c • w.family F) (fun y _ => ?_)
    simpa only [one_mul] using! (h.base p hp y).const_smul (.const c)
  intro p hp t i
  refine (jet B.P r (g := zMix (denom B.P r F.z)⁻¹ i (w.dFamily F)) ?_).congr ?_
  · intro y hy
    have cmp := fare_comparable B.P inpt.hz.unit_size hy
    exact (jet_zMix (h.var p hp y) i).mono
      ((g.limited inpt.hz.lower).mul_left (Budget.bound_base.mpr cmp.1))
  · filter_upwards [hp, eq] with _ hp eq
    exact (continuousAt_fst.eventually (S.isOpen.eventually_mem hp)).mono fun a ha =>
      congrFun (eq _ ha i) a.2

lemma Smooth.green (h : Smooth B w) (g : Gap B r) :
    Smooth B (w.green B.P r) where
  reg := h.reg.green g
  trace := (h.reg.green g).trace_direct rfl (by
    filter_upwards [h.trace, h.reg.seen_cd_d, seen_active B] with q t c hz
    intro a i x
    change HasDerivAt (fun y => solve B.P r (w.read ((q.step i).s y)) x)
      (twist B.P r q.z (w.d q) i x) 0
    rw [hz a, twist_one _ _ (fun i => (c i).continuous)]
    simp only [← t.actual a]
    exact Green.line B.P r (t.cd i) (t.spec i) x)
  echo := h.echo.mono fun _ h => ⟨periodic r h.periodic, repeats r h.repeats⟩

lemma Smooth.green_eq (h : Smooth B w) (g : Gap B r) :
    ∀ᶠ q in seen B, ∀ t, deriv ((w.green B.P r).read q.s) t +
      r * (w.green B.P r).read q.s t = w.read q.s t := by
  filter_upwards [h.echo, h.reg.seen_cd] with _ e c
  exact equation g.nonneg g.real e.periodic c.continuous

lemma Smooth.green_d_eq (h : Smooth B w) (g : Gap B r) :
    ∀ᶠ q in seen B, ∀ i t, deriv ((w.green B.P r).d q i) t +
      r * (w.green B.P r).d q i t = w.d q i t := by
  filter_upwards [h.echo, h.reg.seen_cd_d, g.seen] with _ e c hz
  exact equation_twist g.nonneg hz e.repeats (fun i => (c i).continuous)

lemma green_zero (P r : ℝ) {s : Slow θ} (h : w.read s = 0) :
    (w.green P r).read s = 0 := by
  change solve P r _ = _
  rw [h, solve_zero]

lemma green_d_zero (P r : ℝ) {q : Probe θ} (h : w.d q = 0) :
    (w.green P r).d q = 0 := by
  change twist P r q.z (w.d q) = _
  rw [h, map_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decode
