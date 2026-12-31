module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticShell
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.OpticTests
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Pulse placement

Statement used between parts M and N. The construction supplies a family of new
vacua by adding focused waves near the specified sites. We specify the effect
on light rays (legs or lenses), and retain regular stations for continuation.
See Ma2–3, Mj to Mq, Xh to Xk, Ap and Ms to Mu.

`Placement.Theory` below. Families are compactly indexed; actual and comparison
metrics are in Cartesian coordinates. Terms:

* S is the damping budget.
* The caps are latitudes; at each placement we take a smaller one, retaining
  vacuum below the cap. We either work above 1 (uncapped), or below 1
  (capped, using a finite future stop).
* B is a bound on macroscopic geometry, b the small pitch scale, r the pulse
  width.
* The strong array, with amplitudes at scale √b, can use a large number of
  sites, after repeating the period. They are in a cavity in I. This produces
  the leg solver.
* Weak arrays have finitely many macroscopically separated sites; amplitudes
  are at scale √r for the lenses, and much smaller for reading packets.
  In capped placements also room for a separate focusing packet (Ap).
* Optical results are supplied for tests through requested order J on requested
  windows (W). They're robust in the topology through order j, some finite order;
  the output metrics can meanwhile be taken continuous through many more orders
  (prescribe a function L(j)). Allows high regularity restoration.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open TopologicalSpace
open SmoothBranching.Cyl Set Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

structure Beam.Good (w : Beam) : Prop where
  c1 : rad w.c1 = 1
  c2 : rad w.c2 = 1
  aperture : 0 ≤ w.aperture

structure Flash.Good (f : Flash) : Prop where
  freq : f.ξ ≠ 0
  re : Pulse.TT (dir f.ξ) f.re
  im : Pulse.TT (dir f.ξ) f.im

namespace Placement

/-! ## Requests -/

structure Hall where
  period : ℕ
  cap0 : ℝ
  cap : ℝ
deriving Inhabited

def Hall.repeated (v : Hall) (n : ℕ) : Hall :=
  { v with period := v.period * n }

structure Hall.Good (v : Hall) : Prop where
  pos : 0 < v.period
  rear : cut 0.182 ≤ v.cap
  lt : v.cap < v.cap0
  top : v.cap0 ≤ cut 0.203 ∨ 1 < v.cap

structure Inside (v : Hall) (d : Kit) : Prop where
  period : d.period = v.period
  cap0 : d.cap0 = v.cap0
  cap : d.cap = v.cap

/-- Starting compact family for strong placement. -/
structure Basis (X : Type) where
  hall : Hall
  K : Set X
  g : X → Fabric
  Y : X → V 4 → V 4
deriving Inhabited

variable {X Y : Type}

def Basis.contains (u : Basis X) (d : Kit) : Prop :=
  ∃ t ∈ u.K, d.g = u.g t ∧ d.Y = u.Y t

structure Basis.Good [TopologicalSpace X] (u : Basis X) (I S : ℕ) : Prop where
  hall : u.hall.Good
  compact : IsCompact u.K
  g : Tracks I u.K u.g
  Y : Tracks I u.K u.Y
  reg : ∀ t ∈ u.K, Render.Reg u.hall.cap0 u.hall.period (u.g t)
  damped : ∀ t ∈ u.K, Damping.Ma (1.0001 / S) (u.g t)
  clock : ∀ t ∈ u.K, Clock I u.hall.period (met (u.g t)) (u.Y t)
  short (ε : ℝ) : 0 < ε → ∃ ρ > 0, ∀ t ∈ u.K, Rig.Short ε ρ (met (u.g t))

structure StrongProfile (p : Profile) : Prop where
  good : p.Good
  support : p.Support Beam.strong.area
  quarter : p.Quarter

/-- Sum-charge condition imposed by bounding the charge of each site. -/
def Charge (B b ε : ℝ) (d : Kit) : Prop :=
  ∃ B₀ ∈ Icc 1 B, d.Sparse B₀ b ∧ ∀ i ∈ d.slots, ∀ n : V 3, rad n = 1 → ∀ z,
    d.amp i ^ 2 * |pd 0 (Profile.phi (d.profile i) n) z| ≤ ε / B₀

structure Strong (S : ℕ) (B b r ρ ε : ℝ) (p : Profile) (d : Kit) : Prop where
  tests : d.StrongTests S B b r ρ
  tiny : d.tiny = ∅
  fake : d.f = d.g
  ramp : d.ramp = 0
  beam : ∀ i ∈ d.slots, d.beam i = Beam.strong
  profile : ∀ i ∈ d.slots, d.profile i = p
  amp : ∀ i ∈ d.slots, |d.amp i| ≤ B
  charge : Charge B b ε d

structure StrongRequest [TopologicalSpace X] (I S : ℕ) (B b r ρ ε : ℝ)
    (u : Basis Y) (n : ℕ) (p : Profile) (a : KitFamily X) : Prop where
  steady : a.Steady I
  inside : ∀ t ∈ a.K, Inside (u.hall.repeated n) (a.d t)
  basis : ∀ t ∈ a.K, u.contains (a.d t)
  strong : ∀ t ∈ a.K, Strong S B b r ρ ε p (a.d t)

/-- Fake metric requirements. Slicedness; chamber temporal functions.
We also use regularity through some number of derivatives. -/
structure Fake (n : ℕ) (F : Fabric) : Prop where
  base : Base F
  echo : Echo n F
  zero : F 0 = 0

structure Weak (S : ℕ) (B : ℝ) (d : Kit) : Prop where
  tests : d.WeakTests S B
  reg : Render.Reg d.cap0 d.period d.g
  damped : Damping.Ma (1.0001 / S) d.g
  fake : Fake d.period d.f
  mask_echo : Echo d.period d.mask
  mask_zero : d.mask 0 = 0
  tiny : d.tiny ⊆ d.slots
  beam : ∀ i ∈ d.slots, (d.beam i).Good
  support : ∀ i ∈ d.slots, Profile.Support (d.profile i) (d.beam i).area
  flash1 : d.cap < 1 → d.flash1.Good
  flash2 : d.cap < 1 → d.flash2.Good

structure WeakRequest [TopologicalSpace X] (I S : ℕ) (B : ℝ) (v : Hall) (a : KitFamily X) : Prop where
  hall : v.Good
  steady : a.Steady I
  inside : ∀ t ∈ a.K, Inside v (a.d t)
  profile : ∀ i ∈ a.slots, Profile.Family (fun t => (a.d t).profile i) a.K
  weak : ∀ t ∈ a.K, Weak S B (a.d t)

/-! ## Output -/

open MeasureTheory

/-- Local uniform smallness at critical regularity. -/
structure Small (δ : ℝ) (h : Fabric) : Prop where
  point (z) : ‖h z‖ ≤ δ
  grad (i) : (∫ z in {z | rad z ∈ Icc (1/128) (1/5)}, ‖fderiv ℝ (recenter i h) z‖ ^ 4) ≤ δ

structure Placed (S : ℕ) (b : ℝ) (d : Kit) (G F : Fabric) : Prop where
  reg : Render.Reg d.cap d.period G
  damped : Damping.Ma (1.0001 / S) G
  small : Small (b ^ (0.001 : ℝ)) (G - d.g)
  echo : Echo d.period F
  puncture : F 0 = 0
  zero : d.zero → G = d.g ∧ F = d.f

/-- Robustness for optical conclusions. -/
def Allows (j : ℕ) (r : ℝ) (d : Kit) (h : Fabric) : Prop :=
  Echo d.period h ∧ cdGauge j h (r ^ 4)

def Ends (J : ℕ) (b : ℝ) (d : Kit) (H : Optic.Phases) : Prop :=
  ∀ i ∈ d.slots, EndPhase J b (d.strongAmp b i) (d.profile i) ((d.v i).E 0) (H i)

def TracksEnds [TopologicalSpace X] (J : ℕ) (a : KitFamily X) (H : X → Optic.Phases) : Prop :=
  ∀ i ∈ a.slots, ∀ h, ∀ t ∈ a.K, ∀ n, rad n = 1 → ∀ z,
    TendsCAt (J+1 : ℕ) (𝓝[a.K] t ×ˢ 𝓝[{m | rad m = 1}] n)
      (fun u => H u.1 i h u.2) (H t i h n) z

/-- Read the leading free waves of small packets, in flat vertex coordinates. -/
structure Reading (J : ℕ) (W b r : ℝ) (d : Kit) (G : Fabric) : Prop where
  tiny : ∀ i ∈ d.tiny, ∀ z, ‖z‖ ≤ W →
    jnorm J (Optic.inFrame r (d.v i) (G - d.g) -
      d.weakAmp r i • Profile.wave (d.profile i)) z ≤ b * r ^ (1.463 : ℝ)
  focus : d.cap < 1 → ∀ z, ‖z‖ ≤ W →
    jnorm J (Optic.inFrame r d.red (G - d.g) -
      (r ^ (1.468 : ℝ) * d.ramp) • (d.flash1.wave + d.flash2.wave)) z ≤ b * r ^ (1.468 : ℝ)

structure WeakTests (J : ℕ) (W b r : ℝ) (d : Kit) (G F : Fabric) : Prop where
  read : Reading J W b r d G
  lens : Optic.LensOps J W b r d G F (fun i => Profile.phi (d.profile i))

def Masked (d : Kit) (G F : Fabric) : Prop :=
  ∀ z, F z = d.f z + d.mask z • (G z - d.g z)

section
variable [TopologicalSpace X]

structure Result (k S : ℕ) (b : ℝ) (a : KitFamily X) (G F : X → Fabric) : Prop where
  placed : ∀ t ∈ a.K, Placed S b (a.d t) (G t) (F t)
  actual : Tracks k a.K G
  fake : Tracks k a.K F

structure StrongResult (J Ph j k S : ℕ) (W b r : ℝ)
    (a : KitFamily X) (G F : X → Fabric) (H : X → Optic.Phases) : Prop
    extends Result k S b a G F where
  ends : ∀ t ∈ a.K, Ends J b (a.d t) (H t)
  tracksEnds : TracksEnds J a H
  power : ∀ t ∈ a.K, ∀ h, Allows j r (a.d t) h →
    Optic.Power J Ph W b r (a.d t) (G t + h) (F t + h) (H t)

structure WeakResult (J j k S : ℕ) (W b r : ℝ)
    (a : KitFamily X) (G F : X → Fabric) : Prop
    extends Result k S b a G F where
  masked : ∀ t ∈ a.K, Masked (a.d t) (G t) (F t)
  tests : ∀ t ∈ a.K, ∀ h, Allows j r (a.d t) h →
    WeakTests J W b r (a.d t) (G t + h) (F t + h)

def HasStrong (J Ph jmax S : ℕ) (L : ℕ → ℕ) (W b r : ℝ) (a : KitFamily X) : Prop :=
  ∃ j ∈ Icc J jmax, ∃ G F H, StrongResult J Ph j (max j (L j)) S W b r a G F H

def HasWeak (J jmax S : ℕ) (L : ℕ → ℕ) (W b r : ℝ) (a : KitFamily X) : Prop :=
  ∃ j ∈ Icc J jmax, ∃ G F, WeakResult J j (max j (L j)) S W b r a G F

end

/-! ## Statement -/

structure Supply (J Ph I jmax S : ℕ) (L : ℕ → ℕ) : Prop where
  /-- Strong array. Cavity and charge thresholds before repetition, profile,
  and full geometry budget. Arrays can be set after pitch and width. -/
  strong {Y : Type} [TopologicalSpace Y] [Nonempty Y] [MetrizableSpace Y] [SecondCountableTopology Y]
      (u : Basis Y) : u.Good I S →
      ∃ ρ > 0, ∃ ε > 0, ∀ n : ℕ, 0 < n → ∀ p, StrongProfile p →
        ∀ B ≥ (1 : ℝ), ∀ W ≥ (1 : ℝ), ∃ᶠ b in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioc (0:ℝ) (b^J),
          ∀ {X : Type} [TopologicalSpace X] [Nonempty X] [MetrizableSpace X] [SecondCountableTopology X]
            (a : KitFamily X), StrongRequest I S B b r ρ ε u n p a → HasStrong J Ph jmax S L W b r a
  weak {X : Type} [TopologicalSpace X] [Nonempty X] [MetrizableSpace X] [SecondCountableTopology X]
      (B : ℝ) : 1 ≤ B → ∀ v (a : KitFamily X), WeakRequest I S B v a →
        ∀ W ≥ (1 : ℝ), ∃ᶠ b in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioc (0:ℝ) (b^J), HasWeak J jmax S L W b r a

class Theory : Prop where
  placement (J Ph : ℕ) (L : ℕ → ℕ) :
    ∃ I jmax S₀, ∀ S ≥ S₀, Supply J Ph I jmax S L

export Theory (placement)

/-! ## Basic facts -/

variable {I J Ph S n j k jmax : ℕ} {L : ℕ → ℕ} {B W ρ ε b r : ℝ}
  {v : Hall} {d : Kit} {u : Basis Y} {a : KitFamily X} {p : Profile}

lemma Hall.Good.cap_pos (h : v.Good) : 0 < v.cap := (cut_pos _).trans_le h.rear

lemma Hall.Good.caps (h : v.Good) : v.cap0 < 1 ∨ 1 < v.cap :=
  h.top.imp_left fun l => l.trans_lt (cut_lt_one (by norm_num))

lemma Hall.Good.repeated (h : v.Good) (hn : 0 < n) : (v.repeated n).Good :=
  ⟨Nat.mul_pos h.pos hn, h.rear, h.lt, h.top⟩

lemma Allows.zero : Allows j r d 0 :=
  ⟨fun _ => rfl, (cdGauge_valid _).mono (cdGauge_valid _).zero (by positivity)⟩

lemma Allows.of_le {h} (ha : Allows j r d h) (le : k ≤ j) : Allows k r d h :=
  ⟨ha.1, ha.2.lower le⟩

variable [TopologicalSpace X]

lemma Tracks_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → V 4 → E} {K} (h : Tracks k K f) {t} (ht : t ∈ K) (h0 : f t 0 = 0) :
    IsCd k (f t) :=
  ⟨h0, fun hx => (h _ ht _ hx).contDiffAt⟩

lemma Basis.Good.of_le {c : Basis X} (h : c.Good I S) (le : k ≤ I) :
    c.Good k S :=
  { h with
    g := h.g.of_le le
    Y := h.Y.of_le le
    clock := fun _ ht =>
      { h.clock _ ht with cd := fun _ hx => ((h.clock _ ht).cd _ hx).of_le (Nat.cast_le.mpr le) } }

lemma StrongRequest.of_le (h : StrongRequest I S B b r ρ ε u n p a) (le : k ≤ I) :
    StrongRequest k S B b r ρ ε u n p a :=
  { h with steady := h.steady.of_le le }

lemma WeakRequest.of_le (h : WeakRequest I S B v a) (le : k ≤ I) :
    WeakRequest k S B v a :=
  { h with steady := h.steady.of_le le }

lemma StrongRequest.family (h : StrongRequest I S B b r ρ ε u n p a) (hp : StrongProfile p)
    (i) (hi : i ∈ a.slots) :
    Profile.Family (fun t => (a.d t).profile i) a.K :=
  hp.good.family.congr fun t ht =>
    ((h.strong t ht).profile i (by rwa [h.steady.slots t ht])).symm

variable {G F : X → Fabric} {H : X → Optic.Phases}

lemma Result.actual_cd (h : Result k S b a G F) {t} (ht : t ∈ a.K) :
    IsCd k (G t) :=
  Tracks_cd h.actual ht (h.placed _ ht).reg.cd.at_zero

lemma Result.fake_cd (h : Result k S b a G F) {t} (ht : t ∈ a.K) :
    IsCd k (F t) :=
  Tracks_cd h.fake ht (h.placed _ ht).puncture

lemma Result.of_le (h : Result k S b a G F) (le : n ≤ k) : Result n S b a G F :=
  ⟨h.placed, h.actual.of_le le, h.fake.of_le le⟩

/-! ## Reindexing -/

def Basis.pull (u : Basis Y) (K : Set X) (f : X → Y) : Basis X :=
  ⟨u.hall, K, u.g ∘ f, u.Y ∘ f⟩

section
variable {Z : Type} [TopologicalSpace Z] {M : Set Z} {f : Z → X}

lemma Basis.Good.pull {c : Basis X} (h : c.Good I S) (hM : IsCompact M)
    (hc : ContinuousOn f M) (hf : MapsTo f M c.K) :
    (c.pull M f).Good I S where
  hall := h.hall
  compact := hM
  g := h.g.pull hc hf
  Y := h.Y.pull hc hf
  reg _ ht := h.reg _ (hf ht)
  damped _ ht := h.damped _ (hf ht)
  clock _ ht := h.clock _ (hf ht)
  short δ hδ := by
    obtain ⟨r,hr,g⟩ := h.short δ hδ
    exact ⟨r, hr, fun _ ht => g _ (hf ht)⟩

lemma StrongRequest.pull (h : StrongRequest I S B b r ρ ε u n p a) (hM : IsCompact M)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    StrongRequest I S B b r ρ ε u n p (a.pull M f) where
  steady := h.steady.pull hM hc hf
  inside _ ht := h.inside _ (hf ht)
  basis _ ht := h.basis _ (hf ht)
  strong _ ht := h.strong _ (hf ht)

omit [TopologicalSpace Z] in
lemma StrongRequest.replace (h : StrongRequest I S B b r ρ ε u n p a)
    {g : Z → Y} (hg : SurjOn g M u.K) :
    StrongRequest I S B b r ρ ε (u.pull M g) n p a where
  steady := h.steady
  inside := h.inside
  basis t ht := by
    obtain ⟨y,hy,k⟩ := h.basis t ht
    obtain ⟨z,hz,rfl⟩ := hg hy
    exact ⟨z,hz,k⟩
  strong := h.strong

lemma WeakRequest.pull (h : WeakRequest I S B v a) (hM : IsCompact M)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    WeakRequest I S B v (a.pull M f) where
  hall := h.hall
  steady := h.steady.pull hM hc hf
  inside _ ht := h.inside _ (hf ht)
  profile i hi := (h.profile i hi).comp hc hf
  weak _ ht := h.weak _ (hf ht)

lemma Result.pull (h : Result k S b a G F)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    Result k S b (a.pull M f) (G ∘ f) (F ∘ f) where
  placed _ ht := h.placed _ (hf ht)
  actual := h.actual.pull hc hf
  fake := h.fake.pull hc hf

lemma TracksEnds.pull (h : TracksEnds J a H)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    TracksEnds J (a.pull M f) (H ∘ f) :=
  fun i hi l _ ht _ hn z => (h i hi l _ (hf ht) _ hn z).reindex
    (((hc _ ht).tendsto_nhdsWithin hf).prodMap tendsto_id)

lemma StrongResult.pull (h : StrongResult J Ph j k S W b r a G F H)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    StrongResult J Ph j k S W b r (a.pull M f) (G ∘ f) (F ∘ f) (H ∘ f) where
  toResult := h.toResult.pull hc hf
  ends _ ht := h.ends _ (hf ht)
  tracksEnds := h.tracksEnds.pull hc hf
  power _ ht := h.power _ (hf ht)

lemma WeakResult.pull (h : WeakResult J j k S W b r a G F)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    WeakResult J j k S W b r (a.pull M f) (G ∘ f) (F ∘ f) where
  toResult := h.toResult.pull hc hf
  masked _ ht := h.masked _ (hf ht)
  tests _ ht := h.tests _ (hf ht)

lemma HasStrong.pull (h : HasStrong J Ph jmax S L W b r a)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    HasStrong J Ph jmax S L W b r (a.pull M f) :=
  let ⟨_,hj,_,_,_,h⟩ := h
  ⟨_,hj,_,_,_,h.pull hc hf⟩

lemma HasWeak.pull (h : HasWeak J jmax S L W b r a)
    (hc : ContinuousOn f M) (hf : MapsTo f M a.K) :
    HasWeak J jmax S L W b r (a.pull M f) :=
  let ⟨_,hj,_,_,h⟩ := h
  ⟨_,hj,_,_,h.pull hc hf⟩

end

lemma Supply.raise (h : Supply J Ph I jmax S L) {I'} (le : I ≤ I') :
    Supply J Ph I' jmax S L where
  strong u hu := by
    obtain ⟨ρ,hρ,ε,hε,g⟩ := h.strong u (hu.of_le le)
    refine ⟨ρ,hρ,ε,hε,fun n hn p hp B hB W hW =>
      (g n hn p hp B hB W hW).mono fun _ ⟨r,hr,s⟩ =>
        ⟨r,hr,fun a ha => s a (ha.of_le le)⟩⟩
  weak _ hB _ _ ha := h.weak _ hB _ _ (ha.of_le le)

end Placement

namespace Optic
open scoped SmoothBranching.Ultra.Grow

/-! ## Gauge bound and the local estimates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cnorm_raw (n : ℕ) (f : V 4 → E) (z : V 4) :
    cnorm n f z = jnorm n (Raw 1 f z) 0 := by
  unfold Raw
  simpa only [add_zero, cnorm, smul_add, rad_smul_dir, one_mul] using
    (jnorm_comp_add_left n (fun y => f (rad z • y)) (dir z) 0).symm

lemma raw_cd {n : ℕ∞ω} {z : V 4} {f : V 4 → E} (hz : z ≠ 0) :
    ContDiffAt ℝ n (Raw 1 f z) 0 ↔ ContDiffAt ℝ n f z := by
  constructor
  · intro h
    let g := fun y => (rad z)⁻¹ • (y-z)
    have hg : ContDiffAt ℝ n g z := by unfold g; fun_prop
    rw [show (0 : V 4) = g z by simp [g]] at h
    simpa only [Function.comp_def, Raw, g, one_mul,
      smul_inv_smul₀ (rad_eq_zero.not.mpr hz), add_sub_cancel] using h.comp z hg
  · intro h
    apply ContDiffAt.comp (f := fun x => z + (1 * rad z) • x)
    · simpa
    · fun_prop

open SmoothBranching.Ultra
variable {f : Hy (V 4 → E)} {β : Budget} {n : Hy ℕ} {A : Hy ℝ}

lemma cd_iff_jet :
    f ≲g[β, cdGauge n] A ↔ Ev (f 0 = 0) ∧
      ∀ z : Hy (V 4), Ev (z ∈ X) → JetAt β n A (Raw 1 f z) 0 := by
  constructor
  · rintro ⟨u,h,g⟩
    refine ⟨h.mono (fun h => h.isCd.at_zero), fun z hz => JetAt.of_bound g ?_⟩
    filter_upwards [h,hz] with _ h hz
    rw [raw_cd hz, ← cnorm_raw]
    exact ⟨h.isCd.contDiffAt hz, h.bound hz⟩
  · rintro ⟨h0,h⟩
    obtain ⟨C,hC,hpos,h⟩ := jetAt_uniform β (· ∈ X) (fun _ => n)
      (fun _ => A) (Raw 1 f) (fun _ => 0) h
    refine ⟨C * |A|, ?_, by ugrow [hC]⟩
    filter_upwards [h,h0,hpos] with _ h h0 hp
    exact ⟨⟨h0, fun hz => (raw_cd hz).mp (h _ hz).1⟩, by positivity, fun hz =>
      (cnorm_raw ..).le.trans (h _ hz).2⟩

lemma cd_iff_raw :
    (∀ n : ℕ, f ≲g[β, cdGauge n] A) ↔ Ev (f 0 = 0) ∧
      ∀ z : Hy (V 4), Ev (z ∈ X) → RawJet β A 1 f z := by
  simp only [cd_iff_jet]
  exact ⟨fun h => ⟨(h 0).1, fun z hz n => (h n).2 z hz⟩,
    fun h n => ⟨h.1, fun z hz => h.2 z hz n⟩⟩

end Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
