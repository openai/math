module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Play
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.LocalProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Local signed waves as periodic fields

A wave is represented on the crossing ball by a sum of complex waves,
indexed by the sign patterns of the input legs. We give the constructions
for single-leg packets and for localized slots (as used for pairs).
In the latter case the wave given locally extends periodically, precisely
because the carrier and all its derivatives are negligible at the edge.

We then derive solvability and the equation at such a slot if the local
operator is noncharacteristic at each of the signed phases.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.JGrow
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "H" => Ten ℂ
local notation "U" => Ground (Ten ℝ)
local notation "X" => V 4

/-!
## Demodulating second-order operators

Apply a local operator to a wave, remove its carrier and pay two powers
of wavelength for differentiation. The result agrees at principal
order with just the symbol on the phase covector (generally complex).
-/

section
open Stabilization.Branching.Stab.Laser Stabilization.Branching.Rig.Probe.Gaussian

/-! ### Complexified second-order coefficients -/

section
variable (d e : DiffCoeff) (z z' : Jet2 H) (a : ℝ) (c : ℂ) (i : SymIx)

theorem onComplex_re : (onComplex d z i).re = d (realJet z) i := rfl
theorem onComplex_im : (onComplex d z i).im = d (imagJet z) i := rfl

theorem onComplex_real (x : Jet2 G) :
    onComplex d (jetMap cVec x) = cVec (d x) := by
  funext j
  refine Complex.ext rfl ?_
  change d 0 j = 0
  rw [map_zero]
  rfl

theorem onComplex_star : onComplex d (star z) = star (onComplex d z) := by
  funext j
  refine Complex.ext rfl ?_
  change d (-imagJet z) j = -(d (imagJet z) j)
  rw [map_neg]
  rfl

theorem onComplex_add :
    onComplex d (z + z') = onComplex d z + onComplex d z' := by
  unfold onComplex
  rw [← map_add]
  change packC (d (realJet z + realJet z'), d (imagJet z + imagJet z')) = _
  rw [map_add, map_add]
  rfl

theorem realJet_smul :
    realJet (c • z) = c.re • realJet z - c.im • imagJet z :=
  Prod.ext
    (Prod.ext (funext fun i => Complex.mul_re c (z.1.1 i))
      (funext fun j => funext fun i => Complex.mul_re c (z.1.2 j i)))
    (funext fun j => funext fun k => funext fun i => Complex.mul_re c (z.2 j k i))

theorem imagJet_smul :
    imagJet (c • z) = c.re • imagJet z + c.im • realJet z :=
  Prod.ext
    (Prod.ext (funext fun i => Complex.mul_im c (z.1.1 i))
      (funext fun j => funext fun i => Complex.mul_im c (z.1.2 j i)))
    (funext fun j => funext fun k => funext fun i => Complex.mul_im c (z.2 j k i))

theorem onComplex_smul :
    onComplex d (c • z) = c • onComplex d z := by
  funext j
  apply Complex.ext
  · rw [onComplex_re, realJet_smul, map_sub, map_smul, map_smul]
    exact (Complex.mul_re c (onComplex d z j)).symm
  · rw [onComplex_im, imagJet_smul, map_add, map_smul, map_smul]
    exact (Complex.mul_im c (onComplex d z j)).symm

def complexL (d : DiffCoeff) : Jet2 H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := onComplex d
      map_add' := onComplex_add d
      map_smul' := fun c z => onComplex_smul d z c }

theorem onComplex_add_left :
    onComplex (d + e) z = onComplex d z + onComplex e z := by
  unfold onComplex
  rw [← map_add]
  rfl

theorem onComplex_smul_left :
    onComplex (a • d) z = a • onComplex d z := by
  unfold onComplex
  rw [← map_smul]
  rfl

def onComplexB : DiffCoeff →L[ℝ] Jet2 H →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => (complexL d).restrictScalars ℝ
      map_add' := fun d e => ContinuousLinearMap.ext fun z => onComplex_add_left d e z
      map_smul' := fun a d => ContinuousLinearMap.ext fun z => onComplex_smul_left d z a }

end

theorem onComplex_sum {ι : Type} (d : DiffCoeff) (s : Finset ι) (z : ι → Jet2 H) :
    onComplex d (∑ i ∈ s, z i) = ∑ i ∈ s, onComplex d (z i) :=
  map_sum (complexL d) _ _

theorem onComplex_rsmul (d : DiffCoeff) (a : ℝ) (z : Jet2 H) :
    onComplex d (a • z) = a • onComplex d z :=
  map_smul (onComplexB d) a z

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem j2_sum {ι : Type} {s : Finset ι} {f : ι → X → E} {x : X}
    (h : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    j2 (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, j2 (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have he := j2_smul 0 (0 : X → E) x
    rw [zero_smul, zero_smul] at he
    exact he
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [← ih hs]
    exact j2_add (h i (Finset.mem_insert_self ..)) (ContDiffAt.sum hs)
end

theorem pd_star (f : X → H) (i) : pd i (star f) = star (pd i f) := by
  funext x
  change fderiv ℝ (starL' ℝ ∘ f) x _ = _
  rw [ContinuousLinearEquiv.comp_fderiv]
  rfl

theorem j2_star (f : X → H) (x) : j2 (star f) x = star (j2 f x) := by
  unfold j2 j1 grad hess
  simp only [pd_star]
  rfl

/-! ### Demodulated differential expression -/

theorem carrier_star (r : ℝ) (φ : X → ℂ) (x) :
    carrier r (-star φ) x = star (carrier r φ x) := by
  simp [carrier, ← Complex.exp_conj]

theorem diffJet_star (r : ℝ) (φ : X → ℂ) (A : X → H) (x) :
    diffJet r (-star φ) (star A) x = star (diffJet r φ A x) := by
  rw [diffJet, diffJet, star_smul, carrier_neg, carrier_neg r φ, star_inv₀, carrier_star,
    ← j2_star]
  have he : (fun y => carrier r (-star φ) y • (star A) y) =
      star (fun y => carrier r φ y • A y) := by
    funext y
    rw [carrier_star, Pi.star_apply, Pi.star_apply, star_smul]
  rw [he]

theorem scaledJet_star (r : ℝ) (z : Jet2 H) :
    scaledJet r (star z) = star (scaledJet r z) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · simp [scaledJet, star_smul]
  · simp [scaledJet, star_smul]

/-- Operator through the carrier, at the principal scale. -/
def envelope (r : ℝ) (d : X → DiffCoeff) (φ : X → ℂ) (A : X → H) (x : X) : H :=
  onComplex (d x) (r ^ 2 • diffJet r φ A x)

section
variable (r : ℝ) (d : X → DiffCoeff) {φ : X → ℂ} {A B : X → H} {x : X}

theorem wave_cd (hp : ContDiffAt ℝ 2 φ x) (ha : ContDiffAt ℝ 2 A x) :
    ContDiffAt ℝ 2 (fun y => carrier r φ y • A y) x :=
  (carrier_cd _ hp).smul ha

theorem envelope_add (hp : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) (hb : ContDiffAt ℝ 2 B x) :
    envelope r d φ (A + B) x = envelope r d φ A x + envelope r d φ B x := by
  have he : (fun y => carrier r φ y • (A + B) y) =
      (fun y => carrier r φ y • A y) + (fun y => carrier r φ y • B y) :=
    funext fun _ => smul_add ..
  unfold envelope diffJet
  rw [he, j2_add (wave_cd r hp ha) (wave_cd r hp hb), smul_add, smul_add, onComplex_add]

theorem envelope_star (φ : X → ℂ) (A : X → H) (x : X) :
    envelope r d (-star φ) (star A) x = star (envelope r d φ A x) := by
  unfold envelope
  rw [diffJet_star, ← onComplex_star, star_smul, star_trivial (r ^ 2)]

theorem apply2_complex (d : Diff2) (ha : ContDiffAt ℝ 2 A x) :
    complexify (apply2 d) A x = onComplex (d.uncurry x) (j2 A x) := by
  unfold complexify apply2 onComplex
  rw [← Function.comp_def Probe.Gaussian.realPart A, ← Function.comp_def imagPart A,
    j2_clm_comp _ ha, j2_clm_comp _ ha]
  rfl

theorem emitter_eq (d : Diff2) (hp : ContDiffAt ℝ 2 φ x)
    (ha : ContDiffAt ℝ 2 A x) :
    emitter r φ d A x = envelope r d.uncurry φ A x := by
  change carrier r (-φ) x • (r ^ 2 • complexify (apply2 d) (fun y => carrier r φ y • A y) x) = _
  rw [apply2_complex d (wave_cd r hp ha), envelope, onComplex_rsmul, diffJet,
    onComplex_smul, smul_comm]

end

/-- Principal action at a complex phase covector. -/
def principalC (d : DiffCoeff) (ζ : Fin 4 → ℂ) (v : H) : H :=
  onComplex d (0, (plane ζ v).2)

theorem principalC_real (d : DiffCoeff) (ξ : X) (v : H) :
    principalC d (fun i => ξ i) v = principal d ξ v := by
  simp only [principalC, principal, plane, neg_mul]

section
variable [Zoom] [Early] {x : Hy X} {φ : Hy (X → ℂ)} {a : Hy ℝ} {A : Hy (X → H)}
  {d : Hy (X → DiffCoeff)}

private theorem low_diffJet (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp (r * a) (fun y => r ^ 2 • (diffJet r φ A y).1) x := by
  have h := (scaled_diffJet_bound hp ha).fst
  have h₁ := h.fst.const_smul (show r ^ 2 ≲[subp] r from by ugrow [Fixed.small])
  have h₂ := h.snd.const_smul (show r ≲[subp] r from .rfl)
  refine (h₁.prodMk h₂).congr (.of_forall ?_)
  intro
  apply Eventually.of_forall
  intro y
  refine Prod.ext rfl ?_
  exact (sq r).symm ▸ (mul_smul r r _)

theorem envelope_error (hd : AllJetAt subp 1 d x)
    (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp (r * a)
      (fun y => envelope r d φ A y - principalC (d y) (j1 φ y).2 (A y)) x := by
  have h := (low_diffJet hp ha).prodMk (scaled_diffJet_error hp ha).snd
  refine ((hd.bilinear onComplexB h).mono (by ugrow [])).congr (.of_forall ?_)
  intro
  apply Eventually.of_forall
  intro y
  change (onComplexB (d y) _) - onComplexB (d y) _ = _
  rw [← map_sub]
  congr 1
  exact Prod.ext (sub_zero _) rfl

theorem envelope_bound (hd : AllJetAt subp 1 d x)
    (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp a (envelope r d φ A) x :=
  (hd.bilinear onComplexB
    (((low_diffJet hp ha).mono (by ugrow [Fixed.small])).prodMk
      (scaled_diffJet_bound hp ha).snd)).mono (by ugrow [])

theorem emitter_bound {d : Hy Diff2} (hd : AllJetAt subp 1 d.uncurry x)
    (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp a (emitter r φ d A) x := by
  refine (envelope_bound hd hp ha).congr ?_
  filter_upwards [(hp 2).cd, (ha 2).cd] with _ hp ha
  filter_upwards [hp.eventually (by decide), ha.eventually (by decide)]
    with y hp ha using emitter_eq r d hp ha

end

/-! ### The wave linearization -/

abbrev WaveCoeff := LC SymIx ℝ
abbrev waveD := LC.residL SymIx ℝ

def divisor (a : Mat 4 4) (ζ : Fin 4 → ℂ) : ℂ :=
  ∑ i, ∑ j, a i j • (ζ i * ζ j)

def denom (l : X → WaveCoeff) (φ : X → ℂ) (x : X) : ℂ :=
  divisor (l x).a (j1 φ x).2

def waveEnvelope (r : ℝ) (l : X → WaveCoeff) (φ : X → ℂ) (A : X → H) : X → H :=
  envelope r (waveD ∘ l) φ A

theorem onComplex_wave (l : WaveCoeff) (z : Jet2 H) :
    onComplex (waveD l) z = l.toComplex.resid z := by
  funext i
  apply Complex.ext
  · exact congrFun (l.intertwines_ofComplex Complex.reCLM z).symm i
  · exact congrFun (l.intertwines_ofComplex Complex.imCLM z).symm i

theorem divisor_real (a : Mat 4 4) (ξ : X) :
    divisor a (fun i => ξ i) = (bil a ξ ξ : ℂ) := by
  simp only [divisor, bil, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem principalC_wave (l : WaveCoeff) (ζ : Fin 4 → ℂ) (v : H) :
    principalC (waveD l) ζ v = divisor l.a ζ • v := by
  have he : l.toComplex.lower 0 = 0 := by simp [LC.lower]
  rw [principalC, onComplex_wave, LC.resid, he, add_zero]
  simp only [divisor, boxJet, plane, Finset.sum_smul, smul_assoc, neg_smul, smul_neg,
    Finset.sum_neg_distrib, neg_neg]
  rfl

section
variable {b : Budget} {x : Hy X} {l : Hy (X → WaveCoeff)} {φ : Hy (X → ℂ)}

theorem denom_bound (hl : AllJetAt b 1 l x) (hp : AllJetAt b 1 φ x) :
    AllJetAt b 1 (denom l φ) x := by
  unfold denom divisor
  refine .sum fun i _ => .sum fun j _ => ?_
  have ha : AllJetAt b 1 (fun y => (l y).a i j) x := (hl.fst.apply i).apply j
  exact (ha.smul ((hp.pd i).mul (hp.pd j))).mono (by ugrow [])

theorem wave_error [Zoom] [Early] {a : Hy ℝ} {A : Hy (X → H)}
    (hl : AllJetAt subp 1 l x) (hp : AllJetAt subp 1 φ x) (ha : AllJetAt subp a A x) :
    AllJetAt subp (r * a)
      (fun y => waveEnvelope r l φ A y - denom l φ y • A y) x := by
  simpa only [principalC_wave, waveEnvelope, denom, Function.comp_def] using envelope_error (hl.map waveD) hp ha

end

theorem run_at (l : Op) (f : U) (x : X) :
    (LC.run l f).uncurry x = waveD (l.uncurry x) (j2 f.uncurry x) := by
  rw [← Ground.uncurry_j2]
  rfl

end

/-! ## Slot representation -/

open Metric
open Stabilization.Branching.Stab.Laser (cVec)
open Stabilization.Branching.Rig.Probe.Gaussian renaming realPart → vectorRe

/-- Local representation by a signed sum. -/
structure Sings [Zoom] (P : Hy ℝ) (s : Hy Lens) (S : Slot)
    (f : Hy U) (A : Hy (Amps H)) : Prop extends Soft s S A where
  fast : Fast P f
  germ : Ev (∀ x ∈ closedBall s.y (width r),
    cVec ∘ f.uncurry =ᶠ[𝓝 x] synth r s S A)

/-- Hard support within the big crossing ball modulo periods;
negligible jets outside the working ball modulo periods. -/
structure Confined [Zoom] (P : Hy ℝ) (s : Hy Lens) (f : Hy U) : Prop where
  hard : Ev (∀ x, ¬Sweep.Near P s.y (3 * width r) x → f.uncurry =ᶠ[𝓝 x] 0)
  quiet {x : Hy X} : Ev (¬Sweep.Near P s.y (width r) x) → NullJet f.uncurry x

section
variable [Zoom] {P : Hy ℝ} {s : Hy Lens} {S : Slot}
  {f : Hy U} {A : Hy (Amps H)}

namespace Sings

theorem zero : Sings P s S 0 0 where
  fast := Cycle.zero
  twins := .of_forall (by intro _ ε _; simp)
  smooth _ _ _ _ := .zero
  germ := .of_forall (by
    intro _ x _
    refine .of_forall (fun y => ?_)
    change cVec 0 = _
    simp [synth])

theorem plays (h : Sings P s S f A) : Plays P s S 1 f A :=
  ⟨h.toSoft, h.fast, h.germ.mono fun hg x hx =>
    (one_smul ℝ _).trans (hg x hx).eq_of_nhds⟩

end Sings

theorem Confined.localized [Early] (h : Confined P s f) : Localized P s f :=
  fun _ hx => (h.quiet hx).tiny_val

end

/-! ### Single-leg packets -/

/-- Amplitudes for one leg. -/
def solo (i : Fin 4) (A : X → H) : Amps H := fun ε => if ε i then A else star A

theorem solo_plus (i : Fin 4) (A : X → H) : solo i A plus = A := rfl

theorem solo_twins (i : Fin 4) (A : X → H) : Twins {i} (solo i A) := by
  intro ε _
  cases e : ε i <;> simp [solo, flipOn_of_mem (Finset.mem_singleton_self i), e]

private theorem twice_real (v : H) : v + star v = cVec ((2 : ℝ) • vectorRe v) := by
  funext i
  change v i + star (v i) = ((2 * (v i).re : ℝ) : ℂ)
  apply Complex.ext <;> simp [two_mul]

theorem synth_solo (r : ℝ) (s : Lens) (i : Fin 4) (A : X → H) (x) :
    synth r s {i} (solo i A) x = cVec ((2 : ℝ) • vectorRe (Beam.osc r (s.φ i) A x)) := by
  rw [synth, sum_signs_singleton, solo_twins _ _ _ (plus_mem _), solo_plus,
    Lens.carrier_flip, Lens.singleton, Pi.star_apply, ← star_smul, twice_real]
  rfl

theorem sings_packet [Zoom] [Early] {n : ℕ} {P : Hy ℝ} {c : Hy (Choir n)}
    {a : Fin n} {i : Fin 4} {f : Hy U} {A : Hy (X → H)}
    (h : Packet P c.stage i a (c.φ i a) A f)
    (ha : SmoothBox (c.lens a).y 1 A) :
    Sings P (c.lens a) {i} f (solo i A) where
  fast := h.faint.fast
  twins := .of_forall (solo_twins _ _)
  smooth ε _ _ hx := by
    cases he : ε i
    · simp only [solo, he, Bool.false_eq_true, ↓reduceIte]
      exact (ha hx).map (starL' ℝ).toContinuousLinearMap
    · simpa only [solo, he, ↓reduceIte] using ha hx
  germ := by
    have hw : Ev (width r < r ^ (0.45 : ℝ)) := by ugrow [margin, width_pos]
    filter_upwards [h.match_ball, hw] with _ he hw
    intro x hx
    have hx' : x ∈ ball (c.stage.event a) (r ^ (0.45 : ℝ)) := lt_of_le_of_lt hx hw
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    rw [synth_solo, Function.comp_apply, he y hy]
    rfl

/-! ### Realizing higher slots -/

theorem Twins.real {S : Slot} {A : Amps H} (h : Twins S A) (r : ℝ) (s : Lens) (x) :
    cVec (vectorRe (synth r s S A x)) = synth r s S A x := by
  have he : star (synth r s S A x) = synth r s S A x := by
    unfold synth
    rw [star_sum]
    refine Eq.trans ?_ (sum_signs_flip S (fun ε => carrier r (s.ψ S ε) x • A ε x))
    exact Finset.sum_congr rfl fun ε he => by
      rw [h ε he, Lens.carrier_flip, star_smul, Pi.star_apply]
  funext i
  exact (Complex.conj_eq_iff_re.mp (congrFun he i))

section
variable [Zoom] [Early] {P : Hy ℝ} {s : Hy Lens} {S : Slot}
  {f : Hy U} {A : Hy (Amps H)} {x : Hy X}

theorem Soft.synth_bound (h : Soft s S A) (hs : Focused s) (hx : Inside s.y x) :
    AllJetAt poly ‖carrier r (s.ψ S plus) x‖ (synth r s S A) x := by
  refine .sum fun ε he => ?_
  have hc := carrier_jet Fixed.polynomial ((hs.smooth S ε hx).mono_budget subp_poly)
  have hu : ‖carrier r (s.ψ S ε) x‖ ≲[poly] ‖carrier r (s.ψ S plus) x‖ :=
    .of_ev_eq (.of_forall (by intro; simp only [norm_carrier, Lens.im]))
  jgrow [hc, hu, (h.smooth ε he hx).mono_budget subp_poly]

/-- A smooth amplitude system on a multileg slot yields a localized
periodic field. -/
theorem Soft.realize (h : Soft s S A) (hs : Scope P s) (hS : 2 ≤ S.card) :
    ∃ f : Hy U, Sings P s S f A ∧ Confined P s f := by
  have hp : Ev (0 < 3 * width r) := by ugrow [width_pos]
  let u : Hy (X → G) := fun x => vectorRe (synth r s S A x)
  have hj {x : Hy X} (hx : Inside s.y x) : AllJetAt poly 1 u x :=
    ((h.synth_bound hs.focused hx).map vectorRe).mono (by
      ugrow [hs.focused.carrier_bound S plus hx, subp_poly])
  have hn {x : Hy X} (hx : Ev (dist x s.y ∈ Ioc (3 * width r / 4) (3 * width r))) :
      NullJet u x := by
    have hi : Inside s.y x := hx.mono fun h => h.2
    have he : Ev (width r / 2 ≤ dist x s.y) := by
      filter_upwards [hx, width_pos] with _ hd hp
      linarith [hd.1]
    exact NullJet.of_poly ((h.synth_bound hs.focused hi).map vectorRe)
      (hs.focused.carrier_edge hS plus hi he).small
  obtain ⟨f, hf, hg, hh, hq⟩ := Sweep.SmallRadius.extend
    ⟨hp, by ugrow [width_small], by ugrow [width_poly]⟩ hs.time (@hj) (@hn)
  refine ⟨f, ⟨h, hf, ?_⟩, hh, fun hx => hq ?_⟩
  · filter_upwards [hg, h.twins, width_pos] with _ he ht hp
    intro x hx
    have hw : width r < 3 * width r / 2 := by linarith
    have hb : x ∈ ball s.y (3 * width r / 2) := lt_of_le_of_lt hx hw
    filter_upwards [isOpen_ball.mem_nhds hb] with z hz
    rw [Function.comp_apply, he z (le_of_lt hz)]
    exact ht.real ..
  · filter_upwards [hx] with _ hx
    rwa [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-! ### Derivatives of the synthesis -/

theorem Sings.jet (h : Sings P s S f A) (hs : Focused s)
    (hx : Ev (x ∈ closedBall s.y (width r))) :
    Ev (jetMap cVec (j2 f.uncurry x) =
      ∑ ε ∈ signs S,
        carrier r (s.ψ S ε) x • diffJet r (s.ψ S ε) (A ε) x) := by
  have hc : Ev (∀ ε ∈ signs S,
      ContDiffAt ℝ 2 (fun y => carrier r (s.ψ S ε) y • A ε y) x) := by
    refine (signs S).eventually_all.mpr fun ε he => ?_
    filter_upwards [(hs.smooth S ε (inside hx) 2).cd, (h.smooth ε he (inside hx) 2).cd]
      with _ hp ha using wave_cd r hp ha
  filter_upwards [h.germ, hx, (h.fast.jet x 2).cd, hc] with _ hg hx hf hc
  rw [← j2_clm_comp cVec hf, j2_congr (hg x hx)]
  unfold synth
  rw [j2_sum hc]
  simp only [j2_wave]

theorem Sings.run (h : Sings P s S f A) (hs : Focused s) (l : Hy Op)
    (hx : Ev (x ∈ closedBall s.y (width r))) :
    Ev (r ^ 2 • cVec ((LC.run l f).uncurry x) =
      ∑ ε ∈ signs S, carrier r (s.ψ S ε) x •
        waveEnvelope r l.uncurry (s.ψ S ε) (A ε) x) := by
  filter_upwards [h.jet hs hx] with _ he
  rw [run_at, ← onComplex_real, he, onComplex_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [waveEnvelope, envelope, onComplex_rsmul, onComplex_smul, smul_comm]
  rfl

end

/-!
## Solving on a noncharacteristic slot

For a signed pair phase we have a locally invertible principal symbol.
We need an amplitude solving the demodulated equation up to negligible
residual on the crossing ball. This just takes finite iteration, plus
saturation to solve to all orders at once.

No global solution of a PDE and no parametrix theorem are needed here.
-/

section
variable [Zoom] [Early]

section
variable {y : Hy X}

/-- Upgrade approximations of arbitrary fixed order to one approximation
with negligible residual. The jet test uses proximity to a fixed seed,
to avoid having to choose subpower bounds uniformly in the order. -/
private theorem all_orders {A₀ : Hy (X → H)} (h₀ : SmoothBox y 1 A₀)
    (E : Hy ((X → H) → X → H))
    (h : ∀ n : ℕ, ∃ A : Hy (X → H),
      SmoothBox y r (A - A₀) ∧ SmoothBox y (r ^ (n + 1)) (E A)) :
    ∃ A : Hy (X → H), SmoothBox y 1 A ∧
      ∀ ⦃x : Hy X⦄, Inside y x → Dust (E A x) := by
  let test : Hy (ℕ → (X → H) → Prop) :=
    fun k A => ∀ x ∈ Metric.closedBall y (3 * width r),
      (ContDiffAt ℝ k (A - A₀) x ∧ jnorm k (A - A₀) x ≤ 1) ∧ ‖E A x‖ ≤ r ^ k
  obtain ⟨A, ha⟩ := sat test (fun n => by
    obtain ⟨a, hj, he⟩ := h n
    refine ev_exists.mpr ⟨a, ?_⟩
    change Ev (∀ k ≤ n, test k a)
    simp only [← Finset.mem_Iic]
    refine (Finset.Iic n).eventually_all.mpr fun k hk => ?_
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    refine ((hj hx k).cd.and ?_).and ?_
    · ugrow [(hj hx k).bound, Fixed.small]
    · have hr : Ev (r ≤ 1) := by ugrow [Fixed.small]
      have hp : Ev (0 < r ^ n ∧ r ^ n ≤ r ^ k) := by
        filter_upwards [r_pos, hr] with _ hr hr'
        exact ⟨pow_pos hr _, pow_le_pow_of_le_one hr.le hr' (Finset.mem_Iic.mp hk)⟩
      have hb := (he hx).val
      simp only [pow_succ] at hb
      ugrow [hb, hp, Fixed.small])
  refine ⟨A, fun x hx => ?_, fun x hx => Fixed.all_powers.mpr fun k => ?_⟩
  · have hj : AllJetAt subp 1 (A - A₀) x := by
      intro k
      refine .of_bound .rfl ?_
      filter_upwards [ha k, hx] with _ he hx using (he x hx).1
    simpa only [Pi.sub_apply, sub_add_cancel] using hj.add (h₀ hx)
  · refine .norm_of_le ?_ .rfl
    filter_upwards [ha k, hx] with _ he hx using (he x hx).2

end

/-- Locally elliptic at the phase. -/
structure OffShell (y : Hy X) (l : Hy (X → WaveCoeff)) (φ : Hy (X → ℂ)) : Prop where
  smooth : SmoothBox y 1 l
  phase : SmoothBox y 1 φ
  unit : ‖denom l φ y‖ ≐[subp] 1

namespace OffShell

variable {y : Hy X} {l : Hy (X → WaveCoeff)} {φ : Hy (X → ℂ)} (h : OffShell y l φ)
include h

omit [Zoom.Early] in
theorem denom_smooth : SmoothBox y 1 (denom l φ) :=
  fun _ hx => denom_bound (h.smooth hx) (h.phase hx)

theorem near {x : Hy X} (hx : Inside y x) : ‖denom l φ x‖ ≐[subp] 1 := by
  vgrow! [h.unit, (h.denom_smooth.change hx).error, width_small]

/-- One division by the symbol, with a gain on the residual. -/
theorem step {a : Hy ℝ} {F : Hy (X → H)} (hf : SmoothBox y a F) :
    ∃ A : Hy (X → H), SmoothBox y a A ∧
      SmoothBox y (r * a) (F - waveEnvelope r l φ A) := by
  let A : Hy (X → H) := fun x => (denom l φ x)⁻¹ • F x
  have ha : SmoothBox y a A := by
    intro x hx
    unfold A
    jgrow [h.denom_smooth hx, h.near hx, hf hx]
  refine ⟨A, ha, fun x hx => (wave_error (h.smooth hx) (h.phase hx) (ha hx)).neg.congr ?_⟩
  have he : Ev (denom l φ x ≠ 0) := by
    suffices Ev (‖denom l φ x‖ ≠ 0) from this.mono fun hn => norm_ne_zero_iff.mp hn
    ugrow [h.near hx]
  filter_upwards [he, (h.denom_smooth hx 0).cd] with _ hn hc
  filter_upwards [hc.continuousAt.eventually_ne hn] with z hz
  have e : denom l φ z • A z = F z := smul_inv_smul₀ hz _
  rw [Pi.sub_apply, neg_sub, e]

theorem solve {F : Hy (X → H)} (hf : SmoothBox y 1 F) :
    ∃ A : Hy (X → H), SmoothBox y 1 A ∧
      ∀ ⦃x : Hy X⦄, Inside y x → Dust (waveEnvelope r l φ A x - F x) := by
  let E : Hy ((X → H) → X → H) := fun A => F - waveEnvelope r l φ A
  obtain ⟨A₀, h₀, he⟩ := h.step hf
  have it (n : ℕ) : ∃ A : Hy (X → H),
      SmoothBox y r (A - A₀) ∧ SmoothBox y (r ^ (n + 1)) (E A) := by
    induction n with
    | zero =>
      refine ⟨A₀, ?_, by simpa only [Nat.zero_add, pow_one, mul_one, E] using he⟩
      simp only [sub_self]
      exact fun _ _ => .zero
    | succ n ih =>
      obtain ⟨A, hd, he⟩ := ih
      have ha : SmoothBox y 1 A := by
        intro x hx
        simpa only [Pi.sub_apply, sub_add_cancel] using
          ((hd hx).mono Fixed.small.bound).add (h₀ hx)
      obtain ⟨B, hb, hstep⟩ := h.step he
      have hp : r ^ (n + 1) ≲[subp] r := by
        simpa only [pow_succ, one_pow, one_mul] using (Fixed.small.bound.pow n).mul
          (show r ≲[subp] r from .rfl)
      refine ⟨A + B, ?_, ?_⟩
      · simp only [add_sub_right_comm]
        exact fun _ hx => (hd hx).add ((hb hx).mono hp)
      · have p : r * r ^ (n + 1) ≲[subp] r ^ (n + 1 + 1) :=
          .of_ev_eq (.of_forall (pow_succ' ..).symm)
        intro x hx
        refine ((hstep hx).mono p).congr ?_
        filter_upwards [(h.phase hx 2).cd, (ha hx 2).cd, (hb hx 2).cd] with _ hp ha hb
        filter_upwards [hp.eventually (by decide), ha.eventually (by decide),
          hb.eventually (by decide)] with z hp ha hb
        simp only [E, Pi.sub_apply, waveEnvelope]
        rw [envelope_add _ _ hp ha hb, sub_add_eq_sub_sub]
  obtain ⟨A, ha, he⟩ := all_orders h₀ E it
  refine ⟨A, ha, fun x hx => ?_⟩
  simpa only [E, Pi.sub_apply, neg_sub] using (he hx).neg

end OffShell

/-! ### Solving in conjugate pairs -/

variable {s : Hy Lens} {S : Slot} {l : Hy (X → WaveCoeff)} {F : Hy (Amps H)}

/-- Demodulated response to one sign component. -/
structure Responds (s : Hy Lens) (l : Hy (X → WaveCoeff)) (S : Slot)
    (F : Hy (Amps H)) (ε : Signs) (A : Hy (X → H)) : Prop where
  smooth : SmoothBox s.y 1 A
  error {x : Hy X} : Inside s.y x → Dust (waveEnvelope r l (s.ψ S ε) A x - F ε x)

omit [Zoom.Early] in
theorem Responds.star_flip (hf : Soft s S F) {ε : Signs} (he : ε ∈ signs S)
    {A : Hy (X → H)} (h : Responds s l S F (flipOn S ε) A) :
    Responds s l S F ε (star A) where
  smooth := fun _ hx => (h.smooth hx).map (starL' ℝ).toContinuousLinearMap
  error hx := by
    refine ((h.error hx).map (starL' ℝ).toContinuousLinearMap).congr ?_
    filter_upwards [hf.twins] with _ ht
    change star (_ - _) = _
    rw [star_sub, ht ε he, Pi.star_apply, star_star]
    simp only [waveEnvelope]
    rw [← envelope_star, ← Lens.flip, flipOn_flipOn he]

/-- Signed system solving, with the two halves exact twins. -/
structure Answers (s : Hy Lens) (l : Hy (X → WaveCoeff)) (S : Slot)
    (F A : Hy (Amps H)) : Prop extends Soft s S A where
  error (ε : Signs) (he : ε ∈ signs S) {x : Hy X} : Inside s.y x →
    Dust (waveEnvelope r l (s.ψ S ε) (A ε) x - F ε x)

theorem solve_twins (hS : S.Nonempty) (hf : Soft s S F)
    (ho : ∀ ε : Signs, OffShell s.y l (s.ψ S ε)) :
    ∃ A : Hy (Amps H), Answers s l S F A := by
  obtain ⟨i, hi⟩ := hS
  have h (ε : Signs) (he : ε ∈ signs S) : ∃ A, Responds s l S F ε A := by
    obtain ⟨A, ha, h⟩ := (ho ε).solve (hf.smooth ε he)
    exact ⟨A, ha, fun hx => h hx⟩
  choose! B hb using h
  let A : Hy (Amps H) := fun ε => if ε i then B ε else star (B (flipOn S ε))
  have ha (ε : Signs) (he : ε ∈ signs S) : Responds s l S F ε (A ε) := by
    by_cases hp : ε i = true
    · simpa only [A, ite_eq_left hp] using hb ε he
    · simp only [A, ite_eq_right hp]
      exact Responds.star_flip hf he (hb _ (flipOn_mem ..))
  refine ⟨A, ⟨?_, fun ε he => (ha ε he).smooth⟩, fun ε he _ => (ha ε he).error⟩
  refine .of_forall ?_
  intro _ ε he
  cases hp : ε i <;> simp [A, flipOn_of_mem hi, hp, flipOn_flipOn he]

end

/-! ### Accuracy of a realized response -/

variable [Zoom] [Early] {P : Hy ℝ} {s : Hy Lens}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jet_dust {f : Hy (X → E)} {x : Hy X} (h : NullJet f x) : Dust (j2 f x) :=
  (show NullJet (j2 f) x from
    (h.prodMk (.pi fun i => h.pd i)).prodMk (.pi fun i => .pi fun j => (h.pd j).pd i)).tiny_val

omit [Zoom.Early] in
theorem Localized.tiny {f : Hy (Ground E)} (h : Localized P s f) (hf : Fast P f)
    (hball : ∀ x : Hy X, Ev (x ∈ closedBall s.y (width r)) → Dust (f.uncurry x)) : Tiny P f := by
  refine Tiny.of_fast hf fun x => ?_
  by_cases hx : Ev (Sweep.Near P s.y (width r) x)
  · have he : Ev (∃ z ∈ closedBall s.y (width r), f.uncurry z = f.uncurry x) := by
      filter_upwards [hx, hf.time, hf.space] with _ hx ht hs
      obtain ⟨n, k, hx⟩ := hx
      refine ⟨_, hx.le, ?_⟩
      rw [← tx_sp x, ← tx_add, Ground.uncurry_tx, Ground.uncurry_tx,
        ht.int_mul, hs _ trivial]
    obtain ⟨z, hz⟩ := ev_exists.mp he
    exact (hball z hz.left).congr hz.right
  · exact h (ev_not.mpr hx)

end

omit [Zoom.Early] in
theorem run_fast {l : Hy Op} (hl : Fast P l) {f : Hy U} (hf : Fast P f) :
    Fast P (LC.run l f) :=
  hl.bilinear_one hf.j2 waveD

omit [Zoom.Early] in
theorem Dust.wave {z : Hy ℂ} (hz : ‖z‖ ≲[subp] 1) {v : Hy H} (h : Dust v) :
    Dust (z • v) := by
  unfold Dust
  vgrow [subp_poly, hz, h.small]

theorem of_scaled_dust {v : Hy G} (h : Dust (r ^ 2 • cVec v)) : Dust v := by
  have h' : Dust (cVec v) := by
    unfold Dust
    vgrow [h.small, Fixed.polynomial]
  exact h'.map vectorRe

/-- If also the source is localized with the given signed expansion,
the signed equations imply the field equation globally, up to tiny. -/
theorem Answers.residual {l : Hy Op} {S : Slot} {F A : Hy (Amps H)} {f g : Hy U}
    (h : Answers s l.uncurry S F A) (hs : Focused s) (hl : Fast P l)
    (hf : Sings P s S f A) (hc : Confined P s f)
    (hg : Plays P s S (r ^ 2) g F) (hu : Localized P s g) :
    Tiny P (LC.run l f - g) := by
  refine Localized.tiny (s := s) ?_ ((run_fast hl hf.fast).sub hg.fast) (fun x hx => ?_)
  · intro x hx
    have hz : Dust ((LC.run l f).uncurry x) := by
      simp only [run_at]
      exact (jet_dust (hc.quiet hx)).bilinear waveD.flip (hl.bound x)
    exact hz.add (hu hx).neg
  · have hz : Dust (∑ ε ∈ signs S, carrier r (s.ψ S ε) x •
        (waveEnvelope r l.uncurry (s.ψ S ε) (A ε) x - F ε x)) :=
      Dust.sum fun ε he => (h.error ε he (inside hx)).wave (hs.carrier_bound S ε (inside hx))
    refine of_scaled_dust (hz.congr ?_)
    filter_upwards [hf.run hs l hx, hg.expand, hx] with _ he hg hx
    change _ = _ • cVec ((LC.run l f).uncurry x - g.uncurry x)
    rw [map_sub, smul_sub, he, hg x hx, synth, ← Finset.sum_sub_distrib]
    simp only [smul_sub]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
