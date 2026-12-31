module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Report
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Interaction
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat

/-!
# Beat of probe packets

Translating WKB probe hypotheses to the profiles needed for
the resonance argument, and arranging nonvanishing principal
interaction via the targets.

* `Aim`: choose targets via the interaction screen identity.
* `beta_ident`: vertical calculus of the interaction coefficient.
* `Field` from a Lit field. Mode calculus passes through smooth changes of
  variables. In particular, `Field.echo_near`: from leading encoded
  modes, get a smooth limit in Hamiltonian profiles including the cross term.
  Now the interaction identity gives `Ring`: nonvanishing Beat.beta.
* `Broadcast` from winning-index `Report`.
* `Muted`: modes in regions off the tubes.
* `Air`: line up arc phases with the broadcast. Pick them before
  narrowing. Assemble Profiles.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Beat

open Filter Set Topology
open SmoothBranching.Ultra SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Generic (K K_poly poly step step_tiny)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped SmoothBranching.Stab.Port.Beat.FastMeasure SmoothBranching.Stab.Port.Beat.Probes

open SmoothBranching.Bichar hiding Weak
open Generic.Waves
open EAlg.Reduced EAlg.Reduced.Interaction
open scoped ContDiff

namespace Radio

local notation "G" => Ten ℝ
local notation "Y" => G × V 3

/-! ## Targets -/

/-- Coordinates for interaction. -/
def box (g : Met) (z : Sky) : Y := (encode (g z.1),z.2)

def Green (g : Met) (z : Sky) (q : Bool → V 4) : Prop :=
  Resonance (box g z) (q false) (-q true)

/-- Asking for a specified polarization. -/
def Tunes (m : Mat 4 4) (q : V 4) (t : Target) (k : G) : Prop :=
  sC (encode m) q *ᵥ k = 0 ∧ face (encode m) t.frame *ᵥ k = t.a

/-- Targets chosen to detect this interaction. -/
structure Aim (g : Met) (z : Sky) (q : Bool → V 4) (t : Bool → Target) : Prop where
  green : Green g z q
  valid (i) : IsScreen (body (encode (g z.1))) (q i) (t i).frame
  detect (k : Bool → G) : (∀ i, Tunes (g z.1) (q i) (t i) (k i)) →
    Interaction.beta (box g z) (q false) (-q true) (k false) (k true) ≠ 0

variable {g : Met} {z : Sky} {q : Bool → V 4}

private lemma body_factor {m : Mat 4 4} (hs : Sliced m) :
    body (encode m) = (Real.exp (2 * size (encode m)))⁻¹ • ten m := by
  have e := congrArg ten (decode_encode_sliced hs)
  rw [decode, map_smul, ten_mat] at e
  rw [← e, inv_smul_smul₀ (Real.exp_ne_zero _)]

lemma quad {m : Mat 4 4} (hs : Sliced m) (ξ) :
    quadChar (body (encode m)) ξ = Real.exp (2 * size (encode m)) * bil m⁻¹ ξ ξ := by
  rw [body_factor hs, quadChar_smul_left, inv_inv, quadChar, sliced_ten hs]
  rfl

lemma box_tang (hs : Sliced (g z.1)) : T (box g z) = (z.rayGen g).1 := by
  rw [Sky.fst_rayGen]
  change tang (mat (body (encode (g z.1)))) z.2 = tang (g z.1) z.2
  rw [body_factor hs, map_smul, sliced_ten hs, tang_scale]
  exact inv_pos.mpr (Real.exp_pos _)

lemma box_test (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) : Interaction.Test (box g z) :=
  ⟨good_encode hs,hn⟩

lemma box_root (hs : Sliced (g z.1)) : root (box g z) = ham (g z.1) z.2 :=
  congrArg (fun m => ham m z.2) (decode_encode_sliced hs)

lemma green (hs : Sliced (g z.1)) (hn : z.2 ≠ 0)
    (hw : ∀ i, Wav (g z.1) (q i))
    (hd : bil (g z.1)⁻¹ (q false - q true) (q false - q true) ≠ 0)
    (ht : q false ⬝ᵥ (z.rayGen g).1 ≠ 0)
    (he : (q false - q true) ⬝ᵥ (z.rayGen g).1 = 0) :
    Green g z q where
  toTest := box_test hs hn
  null₁ := by simp [box,quad hs,(hw _).null]
  null₂ := by simp [bil_neg_left,bil_neg_right,box,quad hs,(hw _).null]
  off := by
    simp only [box, quad hs, ← sub_eq_add_neg]
    exact mul_ne_zero (Real.exp_ne_zero _) hd
  trans₁ := by rwa [freq, box_tang hs]
  stationary := by rwa [freq, freq, ← add_dotProduct, ← sub_eq_add_neg, box_tang hs]

lemma Green.aim [Cd4API] (h : Green g z q) : ∃ t, Aim g z q t := by
  let y := box g z
  let ξ := q false
  let η := -q true
  have hr : Resonance y ξ η := h
  obtain ⟨e,he⟩ := exists_screen hr.good.sliced.toLorentz (testCov y)
  let v : V 2 := Pi.single 0 1
  let t : Bool → Target
    | false => ⟨slide y ξ e,v⟩
    | true => ⟨slide y η e,v⟩
  refine ⟨t,h,?_,?_⟩
  · intro i
    cases i
    · exact hr.toTest.screen he hr.trans₁
    · have ha := hr.toTest.screen he hr.trans₂
      refine ⟨fun i => ?_,ha.gram⟩
      exact neg_eq_zero.mp ((neg_dotProduct ..).symm.trans (ha.trans i))
  intro k hk
  have hn : sC y.1 η *ᵥ k true = 0 := by
    rw [show η = (-1 : ℝ) • q true from (neg_one_smul ..).symm,
      sC_smul, Matrix.smul_mulVec]
    exact (congrArg _ (hk true).1).trans (smul_zero _)
  have h₁ : face y.1 (slide y ξ e) *ᵥ k false = v := (hk false).2
  have h₂ : face y.1 (slide y η e) *ᵥ k true = v := (hk true).2
  change Interaction.beta y ξ η _ _ ≠ 0
  rw [Cd4API.beta_eq hr (hk false).1 hn he, h₁, h₂]
  exact mul_ne_zero (factor_ne hr) (by simp [v])

/-! ## Interaction coefficient

Only the restrictions of profiles to the test fiber enter.
-/

lemma speed_box (hs : Sliced (g z.1)) (φ : V 4 → ℝ) :
    speed g φ z = freq (box g z) (grad φ z.1) := by
  rw [freq, box_tang hs, grad_dot]
  rfl

lemma fiber_d {f : Sky → ℂ} {b : Y → ℝ} {b' : Y →L[ℝ] ℝ}
    (hf : DifferentiableAt ℝ f z)
    (hb : HasFDerivAt b b' (box g z))
    (he : ∀ p, f (z.1,p) = b (box g (z.1,p)))
    (v : V 3) :
    fderiv ℝ f z (0,v) = (b' (0,v) : ℂ) := by
  have hf' := hf.hasFDerivAt.comp (f := fun p => (z.1,p)) z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hb' := hb.comp (f := fun p => (encode (g z.1),p)) z.2
    ((hasFDerivAt_const (encode (g z.1)) z.2).prodMk (hasFDerivAt_id z.2))
  exact DFunLike.congr_fun
    (hf'.unique ((Complex.ofRealCLM.hasFDerivAt.comp z.2 hb').congr_of_eventuallyEq
      (Eventually.of_forall he))) v

lemma beta_ident {φ : Phases} {h : Option Bool → Sky → ℂ} {k : Bool → G}
    (hs : Sliced (g z.1)) (hspeed : Sm (speed g (φ false)) z)
    (hh : ∀ j, Sm (h j) z) :
    let y := box g z
    let ξ := grad (φ false) z.1
    let η := grad (φ true) z.1
    let b := k false
    let c := k true
    Resonance y ξ η →
    (∀ i p, h (some i) (z.1,p) = droot (box g (z.1,p)) (k i,0)) →
    h none z = ((droot y (cross y.1 ξ η b c,0) + ddroot y (b,0) (c,0) : ℝ) : ℂ) →
    Beat.beta g φ h z = Interaction.beta y ξ η b c := by
  intro y ξ η b c hr hv hmix
  let f (t : Sky) := h (some false) t / speed g (φ false) t
  have hf (p) : f (z.1,p) = (Interaction.ratio (box g (z.1,p)) ξ b : ℂ) := by
    rw [Interaction.ratio, Complex.ofReal_div]
    unfold f
    rw [hv, speed_box (z := (z.1,p)) hs]
  have hd : DifferentiableAt ℝ f z := by
    simp only [f, div_eq_mul_inv]
    refine (hh (some false)).diff.mul ((hspeed.clm Complex.ofRealCLM).diff.inv ?_)
    exact Complex.ofReal_ne_zero.mpr ((speed_box hs _).trans_ne hr.trans₁)
  have hd' : DifferentiableAt ℝ (fun w => Interaction.ratio w ξ b) y :=
    (ratio_cd (n := 1) contDiffAt_id contDiffAt_const contDiffAt_const
      hr.toTest hr.trans₁).differentiableAt (by decide)
  have hcol := (droot_cd (n := 1) hr.toTest).differentiableAt (by decide)
  have hf' : vdiff (φ true) f z =
      (fderiv ℝ (fun w => Interaction.ratio w ξ b) y (0,sp η) : ℂ) :=
    fiber_d hd hd'.hasFDerivAt hf (sp η)
  let eval := ContinuousLinearMap.apply ℝ ℝ ((c,0) : Y)
  have hc' : vdiff (φ false) (h (some true)) z =
      (ddroot y (0,sp ξ) (c,0) : ℂ) :=
    fiber_d (hh _).diff
      (eval.hasFDerivAt.comp y hcol.hasFDerivAt)
      (hv true) (sp ξ)
  have hf₀ : f z = (Interaction.ratio y ξ b : ℂ) := hf _
  have hc₀ : h (some true) z = (droot y (c,0) : ℂ) := hv true _
  rw [beta_right hr]
  change h none z + (vdiff _ f z * _ - f z * _) = _
  rw [hf', hc', hf₀, hc₀, hmix]
  push_cast
  rw [← add_sub_assoc, mul_comm _ ((droot y (c,0)) : ℂ)]

/-! ## The deformed field -/

structure Field (g : Met) (m : Hy (Grid Met)) (z : Sky) : Prop where
  sliced : Sliced (g z.1)
  ne : z.2 ≠ 0
  gen : Sm (Sky.rayGen g) z
  raw : Rooted m g z.1
  slices : ∀ x : Hy (V 4), Near (𝓝 z.1) x → Ev (∀ i k, Sliced (m i k x))

lemma field {a : Shade} {γ : Hy (Grid Shade)}
    (hb : Ev (Grid.base γ = a)) (h : Lit a γ z) : Field a.g (metrics γ) z where
  sliced := h.good.slice
  ne := h.good.ne
  gen := h.good.sm_gen
  raw := h.fine.rooted hb
  slices _ hn :=
    (h.fine.good.ev (hn.prodMk (.const z.2))).mono (by intro _ hg i k; exact (hg i k).slice)

variable {m : Hy (Grid Met)} {φ : Phases} {j : Option Bool} {x : V 4}

def message (g : Met) (x : V 4) : G := encode (g x)

def parcel (g : Met) (z : Sky) := (g z.1,z.2)

def hamRead (y : Mat 4 4 × V 3) := ham y.1 y.2

def cxScalar : Cx ℝ →L[ℝ] ℂ :=
  ((cxReal.restrictScalars ℝ).toContinuousLinearEquiv).toContinuousLinearMap

abbrev mix (φ : Phases) : Sky → Bool → ℝ := tones φ ∘ Prod.fst

lemma tint_mix (hs : Tint (tones φ) j z.1) : Tint (mix φ) j z :=
  fun _ he => (hs _ he).comp sm_fst

lemma profileH_eq [UIdx] (m : Grid Met) :
    profileH φ j m z = cxScalar
      (Beat.mode (mix φ z) j (fun i k => hamRead (parcel (m i k) z))) := by
  change _ = cxReal _
  rw [mode_scalar]
  cases j <;> rfl

/-- Bounds on the arc at this point, with arc phases φ. -/
def Holds (m : Hy (Grid Met)) (φ : Phases) (z : Sky) : Prop :=
  ∀ j, CB .base (profileG φ j m) z.1 1 ∧ CB .base (profileH φ j m) z 1

lemma Holds.eventually (h : Holds m φ z) : ∀ᶠ w in 𝓝 z, Holds m φ w :=
  eventually_all.mpr fun j =>
    (continuousAt_fst.eventually (h j).1.eventually).and (h j).2.eventually

def Painted (g : Met) (m : Hy (Grid Met)) (φ : Phases) (j : Option Bool) (x : V 4) : Prop :=
  Colored (tones φ) j m g x

lemma Painted.bound (h : Painted g m φ j x) :
    CB .base (profileG φ j m) x 1 :=
  (((Colored.clm h ten).mode_bound _ (.inl rfl)).clm
    cxTen.toContinuousLinearMap).grid_eq fun _ => profileG_eq ..

namespace Field

variable (hf : Field g m z)
include hf

lemma payload : Rooted (fun i k => parcel (m i k)) (parcel g) z :=
  (hf.raw.pull sm_fst.cnear).prodMk (.const sm_snd.cnear)

lemma ham : Sm hamRead (parcel g z) := sm_of_omega (cd_ham hf.sliced hf.ne)

lemma test : Interaction.Test (box g z) := box_test hf.sliced hf.ne

lemma msg : Rooted (fun i k => message (m i k)) (message g) z.1 :=
  hf.raw.map (sm_of_omega (encode_cd contDiffAt_id hf.sliced))

lemma boxed : Rooted (fun i k => box (m i k)) (box g) z :=
  (hf.msg.pull sm_fst.cnear).prodMk (.const sm_snd.cnear)

lemma holds (hs : ∀ i, Sm (φ i) z.1)
    (hp : ∀ j, Painted g m φ j z.1) : Holds m φ z := by
  intro j
  have hy : Colored (mix φ) j (fun i k => parcel (m i k)) (parcel g) z :=
    (Colored.pull (hp j) sm_fst).prodMk (.const sm_snd.cnear)
  have hh := hy.map (tint_mix (tint_tones hs j)) hf.ham
  exact ⟨(hp j).bound, ((hh.mode_bound j (.inl rfl)).clm cxScalar).grid_eq
    (fun _ => profileH_eq _)⟩

end Field

/-- Mode of encoded metric. -/
def band (φ : Phases) (j : Option Bool) [UIdx] (m : Grid Met) (x : V 4) : Cx G :=
  Beat.mode (tones φ x) j (fun i k => message (m i k) x)

lemma Field.decode_band (hf : Field g m z) (hs : Tint (tones φ) j z.1)
    (hb : ∀ l, Beat.Through j l → CB .base (band φ l m) z.1 1) :
    Painted g m φ j z.1 := by
  have hy : Colored (tones φ) j (fun i k => message (m i k)) (message g) z.1 :=
    ⟨hf.msg,hb⟩
  have hd := hy.map hs (sm_of_omega (decode_cd contDiffAt_id))
  refine ⟨hf.raw,fun l hl => (hd.mode_bound l hl).congr fun _ hn => ?_⟩
  filter_upwards [hf.slices _ hn] with _ hs'
  exact congrArg (Beat.mode _ _) (funext fun i => funext fun k =>
    (decode_encode_sliced (hs' i k)).symm)

/-! ## Packet limit -/

/-- The output needed in Profiles.limit. -/
def Ring (g : Met) (m : Hy (Grid Met)) (φ : Phases) (z : Sky) : Prop :=
  ∃ h : Option Bool → Sky → ℂ, (∀ j, CNear (profileH φ j m) (h j) z) ∧
    Beat.beta g φ h z ≠ 0

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def padded [FiniteDimensional ℝ E] : Cx E →L[ℝ] Cx (E × V 3) :=
  ((liftOne (ContinuousLinearMap.inl ℝ E (V 3)).toLinearMap).restrictScalars ℝ).toContinuousLinearMap

variable [FiniteDimensional ℝ E]

lemma padded_single (x : E) : padded (Cx.single x) = Cx.single (x,0) :=
  liftOne_single (ContinuousLinearMap.inl ℝ E (V 3)).toLinearMap _

lemma padded_apply (x : Cx E) (τ) : padded x τ = (x τ, 0) := rfl

lemma mode_pair [UIdx] (a : Bool → ℝ) (j) (u : Grid E) (p : V 3) :
    Beat.mode a j (fun i k => (u i k, p)) = padded (Beat.mode a j u) := by
  apply Cx.ext
  intro τ
  rw [padded_apply]
  apply Prod.ext
  · simpa only [ContinuousLinearMap.coe_fst'] using
      (mode_map_probe a j (.fst ..) (fun i k => (u i k,p)) τ).symm
  · have h := (mode_map_probe a j (.snd ..) (fun i k => (u i k,p)) τ).symm
    simp only [ContinuousLinearMap.coe_snd', mode_const] at h
    exact h
end

abbrev Envelope := Option Bool → V 4 → Cx G

def echo (g : Met) (v : Envelope) (j) (z : Sky) :=
  cxScalar (chain root (box g z) (fun k => padded (v k z.1)) j)

lemma echo_single (g : Met) (v : Envelope) (i)
    {k : G} (hv : v (some i) z.1 = Cx.single k) :
    echo g v (some i) z = droot (box g z) (k,0) := by
  simp only [echo, chain, hv, padded_single, liftOne_single, reduceCtorEq, ↓reduceIte, add_zero]
  exact cxReal_single _

lemma echo_mix (g : Met) (v : Envelope) (k : Bool → G) (c : G)
    (hv : ∀ i, v (some i) z.1 = Cx.single (k i)) (hc : v none z.1 = Cx.single c) :
    echo g v none z =
      ((droot (box g z) (c,0) + ddroot (box g z) (k false,0) (k true,0) : ℝ) : ℂ) := by
  simp only [echo, chain, hv, hc, padded_single, liftOne_single, liftTwo_single, ↓reduceIte,
    ← map_add]
  exact cxReal_single _

lemma Field.echo_near (hf : Field g m z) (hs : ∀ i, Sm (φ i) z.1)
    {v : Envelope} (hv : ∀ j, CNear (band φ j m) (v j) z.1) (j) :
    CNear (profileH φ j m) (echo g v j) z := by
  have he (l) :
      CNear (modeC (mix φ) l (fun i k => box (m i k))) (fun w => padded (v l w.1)) z :=
    (((hv l).comp sm_fst.cnear).clm padded).beat_congr
      (fun _ _ => .of_forall (mode_pair ..)) .rfl
  have hcd : Sm root (box g z) := hf.test.eventually.mono fun _ ht => root_cd ht
  have ht := tint_mix (tint_tones hs j)
  have hn := hf.boxed.soft.mode_limit hf.boxed.limit hcd (ht j (.inl rfl))
    (v := fun w l => padded (v l w.1)) (fun l _ => he l)
  refine (hn.clm cxScalar).beat_congr (fun y hy => ?_) .rfl
  filter_upwards [hf.slices _ hy.fst] with _ hs'
  rw [profileH_eq]
  exact congrArg (fun u => cxScalar (Beat.mode _ j u))
    (funext fun i => funext fun k => (box_root (z := y) (hs' i k)).symm)

/-- Encoded metric triple with the right phases and leading values. -/
def trio (g : Met) (z : Sky) (q : Bool → V 4) (k : Bool → G) : Option Bool → G
  | some i => k i
  | none => cross (message g z.1) (q false) (-q true) (k false) (k true)

lemma Field.ring_of_envelope {v : Envelope} {k : Bool → G}
    (hf : Field g m z) (hs : ∀ i, Sm (φ i) z.1)
    (hr : Green g z q) (h₁ : grad (φ false) z.1 = q false)
    (h₂ : grad (φ true) z.1 = -q true)
    (hv : ∀ j, CNear (band φ j m) (v j) z.1)
    (hk : ∀ j, v j z.1 = Cx.single (trio g z q k j))
    (hb : Interaction.beta (box g z) (q false) (-q true) (k false) (k true) ≠ 0) :
    Ring g m φ z := by
  have he := hf.echo_near hs hv
  refine ⟨echo g v, he, ?_⟩
  have hspeed : Sm (speed g (φ false)) z :=
    (sm_fst.beat_post (hs false).fderiv).clm_apply (hf.gen.beat_post sm_fst)
  have hid := beta_ident (k := k) hf.sliced hspeed (fun j => (he j).sm)
  dsimp only at hid
  rw [h₁,h₂] at hid
  rw [hid hr]
  · exact Complex.ofReal_ne_zero.mpr hb
  · exact fun i p => echo_single _ _ _ (z := (z.1,p)) (hk (some i))
  · exact echo_mix g v k _ (fun i => hk (some i)) (hk none)

/-! ## A broadcast: hypotheses near the packet centers -/

def sounds (w : Bool → Window) : Phases := fun i => (w i).phase

def carrierOf (w : Bool → Window) := signed (sounds w)

structure Broadcast (g : Met) (m : Hy (Grid Met)) (z : Sky)
    (q : Bool → V 4) (w : Bool → Window) : Prop where
  event : ∀ i, z.1 ∈ (w i).cloud
  phase (i) {x : V 4} : x ∈ (w i).cloud → Sm (sounds w i) x
  pitch (i) : grad (sounds w i) z.1 = q i
  single (i) {x : V 4} : x ∈ (w i).cloud → CB .base (band (carrierOf w) (some i) m) x 1
  both {x : V 4} : (∀ i, x ∈ (w i).cloud) → CB .base (band (carrierOf w) none m) x 1
  green : Green g z q
  limit : ∃ k : Bool → G, Interaction.beta (box g z) (q false) (-q true) (k false) (k true) ≠ 0 ∧
    ∀ j, Near (𝓝 (Cx.single (trio g z q k j))) (band (carrierOf w) j m z.1)

variable {w : Bool → Window}

namespace Broadcast

variable (h : Broadcast g m z q w)
include h

lemma packet {u : Sky} (hf : Field g m u) (i) (hx : u.1 ∈ (w i).cloud) :
    CB .base (profileG (carrierOf w) (some i) m) u.1 1 :=
  (hf.decode_band (tint_single (h.phase i hx))
    (fun _ he => he.of_some.symm ▸ h.single i hx)).bound

lemma sm (he : ∀ i, φ i =ᶠ[𝓝 x] carrierOf w i) (hx : ∀ i, x ∈ (w i).cloud) (i) :
    Sm (φ i) x :=
  (sm_signed (h.phase i (hx _))).congr (he i)

lemma bound (he : ∀ i, φ i =ᶠ[𝓝 x] carrierOf w i) (hx : ∀ i, x ∈ (w i).cloud) (j) :
    CB .base (band φ j m) x 1 := by
  have hh : CB .base (band (carrierOf w) j m) x 1 := by
    cases j
    · exact h.both hx
    · exact h.single _ (hx _)
  exact hh.congr fun _ hn =>
    (hn.ev (tones_congr he)).mono (by intro _ e; rw [band, band, e])

lemma holds {u : Sky} (hf : Field g m u)
    (he : ∀ i, φ i =ᶠ[𝓝 u.1] carrierOf w i) (hx : ∀ i, u.1 ∈ (w i).cloud) :
    Holds m φ u :=
  hf.holds (h.sm he hx) fun j =>
    hf.decode_band (tint_tones (h.sm he hx) j) (fun l _ => h.bound he hx l)

lemma ring (hf : Field g m z)
    (he : ∀ i, φ i =ᶠ[𝓝 z.1] carrierOf w i) :
    Ring g m φ z := by
  let v : Envelope := fun j => cshadow (band φ j m)
  have hv (j) : CNear (band φ j m) (v j) z.1 :=
    (h.bound he h.event j).cnear
  have hg (i) : grad (φ i) z.1 = signOf i • q i := by
    have h₁ : grad (φ i) z.1 = grad (carrierOf w i) z.1 := by
      unfold grad pd
      rw [(he i).fderiv_eq]
    rw [h₁, carrierOf, grad_signed, h.pitch]
  obtain ⟨k,hb,hk⟩ := h.limit
  refine hf.ring_of_envelope (h.sm he h.event) h.green ?_ ?_ hv (fun j => ?_) hb
  · simp [hg,signOf]
  · simp [hg,signOf]
  · apply ((hv j).near (.const z.1)).unique
    exact (hk j).congr (.of_forall (by intro; rw [band, band, (tones_congr he).eq_of_nhds]))

end Broadcast

open Cal

lemma band_single [UIdx] (m : Grid Met) (i) (x) :
    cxTen (band (carrierOf w) (some i) m x) = Stack.single i (w i) m x := by
  change cxVec (Beat.mode _ _ _) = _
  rw [mode_vector]
  cases i <;> rfl

lemma band_both [UIdx] (m : Grid Met) (x) :
    cxTen (band (carrierOf w) none m x) = Stack.beat w m x := by
  change cxVec (Beat.mode _ _ _) = _
  rw [mode_vector, Stack.beat, sub_eq_add_neg]
  rfl

lemma ready_phase {s : Shell} {l : Pose} {δ : ℝ} {w : Window}
    (h : Window.Ready s l δ w) (hx : x ∈ w.cloud) :
    Eik s.i w.phase x :=
  ⟨(h.isOpen.eventually_mem hx).mono fun _ ht => h.cd ht,
   (h.isOpen.eventually_mem hx).mono fun _ ht => h.wav ht⟩

lemma near_of_leading {u : Hy (Cx G)} {p : Hy (V 4 → Ten ℂ)} {k : G}
    (hp : Stack.leading p x k) (he : Ev (cxTen u = p x)) :
    Near (𝓝 (Cx.single k)) u := by
  have hn : Near (𝓝 (cxTen (Cx.single k))) (p x) := by
    rw [near_nhds_iff, show cxTen (Cx.single k) = _ from cxVec_single k]
    simpa only [dist_eq_norm] using! hp
  have hn' := hn.map_nhds cxTen.symm.continuous.continuousAt
  rw [cxTen.symm_apply_apply] at hn'
  exact hn'.congr (he.mono (by intro _ e; rw [← e, cxTen.symm_apply_apply]))

variable {n : ℕ} {s : Shell} {v : Stack n} {win : Fin n → Bool → Window}
  {ε : ℝ} {m' : Hy (Grid Met)} {i : Fin n}

/-- At the winning index. We allow replacement of the grid by an
eventually equal grid (e.g., metrics of continued field). -/
lemma broadcast
    (hr : v.Report s win ε m' i)
    (hw : ∀ b, Window.Ready s (v.pose i b) v.δ (win i b))
    (hx : ∀ b, (v.pose i b).e = z.1)
    (hq : ∀ b, (v.pose i b).q s z.1 = q b)
    (ha : Aim s.i z q (v.target i))
    (hm : Ev (m = m')) :
    Broadcast s.i m z q (win i) where
  event b := hx b ▸ (hw b).event
  phase b {x} h := (ready_phase (hw b) h).sm
  pitch b := ((hw b).grad (hx b ▸ Pose.event_mem_look ..)).trans (hq b)
  single b {x} h :=
    ((hr.single b h).clm cxTen.symm.toContinuousLinearMap).congr fun y _ =>
      hm.mono (by intro _ e; rw [← e, ← band_single]; exact (cxTen.symm_apply_apply _).symm)
  both {x} h :=
    ((hr.beat h).clm cxTen.symm.toContinuousLinearMap).congr fun y _ =>
      hm.mono (by intro _ e; rw [← e, ← band_both]; exact (cxTen.symm_apply_apply _).symm)
  green := ha.green
  limit := by
    have h := hr.limit
    dsimp only at h
    rw [hx, hq, hq] at h
    obtain ⟨k,hk,hs,hb⟩ := h
    refine ⟨k,ha.detect _ (fun b => ?_),?_⟩
    · rw [← hq, ← hx b]
      exact ⟨(hk b).lorenz, (hk b).target⟩
    · rintro (_|b)
      · exact near_of_leading hb (hm.mono (by intro _ e; rw [e, band_both]))
      · exact near_of_leading (hs b) (hm.mono (by intro _ e; rw [e, band_single]))

/-! ## Off the packet tubes -/

section

variable {D E F H : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def Tiny (u : Hy (D → E)) (t : D) : Prop :=
  ∃ r : Hy ℝ, r ≺[poly] 1 ∧ CB poly u t r

variable [FiniteDimensional ℝ D] {t : D}
    {u v : Hy (D → E)} {w : Hy (D → F)}

namespace Tiny

lemma cb (h : Tiny u t) : CB .base u t 1 :=
  let ⟨_,hr,hu⟩ := h
  hu.beat_base hr

lemma congr (h : Tiny u t) (he : ∀ [UIdx], ∀ x, v x = u x) : Tiny v t :=
  let ⟨_,hr,hu⟩ := h
  ⟨_,hr,hu.grid_eq he⟩

lemma clm (h : Tiny u t) (L : E →L[ℝ] F) : Tiny (fun x => L (u x)) t :=
  let ⟨_,hr,hu⟩ := h
  ⟨_,hr,hu.clm L⟩

lemma add (h : Tiny u t) (g : Tiny v t) : Tiny (u+v) t := by
  obtain ⟨r,hr,hu⟩ := h
  obtain ⟨s,hs,hv⟩ := g
  rcases poly.total r s with h'|h'
  · exact ⟨_,hs,(hu.mono h').add hv⟩
  · exact ⟨_,hr,hu.add (hv.mono h')⟩

lemma bilinear (h : Tiny u t) (hw : CB poly w t 1) (L : F →L[ℝ] E →L[ℝ] H) :
    Tiny (fun x => L (w x) (u x)) t :=
  let ⟨_,hr,hu⟩ := h
  ⟨_,hr,(hw.bilinear L hu).one_mul⟩

omit [FiniteDimensional ℝ D] in
lemma pull [FiniteDimensional ℝ F] {y : F} {p : F → D}
    (h : Tiny u (p y)) (hp : Sm p y) :
    Tiny (u ∘ p) y :=
  let ⟨_,hr,hu⟩ := h
  ⟨_,hr,hu.comp hp.cnear⟩

end Tiny

lemma tiny_combine [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {u : Hy (D → Bool → E)} (h : ∀ i, Tiny (fun x => u x i) t) :
    Tiny (fun x => combine (u x)) t :=
  (h false).add ((h true).clm (.lsmul ℝ ℂ Complex.I))

def Muted (u : Hy (Grid (D → E))) (t : D) : Prop :=
  ∀ s ⊆ Grid.axes, s.Nonempty → ∀ b c, Tiny (Grid.coef s b c u) t

variable {a : D → Bool → ℝ} {u : Hy (Grid (D → E))}

lemma Muted.mode (h : Muted u t) (ha : Sm (carrier a j) t) :
    Tiny (modeC a j u) t := by
  have hh (s) (hs : s ⊆ Grid.axes) (hn : s.Nonempty) (b c) :
      Tiny (fun x => Grid.coef s b c (fun i k => Cx.single (u i k x))) t :=
    ((h s hs hn b c).clm singleCLM).congr (by
      intro _ x
      rw [Grid.coef_map, Grid.coef_apply]
      rfl)
  have hc : Tiny (fun x => coeff j (fun i k => Cx.single (u i k x))) t := by
    cases j
    · simp only [coeff_none, combine₂]
      exact tiny_combine fun b => tiny_combine (hh _ (by exact Finset.Subset.refl _) (by decide) b)
    · rename_i i
      exact tiny_combine fun b => hh _ (Grid.spoke_subset i) (by cases i <;> decide) b b
  exact hc.bilinear (demod_cb ha) (.lsmul ℝ ℂ)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def cxApp : (E →L[ℝ] F) →L[ℝ] Cx E →L[ℝ] Cx F :=
  contBL {
    toFun := fun L => (Cx.map L.toLinearMap).restrictScalars ℝ
    map_add' := fun _ _ => LinearMap.ext fun _ => Cx.ext fun _ => rfl
    map_smul' := fun _ _ => LinearMap.ext fun _ => Cx.ext fun _ => rfl }

lemma tiny_map_some {i : Bool} {f : E → F} {v : D → E}
    (hu : Rooted u v t) (hf : Sm f (v t))
    (ha : Sm (carrier a (some i)) t)
    (ht : Tiny (modeC a (some i) u) t) :
    Tiny (modeC a (some i) (fun b c => f ∘ u b c)) t := by
  let n : Hy (D → Cx F) := modeC a (some i) (fun b c => f ∘ u b c)
  let l : Hy (D → Cx F) := fun y =>
    chain f (Grid.base u y) (fun j => modeC a j u y) (some i)
  have hl : Tiny l t :=
    (ht.bilinear ((hf.fderiv.cnear.comp hu.limit).cb.mono_budget poly.base_le) cxApp).congr
      fun y => Cx.ext (chain_some _ _ _ _)
  have he : Tiny (n - l) t :=
    ⟨step, step_tiny, hu.soft.chain_estimate hu.limit hf ha⟩
  exact (he.add hl).congr fun _ => (sub_add_cancel ..).symm

end

lemma Field.holds_muted (hf : Field g m z) (hm : Muted m z.1)
    (hs : ∀ i, Sm (φ i) z.1) :
    Holds m φ z :=
  hf.holds hs (fun j => ⟨hf.raw,fun _ h => (hm.mode (tint_tones hs j _ h)).cb⟩)

lemma Field.thin (hf : Field g m z) (hm : Muted m z.1) (b) :
    Tiny (profileH 0 (some b) m) z := by
  have hs : Tint (tones 0) (some b) z.1 := tint_tones (fun _ => Sm.zero) _
  have ht : Tiny (modeC (mix 0) (some b) (fun i k => parcel (m i k))) z :=
    (((hm.mode (hs _ (.inl rfl))).pull sm_fst).clm padded).congr fun _ => mode_pair ..
  exact ((tiny_map_some hf.payload hf.ham (tint_mix hs _ (.inl rfl)) ht).clm cxScalar).congr
    (fun _ => profileH_eq _)

lemma muted (hr : v.Report s win ε m' i) (hm : Ev (m = m'))
    (hs : s.sheet.gap x ≤ 0) (hn : sp x ≠ (s.red (x 0)).1)
    (hx : x ∉ closure (v.region s ε)) :
    Muted m x := by
  intro l hl he b c
  obtain ⟨r,hd,hb⟩ := hr.silent hs hn hx l hl he b c
  exact ⟨r,hd,hb.congr fun y _ => hm.mono (by intro _ e; change Grid.coef l b c m y = _; rw [e])⟩

/-! ## Extending the phases along the arc

The extension need not be optical, just keep nonzero speed.
Prescribe the restriction to the arc by a function of time, then
correct back to the original germ via a bump (without changing
the restriction).
-/

lemma keep_sign {d : ℝ → ℝ} (hd : Sm d 0) (hn : d 0 ≠ 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, u t ≠ 0) ∧ u =ᶠ[𝓝 0] d := by
  have hh := (hd.beat_cont.mul (continuousAt_const (y := d 0))).eventually
    (lt_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨χ,hχ,e⟩ := exists_bump (hd.eventually.and hh)
  refine ⟨fun t => χ t * (χ t * d t) + (1-χ t)^2 * d 0,
    (hχ.cd.mul (hχ.smul_right fun _ h => h.1).cd).add
      (((contDiff_const.sub hχ.cd).pow 2).mul contDiff_const),
    ?_,e.mono (by intro t ht; simp [ht])⟩
  intro t
  by_cases ht : χ t = 0
  · simpa [ht]
  have hp : 0 < d t * d 0 := (hχ.support (subset_tsupport _ ht)).2
  apply left_ne_zero_of_mul (b := d 0)
  rw [add_mul, ← mul_assoc (χ t), mul_assoc (χ t * χ t), mul_assoc _ (d 0)]
  exact (add_pos_of_pos_of_nonneg (mul_pos (mul_self_pos.mpr ht) hp)
    (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))).ne'

lemma keep_speed {f : ℝ → ℝ} (hf : Sm f 0) (hn : deriv f 0 ≠ 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, deriv u t ≠ 0) ∧ u =ᶠ[𝓝 0] f := by
  have h : Sm (deriv f) 0 :=
    (hf.fderiv.clm (ContinuousLinearMap.apply ℝ ℝ 1)).congr
      (Eventually.of_forall fun _ => (fderiv_apply_one_eq_deriv ..).symm)
  obtain ⟨d,hd,hne,he⟩ := keep_sign h hn
  obtain ⟨v,hv,heq⟩ := Chord.primitive_of_cd hd
  refine ⟨fun t => v t - (v 0 - f 0), hv.sub contDiff_const,
    fun t => ?_, ?_⟩
  · rw [deriv_sub_const, heq]; exact hne t
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually.and he)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
  have hv' := hv.differentiable (by decide)
  apply sub_eq_iff_eq_add'.mpr
  apply sub_eq_iff_eq_add.mp
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := v - f)
    (convex_ball (0:ℝ) r).isPreconnected
    (fun _ hs => ((hv' _).sub (hball hs).1.diff).differentiableWithinAt)
    (fun _ hs => by rw [deriv_sub (hv' _) (hball hs).1.diff, heq, (hball hs).2]; simp)
    ht (Metric.mem_ball_self hr)

lemma extend {f : V 4 → ℝ} (hf : Sm f z.1)
    (hn : speed g f z ≠ 0) (hg : Sm g z.1)
    (hl : Beat.Lives g 0 z) :
    ∃ F : V 4 → ℝ, F =ᶠ[𝓝 z.1] f ∧
      ∀ s, Beat.Lives g s z → Sm F (flow g s z).1 ∧ speed g F (flow g s z) ≠ 0 := by
  let X t := (flow g t z).1
  have hx : Sm X 0 := by
    have hm := hl.stream_sm (by simpa)
    exact (((Sm.const z).prodMk sm_id).beat_post hm).beat_post sm_fst
  have hf₀ : Sm f (X 0) := by simpa [X]
  have hd : deriv (f ∘ X) 0 = speed g f z := by
    simpa [X,speed] using (hf₀.diff.hasFDerivAt.comp_hasDerivAt 0 hl.deriv.fst).deriv
  obtain ⟨u,hu,hne,he⟩ := keep_speed (hf₀.comp hx) (hd.trans_ne hn)
  let t (x : V 4) := x 0 - z.t
  have ht : ContDiff ℝ ∞ t := (contDiff_apply ..).sub contDiff_const
  have ht' (s) : t (X s) = s := by
    change (flow ..).t - z.t = _
    rw [flow_t, add_sub_cancel_left]
  have he' : ∀ᶠ x in 𝓝 z.1, u (t x) = f (X (t x)) :=
    ht.continuous.continuousAt.eventually (by rw [show t z.1 = 0 from sub_self _]; exact he)
  obtain ⟨χ,hχ,e⟩ := exists_bump (hf.eventually.and he')
  let F := fun x => u (t x) + χ x * (f x - u (t x))
  have hc : ContDiff ℝ ∞ F :=
    (hu.comp ht).add (hχ.smul_right
      (fun _ h => h.1.sub (Eventually.of_forall fun _ => (hu.comp ht).contDiffAt))).cd
  have hx' : F ∘ X = u := by
    funext s
    by_cases hs : χ (X s) = 0
    · simp [F,hs,ht']
    · have e' := (hχ.support (subset_tsupport _ hs)).2
      change u (t (X s)) = _ at e'
      rw [ht'] at e'
      simp [F,ht',e']
  refine ⟨F, e.mono (by intro x hx; simp [F,hx]),
    fun s hl => ⟨Eventually.of_forall fun _ => hc.contDiffAt, ?_⟩⟩
  have dh : deriv (F ∘ X) s = speed g F (flow g s z) :=
    (((hc.differentiable (by decide)) _).hasFDerivAt.comp_hasDerivAt s hl.deriv.fst).deriv
  rw [← dh, hx']
  exact hne s

def halo (w : Bool → Window) (φ : Phases) : Set (V 4) :=
  {x | (∀ i, φ i =ᶠ[𝓝 x] carrierOf w i) ∧ (∀ i, x ∈ (w i).cloud)}

structure Air (g : Met) (z : Sky) (w : Bool → Window) (φ : Phases) : Prop where
  near : halo w φ ∈ 𝓝 z.1
  phases (s : ℝ) : Beat.Lives g s z → ∀ i,
    Sm (φ i) (flow g s z).1 ∧ speed g (φ i) (flow g s z) ≠ 0

lemma air
    (hs : ∀ i, Sm (sounds w i) z.1)
    (hn : ∀ i, speed g (carrierOf w i) z ≠ 0)
    (hc : ∀ i, (w i).cloud ∈ 𝓝 z.1)
    (hg : Sm g z.1) (hl : Beat.Lives g 0 z) :
    ∃ φ, Air g z w φ := by
  choose φ he hp using fun i => extend (sm_signed (hs i)) (hn i) hg hl
  exact ⟨φ,
    (eventually_all.mpr fun i => (he i).eventuallyEq_nhds).and
      (eventually_all.mpr hc),
    fun s hl i => hp i s hl⟩

lemma Air.eq (h : Air g z w φ) :
    ∀ i, φ i =ᶠ[𝓝 z.1] carrierOf w i :=
  (mem_of_mem_nhds h.near).1

lemma Air.holds (h : Air g z w φ)
    (hb : Broadcast g m z q w) {s} (hl : Beat.Lives g s z)
    (hf : Field g m (flow g s z))
    (hm : (flow g s z).1 ∉ halo w φ → Muted m (flow g s z).1) :
    Holds m φ (flow g s z) := by
  by_cases hx : (flow g s z).1 ∈ halo w φ
  · exact hb.holds hf hx.1 hx.2
  · exact hf.holds_muted (hm hx) (fun i => (h.phases s hl i).1)

lemma Air.profiles (h : Air g z w φ)
    (hb : Broadcast g m z q w) (hf : Field g m z)
    {c r : ℝ} (ht : ∀ s ∈ uIcc c r, Beat.Lives g s z ∧ Holds m φ (flow g s z)) :
    Profiles g m φ z c r where
  phases s hs := h.phases s (ht s hs).1
  boundedG s hs j := ((ht s hs).2 j).1
  boundedH s hs j := ((ht s hs).2 j).2
  limit := hb.ring hf h.eq

end Radio

/-! ## Germ invariance of the curve test -/

lemma grad_eq {x : V 4} {f g : V 4 → ℝ} (e : f =ᶠ[𝓝 x] g) :
    grad f x = grad g x := by
  unfold grad pd
  rw [e.fderiv_eq]

lemma OnPath.congr {a : Shade} {z : Sky} {φ ψ : Phases}
    (h : OnPath a φ z) (e : ∀ i, ψ i =ᶠ[𝓝 z.1] φ i) :
    OnPath a ψ z := by
  rintro F c rfl hF hs hn
  have he : Beat.diff ψ =ᶠ[𝓝 (F c).1] Beat.diff φ := (e _).sub (e _)
  have hs' : ∀ᶠ t in 𝓝 c, speed a.g (Beat.diff φ) (F t) = 0 := by
    filter_upwards [hs,hF.beat_cont.eventually (speed_congr (g := a.g) he)]
      with t ht e' using e'.symm.trans ht
  apply (h F c rfl hF hs' hn).congr_sub
  have hc := hF.beat_cont.fst
  filter_upwards [hc.eventually he.eventuallyEq_nhds, hc.eventually (e false).eventuallyEq_nhds,
    hc.eventually (e true).eventuallyEq_nhds] with t e₁ e₂ e₃
  intro _
  unfold vdiff verticalOf graph
  rw [grad_eq e₁, grad_eq e₂, grad_eq e₃]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat
