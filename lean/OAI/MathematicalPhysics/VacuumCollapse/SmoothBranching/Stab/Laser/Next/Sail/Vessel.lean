module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Boardwalk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Wizard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.FillVelocity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge

/-!
# A whole arc up the exterior deck

Part of implementing Hn. We make the `StageAPI` call in the form
needed in both chambers. A `Vessel` assembles the experiments
(parameterized by the cues). We run them to obtain an output arc
and WKB representatives.

Two kinds of hypotheses:
* preparation: bounds on the fields used as trace data, columns,
  dial validity etc.
* accuracy: the precise WKB estimates in the collar, including
  the twin certificates for variations.

This file handles in particular:

* Trimming and extension of the trace fields from the apron.
* Obtaining the leading columns and actual dials, also under a
  previous tilt.
* Condition on close pairs of experiments. This is needed to get
  actual differentiability, and also to propagate coherence of
  representatives from the first chamber to the second.
* All properties resulting from the stage invocation.
* Asymptotic estimates on the output arc. We turn the WKB
  certificates into `Eyepatch` bounds on the field and its
  variations.

## Pulling trace arcs into a deck

Here we have fields featuring the high-frequency profile on a
collar, which we want to use as trace data for `StageAPI`.
Some care is needed that, after trimming and canonical
extension into the representation of `Deck.Boarding`, we
have actual `Jets` in the parameter at the required high
regularity (much higher than WKB orders).

We'll only need this input for the parametrized fields:
* high spacetime bounds for the field and its velocities;
* parameter jets at each fixed spacetime point (no derivatives).

The upgrade is by finite differences plus compactness. The
extension is linear and also transports the twisted variations.

The same tools work in both chambers and also handle the splice
of two approximate rounds (the shrinking-chamber continuation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Sail

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ha WJ EAlg Ground Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

open Deck Gauge

/-! ## High regularity of parameter jets

Given pointwise parameter differentiability and uniform bounds
through order k on fields and velocities on the deck, upgrade to
jets with convergence in cube gauge through k−2.
-/

section

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set P}

theorem jets_neg {f : P → Y} {g : P → P → Y} (h : Jets .ofNorm S f g) :
    Jets .ofNorm S (fun p => -f p) (fun p v => -g p v) :=
  h.map_gauge (-LinearMap.id) one_pos fun hx => by rw [mul_one]; exact ofNorm_valid.neg hx

theorem jets_sub {f f' : P → Y} {g g' : P → P → Y}
    (h : Jets .ofNorm S f g) (h' : Jets .ofNorm S f' g') :
    Jets .ofNorm S (fun p => f p - f' p) (fun p v => g p v - g' p v) := by
  simp only [sub_eq_add_neg]
  exact h.add_gauge (jets_neg h') ofNorm_valid

variable [FiniteDimensional ℝ P]
  {f : P → X → Y} {g : P → P → X → Y}
  {U : Set X} {B : ℝ} {k : ℕ}

structure Current (k : ℕ) (S : Set P) (U : Set X) (f : P → X → Y) (g : P → P → X → Y)
    (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  atPoint (x : X) (hx : x ∈ U) : Jets .ofNorm S (fun p => f p x) (fun p v => g p v x)
  bound (p : P) (hp : p ∈ S) (v : P) : ofNorm.cube k U (g p v) (B * ‖v‖)

variable {p q : P}

theorem Current.value (h : Current k S U f g B) (hS : Convex ℝ S)
    (hp : p ∈ S) (hq : q ∈ S) :
    0 ≤ B * ‖q - p‖ ∧ ∀ x ∈ U, ofNorm ((f q - f p) x) (B * ‖q - p‖) := by
  refine ⟨mul_nonneg h.nonneg (norm_nonneg _), fun x hx => ?_⟩
  have j := h.atPoint x hx
  refine hS.norm_image_sub_le_of_norm_fderiv_le j.differentiableAt
    (fun p hp => ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun v => ?_) hp hq
  rw [j.fderiv_eq p hp]
  exact cube_apply (h.bound p hp v) hx

theorem Current.cube (h : Current k S U f g B) (hS : Convex ℝ S)
    (hp : p ∈ S) (hq : q ∈ S) :
    ofNorm.cube k U (f q - f p) (B * ‖q - p‖) := by
  induction k generalizing f g U B with
  | zero => exact cube_zero_iff.mpr (h.value hS hp hq)
  | succ k ih =>
    refine cube_succ_iff.mpr ⟨h.value hS hp hq, fun a δ hδ ha => ?_⟩
    have h₁ : Current k S {x | x ∈ U ∧ x+a ∈ U}
        (fun p x => f p (x+a) - f p x) (fun p v x => g p v (x+a) - g p v x) (B * δ) :=
      ⟨mul_nonneg h.nonneg hδ.1.le,
       fun _ hx => jets_sub (h.atPoint _ hx.2) (h.atPoint _ hx.1),
       fun p hp v => by rw [mul_right_comm]; exact cube_delta (h.bound p hp v) hδ.1 hδ.2 ha⟩
    rw [mul_right_comm]
    exact cube_congr (ih h₁) (fun _ _ => sub_sub_sub_comm ..)

theorem Current.quote (h : Current k S U f g B) (hS : Convex ℝ S)
    {s : Seg P} (hs : s.1 ∈ S) (ht : tip s ∈ S) :
    ofNorm.cube k U (rise f g s) (B * ‖s.2.1‖) := by
  by_cases hz : s.2.2 = 0
  · rw [rise, ite_eq_left hz]
    exact h.bound _ hs _
  rw [rise, ite_eq_right hz]
  have v := (ofNorm_valid.cube _ _).smul s.2.2⁻¹ (h.cube hS hs ht)
  rw [tip, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_inv, mul_left_comm, inv_mul_cancel_left₀ (abs_ne_zero.mpr hz)] at v
  exact v

end

section

variable {d : Deck} {k : ℕ}

theorem field_convex (d : Deck) : Convex ℝ d.field := by
  have h : ConvexOn ℝ univ (fun x : Sp => rad (sp x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => (rad_add_le (a • sp x) (b • sp y)).trans ?_⟩
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact le_rfl
  simpa only [mem_univ, true_and] using! h.convex_lt d.R

abbrev loft (d : Deck) (k : ℕ) : Gauge TenField := ofNorm.cube k d.field

theorem loft_valid (d : Deck) (k : ℕ) : (loft d k).Valid := ofNorm_valid.cube _ _

/-- A uniform continuity estimate up to (but not including) the boundary. -/
private theorem high_near {f : TenField} {B δ : ℝ} {x y : Sp}
    (h : loft d (k+2) f B) (hx : x ∈ d.field) (hy : y ∈ d.field)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hxy : dist y x < δ) :
    jnorm k f y ≤ jnorm k f x + B * δ := by
  let a := y-x
  have hxa : x+a = y := add_sub_cancel ..
  let D := d.field ∩ (· + a) ⁻¹' d.field
  have hD : IsOpen D := d.open_field.inter (d.open_field.preimage (continuous_add_const a))
  have hd : x ∈ D := ⟨hx, show x+a ∈ d.field from hxa.symm ▸ hy⟩
  rw [dist_eq_norm] at hxy
  let g := fun z => f (z+a)
  have he : ofNorm.cube (k+1) D (g-f) (B * δ) := cube_delta h hδ.1 hδ.2 hxy.le
  have hf : loft d (k+1) f B := cube_of_le h (Nat.le_succ _)
  have e : jnorm k g x = jnorm k f y := by rw [← hxa]; exact jnorm_comp_add_right ..
  rw [← e]
  have hab := jnorm_add
    ((cube_contDiffOn hf d.open_field).contDiffAt (d.open_field.mem_nhds hx))
    ((cube_contDiffOn he hD).contDiffAt (hD.mem_nhds hd))
  rw [add_sub_cancel] at hab
  exact hab.trans (add_le_add le_rfl (cube_jnorm he hD hd))

def round (d : Deck) : Set Sp := {x | rad (sp x) ≤ d.R}

theorem field_round (d : Deck) : d.field ⊆ round d :=
  fun _ h => le_of_lt (show rad (sp _) < d.R from h)

theorem round_fold (d : Deck) (hP : 0 < d.P) : Folds (round d) d.jump := by
  refine ⟨_, ((isCompact_Icc (a := 0) (b := 0 + d.P)).prod (isCompact_rad_le d.R)).image
    (txCLE 3).continuous, ?_, fun x hx => ?_⟩
  · rintro _ ⟨⟨u, x⟩, ⟨_, hx⟩, rfl⟩
    change rad (sp (tx u x)) ≤ _
    rw [sp_tx]
    exact hx
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hP (x 0) 0).exists
  let y := x + m • d.jump
  have hp : Function.Periodic sp d.jump := sp_jump
  exact ⟨m, (y 0, sp y), ⟨⟨hm.1, hm.2.le⟩,
    show rad (sp y) ≤ _ by unfold y; rw [hp.zsmul m]; exact hx⟩, tx_sp y⟩

private theorem net (d : Deck) (hP : 0 < d.P) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S ⊆ d.field, S.Finite ∧
      ∀ x ∈ d.field, ∃ (m : ℤ), x + m • d.jump ∈ d.field ∧ ∃ y ∈ S, dist (x + m • d.jump) y < δ := by
  obtain ⟨K, hk, _, hv⟩ := round_fold d hP
  obtain ⟨S, hS, hf, hc⟩ := totallyBounded_iff_subset.mp
    (hk.totallyBounded.subset (inter_subset_right (s := d.field))) _ (Metric.dist_mem_uniformity hδ)
  refine ⟨S, fun _ h => (hS h).1, hf, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hv x (field_round d hx)
  have h : x + m • d.jump ∈ d.field := by
    have hp : Function.Periodic sp d.jump := sp_jump
    change sp _ ∈ d.center
    rw [hp.zsmul m]
    exact hx
  obtain ⟨y, hy, hd⟩ := mem_iUnion₂.mp (hc ⟨h, hm⟩)
  exact ⟨m, h, y, hy, hd⟩

private theorem spin {f : TenField} (hs : Shifts d.field d.jump f) (k : ℕ) :
    Function.Periodic (d.field.indicator (jnorm k f)) d.jump := by
  intro x
  have e : x + d.jump ∈ d.field ↔ x ∈ d.field := by simp [field]
  by_cases hx : x ∈ d.field
  · rw [indicator_of_mem hx, indicator_of_mem (e.mpr hx), ← jnorm_comp_add_right]
    exact jnorm_congr ((d.open_field.eventually_mem hx).mono hs)
  rw [indicator_of_notMem hx, indicator_of_notMem (e.not.mpr hx)]

open Filter

private theorem flatten {I : Type} {l : Filter I} [l.NeBot] {f : I → TenField} {B : ℝ}
    (hP : 0 < d.P) (hs : ∀ᶠ i in l, Shifts d.field d.jump (f i))
    (hb : ∀ᶠ i in l, loft d (k+2) (f i) B)
    (ht : ∀ x ∈ d.field, Filter.Tendsto (fun i => f i x) l (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, loft d k (f i) ε := by
  have hoe := d.open_field
  have hp (x) (hx : x ∈ d.field) : ∀ᶠ i in l, jnorm k (f i) x ≤ ε/2 := by
    have h : TendsCAt k l f 0 x := by
      refine .ascoli_of_pointwise (B := B) ?_ ((hoe.eventually_mem hx).mono ht)
      filter_upwards [tendsto_fst.eventually hb, tendsto_snd.eventually (hoe.eventually_mem hx)]
        with z hf hz
      rw [← Nat.cast_add_one]
      exact ⟨(cube_contDiffOn hf hoe).contDiffAt (hoe.mem_nhds hz), cube_jnorm hf hoe hz⟩
    exact ((h.tendsto_jnorm le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds)).eventually
      (ge_mem_nhds (by rw [jnorm_zero_fun]; exact half_pos he))
  obtain ⟨_, h⟩ := hb.exists
  have hB := h.1
  let δ := min 1 (ε/2 / (B + 1))
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨by unfold δ; positivity, min_le_left ..⟩
  have hm : B * δ ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (lt_add_one B).le hδ.1.le).trans
      ((le_div_iff₀' (by positivity)).mp (min_le_right ..))
  obtain ⟨S, hS, hf, hnet⟩ := net d hP δ hδ.1
  have ha : ∀ᶠ i in l, ∀ x ∈ S, jnorm k (f i) x ≤ ε/2 :=
    (eventually_all_finite hf).mpr fun _ hx => hp _ (hS hx)
  filter_upwards [hb, hs, ha] with i hi hs ha
  refine (cube_jnorm_open_iff (field_convex d) hoe
    (cube_contDiffOn (cube_of_le hi (Nat.le_succ _)) hoe)).mpr ⟨he.le, fun x hx => ?_⟩
  obtain ⟨m, hu, y, hy, hd⟩ := hnet x hx
  have e := (spin hs k).zsmul m x
  rw [indicator_of_mem hx, indicator_of_mem hu] at e
  rw [← e, ← add_halves ε]
  exact (high_near hi (hS hy) hu hδ hd).trans (add_le_add (ha y hy) hm)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {f : P → TenField} {g : P → P → TenField} {S : Set P} {B : ℝ}

theorem Current.jets (hP : 0 < d.P) (ho : IsOpen S) (hc : Convex ℝ S)
    (h : Current (k+2) S d.field f g B) (hf : ∀ p ∈ S, (loft d k).mem (f p))
    (hs : ∀ p ∈ S, Shifts d.field d.jump (f p)) :
    Jets (loft d k) S f g where
  mem := hf
  mem' _ hp v := ⟨_, cube_of_le (h.bound _ hp v) (Nat.le_add_right ..)⟩
  cont p hp ε he := by
    have ct : Continuous (fun q => B * ‖q-p‖) := continuous_const.mul
      ((continuous_id'.sub continuous_const).norm)
    have hz : B * ‖p-p‖ < ε := by rwa [sub_self, norm_zero, mul_zero]
    filter_upwards [ho.eventually_mem hp, (ct.tendsto p).eventually (ge_mem_nhds hz)] with q hq hb
    exact (loft_valid d k).mono (cube_of_le (h.cube hc hp hq) (Nat.le_add_right ..)) hb
  slope p hp v := by
    have hg (p) (hp : p ∈ S) (v) : Shifts d.field d.jump (g p v) := by
      intro x hx
      have hx' : x + d.jump ∈ d.field := by simpa only [field, mem_preimage, sp_jump]
      have he : (fun p => f p (x + d.jump)) =ᶠ[𝓝 p] fun p => f p x :=
        (ho.eventually_mem hp).mono fun p hp => hs p hp x hx
      exact (congrFun ((h.atPoint _ hx').fderiv_eq _ hp).symm v).trans (by
        rw [he.fderiv_eq, (h.atPoint _ hx).fderiv_eq _ hp])
    let s : Seg P := (p,v,0)
    have hbase := (continuous_fst.tendsto s).eventually (ho.eventually_mem hp)
    have htip := (tip_tendsto p v).eventually (ho.eventually_mem hp)
    apply flatten (B := B * (‖v‖ + 1) + B * ‖v‖) hP
    · filter_upwards [hbase, htip] with s hp' ht
      refine Shifts.sub ?_ (hg p hp v)
      unfold rise
      split
      · exact hg _ hp' _
      · exact ((hs _ ht).sub (hs _ hp')).comp (s.2.2⁻¹ • ·)
    · filter_upwards [hbase, htip, (continuous_snd.fst.norm.tendsto s).eventually
        (ge_mem_nhds (lt_add_one ‖v‖))] with s hp' ht hv
      have u := (loft_valid d (k+2))
      exact u.sub (u.mono (h.quote hc hp' ht)
        (mul_le_mul_of_nonneg_left hv h.nonneg)) (h.bound p hp v)
    intro x hx
    rw [← sub_self (g p v x)]
    refine Filter.Tendsto.sub ?_ tendsto_const_nhds
    refine ((h.atPoint _ hx).rise_tendsto _ hp v).congr fun s => ?_
    rw [rise, rise]
    split <;> rfl

end

/-! ## Arcs and probes

Alongside `Sting` (bounded velocities, real and imaginary parts), it's
handy to have a probe with arbitrary input size, for exact statements.
-/

variable [Keys] {e : Cal.Env}

inductive Lance (e : Cal.Env)
  | tangent (v : Hy (Cue e))
  | nil (z : Hy ℂ) (i : OKey e) (w : Hy ℂ)

def hit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : Arc e E) (p : Hy (Cue e)) : Lance e → Hy E
  | .tangent v => a.vel p v
  | .nil z i w => a.nil p z i w

def point : Sting e → Lance e
  | .tangent v => .tangent v
  | .nil z i false => .nil z i 1
  | .nil z i true => .nil z i (-Complex.I)

namespace Lance

def Safe : Lance e → Prop
  | .tangent _ => True
  | .nil z _ _ => Ev (‖z‖ = 1)

def Fair : Lance e → Prop
  | .tangent v => ‖v‖ ≲ 1
  | .nil z _ w => Ev (‖z‖ = 1) ∧ ‖w‖ ≲ 1

theorem Fair.safe {s : Lance e} (h : s.Fair) : s.Safe := by
  cases s with
  | tangent => trivial
  | nil => exact h.1

end Lance

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem hit_point (a : Arc e E) (p : Hy (Cue e)) (s : Sting e) [UIdx] :
    hit a p (point s) = a.grad p s := by
  cases s with
  | tangent => rfl
  | nil _ _ b => cases b <;> rfl

theorem fair {s : Sting e} (h : s.Good) : (point s).Fair := by
  cases s with
  | tangent => exact h
  | nil _ _ b => cases b <;> exact ⟨h, .const _⟩

theorem hit_map (a : Arc e E) (L : Hy (E →ₗ[ℝ] F)) (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit (a.map L) p s = L (hit a p s) := by cases s <;> rfl

end

/-- The two orientations for twisted periodicity. -/
inductive Tack
  | west
  | east

def Tack.twist : Tack → ℂ → ℂ
  | .west => id
  | .east => (·⁻¹)

def spinBy (t : Tack) : Lance e → Lance e
  | .tangent v => .tangent v
  | .nil z i w => .nil z i (w * t.twist z)

/-! ## Extension of local arcs

We have raw input on a zone (typically an apron); we use
a mask supported there. `Flight` is what we need of the
input arc. It feeds into a `Cruiser`, with global state
bounds, jets and twisted periodicity.
-/

/-- The same disk in two forms (for jets / for estimates). -/
abbrev disc (e : Cal.Env) (r : ℝ) : Set (Cue e) := Metric.ball 0 r
abbrev CueIn (r : ℝ) (p : Hy (Cue e)) := Ev (‖p‖ < r)

theorem cue_zero {r : ℝ} (e : Cal.Env) (h : 0 < r) :
    CueIn r (e := e) 0 := .of_forall (by intro; rw [norm_zero]; exact h)

theorem in_disc {r} {p : Hy (Cue e)} : Ev (p ∈ disc e r) ↔ CueIn r p :=
  ⟨fun h => h.mono mem_ball_zero_iff.mp, fun h => h.mono mem_ball_zero_iff.mpr⟩

abbrev Modest (k : ℕ) (f : Hy TenField) (x : Hy Sp) := JetAt pulse.poly k 1 f x

def Billed (k : ℕ) (U : Set Sp) (f : Hy TenField) :=
  ∀ x : Hy Sp, Ev (x ∈ U) → Modest k f x

structure Flight (k : ℕ) (U : Set Sp) (z : Sp) (t : Tack) (r : ℝ) (a : Arc e TenField) : Prop where
  fn (p : Hy (Cue e)) (hp : CueIn r p) : Billed k U (a.fn p)
  lance (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Fair) : Billed k U (hit a p s)
  echo (p : Hy (Cue e)) (hp : CueIn r p) : Ev (Shifts U z (a.fn p))
  twist (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Fair) :
    Ev (∀ x ∈ U, hit a p s (x + z) = hit a p (spinBy t s) x)
  point (x : Hy Sp) (hx : Ev (x ∈ U)) :
    Ev (Jets .ofNorm (disc e r) (fun p => a.fn p x) (fun p v => a.vel p v x))

structure Mask (d : Deck) (k : ℕ) (U : Set Sp) (m : Scalar) : Prop where
  coat : JB d.field k 1 m
  echo : Shifts d.field d.jump m
  cut (x : Sp) (hx : x ∈ d.field) : x ∈ U ∨ m =ᶠ[𝓝 x] 0

def wrap (m : Scalar) : TenField →ₗ[ℝ] TenField where
  toFun := (m • ·)
  map_add' := smul_add m
  map_smul' c f := funext fun x => smul_comm (m x) c (f x)

variable {d : Deck} {k : ℕ} {m : Scalar} {U : Set Sp}
  {a : Arc e TenField} {t : Tack} {r : ℝ}

section
omit [Keys]

theorem relax {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy E} {f : Hy (E → F)} {A : Hy ℝ}
    (b : Budget) (h : JetAt Budget.base k A f x) : JetAt b k A f x :=
  ⟨h.cd, by ugrow [Budget.bound_base.mp h.bound]⟩

theorem Mask.tag {b : Budget} {A : Hy ℝ} {f : Hy TenField}
    (hm : Mask d k U m)
    (hf : ∀ x : Hy Sp, Ev (x ∈ U) → JetAt b k A f x)
    (x : Hy Sp) (hx : Ev (x ∈ d.field)) : JetAt b k A (wrap m f) x := by
  rcases ev_or.mp (hx.mono (hm.cut _)) with hu|hz
  · exact ((relax b (hm.coat x hx)).smul (hf x hu) (.const _)).mono (by ugrow [])
  · refine JetAt.zero.congr (hz.mono fun h => h.mono fun y hy => ?_)
    change m y • f y = 0
    rw [show m y = 0 from hy, zero_smul]

theorem Mask.tape {f g : TenField} (hm : Mask d k U m)
    (he : ∀ x ∈ U, f (x + d.jump) = g x)
    (x : Sp) (hx : x ∈ d.field) :
    wrap m f (x + d.jump) = wrap m g x := by
  change m _ • _ = m x • g x
  rw [hm.echo x hx]
  rcases hm.cut x hx with hu|hz
  · rw [he x hu]
  · rw [show m x = 0 from hz.self_of_nhds, zero_smul, zero_smul]

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set P}

theorem jets_const (x : E) :
    Jets .ofNorm S (fun _ => x) (fun _ _ => 0) :=
  (Jets.of_contDiffOn isOpen_univ contDiffOn_const
    (fun p _ => by rw [fderiv_const_apply]; rfl)).mono (subset_univ _)

theorem jets_scale {f : P → E} {g : P → P → E} (c : ℝ)
    (h : c = 0 ∨ Jets .ofNorm S f g) :
    Jets .ofNorm S (fun p => c • f p) (fun p v => c • g p v) := by
  rcases h with rfl|h
  · simp only [zero_smul]
    exact jets_const _
  have h0 := abs_nonneg c
  exact h.map_gauge (c • LinearMap.id) (show 0 < |c| + 1 by positivity) fun hx => by
    rw [mul_comm]
    exact ofNorm_valid.mono (ofNorm_valid.smul c hx)
      (mul_le_mul_of_nonneg_right (lt_add_one _).le (ofNorm_valid.nonneg hx))

end

theorem Flight.mask (h : Flight k U d.jump t r a) (hm : Mask d k U m) :
    Flight k d.field d.jump t r (a.map (wrap m)) where
  fn p hp := hm.tag (h.fn p hp)
  lance p hp s hs := by
    simp only [hit_map]
    exact hm.tag (h.lance p hp s hs)
  echo p hp := (h.echo p hp).mono hm.tape
  twist p hp s hs := by
    simp only [hit_map]
    exact (h.twist p hp s hs).mono hm.tape
  point x hx := by
    rcases ev_or.mp (hx.mono (hm.cut _)) with hu|hz
    · exact (h.point x hu).mono fun j => jets_scale _ (.inr j)
    · exact hz.mono fun h => jets_scale _ (.inl h.self_of_nhds)

/-- After extension. -/
structure Cruiser (d : Deck) (n : ℕ) (t : Tack) (r : ℝ)
    (a : Arc e TenField) (v : Arc e State) : Prop where
  ext (p : Hy (Cue e)) (hp : CueIn r p) : Ev (d.Ext n (v.fn p))
  matchFn (p : Hy (Cue e)) (hp : CueIn r p) : Ev (EqOn (v.fn p).uncurry (a.fn p) d.field)
  echo (p : Hy (Cue e)) (hp : CueIn r p) : Ev (Function.Periodic (v.fn p) d.P)
  poly (p : Hy (Cue e)) (hp : CueIn r p) : v.fn p ≲g[pulse.poly, Iso n univ] 1
  jets : Ev (Jets (Iso n univ) (disc e r) v.fn v.vel)
  close (p q : Hy (Cue e)) (hp : CueIn r p) (hq : CueIn r q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    v.fn q - v.fn p ≺₀g[pulse.poly, Iso n univ] 1
  lance (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Safe) : Ev (d.Ext n (hit v p s))
  matchLance (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Safe) :
    Ev (EqOn (hit v p s).uncurry (hit a p s) d.field)
  twist (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Safe) :
    Ev (∀ t', hit v p s (t'+d.P) = hit v p (spinBy t s) t')
  lance_poly (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Fair) :
    hit v p s ≲g[pulse.poly, Iso n univ] 1

/-! We have bounds for bounded directions and want to scale to arbitrary
ones. The raw velocity data needn't be presented linearly *a priori*;
they are linear in any case, on the zone. -/

section
omit [Keys]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def unit (v : P) := ‖v‖⁻¹ • v

theorem unit_le (v : P) : ‖unit v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp only [unit, h, smul_zero, norm_zero]; exact zero_le_one
  rw [unit, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unit_id (v : P) : ‖v‖ • unit v = v := by
  by_cases h : v = 0
  · simp only [unit, h, smul_zero]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

theorem unit_ok (v : Hy P) : ‖unit v‖ ≲ 1 :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (unit_le _))

end

def widen (c : Hy ℝ) : Lance e → Lance e
  | .tangent v => .tangent (c • v)
  | .nil z i w => .nil z i (c • w)

theorem spin_widen (t) (c : Hy ℝ) (s : Lance e) :
    spinBy t (widen c s) = widen c (spinBy t s) := by
  cases s with
  | tangent => rfl
  | nil z i w => simp only [spinBy, widen, smul_mul_assoc]

theorem Lance.Safe.reduce {s : Lance e} (hs : s.Safe) :
    ∃ (c : Hy ℝ) (s' : Lance e), s'.Fair ∧ widen c s' = s := by
  cases s with
  | tangent v =>
    refine ⟨‖v‖, .tangent (unit v), unit_ok v, ?_⟩
    simp only [widen, unit_id]
  | nil z i w =>
    refine ⟨‖w‖, .nil z i (unit w), ⟨hs, unit_ok w⟩, ?_⟩
    simp only [widen, unit_id]

namespace Flight

variable (h : Flight k d.field d.jump t r a)
include h

theorem internal_points :
    Ev (∀ x ∈ d.field, Jets .ofNorm (disc e r) (fun p => a.fn p x) (fun p v => a.vel p v x)) :=
  ev_forall.mpr fun x => ev_imp.mpr (h.point x)

theorem widened {p : Hy (Cue e)} (hp : CueIn r p) (c : Hy ℝ) (s : Lance e) :
    Ev (EqOn (hit a p (widen c s)) (c • hit a p s) d.field) := by
  cases s with
  | tangent v =>
    filter_upwards [h.internal_points, in_disc.mpr hp] with _ hs hp x hx
    obtain ⟨m, hm⟩ := (hs x hx).exists_clm _ hp
    exact (congrFun hm.symm _).trans ((map_smul ..).trans (congrArg _ (congrFun hm _)))
  | nil z i w =>
    exact .of_forall (fun [_] {x} _ => congrFun (map_smul (a.nil p z i) c w) x)

theorem twist_safe {p : Hy (Cue e)} (hp : CueIn r p) {s : Lance e} (hs : s.Safe) :
    Ev (∀ x ∈ d.field, hit a p s (x + d.jump) = hit a p (spinBy t s) x) := by
  obtain ⟨c, q, hq, rfl⟩ := hs.reduce
  rw [spin_widen]
  filter_upwards [h.widened hp c q, h.widened hp c (spinBy t q), h.twist p hp q hq]
    with _ h₁ h₂ ht x hx
  have hx' : x + d.jump ∈ d.field := by simpa only [field, mem_preimage, sp_jump]
  rw [h₁ hx', h₂ hx]
  exact congrArg (c • ·) (ht _ hx)

end Flight

omit [Keys] in
theorem Billed.loft {f : Hy TenField} (h : Billed k d.field f) :
    f ≲g[pulse.poly, loft d k] 1 :=
  GBound.cube_of_jet (.of_forall d.open_field) (.of_forall fun [_] => field_convex d) h

namespace Flight

variable (h : Flight k d.field d.jump t r a)
include h

theorem loft_lance {p : Hy (Cue e)} (hp : CueIn r p) {s} (hs : Lance.Safe s) :
    Ev ((loft d k).mem (hit a p s)) := by
  obtain ⟨c, q, hq, rfl⟩ := hs.reduce
  obtain ⟨_, hb, _⟩ := (h.lance _ hp q hq).loft
  filter_upwards [hb, h.widened hp c q] with _ hb he
  exact ⟨_, cube_congr ((loft_valid d k).smul c hb) he.symm⟩

theorem ticket : ∃ B : Hy ℝ, B ≲[pulse.poly] 1 ∧
    Ev (Current k (disc e r) d.field a.fn a.vel B) := by
  obtain ⟨B, hb, hp, hv⟩ := (loft_valid d k).evValid.uniform
    (fun z : Cue e × Cue e => z.1 ∈ disc e r) (fun z => a.vel z.1 (unit z.2)) (fun _ => 1)
    (fun z hz => (h.lance z.1 (in_disc.mp hz) (.tangent (unit z.2)) (unit_ok z.2)).loft)
  refine ⟨B, hb, ?_⟩
  filter_upwards [hp, hv, h.internal_points] with _ hp hv hs
  refine ⟨hp.le, hs, fun p hp v => ?_⟩
  have g := (loft_valid d k).smul ‖v‖ (hv (p,v) hp)
  rw [abs_one, mul_one, abs_of_nonneg (norm_nonneg v), mul_comm] at g
  refine cube_congr g ?_
  intro x hx
  change ‖v‖ • a.vel p (unit v) x = a.vel p v x
  obtain ⟨m, hm⟩ := (hs x hx).exists_clm p hp
  have hg : ∀ v, a.vel p v x = m v := congrFun hm.symm
  rw [hg, hg, ← map_smul, unit_id]

theorem loft_close (p q : Hy (Cue e)) (hp : CueIn r p) (hq : CueIn r q)
    (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    a.fn q - a.fn p ≺₀g[pulse.poly, loft d k] 1 := by
  obtain ⟨B, hb, cur⟩ := h.ticket
  exact ⟨_, filter_all _i =>
    (¡cur).cube (convex_ball ..) ¡(in_disc.mpr hp) ¡(in_disc.mpr hq), by ugrow [hb, hd]⟩

theorem loft_fn :
    Ev (∀ p ∈ disc e r, (loft d k).mem (a.fn p)) :=
  ev_forall.mpr fun p => ev_imp.mpr fun hp =>
    let ⟨_, hb, _⟩ := (h.fn p (in_disc.mp hp)).loft
    hb.mono fun h => ⟨_, h⟩

end Flight

theorem Flight.loft_jets (h : Flight (k+2) d.field d.jump t r a)
    (hP : 0 < d.P) :
    Ev (Jets (loft d k) (disc e r) a.fn a.vel) := by
  obtain ⟨_, _, hc⟩ := h.ticket
  have he : Ev (∀ p ∈ disc e r, Shifts d.field d.jump (a.fn p)) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => h.echo p (in_disc.mp hp)
  filter_upwards [h.loft_fn, hc, he] with _ hf hc he
  exact hc.jets hP Metric.isOpen_ball (convex_ball ..) (fun p hp =>
    let ⟨_, hb⟩ := hf p hp
    ⟨_, cube_of_le hb (Nat.le_add_right ..)⟩) he

section

variable [PanelAPI] [RegAPI] [Micro.ParaPhysAPI] {n : ℕ}

omit [Keys] in
theorem walk_loft (hk : n+11 ≤ k) (hr : d.R ∈ Icc 0.05 0.25) :
    ∃ C > 0, ∀ {f B}, loft d k f B →
      Iso n univ (d.walk f) (B * C) ∧ d.Ext n (d.walk f) ∧
      EqOn (d.walk f).uncurry f d.field := by
  obtain ⟨C, hC, h⟩ := walk_bound hr n
  refine ⟨C, hC, fun {f B} hf => ?_⟩
  have g : loft d ((n+10)+1) f B := cube_of_le hf hk
  rw [mul_comm]
  exact h hf.1 fun x hx =>
    ⟨(cube_contDiffOn g d.open_field).contDiffAt (d.open_field.mem_nhds hx),
     cube_jnorm g d.open_field hx⟩

omit [Keys] in
theorem loft_walk_bound {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {A : Hy ℝ} {f : Hy TenField}
    (h : GBound R (loft d k) f A)
    (hk : n+11 ≤ k) (hr : d.R ∈ Icc 0.05 0.25) :
    GBound R (Iso n univ) (d.walk f) A := by
  obtain ⟨C, _, hv⟩ := walk_loft hk hr
  obtain ⟨_, hf, hb⟩ := h
  exact ⟨_, hf.mono (fun h => (hv h).1), GRel.pre (by ugrow []) hb⟩

omit [Keys] in
theorem loft_walk_maps {f : Hy TenField} (h : Ev ((loft d k).mem f))
    (hk : n+11 ≤ k) (hr : d.R ∈ Icc 0.05 0.25) :
    Ev (d.Ext n (d.walk f)) ∧ Ev (EqOn (d.walk f).uncurry f d.field) := by
  obtain ⟨_, _, hv⟩ := walk_loft hk hr
  exact ev_and.mp (h.mono fun ⟨_, hb⟩ => (hv hb).2)

omit [Keys] [PanelAPI] [RegAPI] [Micro.ParaPhysAPI] in
theorem walk_twist {f g} (h : ∀ x ∈ d.field, f (x + d.jump) = g x) (t) :
    d.walk f (t + d.P) = d.walk g t :=
  congrArg d.shop.cut (indicator_congr fun _ hx => by
    rw [tx_jump, h _ (by simpa [field] using Walk.fold_mem hx)])

theorem Flight.cruiser (h : Flight (n+13) d.field d.jump t r a)
    (hr : d.R ∈ Icc 0.05 0.25) (hP : 0 < d.P) :
    Cruiser d n t r a (a.map d.walk) := by
  have hk : n+11 ≤ n+13 := Nat.le_add_right _ 2
  have hf (p : Hy (Cue e)) (hp : CueIn r p) :=
    loft_walk_maps ((h.loft_fn.and (in_disc.mpr hp)).mono fun ⟨h,hp⟩ => h _ hp) hk hr
  exact {
    ext := fun p hp => (hf p hp).1
    matchFn := fun p hp => (hf p hp).2
    echo := fun p hp => (h.echo p hp).mono walk_periodic
    poly := fun p hp => loft_walk_bound (h.fn p hp).loft hk hr
    jets := by
      obtain ⟨_, hC, hb⟩ := walk_loft (n := n) le_rfl hr
      exact (h.loft_jets (k := n+11) hP).mono fun j =>
        j.map_gauge d.walk hC fun hf => (hb hf).1
    close := fun p q hp hq hd =>
      (loft_walk_bound (h.loft_close p q hp hq hd) hk hr).congr (.of_forall (map_sub ..))
    lance := fun _ hp _ hs => by
      simp only [hit_map]
      exact (loft_walk_maps (h.loft_lance hp hs) hk hr).1
    matchLance := fun _ hp _ hs => by
      simp only [hit_map]
      exact (loft_walk_maps (h.loft_lance hp hs) hk hr).2
    twist := fun _ hp _ hs => by simp only [hit_map]; exact (h.twist_safe hp hs).mono walk_twist
    lance_poly := fun p hp s hs => by
      simp only [hit_map]
      exact loft_walk_bound (h.lance p hp s hs).loft hk hr
  }

end

/-! ## Preparing a trace

An incoming arc approximates a reference on the apron. We'd like to
trim to the apron without damaging this behavior where actually
needed in the continuation argument. Accordingly, trim using:
* `hem` on the inside, the same as in preparing the reference;
* a mask through the collar on the outside.

Cf. `Deck.Boarding`: this way we keep dimness on the shadow,
the trace exactly on the collar, the field still bounded across
the shadow and the whole apron. Also the trimming doesn't interfere
with recovering the exact reference at zero.
-/

section
omit [Keys]

theorem hem_one {x : Sp} (hx : x ∈ d.active) : d.hem x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx.2])

theorem swathe (d : Deck) : d.collar ⊆ d.apron := by
  rintro x ⟨⟨hx, hl⟩, hu⟩
  exact ⟨hx, by linarith, by linarith⟩

def cuff (d : Deck) (x : Sp) :=
  d.hem x * Real.smoothTransition (5 - 2 * d.h x)

theorem cuff_low {x : Sp} (hx : x ∈ d.shadow ∪ d.collar) : cuff d x = d.hem x := by
  have hv : d.h x < 2 := hx.elim (fun h => lt_trans h.2 (by norm_num)) (·.2)
  rw [cuff, Real.smoothTransition.one_of_one_le (by linarith only [hv]), mul_one]

theorem cuff_one {x : Sp} (hx : x ∈ d.collar) : cuff d x = 1 :=
  (cuff_low (.inr hx)).trans (hem_one hx.1)

variable {q b : ℕ} (hd : d.Firm q b)
include hd

theorem apron_open : IsOpen d.apron :=
  d.open_field.inter (isOpen_Ioo.preimage hd.cd_height.continuous)

open scoped ContDiff

theorem cuff_mask (k : ℕ) : Mask d k d.apron (cuff d) := by
  have hp : Function.Periodic (cuff d) d.jump := by intro x; unfold cuff hem; rw [hd.echo]
  refine ⟨?_, fun x _ => hp x, fun x hx => ?_⟩
  · have hc : ContDiff ℝ ∞ (cuff d) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.add
        (contDiff_const.mul (hd.cd_height.add contDiff_const)))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hd.cd_height)))
    exact ((round_fold d (zero_lt_one.trans_le hd.period)).bound hp
      (fun _ _ => (hc.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)).restrict (field_round d)
  · have ht := hd.cd_height.continuous.tendsto x
    rcases le_or_gt (d.h x) (-d.depth - 1) with hl | hl
    · right
      have hu : d.h x < -d.depth - 1/2 := by linarith only [hl]
      exact (ht.eventually (gt_mem_nhds hu)).mono fun y hy => by
        rw [cuff, hem, Real.smoothTransition.zero_of_nonpos (by linarith only [hy]), zero_mul]
        rfl
    rcases lt_or_ge (d.h x) 3 with hu | hu
    · exact .inl ⟨hx, hl, hu⟩
    right
    have hn : 5/2 < d.h x := by linarith only [hu]
    exact (ht.eventually (lt_mem_nhds hn)).mono fun y hy => by
      rw [cuff, Real.smoothTransition.zero_of_nonpos (by linarith only [hy]), mul_zero]
      rfl

end

structure Intake (d : Deck) (n : ℕ) (t : Tack) (r : ℝ) (a : Arc e TenField) : Prop where
  radius : 0 < r
  flight : Flight (n+13) d.apron d.jump t r a
  near : ∃ f : TenField, JB d.apron 1 1 f ∧
    EqOn (d.hem • f) d.u.uncurry (d.shadow ∪ d.collar) ∧
    Ev (EqOn (a.fn 0) f d.apron) ∧
    ∀ p : Hy (Cue e), CueIn r p →
      ∃ B : Hy ℝ, B ≺[pulse.sub] 1 ∧ JB d.apron 1 B (a.fn p - f)

/-- Trimming and extending an incoming arc. -/
def pack (d : Deck) (a : Arc e TenField) : Arc e State :=
  (a.map (wrap (cuff d))).map d.walk

structure Packed (d : Deck) (n : ℕ) (t : Tack) (r : ℝ) (a : Arc e TenField) : Prop extends
    Cruiser d n t r (a.map (wrap (cuff d))) (pack d a) where
  bounded (p : Hy (Cue e)) (hp : CueIn r p) : JB d.field 1 1 ((pack d a).fn p).uncurry
  dim (p : Hy (Cue e)) (hp : CueIn r p) (x : Hy Sp) (hx : Ev (x ∈ d.shadow)) :
    jnorm 1 ((pack d a).fn p - d.u).uncurry x ≺[pulse.sub] 1
  origin : Ev (EqOn ((pack d a).fn 0).uncurry d.u.uncurry (d.shadow ∪ d.collar))

variable {n : ℕ}

theorem Intake.packup [PanelAPI] [RegAPI] [Micro.ParaPhysAPI]
    {q b} (hd : d.Firm q b) (h : Intake d n t r a) :
    Packed d n t r a := by
  obtain ⟨f, hf, hbase, ho, diff⟩ := h.near
  have hv := (h.flight.mask (cuff_mask hd _)).cruiser hd.radius (zero_lt_one.trans_le hd.period)
  have m := cuff_mask hd 1
  have front : EqOn (wrap (cuff d) f) d.u.uncurry (d.shadow ∪ d.collar) := by
    intro x hx
    change cuff d x • f x = _
    rw [cuff_low hx]
    exact hbase hx
  refine ⟨hv, fun p hp => ?_, fun p hp x hx => ?_, ?_⟩
  · obtain ⟨B, hB, hj⟩ := diff p hp
    have hfn : JB d.apron 1 1 (a.fn p) :=
      ((hj.mono (by ugrow [hB])).add hf).congr (.of_forall (sub_add_cancel ..))
    exact JB.eqOn (m.tag hfn) d.open_field
      ((hv.matchFn p hp).mono fun h => h.symm)
  · obtain ⟨B, hB, hj⟩ := diff p hp
    have hs : JB d.shadow 1 B (wrap (cuff d) (a.fn p - f)) :=
      JB.restrict (m.tag hj) fun _ h => h.1
    have hs' : JB d.shadow 1 B ((pack d a).fn p - d.u).uncurry := by
      refine hs.eqOn hd.open_shadow ?_
      filter_upwards [hv.matchFn p hp] with _ hh y hy
      rw [map_sub]
      exact congrArg₂ (· - ·) (hh hy.1).symm (front (.inl hy))
    exact by ugrow [Budget.bound_base.mp (hs' x hx).bound, hB]
  · filter_upwards [ho, hv.matchFn _ (cue_zero e h.radius)] with _ ho hh x hx
    have hy : x ∈ d.field := hx.elim (·.1) (·.1.1)
    refine (hh hy).trans (Eq.trans ?_ (front hx))
    change cuff d x • a.fn 0 x = cuff d x • f x
    rcases m.cut x hy with hu|hz
    · rw [ho hu]
    · rw [show cuff d x = 0 from hz.self_of_nhds, zero_smul, zero_smul]

theorem Packed.trace (h : Packed d n t r a) {p : Hy (Cue e)} (hp : CueIn r p) :
    Ev (EqOn ((pack d a).fn p).uncurry (a.fn p) d.collar) := by
  filter_upwards [h.matchFn p hp] with _ hh x hx
  refine (hh hx.1.1).trans ?_
  change cuff d x • (_ : Ten ℝ) = _
  rw [cuff_one hx, one_smul]

theorem Packed.trace_lance (h : Packed d n t r a) {p : Hy (Cue e)} (hp : CueIn r p)
    {s} (hs : Lance.Safe s) :
    Ev (EqOn (hit (pack d a) p s).uncurry (hit a p s) d.collar) := by
  filter_upwards [h.matchLance p hp s hs] with _ hh x hx
  refine (hh hx.1.1).trans ?_
  rw [hit_map]
  change cuff d x • (_ : Ten ℝ) = _
  rw [cuff_one hx, one_smul]

end

open Deck

/-! ## Leading columns and dial data -/

variable [Keys] {e : Cal.Env}

section

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [Keys]

theorem jets_pair {F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {S : Set P} {f : P → E} {v : P → P → E} {g : P → F} {w : P → P → F}
    {p : Gauge E} {q : Gauge F}
    (hp : p.Valid) (hq : q.Valid)
    (hf : Jets p S f v) (hg : Jets q S g w) :
    Jets (p.prod q) S (fun x => (f x, g x)) (fun x y => (v x y, w x y)) := by
  have h₁ := hf.map_gauge (q' := p.prod q) (LinearMap.inl ..) one_pos
    (fun h => by rw [mul_one]; exact ⟨h, hq.zero_of_nonneg (hp.nonneg h)⟩)
  have h₂ := hg.map_gauge (q' := p.prod q) (LinearMap.inr ..) one_pos
    (fun h => by rw [mul_one]; exact ⟨hp.zero_of_nonneg (hq.nonneg h), h⟩)
  simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    using h₁.add_gauge h₂ (hp.prod hq)

theorem jets_affine [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {S : Set P} {x : E} (hx : p.mem x)
    {L : P →ₗ[ℝ] E} (hL : (Gauge.ofNorm.op p).mem L) :
    Jets p S (fun y => x + L y) (fun _ v => L v) := by
  obtain ⟨C, hC⟩ := hL
  have hi : Jets .ofNorm S id (fun _ => id) :=
    (Jets.of_contDiffOn isOpen_univ contDiffOn_id (fun _ _ => by rw [fderiv_id]; rfl)).mono
      (subset_univ _)
  have h₁ := hi.map_gauge (q' := p) L (add_pos_of_nonneg_of_pos hC.1 one_pos)
    (fun hy => hp.mono (hC.2 hy) (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (lt_add_one _).le (Gauge.ofNorm_valid.nonneg hy)))
  have h₂ : Jets p S (fun _ => x) (fun _ _ => 0) :=
    ⟨fun _ _ => hx, fun _ _ _ => ⟨_, hp.zero⟩,
     fun _ _ _ he => .of_forall (fun _ => by rw [sub_self]; exact hp.zero_of_nonneg he.le),
     fun _ _ _ _ he => .of_forall (fun _ => by
       simp only [rise, sub_self, smul_zero, ite_self]
       exact hp.zero_of_nonneg he.le)⟩
  simpa only [id_eq, zero_add] using h₂.add_gauge h₁ hp

end

variable {r : ℝ}

theorem cue_bound {p : Hy (Cue e)} (hp : CueIn r p) : ‖p‖ ≲ 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (hp.mono fun h => h.le)) (.const r)

theorem tilt_close {R} {t : Tilt e} (h : t.Good r R)
    {p q : Hy (Cue e)} (hp : CueIn r p) (hq : CueIn r q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    ‖t.fn q - t.fn p‖ ≺[pulse.poly] 1 := by
  obtain ⟨C, hb, hc, hm⟩ := Budget.base.uniform
    (fun z : Cue e × Cue e => z.1 ∈ disc e r)
    (fun z => ‖t.vel z.1 (unit z.2)‖) (fun _ => 1)
    (fun z hz => Budget.bound_base.mpr (h.safe z.1 _ (in_disc.mp hz) (unit_ok z.2)))
  have he : Ev (‖t.fn q - t.fn p‖ ≤ C * ‖q-p‖) := by
    filter_upwards [h.jets, hc, hm, in_disc.mpr hp, in_disc.mpr hq] with _ j hc hm hp hq
    refine (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le j.differentiableAt
      (fun x hx => ContinuousLinearMap.opNorm_le_bound _ hc.le fun v => ?_) hp hq
    have hh : ‖fderiv ℝ t.fn x (unit v)‖ ≤ C := by
      rw [j.fderiv_eq x hx]
      simpa only [abs_norm, abs_one, mul_one] using hm (x,v) hx
    have hv := mul_le_mul_of_nonneg_left hh (norm_nonneg v)
    conv_lhs => rw [← unit_id v, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact hv.trans (mul_comm ..).le
  have h₁ : C ≲ 1 := hb
  have h₂ := Bound.of_le (.of_forall (norm_nonneg _)) he
  ugrow [h₁, h₂, hd]

/-- All data for a stage call (shrinking or expanding). The trace
field is obtained from `raw` by trimming. -/
structure Vessel (e : Cal.Env) where
  d : Deck
  n : ℕ
  incline : Tilt e
  M : Album e.θ →ₗ[ℝ] Request
  raw : Arc e TenField
  rep : Hy (Cue e → Rep)

variable [Album.Base]
open Album.Base

namespace Vessel

variable (a : Vessel e)

/-- Column data at this argument of the path. -/
def col := ((Album.line e).pre a.incline).map a.M

/-- Dial data, mapped from the guide arc at this argument. -/
def dial := ((Album.guide e).pre a.incline).map ((LinearMap.fst ..).comp a.M)

abbrev trace := pack a.d a.raw

def input : Arc e Request where
  fn p := (a.dial.fn p, a.trace.fn p)
  vel p v := (a.dial.vel p v, a.trace.vel p v)
  nil p z i := Cx.ofLinear ((a.dial.nil p z i).toLinear.prod (a.trace.nil p z i).toLinear)

def test : Hy (Cue e → Experiment) :=
  fun p => ⟨a.input.fn p, a.rep p, a.col.fn p⟩

theorem input_hit (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit a.input p s = (hit a.dial p s, hit a.trace p s) := by cases s <;> rfl

theorem dial_hit (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit a.dial p s = pulse.σ • (hit a.col p s).1 := by
  rw [dial, col, hit_map, hit_map]
  have h : hit ((Album.guide e).pre a.incline) p s =
      pulse.σ • hit ((Album.line e).pre a.incline) p s := by cases s <;> rfl
  rw [h, map_smul]
  rfl

structure Rigged (r : ℝ) (b : ℕ) (t : Tack) : Prop where
  equip : a.d.Equipped a.n b
  incline : ∃ R, a.incline.Good r R
  columns : Wizard.Columns e a.d a.n a.M
  zero : (a.M (zero e)).1 = a.d.ξ
  valid (p : Hy (Cue e)) (hp : CueIn r p) : Ev (a.d.setup.Valid a.d.P (a.dial.fn p))
  twist (p : Hy (Cue e)) (hp : CueIn r p) (s : Lance e) (hs : s.Safe) :
    Ev (∀ z, hit a.dial p s (z + a.d.setup.reps a.d.P) = hit a.dial p (spinBy t s) z)
  radius : 0 < r
  pack : Packed a.d b t r a.raw

structure Primed (r : ℝ) (b : ℕ) (t : Tack) : Prop extends a.Rigged r b t where
  echo (p : Hy (Cue e)) (hp : CueIn r p) : Ev (Rep.Periodic a.d.collar a.d.P (a.rep p))
  zero_rep : Ev (a.d.Rested a.d.collar (a.rep 0))
  cert (p : Hy (Cue e)) (hp : CueIn r p) :
    Accurate pulse a.d.beam a.d.collar (fuel a.n) 1 (a.col.fn p).2.uncurry
      (a.d.label pulse.K (a.input.fn p) (a.rep p) - a.d.blank)
  twin (p : Hy (Cue e)) (hp : CueIn r p) (s : Sting e) (hs : s.Good) :
    a.d.Twin pulse a.d.collar (fuel a.n) (a.input.fn p) (a.rep p)
      (a.input.grad p s) (a.col.grad p s)
  pair (p q : Hy (Cue e)) (hp : CueIn r p) (hq : CueIn r q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    RepNegl pulse a.d.collar (fuel a.n) (a.rep q - a.rep p)

variable {a} {b : ℕ} {t : Tack}
  {p q : Hy (Cue e)} {s : Lance e}

namespace Rigged

variable (h : a.Rigged r b t)
include h

theorem firm : a.d.Firm (2 * fuel a.n) b := h.equip.2

theorem dial (p : Hy (Cue e)) [UIdx] :
    a.dial.fn p = a.d.ξ + pulse.σ • (a.col.fn p).1 := by
  change (a.M (Album.Base.zero e + pulse.σ • beam e (a.incline.fn p))).1 = _
  rw [map_add, map_smul, ← h.zero]
  rfl

theorem angled (hp : CueIn r p) : ‖a.incline.fn p‖ ≲ 1 :=
  let ⟨_, ht⟩ := h.incline
  cue_bound (ht.lt _ hp)

theorem column (hp : CueIn r p) : a.d.Column (fuel a.n) (a.col.fn p) :=
  h.columns.beam _ (h.angled hp)

theorem lance_col (hp : CueIn r p) (hs : s.Fair) :
    a.d.Column (fuel a.n) (hit a.col p s) := by
  cases s with
  | tangent v =>
    obtain ⟨_, ht⟩ := h.incline
    exact h.columns.beam (a.incline.vel p v) (ht.safe _ _ hp hs)
  | nil z i w => exact h.columns.nil z hs.1 i w hs.2

theorem grad_col (hp : CueIn r p) {s : Sting e} (hs : s.Good) :
    a.d.Column (fuel a.n) (a.col.grad p s) := by
  simp only [← hit_point]
  exact h.lance_col hp (fair hs)

theorem dial_cost (hp : CueIn r p) : a.dial.fn p ≲g[slotsGauge] 1 := by
  simp only [h.dial]
  refine dial_valid.add ?_ ((dial_valid.smul (s := 1) (by ugrow [σ_tiny pulse])
    (h.column hp).knobs).trans (by ugrow []))
  obtain ⟨_, hb⟩ := h.firm.valid.mem_slots h.firm.periodic
  exact ⟨_, .of_forall hb, by ugrow []⟩

theorem dial_fair (hp : CueIn r p) (hs : s.Fair) : hit a.dial p s ≲g[slotsGauge] 1 := by
  simp only [dial_hit]
  exact (dial_valid.smul (s := 1) (by ugrow [σ_tiny pulse])
    (h.lance_col hp hs).knobs).trans (by ugrow [])

theorem poly (hp : CueIn r p) : a.input.fn p ≲g[pulse.poly, reqGauge b] 1 :=
  (dial_valid.prod_iff Iso_valid.evValid).mpr
    ⟨(h.dial_cost hp).mono (Budget.base_le _), h.pack.poly p hp⟩

theorem hit_poly (hp : CueIn r p) (hs : s.Fair) :
    hit a.input p s ≲g[pulse.poly, reqGauge b] 1 := by
  simp only [input_hit]
  exact (dial_valid.prod_iff Iso_valid.evValid).mpr
    ⟨(h.dial_fair hp hs).mono (Budget.base_le _), h.pack.lance_poly p hp s hs⟩

theorem dial_jets : Ev (Jets slotsGauge (disc e r) a.dial.fn a.dial.vel) := by
  let L : Hy (Cue e →ₗ[ℝ] Dial) :=
    pulse.σ • ((LinearMap.fst ..).comp (a.M.comp (beam e)))
  have hb : ⇑L ≲g[Gauge.ofNorm.op slotsGauge] 1 :=
    Gauge.ofNorm_valid.evValid.op_of_unit dial_valid (.of_forall fun _ _ _ => map_smul ..)
      fun v hv =>
        (dial_valid.smul (s := 1) (by ugrow [σ_tiny pulse])
          (h.columns.beam v (.of_le (.of_forall (norm_nonneg _)) hv)).knobs).trans (by ugrow [])
  obtain ⟨R, ht⟩ := h.incline
  have he : Ev (a.dial.fn = (fun v => a.d.ξ + L v) ∘ a.incline.fn ∧
      a.dial.vel = fun p v => L (a.incline.vel p v)) :=
    .of_forall ⟨by
      funext p
      change (a.M (_ + _)).1 = _
      rw [map_add, map_smul, Function.comp_apply, ← h.zero]
      rfl,
      by
      funext p v
      change (a.M (pulse.σ • _)).1 = _
      rw [map_smul]; rfl⟩
  filter_upwards [hb.mem, ht.jets, ht.maps, he] with _ hb hj hm he
  rw [he.1, he.2]
  exact (jets_affine slotsGauge_valid (h.firm.valid.mem_slots h.firm.periodic) hb).comp hj hm

theorem input_jets : Ev (Jets (reqGauge b) (disc e r) a.input.fn a.input.vel) :=
  (h.dial_jets.and h.pack.jets).mono fun ⟨j,k⟩ => jets_pair slotsGauge_valid Iso_valid j k

theorem ready (hp : CueIn r p) (hs : s.Safe) :
    Ev (a.d.Ready b (hit a.input p s)) := by
  simp only [input_hit]
  refine Ev.and ?_ (h.pack.lance _ hp _ hs)
  cases s with
  | tangent v =>
    exact ((in_disc.mpr hp).and h.dial_jets).mono fun ⟨hp, j⟩ => j.mem' _ hp _
  | nil z i w =>
    have hb := h.dial_fair hp (s := .nil z i (unit w)) ⟨hs, unit_ok w⟩
    filter_upwards [hb.mem] with _ hm
    change slotsGauge.mem (a.dial.nil p z i w)
    rw [← unit_id w, map_smul]
    exact slotsGauge_valid.smul_mem _ hm

theorem shift (hp : CueIn r p) (hs : s.Safe) :
    Ev (a.d.shift (hit a.input p s) = hit a.input p (spinBy t s)) := by
  simp only [input_hit]
  exact ((h.twist p hp s hs).and (h.pack.twist p hp s hs)).mono
    fun ⟨hd, hf⟩ => Prod.ext (funext hd) (funext hf)

theorem close (hp : CueIn r p) (hq : CueIn r q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    Negl pulse a.d.active (fuel a.n) (a.col.fn q - a.col.fn p).2.uncurry ∧
    a.input.fn q - a.input.fn p ≺₀g[pulse.poly, reqGauge b] 1 := by
  let v : Hy (Cue e) := a.incline.fn q - a.incline.fn p
  have hv : ‖v‖ ≺[pulse.poly] 1 :=
    let ⟨_, ht⟩ := h.incline
    tilt_close ht hp hq hd
  let c : Hy Request := a.M (beam e (unit v))
  have hc : a.d.Column (fuel a.n) c := h.columns.beam _ (unit_ok v)
  have eq [UIdx] : a.col.fn q - a.col.fn p = ‖v‖ • c := by
    change a.M (beam e _) - a.M (beam e _) = _
    unfold c
    rw [← map_sub, ← map_sub, ← map_smul, ← map_smul, unit_id]
  constructor
  · simp only [eq]
    exact (hc.bound.const_smul (.rfl (x := ‖v‖))).negl (by ugrow [hv])
  refine (dial_valid.prod_iff Iso_valid.evValid).mpr ⟨?_, h.pack.close p q hp hq hd⟩
  obtain ⟨_, hb, hr⟩ := hc.knobs
  have he : Ev ((a.input.fn q - a.input.fn p).1 = pulse.σ • (‖v‖ • c.1)) := by
    refine .of_forall ?_
    intro
    change a.dial.fn q - a.dial.fn p = _
    rw [h.dial, h.dial, add_sub_add_left_eq_sub, ← smul_sub]
    exact congrArg (fun x => pulse.σ • x.1) eq
  exact ⟨_, filter_all _i =>
      (¡he).symm ▸ slotsGauge_valid.smul pulse.σ (slotsGauge_valid.smul ‖v‖ ¡hb),
    by ugrow [σ_tiny pulse, hv, hr]⟩

end Rigged

namespace Primed

variable (h : a.Primed r b t)
include h

theorem board (hp : CueIn r p) : a.d.Boarding pulse a.n b (a.test p) where
  column := h.column hp
  valid := h.valid p hp
  high := (h.dial_cost hp).mem.and (h.pack.ext p hp)
  dial := .of_forall (h.dial p)
  echo := (h.pack.echo p hp).and ((h.echo p hp).and (h.columns.shifts _ (h.angled hp)))
  cert := h.cert p hp
  bounded := (h.pack.bounded p hp).restrict fun _ h => h.1
  poly := h.poly hp
  dim := h.pack.dim p hp

theorem ground : Ev (a.d.Grounded (a.test 0)) := by
  obtain ⟨_, ht⟩ := h.incline
  have he : Ev ((a.test 0).col = 0) := by
    filter_upwards [ht.origin] with _ hz
    change a.M (beam e (a.incline.fn 0)) = _
    rw [hz, map_zero, map_zero]
  filter_upwards [he, h.zero_rep, h.pack.origin] with _ he hr ho
  exact ⟨by rw [he]; exact fun _ _ => rfl, congrArg Prod.fst he, hr, ho⟩

theorem paired (hp : CueIn r p) (hq : CueIn r q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    a.d.Paired pulse a.n (a.test p) (a.test q) := by
  obtain ⟨hc, hi⟩ := h.close hp hq hd
  have le : fuel a.n ≤ b := le_trans (by omega) h.firm.levels
  exact ⟨hc, h.pair p q hp hq hd, hi.map (.of_forall fun _ hb => ⟨hb.1, Iso_of_le hb.2 le⟩)⟩

end Primed

/-! ## Run the experiments -/

variable [Procedure] (a)

def solution : Hy (Cue e → State) := voyage a.d pulse a.n ∘ a.test
def wake : Hy (Cue e → Rep) := logbook a.d pulse a.n ∘ a.test

def response : Hy (Cue e → Request →ₗ[ℝ] State) :=
  fun p => a.d.flow (a.input.fn p) (a.solution p)

/-- Output solution arc. -/
def arc : Arc e State where
  fn := a.solution
  vel p v := a.response p (a.input.vel p v)
  nil p z i := Cx.map (a.response p) (a.input.nil p z i)

theorem arc_hit (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit a.arc p s = a.response p (hit a.input p s) := by cases s <;> rfl

theorem arc_grad (p : Hy (Cue e)) (s : Sting e) [UIdx] :
    a.arc.grad p s = a.response p (a.input.grad p s) := by
  simp only [← hit_point, arc_hit]

structure Run (r : ℝ) (b : ℕ) (t : Tack) : Prop extends a.Primed r b t where
  atCue (p : Hy (Cue e)) (hp : CueIn r p) :
    a.d.Arrival pulse a.n b (a.test p) (a.arc.fn p) (a.wake p)
  jets : Ev (Jets (Iso (keepLevel b) univ) (disc e r) a.arc.fn a.arc.vel)
  wake_pair (p q : Hy (Cue e)) (hp : CueIn r p) (hq : CueIn r q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    RepNegl pulse a.d.active a.n (a.wake q - a.wake p)

variable {a}

theorem Primed.run [StageAPI] (h : a.Primed r b t) : a.Run r b t where
  toPrimed := h
  atCue _ hp := StageAPI.arrive h.equip (h.board hp)
  wake_pair _ _ hp hq hd :=
    StageAPI.coherence h.equip (h.board hp) (h.board hq) (h.paired hp hq hd)
  jets := StageAPI.jets (E := a.test) h.equip Metric.isOpen_ball
    (fun _ hp => h.board (in_disc.mp hp))
    (fun _ _ hp hq => h.paired (in_disc.mp hp) (in_disc.mp hq)) h.input_jets
    (ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun v =>
      h.ready (p := p) (s := .tangent v) (in_disc.mp hp) trivial)

namespace Run

variable (h : a.Run r b t)
include h

theorem origin : Ev (a.arc.fn 0 = a.d.u ∧ a.d.Rested a.d.active (a.wake 0)) :=
  (h.atCue _ (cue_zero e h.radius)).grounded h.ground

theorem lance (hp : CueIn r p) (hs : s.Safe) :
    Ev (a.d.Slope (keepLevel b) (a.input.fn p) (a.arc.fn p) (hit a.input p s) (hit a.arc p s)) := by
  simp only [arc_hit]
  exact ((h.atCue _ hp).slope.and (h.ready hp hs)).mono fun ⟨hx, hr⟩ => hx _ hr

theorem echo_lance (hp : CueIn r p) (hs : s.Safe) :
    Ev (∀ τ, hit a.arc p s (τ + a.d.P) = hit a.arc p (spinBy t s) τ) := by
  filter_upwards [(h.atCue _ hp).shift, h.ready hp hs, h.shift hp hs] with _ hx hr he τ
  rw [arc_hit, arc_hit, ← he]
  exact congrFun (hx _ hr).symm τ

theorem lance_poly (hp : CueIn r p) (hs : s.Fair) :
    hit a.arc p s ≲g[pulse.poly, Iso (keepLevel b) univ] 1 := by
  simp only [arc_hit]
  exact (h.atCue _ hp).slope_poly _ (h.ready hp hs.safe) (h.hit_poly hp hs)

theorem wake_twin (hp : CueIn r p) {s : Sting e} (hs : s.Good) :
    a.d.Twin pulse a.d.active a.n (a.dial.fn p, a.arc.fn p) (a.wake p)
      ((a.input.grad p s).1, a.arc.grad p s) (a.col.grad p s) := by
  simp only [arc_grad]
  refine (h.atCue _ hp).twin _ _ ?_ (h.grad_col hp hs) ?_ (h.twin p hp s hs)
  · simp only [← hit_point]
    exact h.ready hp (fair hs).safe
  · simp only [← hit_point, input_hit, dial_hit]
    exact .of_forall trivial

end Run
end Vessel

/-! ## Reading the WKB certificates

For glint estimates we need little-o not just big-O on
amplitude or phase increments: for a variation the phase
increment costs a factor of K. The resulting fast field
difference pays essentially

  δ × (amplitude size) × (phase variation size).

Since both sizes have square-root modulation bounds, at least
one little, this is acceptable.
-/

section
omit [Keys] [Album.Base]

structure Light (A : Set Sp) (b : Beam) (n : ℕ) (s : Hy Rep) : Prop where
  shape : Ev (Shape b A s.amp)
  cost : RepCost A n 1 s
  amp : JB (padded A) n (β pulse) s.amp

/-- A certified increment, encoding the field variation f with step δ.
We also use this in the case of a solution relative to the fixed
resting background, with δ=1. -/
structure Hue (A : Set Sp) (b : Beam) (n : ℕ)
    (δ : Hy ℝ) (s s' : Hy Rep) (c f : Hy TenField) : Prop where
  open_zone : IsOpen A
  continuous (x : Sp) (hx : x ∈ A) : ContinuousAt b.ρ x
  high : 1 ≤ n
  pos : Ev (δ ∈ Ioc (0 : ℝ) 1)
  start : Light A b n s
  column : JB A n 1 c
  leads : Leads pulse A n δ c (s'-s)
  shape : Ev (Shape b A (s'-s).amp)
  error : JB A n (δ * pulse.K⁻¹)
    (δ • f - (s'.eval pulse.K - s.eval pulse.K))

variable {A A' : Set Sp} {b : Beam} {n m : ℕ}
  {δ : Hy ℝ} {s s' : Hy Rep} {c f g : Hy TenField}

namespace Hue

variable (h : Hue A b n δ s s' c f)
include h

theorem cost : RepCost A n (β pulse) (s'-s) := by
  have hd : δ ≲ 1 := .of_le (h.pos.mono fun h => h.1.le) (h.pos.mono (·.2))
  exact (h.leads.cost h.column).mono (by ugrow [hd])

theorem light : Light A b n s' where
  shape := by
    filter_upwards [h.shape, h.start.shape] with _ he hh
    have : Shape b A (s'.amp - s.amp + s.amp) := he.add hh
    rwa [sub_add_cancel] at this
  cost := h.cost.of_diff h.start.cost (β_tiny pulse).bound
  amp := by
    have : JB (padded A) n (β pulse) (s'.amp - s.amp + s.amp) := h.cost.amp.add h.start.amp
    simpa only [sub_add_cancel] using this

/-- We group together the slow part and the tiny evaluation error,
so that what remains vanishes even before estimating, off the beam. -/
def fast (s : Rep) (K : ℝ) := s.eval K - s.g

def flash (s s' : Hy Rep) : Hy TenField := fast s' pulse.K - fast s pulse.K

theorem glint : Glint A b n (f - pulse.σ • c) := by
  obtain ⟨a, hlo, hhi, hcost, hslow⟩ := h.leads.pay h.column
  let B : Hy ℝ := β pulse * a
  have hg : JB A n B (δ • (f - pulse.σ • c) - flash s s') := by
    have hh : δ * pulse.K⁻¹ ≲ B := by
      unfold B
      ugrow [β_sq pulse, β_low pulse, β_tiny pulse, hlo]
    refine ((h.error.mono hh).add hslow).congr (.of_forall ?_)
    intro
    change _ + (s'.g - s.g - _) = _ - (fast s' _ - fast s _)
    rw [smul_sub, smul_smul]
    unfold fast
    abel
  have hfast : JB A 0 B (flash s s') := by
    intro x hx
    have hflash := (h.light.cost.lower n.zero_le).diff_fast (one_le_K pulse)
      (h.start.cost.lower n.zero_le) (h.start.amp.lower h.high)
      (hcost.lower n.zero_le) (c := B) (by unfold B; ugrow [Kinv_β pulse]) .rfl hx
    refine ((hflash.to_jet (one_le_K pulse)).relax ?_).congr ?_
    · simp only [pow_zero, one_mul]; exact .rfl
    · exact .of_forall (Filter.Eventually.of_forall fun _ => sub_sub_sub_comm ..)
  have hn := h.pos.mono fun h => h.1.ne'
  have small : δ⁻¹ * B ≺₀ pulse.σ := by
    unfold B; ugrow [hn, β_sq pulse, hhi]
  have finish {j U} (hx : JB U j B (δ • (f - pulse.σ • c))) :
      Little U j pulse.σ (f - pulse.σ • c) :=
    ((hx.const_smul .rfl).congr (hn.mono fun h => inv_smul_smul₀ h _)).little small
  constructor
  · exact finish (((hg.lower n.zero_le).add hfast).congr (.of_forall (sub_add_cancel ..)))
  · apply finish
    intro x hx
    refine (hg _ (hx.mono (·.1))).congr ?_
    filter_upwards [hx, h.light.shape, h.start.shape] with _ hx hr hs
    filter_upwards [h.open_zone.eventually_mem hx.1,
      (h.continuous _ hx.1).eventually (lt_mem_nhds hx.2)] with y hy hb
    have off {v : Rep} (hv : Shape b A v.amp) : fast v pulse.K y = 0 := by
      rw [fast, Rep.eval, add_sub_cancel_left]
      change pulse.K⁻¹ • v.amp (y, _) = 0
      rw [hv.support y hy hb, smul_zero]
    simp only [Pi.sub_apply, flash, off hr, off hs, sub_zero]

end Hue

theorem small_power {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {f : Hy (E → Ten ℝ)}
    (h : AtCost n (β pulse) f x) :
    jnorm n f x ≺[pulse.sub] 1 := by
  ugrow [Budget.bound_base.mp h.bound, β_sub pulse]

theorem Hue.haze (h : Hue A b n 1 s s' c f) (hm : m ≤ n) : Haze A m f := by
  let g : Hy TenField := f - Hue.flash s s'
  have hg : JB A n (β pulse) g := by
    have he := h.error.mono (b := β pulse) (by ugrow [Kinv_β pulse])
    refine (he.add h.cost.g).congr (.of_forall ?_)
    intro
    change _ + (s'.g - s.g) = _
    unfold g Hue.flash Hue.fast
    rw [one_smul]
    abel
  have hf (x : Hy Sp) (hx : Ev (x ∈ A)) :
      SharpAt pulse.K n (pulse.K⁻¹ * β pulse) (f-g) x := by
    simp only [g, sub_sub_cancel]
    exact (h.light.cost.fast (one_le_K pulse) h.light.amp hx).sub
      (h.start.cost.fast (one_le_K pulse) h.start.amp hx)
  refine ⟨fun x hx => ?_, g, fun x hx => ?_⟩
  · have hu := (((hf x hx).lower h.high).two_speed (one_le_K pulse)
      ((hg.lower h.high) x hx) (by ugrow [one_le_K pulse])).1
    exact ⟨by simpa only [Nat.cast_one] using hu.cd, small_power hu⟩
  · have hh := (hf x hx).lower hm
    have hi := hg.lower hm x hx
    refine ⟨?_, small_power hi, ?_⟩
    · filter_upwards [(hh.to_jet (one_le_K pulse)).cd, hi.cd] with _ hu hv
      exact ⟨by simpa only [Pi.sub_apply, sub_add_cancel] using hu.add hv, hv⟩
    · ugrow [Budget.bound_base.mp hh.bound, β_sub pulse, one_le_K pulse]

theorem rest_eval (b : Beam) (u : TenField) (K : ℝ) :
    (rest b u).eval K = u := by
  change u + K⁻¹ • (0 : TenField) = u
  rw [smul_zero, add_zero]

theorem dawn {d : Deck} {q l} (hd : d.Firm q l) (hn : n < q) :
    Light d.active d.beam n d.blank.1 := by
  have folds := hd.folds_active
  exact ⟨.of_forall Shape.zero, ⟨(folds.bound (jump_periodic hd.base_per) fun x _ =>
    hd.cd_base hn x).restrict subset_closure, .zero, (folds.bound hd.rays.per_φ fun x hx =>
    (hd.rays.cd_φ x hx).of_le (by exact_mod_cast hn.le)).restrict subset_closure⟩, .zero⟩

theorem one_power (hn : 1 ≤ n) : (pulse.K ^ n)⁻¹ ≲ pulse.K⁻¹ := by
  simpa only [pow_one] using Kpow_inv_le pulse hn

theorem less_eq {v w z : Hy ℝ} (h : v ≺[pulse.sub] z) (he : Ev (v = w)) :
    w ≺[pulse.sub] z := by ugrow [he, h]

theorem haze_read (h : Haze A n f) (ho : IsOpen A') (hs : A' ⊆ A)
    (he : Ev (EqOn f g A')) : Haze A' n g := by
  have eg (x : Hy Sp) (hx : Ev (x ∈ A')) : Ev (g =ᶠ[𝓝 x] f) :=
    (he.and hx).mono fun ⟨he,hx⟩ => (ho.eventually_mem hx).mono (fun _ hz => (he hz).symm)
  constructor
  · intro x hx
    obtain ⟨hc,hj⟩ := h.one x (hx.mono fun h => hs h)
    exact ⟨(hc.and (eg x hx)).mono fun ⟨hc,he⟩ => hc.congr_of_eventuallyEq he,
      less_eq hj ((eg x hx).mono fun h => jnorm_congr h.symm)⟩
  · obtain ⟨u,hu⟩ := h.split
    refine ⟨u, fun x hx => ?_⟩
    obtain ⟨hc,hj,hf⟩ := hu x (hx.mono fun h => hs h)
    refine ⟨(hc.and (eg x hx)).mono (fun ⟨hc,he⟩ => ⟨hc.1.congr_of_eventuallyEq he, hc.2⟩),
      hj, less_eq hf ?_⟩
    filter_upwards [eg x hx] with _ he
    have t : Filter.Tendsto (fun y => x + pulse.K⁻¹ • y) (𝓝 0) (𝓝 x) := by
      simpa only [Pi.add_apply, smul_zero, add_zero] using!
        ((continuous_const (y := x)).add (continuous_const_smul pulse.K⁻¹)).tendsto 0
    exact jnorm_congr ((he.symm.sub (.refl ..)).comp_tendsto t)

theorem glint_read (h : Glint A b n f) (hm : m ≤ n) (ho : IsOpen A') (hs : A' ⊆ A)
    (he : Ev (EqOn f g A')) : Glint A' b m g := by
  have transfer {U U' : Set Sp} {n} (hx : Little U n pulse.σ f) (hs : U' ⊆ U)
      (ha : U' ⊆ A') : Little U' n pulse.σ g := by
    obtain ⟨c,hc,hf⟩ := hx.choose_bound
    refine JB.little ?_ hc
    intro x hx
    refine (hf x (hx.mono fun h => hs h)).congr ?_
    exact (hx.and he).mono fun ⟨hx, he⟩ => (ho.eventually_mem (ha hx)).mono fun _ hz => (he hz).symm
  exact ⟨transfer h.low hs Subset.rfl,
    transfer (h.off.lower hm) (fun _ h => ⟨hs h.1,h.2⟩) (fun _ h => h.1)⟩

theorem fuel_le (n : ℕ) : n ≤ fuel n := by unfold fuel W; omega

end

namespace Vessel.Run

variable [Procedure] {a : Vessel e} {t : Tack} {b : ℕ}
  {p : Hy (Cue e)} {s : Sting e}
  (h : a.Run r b t)
include h

theorem high : 1 ≤ a.n := le_trans (by unfold W; decide) h.equip.1

theorem day (hp : CueIn r p) :
    Hue a.d.active a.d.beam a.n 1 a.d.blank.1 (a.wake p) (a.col.fn p).2.uncurry
      (a.arc.fn p - a.d.u).uncurry := by
  have le := fuel_le a.n
  have hi := h.high
  have cert := (h.atCue p hp).cert
  refine ⟨h.firm.open_active,
    fun x hx => (h.firm.rays.cd_ρ x (subset_closure hx)).continuousAt,
    hi, .of_forall ⟨one_pos, le_rfl⟩, dawn h.firm (by omega),
    (h.column hp).bound.lower le, cert.leads, cert.shape, ?_⟩
  refine (cert.eval.mono (Bound.mul .rfl (one_power hi))).congr (.of_forall ?_)
  intro
  change _ - 0 = _
  rw [one_smul, sub_zero]
  change _ = _ - (_ - (rest _ _).eval pulse.K)
  rw [rest_eval]
  exact (sub_sub_sub_cancel_right ..).symm

theorem night (hp : CueIn r p) (hs : s.Good) :
    ∃ δ s', Hue a.d.active a.d.beam a.n δ (a.wake p) s'
      (a.col.grad p s).2.uncurry (a.arc.grad p s).uncurry := by
  have hd := h.day hp
  obtain ⟨δ,s',hp',cert⟩ := h.wake_twin hp hs 1 (.of_forall one_pos)
  refine ⟨δ, s', hd.open_zone, hd.continuous, hd.high, hp'.mono (fun h => ⟨h.1,h.2.le⟩), hd.light,
    (h.grad_col hp hs).bound.lower (fuel_le _), cert.leads, cert.shape, ?_⟩
  refine (cert.eval.mono (Bound.mul .rfl (one_power hd.high))).congr (.of_forall ?_)
  intro
  change ((a.arc.fn p).uncurry + δ • (a.arc.grad p s).uncurry - _) - ((a.arc.fn p).uncurry - _) = _
  rw [sub_sub_sub_comm, add_sub_cancel_left]

/-- Reading off leading behavior on a subzone. We allow taking
the output in a new arc that agrees there (e.g. for a canonical
extension). `L` extracts the relevant album field. -/
theorem scope {zone : Set Sp} (ho : IsOpen zone) (hz : zone ⊆ a.d.active)
    (le : e.θ.L - 50 ≤ a.n)
    (base : State) (L : Album e.θ →ₗ[ℝ] State)
    (hb : EqOn a.d.u.uncurry base.uncurry zone)
    (hm : ∀ x, EqOn (a.M x).2.uncurry (L x).uncurry zone)
    (h0 : L (zero e) = base)
    (out : Arc e State)
    (hfn : ∀ p : Hy (Cue e), CueIn r p →
      Ev (EqOn (a.arc.fn p).uncurry (out.fn p).uncurry zone))
    (hgrad : ∀ p : Hy (Cue e), CueIn r p → ∀ s : Sting e, s.Good →
      Ev (EqOn (a.arc.grad p s).uncurry (out.grad p s).uncurry zone)) :
    Eyepatch zone a.d.beam base out (((Album.guide e).pre a.incline).map L) r where
  haze p hp := haze_read ((h.day hp).haze le) ho hz
    ((hfn p hp).mono fun he => fun _ hx => congrArg₂ (· - ·) (he hx) (hb hx))
  fn p hp := by
    refine glint_read (h.day hp).glint le ho hz ?_
    filter_upwards [hfn p hp] with _ he x hx
    let y := beam e (a.incline.fn p)
    change (a.arc.fn p).uncurry x - a.d.u.uncurry x - pulse.σ • (a.M y).2.uncurry x =
      (out.fn p).uncurry x - (L (zero e + pulse.σ • y)).uncurry x
    rw [he hx, hb hx, hm _ hx, map_add, map_smul, h0, sub_sub]
    rfl
  grad p hp s hs := by
    obtain ⟨_, _, hue⟩ := h.night hp hs
    refine glint_read hue.glint le ho hz ?_
    simp only [col, Arc.grad_map, Arc.grad_pre, Album.grad_guide, map_smul]
    filter_upwards [hgrad p hp s hs] with _ he x hx
    exact congrArg₂ (· - ·) (he hx) (congrArg (pulse.σ • ·) (hm _ hx))

end Vessel.Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Next.Sail
