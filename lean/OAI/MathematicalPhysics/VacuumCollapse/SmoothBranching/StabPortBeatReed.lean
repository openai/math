module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatWind
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Mixed-mode gauge

Apply the transport algorithm of `Wind` to bound the relevant dual modes
in Hj.

Given a `Hit`, first choose a gauge near the interaction to solve both
optical graph conditions (the focus gauge). Along each probe in turn,
extend the current local choice and improve the Ricci estimates by
successive trimming of pure gauge. Do not require these extended choices
to be globally compatible! But near the interaction, each only changes the
current gauge at certain corners (`Mask` support), so the results compose.
Then trim again to handle the mixed mode and extend along the remaining
testing arc; see `Hit.tune`.

In preparation for the test, we also develop here the geometry along
the arc (`Arc.pitch`: phase difference quotient) and a retraction trick
to pass from the resonance sheet to paths contained in it.

In the application we use the chamber metric pair `(g,w)` with transport
and arc tests, whereas the pair rescaled to physical metric units (i.e.
multiply both fields by `scale`) is used here with the Ricci symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Stab.Port.Beat
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology
open Ultra Distr EAlg
open Generic (K K_poly poly step step_tiny)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open scoped FastMeasure Probes

open WJ Wind
open scoped Wind.Speed

local notation "X" => V 4
local notation "G" => Ten ℝ

variable {g : Bichar.Met} {a : Shade} {γ : Hy (Grid Shade)} {x : V 4} {z : Sky}
  {ψ φ : Phases} {i : Bool} {j : Option Bool}

/-! ## Equations -/

lemma Shade.Vacuum.wind_regular (h : a.Vacuum x) :
    Regular (j2 (phys a.g) x) :=
  h.det

lemma Shade.Vacuum.wind [UIdx] (h : a.Vacuum x) :
    (fun t => A (short (phys a.g) t) (short (scaled a.w) t)) =ᵈ[x] 0 := by
  have u := h.sm_phys.beat_post h.wind_regular.undo
  apply ((h.linear.beat_zero u).beat_smul (Sm.const (K⁻¹ ^ 2))).congr_sub
  filter_upwards [h.eventually, h.zero] with t ht e _
  rw [short, short, A_shrink ht.wind_regular, A_apply ht.wind_regular, e, map_zero, add_zero,
    Pi.zero_apply, Pi.smul_apply', Pi.smul_apply', Pi.zero_apply, smul_zero]
  rfl

lemma Shade.Good.wind_remove [GaugeAPI] (ha : a.Good z)
    {k : X → X} (hk : Sm k z.1) (hn : k z.1 ≠ 0) (hy : a.y =ᵈ[z] 0) :
    (fun t => remove (phys a.g t) (k t) (scaled a.w t)) =ᵈ[z.1] 0 := by
  have r := sm_remove ha.vacuum.sm_phys hk ha.vacuum.det hn
  apply (((GaugeAPI.conformal ha hy).beat_smul sm_scale).clm_apply r).congr_sub
  filter_upwards [ha.vacuum.eventually, hk.beat_cont.eventually_ne hn] with t ht h _
  rw [Pi.smul_apply', Pi.smul_apply', smul_comm (scale t) (tracePart ..), map_smul _ (tracePart ..)]
  change _ = _ - (_ : ℝ) • remove _ _ (phys a.g t)
  rw [remove_self ht.det h, smul_zero]
  rfl

/-! ## Interfaces to profiles -/

def tones (φ : Phases) (t : X) (i : Bool) := φ i t

lemma carrier_tones (φ : Phases) (j) :
    carrier (tones φ) j = frequency φ j := by
  cases j <;> rfl

def cxTen : Cx G ≃L[ℝ] Ten ℂ :=
  (cxVec.restrictScalars ℝ).toContinuousLinearEquiv

lemma profileG_eq [UIdx] (φ : Phases) (j) (f : Grid Bichar.Met) (x : X) :
    profileG φ j f x = cxTen (mode (tones φ x) j (fun b c => ten (f b c x))) := by
  change _ = cxVec _
  rw [mode_vector]
  cases j <;> rfl

lemma sliced_ten {g : Mat 4 4} (hs : Sliced g) : mat (ten g) = g :=
  (mat_ten _).trans (symmMat_of_isSymm hs.isSymm)

lemma Fine.colored (h : Fine γ z) (hb : Ev (Grid.base γ = a))
    (hp : ∀ k, Through j k → CB .base (profileG φ k (metrics γ)) z.1 1) :
    Colored (tones φ) j (metrics γ) a.g z.1 := by
  have ht : Colored (tones φ) j (fun b c t => ten (metrics γ b c t))
      (fun t => ten (a.g t)) z.1 := by
    refine ⟨(h.rooted hb).clm ten, fun k hk => ?_⟩
    apply ((hp k hk).clm cxTen.symm.toContinuousLinearMap).congr
    refine fun _ _ => .of_forall ?_
    intro
    rw [profileG_eq]
    exact (cxTen.symm_apply_apply _).symm
  refine ⟨h.rooted hb, fun k hk => ((ht.clm mat).mode_bound k hk).congr fun t hn => ?_⟩
  filter_upwards [h.good.ev (hn.prodMk (.const z.2))] with _ hg
  exact congrArg (mode _ _) (funext fun b => funext fun c => (sliced_ten (hg b c).slice).symm)

lemma Through.of_some (h : Through (some i) j) : j = some i := by
  simpa [Through] using h

lemma sm_signed (h : Sm (ψ i) x) : Sm (signed ψ i) x := by
  cases i
  · exact h
  · exact h.neg

lemma tint_single (h : Sm (ψ i) x) : Tint (tones (signed ψ)) (some i) x := by
  intro j hj
  rw [hj.of_some]
  exact sm_signed h

lemma sm_frequency (h : ∀ i, Sm (ψ i) x) (j) : Sm (frequency ψ j) x := by
  cases j
  · exact (h _).add (h _)
  · exact h _

lemma tint_tones (h : ∀ i, Sm (ψ i) x) (j) : Tint (tones ψ) j x := by
  intro k _
  rw [carrier_tones]
  exact sm_frequency h k

lemma frequency_diff (ψ : Phases) :
    frequency (signed ψ) none = diff ψ :=
  funext fun _ => (sub_eq_add_neg ..).symm

lemma tones_congr (h : ∀ i, φ i =ᶠ[𝓝 x] ψ i) : tones φ =ᶠ[𝓝 x] tones ψ :=
  (eventually_all.mpr h).mono fun _ p => funext p

lemma frequency_congr (h : ∀ i, φ i =ᶠ[𝓝 x] ψ i) (j) :
    frequency φ j =ᶠ[𝓝 x] frequency ψ j := by
  cases j
  · exact (h false).add (h true)
  · exact h _

lemma profileG_congr {f : Hy (Grid Bichar.Met)} (h : ∀ i, φ i =ᶠ[𝓝 x] ψ i)
    (hf : CB .base (profileG φ j f) x 1) : CB .base (profileG ψ j f) x 1 :=
  hf.congr fun _ hn => (hn.ev (frequency_congr h j)).mono
    (by intro _ e; rw [profileG, profileG, e])

/-! ## Choosing notes -/

variable {T S : Turn}

/-- Physical dual field. -/
def duals [UIdx] (γ : Grid Shade) (T : Turn) : Grid (Sq (X → G)) :=
  fun b c => scaled (T.act γ b c).w

def reed (a : Shade) (γ : Hy (Grid Shade)) (ψ : Phases)
    (j : Option Bool) (T : Turn) : Note where
  tone := tones (signed ψ)
  key := j
  f := phys a.g
  w := scaled (T.apply a).w
  tiles := fun b c => phys (γ b c).g
  shade := duals γ T

local notation "N" => reed a γ ψ

def Turn.Low (T : Turn) (γ : Hy (Grid Shade)) (ψ : Phases) (j : Option Bool) (x : X) : Prop :=
  ∀ τ, DB .base (sound (tones (signed ψ)) j (duals γ T) τ) x 1

lemma Turn.Low.like (h : T.Low γ ψ j x) (e : T.Like S x) :
    S.Low γ ψ j x := by
  intro τ
  apply (h τ).congr
  intro t ht
  filter_upwards [e.w (γ:=γ) ht] with _ p _
  simp only [sound, modeD, duals, scaled, p _ _ trivial]

lemma Turn.Low.retain (h : T.Low γ ψ (some i) x)
    (e : T.Agree S x (Mask j)) (hi : some i ≠ j) :
    S.Low γ ψ (some i) x := by
  intro τ
  apply (h τ).congr
  intro t ht
  filter_upwards [e.w (γ:=γ) ht] with _ p _
  refine DFunLike.congr_fun (mask_mode _ ?_ i hi) τ
  intro b c hm
  rw [duals, duals, scaled, scaled, p b c hm]

lemma tuned [Calculus] [GaugeAPI]
    (hb : Ev (Grid.base γ = a)) (hf : Fine γ z) (ht : T.At z.1)
    (hs : Tint (tones (signed ψ)) j z.1) (hn : (N j T).cov z.1 ≠ 0)
    (hp : ∀ k, Through j k → CB .base (profileG (signed ψ) k (metrics γ)) z.1 1)
    (hl : j = none → ∀ i, T.Low γ ψ (some i) z.1) :
    (N j T).Tuned z.1 where
  fair :=
    let v := (hf.base hb).vacuum
    ⟨v.sm_phys, hs _ (.refl _), v.det, hn⟩
  tint := hs
  wave :=
    ((Colored.const sm_scale.cnear).prodMk ((hf.colored hb hp).clm ten)).map hs
      (sm_fst.smul sm_snd)
  weak := (ht.good (hf.base hb)).vacuum.weak_scaled
  mild := (ht.fine hb hf).mild_w.smul sm_scale
  base_f := hb.mono fun e => congrArg (fun q : Shade => phys q.g) e
  base_w := (T.base hb).mono fun e => congrArg (fun q : Shade => scaled q.w) e
  equation b c := .of_ev fun _ h =>
    ((ht.fine hb hf).good.ev (h.prodMk (.const z.2))).mono fun p => (p b c).vacuum.wind
  lower := hl

lemma central_low [Calculus] [GaugeAPI]
    (hb : Ev (Grid.base γ = a)) (hf : Fine γ z) (ht : T.At z.1) (hc : T.Center γ z)
    (h : (N j T).Solo z.1) :
    T.Low γ ψ j z.1 := by
  apply h.central
  intro b c
  apply HSame.of_ev
  intro t hn
  have nz := hn.prodMk (.const z.2)
  filter_upwards [hn.ev h.fair.eventually, (ht.fine hb hf).good.ev nz, Nearby.ev hc nz]
    with _ p q r
  exact (q b c).wind_remove p.sm_k p.gradient (r b c)

lemma after (ht : T.At x) (h : (N j T).Tuned x) :
    (N j T).After (N j (T + (N j T).kick)) x where
  tone := rfl
  key := rfl
  shade := by
    intro t hn
    filter_upwards [ht.mild.ev_weak hn, h.kick_at.mild.ev_weak hn] with _ p q _ b c
    change scaled (subGauge _ _).w t = scaled (subGauge _ _).w t - _
    rw [scaled_subGauge, scaled_subGauge, scaled_gauge, scaled_gauge,
      Pi.sub_apply, Pi.sub_apply]
    change _ - lie _ (j1 (T.disc b c + (N j T).kick.disc b c) t) = _
    rw [j1_add (p b c).reps.sm.diff (q b c).reps.sm.diff, lie_add, sub_add_eq_sub_sub]
    rfl

/-! ## Rescaling the symbols -/

lemma inv_phys (hs : Sliced (g x)) :
    (mat (phys g x))⁻¹ = (scale x)⁻¹ • (g x)⁻¹ := by
  rw [phys, scaled, map_smul, sliced_ten hs, mat_inv_real_smul]

lemma quad_phys (hs : Sliced (g x)) (k) :
    quadChar (phys g x) k = (scale x)⁻¹ * bil (g x)⁻¹ k k := by
  rw [quadChar, inv_phys hs, Matrix.smul_mulVec, dotProduct_smul]
  rfl

def signOf (i : Bool) : ℝ := if i then -1 else 1

lemma grad_signed :
    grad (signed ψ i) x = signOf i • grad (ψ i) x := by
  cases i
  · exact (one_smul ..).symm
  · change grad (-(ψ _)) _ = (-1:ℝ) • _
    rw [neg_one_smul]
    exact funext fun _ => pd_neg

lemma nz_signOf (i) : signOf i ≠ 0 := by cases i <;> simp [signOf]

def ratio (i : Bool) (x : X) := (scale x)⁻¹ * signOf i

def pv (g : Bichar.Met) (ψ : Phases) (i : Bool) (x : X) :=
  ell (phys g x) (grad (signed ψ i) x)

namespace Station
variable (h : Station a (ψ i) x)
include h

lemma nz_grad : grad (signed ψ i) x ≠ 0 := by
  rw [grad_signed]
  exact smul_ne_zero (nz_signOf i) h.eik.here.ne

lemma quad : quadChar (phys a.g x) (grad (signed ψ i) x) = 0 := by
  rw [quad_phys h.slice, grad_signed, bil_smul_smul, h.eik.here.null, mul_zero, mul_zero]

lemma pv_eq : pv a.g ψ i x = ratio i x • (a.g x)⁻¹ *ᵥ grad (ψ i) x := by
  rw [pv, ell, inv_phys h.slice, Matrix.smul_mulVec, grad_signed, Matrix.mulVec_smul, smul_smul]
  rfl

lemma nz_pv : pv a.g ψ i x 0 ≠ 0 := by
  rw [h.pv_eq, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (scale_pos _).ne') (nz_signOf i)) h.eik.here.neg.ne

lemma tangent :
    ((graph (ψ i) x).rayGen a.g).1 = (pv a.g ψ i x 0)⁻¹ • pv a.g ψ i x := by
  have e := Sky.nullVec_eq h.good.slice h.good.ne
  rw [Sky.nullVec, h.cov, Pi.neg_apply, neg_smul] at e
  refine ((inv_smul_smul₀ h.nz_pv _).symm.trans (congrArg _ ?_))
  rw [h.pv_eq, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact congrArg _ (neg_injective e.symm)

lemma kill [GaugeAPI] (ht : T.At x) (hg : T.Graph a (ψ i) x) :
    (fun t => bil (mat (scaled (T.apply a).w t)) (pv a.g ψ i t) (pv a.g ψ i t)) =ᵈ[x] 0 := by
  have r : Sm (ratio i) x := (sm_scale.beat_inv (scale_pos _).ne').smul (Sm.const _)
  apply ((hg.kill h.good h.clear h.eik ht).beat_smul
    (r.smul (r.smul sm_scale))).congr_sub
  filter_upwards [h.eventually] with _ s _
  simp only [Pi.smul_apply', Pi.zero_apply, smul_zero, sub_zero]
  rw [s.pv_eq, bil_smul_left, bil_smul_right, scaled, map_smul]
  simp only [bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]

end Station

/-! ## Single probe -/

lemma Lives.sky {s} (h : Lives g s z) : z.LivesFor g s := h

lemma NoteBound_mono {n : Note} {r s : Hy ℝ} (h : n.Bound x r) (hrs : r ≲[.base] s) :
    n.Bound x s :=
  fun τ => (h τ).mono hrs

namespace Segment

variable {b : ℝ}
  (h : Segment a γ ψ x i b) (hb : Ev (Grid.base γ = a))
include h

local notation "c" => road a.g (ψ i) x

lemma deriv {s} (hs : s ∈ uIcc 0 b) :
    HasDerivAt c ((pv a.g ψ i (c s) 0)⁻¹ • pv a.g ψ i (c s)) s := by
  rw [← (h.station hs).tangent, road, (h.during s hs).2.2.1]
  exact (h.lives.sky.sub hs).deriv.fst

lemma compact : IsCompact (c '' uIcc 0 b) :=
  isCompact_uIcc.image_of_continuousOn
    (fun _ hs => (h.deriv hs).continuousAt.continuousWithinAt)

variable [Calculus] [GaugeAPI]
include hb

local notation "n" => reed a γ ψ (some i)

lemma solo (ht : Guides a (ψ i) x b T) {s} (hs : s ∈ uIcc 0 b) :
    (n T).Solo (c s) := by
  have st := h.station hs
  obtain ⟨at',g⟩ := ht s hs
  obtain ⟨l,-,-,p⟩ := h.during s hs
  refine ⟨?_, ⟨i,rfl⟩, st.eventually.mono (fun _ q => q.quad), st.kill at' g⟩
  exact tuned hb l.fine at' (tint_single st.eik.sm) st.nz_grad
    (fun k hk => by rwa [hk.of_some]) (by simp)

variable [Transport]

lemma play (ht : Guides a (ψ i) x b T) (endpt : (n T).Bound (c b) 1) :
    ∃ S : Turn, S.At x ∧ S.Agree T x (Mask (some i)) ∧ S.Low γ ψ (some i) x := by
  have seed : ∃ k, ∀ s ∈ uIcc 0 b, (n T).Bound (c s) (rate k) := by
    obtain ⟨k,hk⟩ := Note.rate_compact («n» := n T) h.compact
      (by rintro _ ⟨s,hs,rfl⟩; exact (h.solo hb ht hs).toTuned)
    exact ⟨k,fun s hs => hk _ ⟨s,hs,rfl⟩⟩
  obtain ⟨k,hk⟩ := seed
  induction k generalizing T with
  | zero =>
    have w := hk 0 left_mem_uIcc
    rw [road_zero] at w
    exact ⟨T, ht.start.1, .refl, w⟩
  | succ k ih =>
    let S := T + (n T).kick
    have t s (hs : s ∈ uIcc 0 b) := (h.solo hb ht hs).toTuned
    have e y : S.Agree T y (Mask (some i)) := (n T).kick_agree.add_left
    have g : Guides a (ψ i) x b S :=
      fun s hs => ⟨(ht s hs).1.add (t s hs).kick_at, (ht s hs).2.congr (e _).symm .base⟩
    have af s hs : (n T).After (n S) (c s) := after (ht s hs).1 (t s hs)
    have w : (n S).Bound (c b) 1 :=
      (af _ right_mem_uIcc).keep (t _ right_mem_uIcc) (.refl _) endpt
    have prop : ∀ s ∈ uIcc 0 b, (n S).Bound (c s) (rate k) :=
      Note.propagate isPreconnected_uIcc (fun _ => h.solo hb g)
        (fun y => ((n S).l y 0)⁻¹)
        (fun s hs => ((t s hs).fair.sm_ell.beat_pi 0).beat_inv (h.station hs).nz_pv)
        (fun _ => h.deriv) (rate_ge k)
        (fun s hs => (af s hs).keep (t s hs) (rate_ge (k+1)) (hk s hs))
        (fun s hs => (af s hs).trim (t s hs) (rate_ge k) (hk s hs))
        right_mem_uIcc (NoteBound_mono w (rate_ge k))
    obtain ⟨R,aR,eR,lR⟩ := ih g w prop
    exact ⟨R,aR,eR.trans (e x),lR⟩

lemma tune (ht : T.At x) (hg : T.Graph a (ψ i) x) :
    ∃ S : Turn, S.At x ∧ S.Agree T x (Mask (some i)) ∧ S.Low γ ψ (some i) x := by
  obtain ⟨S,g,e,center⟩ := h.extend hb ht hg
  have w := central_low hb (h.during b right_mem_uIcc).1.fine
    (g b right_mem_uIcc).1 center (h.solo hb g right_mem_uIcc)
  obtain ⟨R,aR,eR,lR⟩ := h.play hb g w
  exact ⟨R,aR,eR.trans e.weaken,lR⟩

end Segment

/-! ## Mixed mode -/

variable {c r : ℝ}

namespace Hit
variable (h : Hit a γ ψ z c r)
include h

lemma quad :
    quadChar ((N none T).f z.1) ((N none T).cov z.1) ≠ 0 := by
  change quadChar (phys a.g _) (grad (carrier (tones (signed ψ)) none) _) ≠ 0
  rw [quad_phys h.slice, carrier_tones, frequency_diff]
  exact mul_ne_zero (inv_ne_zero (scale_pos _).ne') h.spacelike.ne'

lemma profilesG (j) : CB .base (profileG (signed ψ) j (metrics γ)) z.1 1 := by
  obtain ⟨_,e,p⟩ := h.packets
  apply profileG_congr e
  simpa using p.boundedG 0 h.zero j

variable [Calculus] [GaugeAPI]

lemma mixed (ht : T.At z.1) (hl : ∀ i, T.Low γ ψ (some i) z.1) :
    (N none T).Tuned z.1 := by
  apply tuned h.base h.lit.fine ht (tint_tones (fun i => sm_signed (h.phases i)) _) _
    (fun k _ => h.profilesG k) (fun _ => hl)
  intro e
  apply h.quad (T := T)
  rw [e, quadChar, zero_dotProduct]

lemma duet [Transport] :
    ∃ T, Focus a ψ z T ∧ ∀ i, T.Low γ ψ (some i) z.1 := by
  obtain ⟨T,f⟩ := h.focus
  obtain ⟨_,p⟩ := h.probe false
  obtain ⟨R,aR,eR,lR⟩ := p.tune h.base f.here (f.graph false)
  have fR := f.congr aR eR.symm .base
  obtain ⟨_,q⟩ := h.probe true
  obtain ⟨S,aS,eS,lS⟩ := q.tune h.base fR.here (fR.graph true)
  refine ⟨S, fR.congr aS eS.symm .base, ?_⟩
  rintro (_|_)
  · exact lR.retain eS.symm (by decide)
  · exact lS

lemma all_low [Transport] :
    ∃ T, Focus a ψ z T ∧ ∀ j, T.Low γ ψ j z.1 := by
  obtain ⟨T,f,l⟩ := h.duet
  obtain ⟨k,w⟩ := (h.mixed f.here l).rate
  induction k generalizing T with
  | zero =>
    refine ⟨T,f,?_⟩
    rintro (_|i)
    · exact w
    · exact l i
  | succ k ih =>
    let S := T + (N none T).kick
    have e : S.Agree T z.1 (Mask none) := (N none T).kick_agree.add_left
    have t := h.mixed f.here l
    have s : S.At z.1 := f.here.add t.kick_at
    have ls i := (l i).retain e.symm (by simp)
    have af := after f.here t
    exact ih S (f.congr s e.symm .base) ls
      ((h.mixed s ls).nonchar (rate_ge k) (af.keep t (rate_ge (k+1)) w)
        h.quad (af.trim t (rate_ge k) w))

end Hit

/-! ## Setting up the testing arc

Intermediate goal for establishing `HitAPI`: show that for a `Movement`
satisfying `Ready`, we have `Silence`. Geometry recorded in `Arc`.
-/

/-- The ray on which we test a beat of phase Φ. -/
structure Arc where
  g : Bichar.Met
  Φ : X → ℝ
  z : Sky
  c : ℝ
  r : ℝ

namespace Arc
variable (d : Arc)

abbrev interval : Set ℝ := uIcc d.c d.r
abbrev track (s : ℝ) := flow d.g s d.z
abbrev rate := speed d.g d.Φ

structure Ringing : Prop where
  between : 0 ∈ uIoo d.c d.r
  life {s : ℝ} : s ∈ d.interval → Lives d.g s d.z
  smooth {s : ℝ} : s ∈ d.interval → Sm d.g (d.track s).1
  phase {s : ℝ} : s ∈ d.interval → Sm d.Φ (d.track s).1
  resonance : d.rate d.z = 0
  vertical : VerticalTest d.rate d.z
  far {s : ℝ} : s ∈ d.interval → s ≠ 0 →
    VerticalTest (fun w => d.Φ (flow d.g (-s) w).1) (d.track s)

/-- Test path in the sheet. -/
structure Path (f : ℝ → Sky) (b : ℝ) : Prop where
  through : f b = d.z
  sm : Sm f b
  sheet : ∀ᶠ t in 𝓝 b, d.rate (f t) = 0
  crosses : ∀ k : X, bil (d.g d.z.1)⁻¹ k k = 0 → k ⬝ᵥ (fderiv ℝ f b 1).1 = 0 → k = 0

@[simp] lemma track_zero : d.track 0 = d.z := flow_zero
lemma Ringing.zero {d} (h : Ringing d) : 0 ∈ d.interval := uIoo_subset_uIcc_self h.between

end Arc

def Quiet (γ : Hy (Grid Shade)) (z : Sky) : Prop :=
  Nearby z (fun t => ∀ i j, (γ i j).y =ᵈ[t] 0)

/-- Gauged configuration. -/
structure Movement where
  a : Shade
  γ : Hy (Grid Shade)
  φ : Phases
  z : Sky
  c : ℝ
  r : ℝ

namespace Movement
variable (m : Movement)

abbrev Φ := frequency m.φ none
abbrev arc : Arc := ⟨m.a.g, m.Φ, m.z, m.c, m.r⟩

/-- Alternative for the remote endpoint if not quiet. -/
structure Echo : Prop where
  fades : Fades m.a.g m.γ m.z m.r m.Φ
  tiny (i : Bool) : ∃ d : Hy ℝ, d ≺[poly] 1 ∧
    CB poly (profileH 0 (some i) (metrics m.γ)) (m.arc.track m.r) d

structure Ready : Prop where
  arc : m.arc.Ringing
  base : Ev (Grid.base m.γ = m.a)
  fine {s : ℝ} : s ∈ m.arc.interval → Fine m.γ (m.arc.track s)
  profiles : Profiles m.a.g (metrics m.γ) m.φ m.z m.c m.r
  high {s : ℝ} : s ∈ m.arc.interval → High m.a.y (m.arc.track s)
  clear : m.a.Clear m.z
  low (j : Option Bool) : DB .base
    (modeD (tones m.φ) j (fun b c => (m.γ b c).w)) m.z.1 1
  quiet : Quiet m.γ (m.arc.track m.c)
  endpt : Quiet m.γ (m.arc.track m.r) ∨ m.Echo

def Silence : Prop :=
  ∀ (f : ℝ → Sky) (b : ℝ), m.arc.Path f b →
    vdiff m.Φ m.a.y ∘ f =ᵈ[b] 0

end Movement

lemma Turn.Low.db (h : T.Low γ ψ j x) (e : ∀ i, φ i =ᶠ[𝓝 x] signed ψ i) :
    DB .base (modeD (tones φ) j (fun b c => (T.act γ b c).w)) x 1 := by
  refine db_cx.mpr fun τ => ?_
  apply ((h τ).smul (sm_scale.beat_inv (scale_pos _).ne').cb).one_mul.congr
  intro t hn
  filter_upwards [hn.ev (tones_congr e)] with _ p _
  rw [modeD, p, sound, modeD]
  let L : G →L[ℝ] G := scale t • ContinuousLinearMap.id ℝ G
  let w b c := (T.act γ b c).w t
  change _ = (scale t)⁻¹ • mode _ _ (fun b c => L (w b c)) τ
  rw [mode_map_probe]
  exact (inv_smul_smul₀ (scale_pos _).ne' _).symm

section
variable {E : Type} [MeasureTheory.MeasureSpace E]

/-- Complex testing (bilinear convention, as in `Fades`). -/
def cpair (u : Sq (E → ℂ)) (f : E → ℂ) : ℂ :=
  pair u (fun t => ContinuousLinearMap.mul ℝ ℂ (f t))

variable {u v : Sq (E → ℂ)} {f p : E → ℂ}

lemma cpair_congr (h : ∀ [RIdx] t, f t * u t = p t * v t) :
    cpair u f = cpair v p := by
  unfold cpair pair eval
  simp only [ContinuousLinearMap.mul_apply', h]

lemma cpair_test_congr [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s} (ht : Test f s) (h : ∀ [RIdx], EqOn u v s) :
    cpair u f = cpair v f := by
  refine cpair_congr ?_
  intro _ t
  by_cases h' : t ∈ tsupport f
  · rw [h (ht.support h')]
  · rw [image_eq_zero_of_notMem_tsupport h', zero_mul, zero_mul]

end

lemma Lives.continuous {s} (h : Lives g s z) :
    ContinuousAt (flow g s) z :=
  h.sky.diff.continuousAt

lemma Turn.Agree.restore (h : T.Like 0 z.1) :
    ∀ᶠ w in 𝓝 z, ∀ [UIdx] [RIdx] b c, (T.act γ b c).y w = (γ b c).y w :=
  (continuousAt_fst.eventually h).mono fun _ p => by
    intro _ _ _ _
    refine Eq.trans ?_ (Turn.zero_y ..)
    exact Turn.sub_y_congr (p _ _ trivial)

lemma Quiet.act (hq : Quiet γ z) (h : T.Like 0 z.1) :
    Quiet (T.act γ) z := by
  apply Nearby.of_ev
  intro y hy
  filter_upwards [Nearby.ev hq hy, hy.ev (h.restore (γ:=γ)).eventually_nhds] with _ p r b c
  exact Same.trans (.of_eq (r.mono fun _ e => e _ _)) (p b c)

variable {p q : V 4 → ℝ}

lemma Fades.act (hf : Fades g γ z r p) (hl : Lives g r z) (h : T.Like 0 (flow g r z).1)
    (e : q =ᶠ[𝓝 z.1] p) :
    Fades g (T.act γ) z r q := by
  obtain ⟨U,u,f⟩ := hf
  have eq := (continuousAt_fst.eventually e).and (hl.continuous.eventually (h.restore (γ:=γ)))
  refine ⟨_, inter_mem u eq, fun test ht => ?_⟩
  refine Bound.trans_strict (.of_abs_le (.of_forall ?_)) (f test (ht.mono inter_subset_left))
  intro
  apply le_of_eq
  refine congrArg (fun w : ℂ => |‖w‖|) (cpair_test_congr ht ?_)
  intro _ t ht
  simp only [ht.2.1, yBeat, ht.2.2]

lemma speed_congr (e : p =ᶠ[𝓝 z.1] q) : speed g p =ᶠ[𝓝 z] speed g q :=
  (continuousAt_fst.eventually e.eventuallyEq_nhds).mono fun t h => by
    rw [speed, speed, h.fderiv_eq]

lemma VerticalTest.congr {f g : Sky → ℝ} (h : VerticalTest f z)
    (e : f =ᶠ[𝓝 z] g) : VerticalTest g z := by
  rwa [VerticalTest, ← e.fderiv_eq]

lemma Lives.rev {s} (h : Lives g s z) : Lives g (-s) (flow g s z) :=
  h.sky.rev

lemma Lives.back {s} (h : Lives g s z) : flow g (-s) (flow g s z) = z :=
  h.sky.back

lemma Hit.ringing (h : Hit a γ ψ z c r)
    (e : frequency φ none =ᶠ[𝓝 z.1] diff ψ) (hp : Profiles a.g (metrics γ) φ z c r) :
    Arc.Ringing ⟨a.g,frequency φ none,z,c,r⟩ where
  between := h.between
  life hs := (h.during _ hs).1
  smooth hs := (h.during _ hs).2.good.vacuum.sm
  phase hs := sm_frequency (fun i => (hp.phases _ hs i).1) none
  resonance := (speed_congr e).eq_of_nhds.trans h.resonance
  vertical := h.vertical.congr (speed_congr e.symm)
  far hs hn :=
    let k := (h.during _ hs).1
    (h.vertical_far _ hs hn).congr
      (e.symm.comp_tendsto
        (by simpa only [ContinuousAt,k.back] using k.rev.continuous.fst))

/-- Reduction of the resonant identity to the gauged setting. -/
lemma Hit.tune [Calculus] [GaugeAPI] [Transport]
    (result : ∀ m : Movement, m.Ready → m.Silence)
    (h : Hit a γ ψ z c r) : OnPath a ψ z := by
  obtain ⟨S,fs,ls⟩ := h.all_low
  obtain ⟨T,t,e,q,k⟩ := h.extend fs.here
  have f := fs.congr (t _) e.symm trivial
  obtain ⟨φ,u,hp⟩ := h.packets
  have v := frequency_congr u none
  rw [frequency_diff] at v
  let m : Movement := ⟨T.apply a, T.act γ, φ, z, c, r⟩
  have endpt : Quiet m.γ (m.arc.track r) ∨ m.Echo := by
    rcases h.endpoint with r|⟨r,w⟩
    · exact .inl (Quiet.act r k)
    · exact .inr ⟨r.act (h.during _ right_mem_uIcc).1 k v,w⟩
  have ready : m.Ready := {
    arc := h.ringing v hp
    base := T.base h.base
    fine hs := (t _).fine h.base (h.during _ hs).2.fine
    profiles := hp
    high hs := (t _).high (h.during _ hs).2.good (h.during _ hs).2.clear
    clear := f.clear
    low j := ((ls j).like e.symm).db u
    quiet := q
    endpt := endpt }
  apply h.undo f
  intro F b hf sm hs hn
  have hc : Tendsto F (𝓝 b) (𝓝 z) := hf ▸ sm.beat_cont
  have path : m.arc.Path F b := ⟨hf,sm,
    ((speed_congr (g:=a.g) v).comp_tendsto hc).trans hs, hn⟩
  apply (result m ready F b path).congr_sub
  filter_upwards [hc.eventually (continuousAt_fst.eventually v.eventuallyEq_nhds)] with _ p _
  rw [vdiff, verticalOf, ← grad_congr p]
  rfl

/-! ## More about arc geometry -/

variable {s : ℝ}

/-- Joint flow, time variable last. -/
def stream (g : Bichar.Met) (w : Sky × ℝ) := flow g w.2 w.1

namespace Lives
variable (h : Lives g s z)
include h

lemma eventually : ∀ᶠ w : Sky × ℝ in 𝓝 (z,s), Lives g w.2 w.1 := h.sky.eventually

lemma deriv : HasDerivAt (fun r => flow g r z) ((flow g s z).rayGen g) s :=
  h.sky.deriv

lemma surj : Function.Surjective (fderiv ℝ (flow g s) z) := h.sky.surjective

lemma stream_d :
    fderiv ℝ (stream g) (z,s) (0,1) = (flow g s z).rayGen g :=
  ((h.sky.cd1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id s))).unique h.deriv

lemma stream_sm (hc : ∀ u ∈ uIcc 0 s, Sm g (flow g u z).1) :
    Sm (stream g) (z,s) := h.sky.sm hc

end Lives

lemma stream_fixed (h : Sm (stream g) (z,s)) : Sm (flow g s) z :=
  (sm_id.prodMk (Sm.const s)).beat_post h

namespace Arc

/-- Phase slope between two points on a stream. -/
def pitch (d : Arc) (s : ℝ) (w : Sky) : ℝ :=
  if s = 0 then d.rate w else s⁻¹ * (d.Φ (flow d.g s w).1 - d.Φ w.1)

variable {d : Arc} {w : Sky}

@[simp] lemma pitch_zero : d.pitch 0 = d.rate :=
  funext fun _ => ite_eq_left rfl

lemma mul_pitch (d : Arc) (s) (w) :
    s * d.pitch s w = d.Φ (flow d.g s w).1 - d.Φ w.1 := by
  rw [pitch]
  split
  · subst s; simp
  · exact mul_inv_cancel_left₀ ‹_› _

lemma pitch_shift (h : Lives d.g s w) :
    d.pitch s w = d.pitch (-s) (flow d.g s w) := by
  by_cases hs : s = 0
  · subst s; simp
  rw [pitch, pitch, ite_eq_right hs, ite_eq_right (neg_ne_zero.mpr hs), h.back, inv_neg,
    neg_mul, ← mul_neg, neg_sub]

lemma sm_pitch
    (hl : Lives d.g s w)
    (hf : Sm (stream d.g) (w,s))
    (hs : Sm d.Φ w.1)
    (ht : Sm d.Φ (flow d.g s w).1) :
    Sm (fun x : Sky × ℝ => d.pitch x.2 x.1) (w,s) := by
  let f := fun x => d.Φ (stream d.g x).1
  have c : Sm f (w,s) := (hf.beat_post sm_fst).beat_post ht
  by_cases hn : s = 0
  case neg =>
    refine ((sm_snd.beat_inv hn).smul
      (c.sub ((sm_fst.beat_post sm_fst).beat_post hs))).congr ?_
    exact (continuousAt_snd.eventually_ne hn).mono fun x nx => ite_eq_right nx
  subst s
  have p : Sm (fun x : Sky × ℝ => (x,x.1,(0:ℝ))) (w,0) :=
    sm_id.prodMk (sm_fst.prodMk (Sm.const _))
  have r := p.beat_post (sm_chord c)
  refine (r.clm_apply (Sm.const (0,1))).congr ?_
  have e := eventually_chord_apply_sub (x := (w,0)) (y := (w,0))
    (f := f) (by simpa using c.cd.of_le (show 1 ≤ _ from by simp))
  filter_upwards [p.beat_cont.eventually e, hl.eventually, c.eventually,
    hf.beat_cont.fst.eventually ht.eventually] with ⟨y,t⟩ h l u v
  dsimp only at l h ⊢
  by_cases hz : t = 0
  · subst t
    rw [pitch_zero, chord_diag]
    have k := u.diff.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const _ y).prodMk (hasDerivAt_id (0:ℝ)))
    have g : HasDerivAt (fun s => (flow d.g s y).1) _ 0 := l.deriv.fst
    simpa [rate, speed, stream] using
      (v.diff.hasFDerivAt.comp_hasDerivAt 0 g).unique k
  · apply mul_left_cancel₀ hz
    rw [mul_pitch, ← smul_eq_mul, ← map_smul,
      show t • (0,1) = (y,t) - (y,(0:ℝ)) by simp, h]
    simp [f, stream]

namespace Ringing
variable (h : Ringing d)
include h

lemma sm_Φ : Sm d.Φ d.z.1 := by simpa using h.phase h.zero

lemma compact : IsCompact (d.track '' d.interval) :=
  isCompact_uIcc.image_of_continuousOn fun _ hs =>
    (h.life hs).deriv.continuousAt.continuousWithinAt

variable (hs : s ∈ d.interval)
include hs

lemma sm_stream : Sm (stream d.g) (d.z,s) :=
  (h.life hs).stream_sm fun _ hu => h.smooth (uIcc_subset_uIcc h.zero hs hu)

lemma back : flow d.g (-s) (d.track s) = d.z := (h.life hs).back

lemma sm_back : Sm (stream d.g) (d.track s,-s) := by
  refine (h.life hs).rev.stream_sm fun u hu => ?_
  have hu' : s+u ∈ d.interval := by
    apply uIcc_subset_uIcc hs h.zero
    rcases mem_uIcc.mp hu with ⟨a,b⟩|⟨a,b⟩
    · exact mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩)
  rw [show flow d.g u (flow d.g s d.z) = d.track (s+u) from
    (h.life hs).sky.comp (h.life hu').sky]
  exact h.smooth hu'

lemma sm_joint : Sm (fun x : Sky × ℝ => d.pitch x.2 x.1) (d.z,s) :=
  sm_pitch (h.life hs) (h.sm_stream hs) h.sm_Φ (h.phase hs)

lemma sm_joint_back : Sm (fun x : Sky × ℝ => d.pitch x.2 x.1) (d.track s,-s) :=
  sm_pitch (h.life hs).rev (h.sm_back hs) (h.phase hs)
    (by rw [h.back hs]; exact h.sm_Φ)

omit hs in
lemma sm_rate : Sm d.rate d.z :=
  pitch_zero (d:=d) ▸ (sm_id.prodMk (Sm.const 0)).beat_post (h.sm_joint h.zero)

lemma vertical_back : VerticalTest (d.pitch (-s)) (d.track s) := by
  by_cases e : s = 0
  · subst s
    simpa using h.vertical
  obtain ⟨v,hv⟩ := h.far hs e
  refine ⟨v,?_⟩
  have old : DifferentiableAt ℝ (fun t => d.Φ (flow d.g (-s) t).1) (d.track s) :=
    (((stream_fixed (h.sm_back hs)).beat_post sm_fst).beat_post
      (show Sm d.Φ _ from by rw [h.back hs]; exact h.sm_Φ)).diff
  rw [show d.pitch (-s) = ((-s)⁻¹ •
      ((fun t => d.Φ (flow d.g (-s) t).1) - d.Φ ∘ Prod.fst)) from
      funext fun _ => ite_eq_right (neg_ne_zero.mpr e)]
  have k := (h.phase hs).diff
  rw [fderiv_const_smul_field, Pi.smul_apply,
    fderiv_sub old (k.comp (d.track s) differentiableAt_fst),
    fderiv_comp _ k differentiableAt_fst, fderiv_fst]
  change (-s)⁻¹ * (_ - fderiv ℝ d.Φ (d.track s).1 0) ≠ 0
  rw [map_zero, sub_zero]
  exact mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr e)) hv

end Ringing

/-- Good point for testing over a thickened patch (w near z). -/
structure Clear (d : Arc) (w : Sky) (s : ℝ) : Prop where
  lives : Lives d.g s w
  stream : Sm (stream d.g) (w,s)
  pitch : Sm (fun x : Sky × ℝ => d.pitch x.2 x.1) (w,s)
  back : Sm (fun x : Sky × ℝ => d.pitch x.2 x.1) (flow d.g s w,-s)

lemma Ringing.clear (h : Ringing d) (hs : s ∈ d.interval) : Clear d d.z s :=
  ⟨h.life hs, h.sm_stream hs, h.sm_joint hs, h.sm_joint_back hs⟩

def echoCov (d : Arc) (w : Sky) (s : ℝ) : Sky →L[ℝ] ℝ :=
  fderiv ℝ (d.pitch (-s)) (flow d.g s w)

lemma vertical_nonhoriz {f : Sky → ℝ} (h : VerticalTest f w) :
    ¬ Horiz (fderiv ℝ f w) := by
  obtain ⟨v,hv⟩ := h
  rintro ⟨η,e⟩
  rw [e] at hv
  exact hv (map_zero η)

lemma Ringing.nonhoriz (h : Ringing d) (hs : s ∈ d.interval) :
    ¬ Horiz (d.echoCov d.z s) :=
  vertical_nonhoriz (h.vertical_back hs)

namespace Clear

variable (h : Clear d w s)
include h

lemma eventually : ∀ᶠ x : Sky × ℝ in 𝓝 (w,s), Clear d x.1 x.2 := by
  filter_upwards [h.lives.eventually, h.stream.eventually, h.pitch.eventually,
    (h.stream.prodMk sm_snd.neg).beat_cont.eventually h.back.eventually]
    with _ l t p b using ⟨l,t,p,b⟩

lemma sm_flow : Sm (flow d.g s) w :=
  stream_fixed h.stream

lemma sm_back : Sm (d.pitch (-s)) (flow d.g s w) :=
  (sm_id.prodMk (Sm.const (-s))).beat_post h.back

lemma pitch_d :
    fderiv ℝ (d.pitch s) w = d.echoCov w s ∘L fderiv ℝ (flow d.g s) w :=
  have e : d.pitch s =ᶠ[𝓝 w] d.pitch (-s) ∘ flow d.g s :=
    (h.lives.sky.eventually_fixed).mono fun _ l => pitch_shift l
  e.fderiv_eq.trans (fderiv_comp _ h.sm_back.diff h.sm_flow.diff)

lemma sm_echo : Sm (fun x : Sky × ℝ => d.echoCov x.1 x.2) (w,s) := by
  apply (((h.stream.prodMk sm_snd.neg).beat_post h.back.fderiv).clcomp
    (Sm.const (ContinuousLinearMap.inl ℝ Sky ℝ))).congr
  filter_upwards [h.eventually] with x hx
  exact (hx.back.diff.hasFDerivAt.comp (f := fun y => (y,-x.2)) _
    (hasFDerivAt_id _ |>.prodMk (hasFDerivAt_const (-x.2) _))).fderiv

end Clear
end Arc

/-! ## Retraction onto a sheet -/

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace E] {y : E}

lemma beat_inverse {f : E → F} (h : Sm f y) (hi : (fderiv ℝ f y).IsInvertible) :
    ∃ g : F → E, Sm g (f y) ∧ g ∘ f =ᶠ[𝓝 y] id ∧ f ∘ g =ᶠ[𝓝 (f y)] id := by
  have he := h.fderiv.beat_cont.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have hd := h.cd.hasStrictFDerivAt (by simp)
  obtain ⟨_,e⟩ := hi
  rw [← e] at hd
  refine ⟨_,?_, hd.eventually_left_inverse, hd.eventually_right_inverse⟩
  rw [Sm, ← hd.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [h, he, hd.eventually_left_inverse.eventually_nhds] with t ht ht' k
  obtain ⟨_,e'⟩ := ht'
  have d := ht.hasStrictFDerivAt (by simp)
  rw [← e'] at d
  exact (ht.to_localInverse d.hasFDerivAt (by simp)).congr_of_eventuallyEq
    (d.localInverse_unique k)

lemma beat_retract {p : E → ℝ} {v : E} (h : Sm p y) (hz : p y = 0)
    (hv : fderiv ℝ p y v = 1) :
    ∃ f : E → E, Sm f y ∧
      (∀ᶠ t in 𝓝 y, p (f t) = 0) ∧ (∀ᶠ t in 𝓝 y, p t = 0 → f t = t) ∧
      ∀ w, fderiv ℝ p y w = 0 → fderiv ℝ f y w = w := by
  let L := fderiv ℝ p y
  let F t := t + (p t - L t) • v
  have hf : Sm F y :=
    sm_id.add ((h.sub (sm_id.clm L)).smul (Sm.const _))
  have d := (hasFDerivAt_id (𝕜:=ℝ) y).add
    ((h.diff.hasFDerivAt.sub (fderiv ℝ p y).hasFDerivAt).smul_const v)
  rw [sub_self] at d
  have i : (fderiv ℝ F y).IsInvertible := by
    rw [show fderiv ℝ F y = _ from d.fderiv]
    refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    ext; simp
  obtain ⟨g,s,left,right⟩ := beat_inverse hf i
  let proj t := F t - p t • v
  have sp : Sm proj y := hf.sub (h.smul (Sm.const v))
  have ep : proj y = F y := by simp [proj,hz]
  have lev (t) : L (F t) = p t := by
    unfold F
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one, add_sub_cancel]
  have sg : Sm g (proj y) := ep.symm ▸ s
  refine ⟨g ∘ proj, sp.beat_post sg, ?_, ?_, ?_⟩
  · rw [← ep] at right
    filter_upwards [sp.beat_cont.eventually right] with t ht
    simp only [Function.comp_apply, id_eq] at ht ⊢
    rw [← lev, ht]
    unfold proj
    rw [map_sub, lev, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  · filter_upwards [left] with t ht e
    rw [Function.comp_apply]
    unfold proj
    rw [e, zero_smul, sub_zero]
    exact ht
  · intro w hw
    have dp := hf.diff.hasFDerivAt.sub (h.diff.hasFDerivAt.smul_const v)
    rw [(sg.diff.hasFDerivAt.comp (f := proj) y dp).fderiv,
      ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, hw, zero_smul, sub_zero, ep]
    have e := left.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp y s.diff hf.diff, fderiv_id] at e
    exact DFunLike.congr_fun e w

end

section
open MeasureTheory
variable {D E F B : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [MeasureSpace F]
  {u : Sq (F → B)} {f : D → E} {g : E → F} {t : D}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Transverse.beat_congr {p q : D → F}
    (h : Transverse u p t) (e : q =ᶠ[𝓝 t] p) : Transverse u q t where
  sm := h.sm.congr e
  weak := by rw [e.eq_of_nhds]; exact h.weak
  vertical := by rw [e.eq_of_nhds, e.fderiv_eq]; exact h.vertical

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Transverse.beat_outer (h : Transverse u (g ∘ f) t)
    (hf : Sm f t) (hg : Sm g (f t)) : Transverse u g (f t) where
  sm := hg
  weak := h.weak
  vertical η hn he := h.vertical η hn (by
    rw [fderiv_comp t hg.diff hf.diff,
      ← ContinuousLinearMap.comp_assoc, he, ContinuousLinearMap.zero_comp])

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Transverse.beat_inner
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ B]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    [Calculus] (h : Transverse u (g ∘ f) t)
    (hf : Sm f t) (hg : Sm g (f t)) : Transverse (u ∘ g) f t where
  sm := hf
  weak := (h.beat_outer hf hg).pull_weak
  vertical ξ hn he := by
    apply (h.beat_outer hf hg).pull_rf hn
    rintro η rfl
    apply h.vertical
    · rintro rfl; exact hn (ContinuousLinearMap.zero_comp _)
    · rwa [fderiv_comp t hg.diff hf.diff, ← ContinuousLinearMap.comp_assoc]

end

namespace Arc

variable {d : Arc} {f : ℝ → Sky} {b : ℝ} {u : Sq (Sky → ℂ)}

lemma Path.transverse (p : d.Path f b) (hw : Weak u d.z)
    (hc : ∀ ξ, ¬ Characteristic d.g d.z ξ → RF u d.z ξ) :
    Transverse u f b where
  sm := p.sm
  weak := by rwa [p.through]
  vertical η hn he := by
    rw [p.through]
    apply hc
    rintro ⟨k,hk,e⟩
    obtain rfl := p.crosses k hk ((e _).symm.trans (DFunLike.congr_fun he 1))
    exact hn (DFunLike.ext _ _ fun t => (e t).trans (zero_dotProduct _))

lemma Ringing.of_sheet [Calculus] (h : d.Ringing) (p : d.Path f b)
    (ht : Transverse u f b)
    (on_sheet : ∀ g : Sky → Sky,
      g d.z = d.z → Sm g d.z → (∀ᶠ t in 𝓝 d.z, d.rate (g t) = 0) →
      (∀ v, fderiv ℝ d.rate d.z v = 0 → ∃ w, fderiv ℝ g d.z w = v) →
      u ∘ g =ᵈ[d.z] 0) :
    u ∘ f =ᵈ[b] 0 := by
  obtain ⟨v,hv⟩ := h.vertical
  obtain ⟨g,s,zero,left,r⟩ := beat_retract h.sm_rate h.resonance
    (v := (fderiv ℝ d.rate d.z (0,v))⁻¹ • (0,v))
    (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv])
  have hf : Tendsto f (𝓝 b) (𝓝 d.z) := p.through ▸ p.sm.beat_cont
  have e : g ∘ f =ᶠ[𝓝 b] f :=
    ((hf.eventually left).and p.sheet).mono
      (fun _ q => q.1 q.2)
  have i := on_sheet g (left.self_of_nhds h.resonance) s zero (fun v hv => ⟨v,r v hv⟩)
  rw [← p.through] at i s
  exact Same.trans (.of_eq (e.mono fun _ q => congrArg u q.symm))
    (i.beat_pull_zero ((ht.beat_congr e).beat_inner p.sm s))

end Arc

end Stab.Port.Beat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
