module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals.Air
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Braid
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.SweepAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Noise
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferGlue
import OAI.MathematicalPhysics.VacuumCollapse.BeamFIOProject

/-!
# Film readings

How to generate local `Film` waves from the global noise (`Casted`),
and how to infer the global seed property of the evolution launch from
the local readings left after constraint correction.

* `Relative`: operator with a given principal symbol *after a prescribed
  localization*. Used with the atlas inbox.
* `Marked`: enough wave probes that the film amplitudes determine a
  reading modulo veil (not just the leading covariance).
* `Screen`: a joint display of marked films, related back to the global
  noise. The caller will generate film waves via
  `Relative.high`/`Relative.low`.
* `Screen.seedable`: read sweep outputs through the Braid's jet map
  and fixed operators on each disk; pass back to a global prediction
  on the noise via the markers. Peeling and adding disk contributions
  is important: using separate local seed theorems could fail to capture
  overlap correlations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.DeckStat.Rh SmoothBranching.DeckStat.Rh.Signals SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Fixed operators with a homogeneous principal symbol -/

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {m n : ℝ} {A : FOp 3 I J} {a : MSym 3 I J}

namespace WaveSymbol

public lemma hom (h : WaveSymbol m a) (x ξ : V 3) (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r) :
    a (x, r • ξ) = r ^ m • a (x, ξ) :=
  h.good.hom.exists.choose_spec 0 x ξ hξ r hr

lemma symbol (h : WaveSymbol m a) : Symb sharp 1 0 m (homCut a) :=
  h.good.cut_sym 0

public lemma sings (h : WaveSymbol m a) : Sings m (qt 0 (homCut a)) a where
  real := .qt_cut (by intro x ξ hn; ext; simp [h.parity x ξ hn]) 0
  principal := h
  gap := by simp only [LinearMap.comp_id, sub_self]; exact .zero

lemma comp {b : MSym 3 J K} (g : WaveSymbol n b) (h : WaveSymbol m a) :
    WaveSymbol (n+m) (fun z => b z * a z) where
  good := g.good.mm h.good
  parity x ξ hn := by simp [Matrix.mul_apply, h.parity x ξ hn, g.parity x ξ hn]

lemma day (h : WaveSymbol 0 a) : Daylight (homCut a) := by
  refine .make h.symbol (.of_forall fun j i x ξ => ?_)
  beta_reduce
  by_cases hn : ξ = 0
  · subst ξ
    rw [neg_zero, homCut_origin rfl]
    simp
  simp [homCut_apply, lpLowSym_neg, h.parity x ξ hn]

lemma qt_order [QTAPI] (h : WaveSymbol m a) :
    OrdOp sharp m (qt 0 (homCut a)) :=
  h.symbol.qt_order Daylight.good 0

end WaveSymbol

variable {P : FOp 3 I I}

lemma Relative.after (h : Sings m A a) (p : OrdOp sharp 0 P) (r : RealOp P) :
    Relative P m (A ∘ₗ P) a :=
  ⟨h.principal, h.real.comp r, by
    simpa only [add_zero, LinearMap.comp_id, LinearMap.sub_comp] using h.gap.comp p⟩

omit [Fintype I] [Fintype J] in
lemma mirror (r : RealOp A) : Ev (Mirror A) :=
  .of_forall fun u hu => by rw [r, hu]

section
variable [QTAPI]

lemma Relative.order (h : Relative P m A a) (p : OrdOp sharp 0 P) :
    OrdOp sharp m A := by
  simpa only [sub_add_cancel] using (h.gap.mono_order (sub_le_self _ zero_le_one)).add
    ((h.principal.qt_order.comp p).cong_order (add_zero _))

public lemma Relative.machine (h : Relative P m A a) (p : OrdOp sharp 0 P) :
    Machine m A := ⟨(h.order p).bd, mirror h.real⟩

lemma Relative.comp {B : FOp 3 J K} {b : MSym 3 J K}
    (g : Sings n B b) (h : Relative P m A a) (p : OrdOp sharp 0 P) :
    Relative P (n+m) (B ∘ₗ A) (fun z => b z * a z) where
  principal := g.principal.comp h.principal
  real := g.real.comp h.real
  gap := by
    refine ((g.order .id).comp_sub_comp
      ((h.principal.qt_order.comp p).cong_order (add_zero _)) g.gap h.gap
      (add_sub_assoc ..).symm.le (sub_add_eq_add_sub ..).le).sub_trans ?_
    have k := ((Leading.qt_left g.principal.symbol).comp (.qt_left h.principal.symbol)).congr_high
      (g.principal.comp h.principal).symbol (fun z hz =>
        (eucl_ge_of_high hz 2).mono (fun hn => by simp only [homCut_eq hn]))
    rw [LinearMap.comp_id]
    simpa only [add_zero, LinearMap.sub_comp, LinearMap.comp_assoc] using k.sub_qt.ord.comp p

end

/-! ## Raising and lowering -/

variable [DecidableEq I]

def step (m : ℝ) : MSym 3 I I := fun z => (eucl z.2 ^ m : ℝ) • 1

lemma symbol_step (m : ℝ) : WaveSymbol (I := I) m (step m) where
  good := (homGood_eucl_rpow m).map ((ContinuousLinearMap.id ℝ ℝ).smulRight 1)
  parity x ξ _ j i := by by_cases h : j = i <;> simp [step, eucl_neg, h]

lemma radial_bound {b e : ℝ} (he : 2 ≤ e) (h : e ≤ b) (sq : b^2 = 1 + e^2)
    (hm : m = 1 ∨ m = -1) :
    |b ^ m - e ^ m| ≤ b ^ (m-1) := by
  have e' : 0 < e := by linarith
  have b' : 0 < b := lt_of_lt_of_le e' h
  rcases hm with rfl|rfl
  · rw [Real.rpow_one, Real.rpow_one, sub_self, Real.rpow_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith
  · rw [Real.rpow_neg_one, Real.rpow_neg_one, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ b' e').mpr h)),
      show (-1-1 : ℝ) = -2 by norm_num, Real.rpow_neg b'.le, Real.rpow_two]
    field_simp
    nlinarith

lemma sings_step (hm : m = 1 ∨ m = -1) : Sings (I := I) m (rise m) (step m) where
  real u := by
    funext k
    simp [vflipConj_apply, rise_apply, height, freq_neg, brk_neg]
  principal := symbol_step m
  gap := by
    rw [LinearMap.comp_id]
    let σ : V 3 → ℝ := fun ξ => homCut (fun z => eucl z.2 ^ m) (0, ξ)
    have eq : homCut (step (I := I) m) = fun z => (σ z.2 : ℂ) • 1 := by
      funext z
      rw [Complex.coe_smul]
      exact (mul_smul ..).symm
    simp only [eq, qt_diag 0 (fun ξ => (σ ξ : ℂ)), rise, ← map_sub]
    refine .diag fun k => .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro
    change ‖((brk (freq k.1) ^ m : ℝ) : ℂ) - (σ (freq k.1) : ℂ)‖ ≤
      brk (freq k.1) ^ (m-1)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hk : k.1 = 0
    · simp [hk, freq_zero, show σ 0 = 0 from homCut_origin rfl, brk_zero]
    · have he := two_le_freq_eucl hk
      rw [show σ (freq k.1) = _ from homCut_eq he]
      exact radial_bound he (eucl_le_brk _) (brk_sq_eucl _) hm

variable [QTAPI]
omit [DecidableEq I]

lemma Relative.up (h : Relative P (-1) A a) (p : OrdOp sharp 0 P) :
    Relative P 0 (rise 1 ∘ₗ A) (fun z => eucl z.2 • a z) := by
  classical
  simpa only [step, Real.rpow_one, Matrix.smul_mul, Matrix.one_mul, add_neg_cancel] using
    (sings_step (.inl rfl)).comp h p

lemma Relative.down (h : Sings 1 A a) :
    Sings 0 (A ∘ₗ rise (-1)) (fun z => (eucl z.2)⁻¹ • a z) := by
  classical
  simpa only [step, Real.rpow_neg_one, Matrix.mul_smul, Matrix.mul_one, add_neg_cancel] using
    h.comp (sings_step (.inr rfl)) .id

end

/-- Physical-space application of a fixed operator. -/
@[expose] public def sendFixed [Freq] {I K : Type} (A : FOp 3 I K)
    (y : Shot (I → ℝ)) : Shot (K → ℝ) :=
  fun t => action A (y t)

/-!
## Marked films

A film from `Rh` encodes the local spectrum using **signed**
rank-one weights. This allows markers: dummy waves in canceling
pairs. When active in a full basis at high frequencies, they let
us pass back from the wave calculus to explicit symbol readings
modulo veil.
-/

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

@[expose] public def toC : (I → ℝ) →L[ℝ] (I → ℂ) :=
  .pi fun i => Complex.ofRealCLM.comp (.proj i)

variable [Freq] [Later] [AirAPI] {S : Session} {F : Film (air S) I J}

local notation "N" => Freq.N

/-- Sufficient markers: active waves span all input slots at each high frequency. -/
@[expose] public def Marked (F : Film (air S) I J) : Prop :=
  ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 →
    Ev (∀ a b : I → ℂ, (∀ p, F.w p ≠ 0 → (p.x, N • p.η) = z →
        a ⬝ᵥ F.v p = b ⬝ᵥ F.v p) → a = b)

/-- A convenient complex vector version of `Ray`. -/
def Reading (F : Film (air S) I J) (y : Shot (K → ℝ)) (c : Amp J (K → ℂ)) : Prop :=
  ∃ a, Broadcast S F.tape y a ∧
    Ev (∀ p, F.w p ≠ 0 → a (p.x, N • p.η) *ᵥ F.v p = c p)

variable [MaskTheory]
  {y y' : Shot (K → ℝ)} {c c' : Amp J (K → ℂ)}

lemma Reading.add (h : Reading F y c) (g : Reading F y' c') :
    Reading F (y + y') (c + c') := by
  obtain ⟨_, a, r⟩ := h
  obtain ⟨_, b, s⟩ := g
  refine ⟨_, a.add b, ?_⟩
  filter_upwards [r, s] with _ r s p hp
  rw [Pi.add_apply, Matrix.add_mulVec, r p hp, s p hp]
  rfl

variable [Harmony] [TorBoxAPI] [WickTheory]

omit [AirAPI] in
lemma veil_of_gap {u : Stock I} (p : Signals.Pack S u)
    {A B : Hy (FOp 3 I K)} (r : Ev (Mirror A)) (s : Ev (Mirror B))
    (h : OrdOp sharp (-1) (A-B)) :
    Veil S (send A (play u) - send B (play u)) := by
  have g : Machine (-1) (A-B) :=
    ⟨h.bd, by
      filter_upwards [r, s] with _ f g y hy
      rw [LinearMap.sub_apply, map_sub, f y hy, g y hy]⟩
  refine (p.fade g).congr (.of_forall fun _ => .of_forall ?_)
  intro
  change playReel (A _ - B _) = _
  rw [map_sub]
  rfl

variable [QTAPI]

lemma Marked.veil (m : Marked F) (h : Reading F y c) (g : Reading F y' c) :
    Veil S (y - y') := by
  obtain ⟨a, ha, r⟩ := h
  obtain ⟨b, hb, s⟩ := g
  have e (z : Hy (PS 3)) (hz : 1 ≺[sharp] brk z.2) : Ev (a z = b z) := by
    filter_upwards [m z hz, r, s] with _ mz r s
    refine Matrix.ext fun k i => congrFun (mz _ _ ?_) i
    rintro p hp he
    rw [← he]
    exact congrFun ((r p hp).trans (s p hp).symm) k
  have k := veil_of_gap (proper_sound F.good).toPack
    ha.day.machine.real hb.day.machine.real
    ((ha.day.leading.congr_high hb.day.symbol e).sub_qt.ord.cong_order (zero_sub _))
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using
    (ha.shade.add k).sub hb.shade

/-- Zero amplitude forces mist in a marked film. -/
public lemma Marked.mist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : Shot E}
    (m : Marked F) (h : F.Ray y 0 0) : F.Mist y := by
  intro L
  obtain ⟨a, ha, r⟩ := h L
  change Veil S _
  rw [← sub_zero (up _)]
  refine m.veil (c := 0) ⟨_, ha, ?_⟩ ⟨0, Broadcast.zero.mpr .zero, .of_forall (by simp)⟩
  filter_upwards [r] with _ r p hp
  funext _
  change a _ ⬝ᵥ _ = 0
  simpa using r p hp

lemma Reading.wide (h : Reading F y c) : ∀ᶠ t in S.hp, Wide (y t) 1 :=
  let ⟨_, ha, _⟩ := h
  let ⟨_, _, d⟩ := ha.shown F.good
  d.wide.mono fun _ ht => ht.1

omit [AirAPI] in
/-- Converse to `Reads.stack`; extract by the coordinate projection
as a constant Daylight symbol as in `Reads.begin`. -/
lemma broadcast_reads {T : Tape I} {a : Map I K} (ok : Sound S T)
    (h : Broadcast S T y a) (k : K) :
    Reads S T (fun t => fun x => y t x k) (fun z => a z k) := by
  classical
  let b : MSym 3 K Unit := asMap (coord k)
  have d : Daylight b := .make (SymOn.const (b 0)) (.of_forall (by simp [b, asMap, coord]))
  have e : qt 0 b = mmulOp (fun _ => b 0) := qt_freq 0 (fun _ => b 0)
  have p (f : FSeq 3 K) : pr () (qt 0 b f) = pr k f := by
    funext n
    change vecAt n (qt 0 b f) () = vecAt n f k
    rw [e, vecAt_mmulOp]
    simp [b, Matrix.mulVec, dotProduct, asMap, coord]
  refine (h.onward ok d d.machine.real
    (by simp only [sub_self]; exact .zero)).congr ?_ (.of_forall ?_)
  · obtain ⟨_, _, g⟩ := h.shown ok
    filter_upwards [g.wide] with t w
    filter_upwards [w.1.active.smooth.play_reel] with _ he
    funext x u
    change playReel (qt 0 b (reel (y t))) x u = y t x k
    calc
      _ = playReel (reel (y t)) x k :=
        congrArg (fun r => (synth r x).re) (p _)
      _ = _ := by rw [he]
  · intro; ext; simp [Matrix.mul_apply, b, asMap, coord]

lemma ray_iff {A B : Amp J (K → ℝ)} :
    F.Ray y A B ↔ Reading F y (fun p => toC (A p) + Complex.I • toC (B p)) := by
  constructor
  · intro h
    choose m hm e using fun k => h (ContinuousLinearMap.proj k)
    refine ⟨fun z => Matrix.of (fun k => m k z), Reads.stack hm, ?_⟩
    filter_upwards [eventually_all.mpr e] with _ g p hp
    exact funext fun k => g k p hp
  · rintro ⟨a, h, e⟩
    refine .pi fun k => Film.See.ray ⟨_, broadcast_reads F.good h k, ?_⟩
    exact e.mono fun g p hp => congrFun (g p hp) k

end

/-! ## Playing fixed operators on high and low fields -/

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual smoothness of a shot. -/
@[expose] public def Silk [Freq] (S : Session) (y : Shot E) : Prop :=
  ∀ᶠ t in S.hp, Ev (TPer (y t) ∧ ContDiff ℝ ∞ (y t))

section

variable [Freq] {S : Session}

namespace Silk

public lemma velvet {y : Shot E} (h : Silk S y) : Velvet S y :=
  h.mono fun _ g => g.mono fun k => k.2

lemma smooth {y : Shot E} (h : Silk S y) : ∀ᶠ t in S.hp, Smooth (y t) :=
  h.mono fun _ g => ⟨g.mono fun k => k.1,
    fun n => g.mono fun k => contDiff_infty.mp k.2 n⟩

variable [Harmony] [TorBoxAPI]

lemma send {y : Shot (I → ℝ)} (h : Silk S y) {T : FOp 3 I J} {m : ℝ} (b : Machine m T) :
    Silk S (sendFixed T y) :=
  h.mono fun _ g => g.mono fun h => smooth_const.mp (b.smooth (smooth_const.mpr h))

omit [Harmony] in
lemma rapid {y : Shot (I → ℝ)} (h : Silk S y) :
    ∀ᶠ t in S.hp, Ev (VRapid (reel (y t))) :=
  h.mono fun _ g => g.mono fun h d => ev_const.mp ((smooth_const.mpr h).vquick.fits d)

public lemma play {u : Stock I} (h : Signals.Pack S u) : Silk S (play u) := by
  unfold Silk
  filter_upwards [eventually_all.mpr fun c => (h.packet c).sound] with t g
  filter_upwards [eventually_all.mpr g] with _ e
  rw [Signals.play, lead, value_apply]
  refine smooth_const.mp (VQuick.smooth ⟨.of_forall ?_, fun _ => .of_forall ?_⟩)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => (e c).1
  · exact (band_of (supported_sum fun c _ => (e c).2)).fin.fits _

end Silk

end

/-! ## A tape reached through a local operator

Our local tapes are only known up to a veil as to their relation with
the common stock of randomness, via some localization operator P.
`Relative` lets us go back and forth between local readings and the global
expression from that stock.
-/

variable [Freq] [Later] [AirAPI] {S : Session}

public structure Plugs (F : Film (air S) I J) (P : FOp 3 I I) (u : Stock I) : Prop where
  pack : Signals.Pack S u
  order : OrdOp sharp 0 P
  real : RealOp P
  veil : Veil S (sendFixed P (play u) - play F.tape.run)

variable {P : FOp 3 I I} {u : Stock I} {F : Film (air S) I J}

local notation "N" => Freq.N

lemma WaveSymbol.at_spot {L : Type} [Fintype L] {a : MSym 3 K L} (h : WaveSymbol 0 a)
    (F : Film (air S) I J) :
    Ev (∀ p, F.w p ≠ 0 → homCut a (p.x, N • p.η) = a (p.x, p.η)) := by
  filter_upwards [F.far, n_rate.1] with _ e hn p hp
  rw [homCut_eq (z := (p.x, N • p.η)) (e p hp).2, h.hom _ _ (e p hp).1 hn, Real.rpow_zero, one_smul]

variable [QTAPI] [Harmony] [TorBoxAPI]

namespace Relative

variable {B : FOp 3 I K} {a : MSym 3 I K}

public lemma silk {m} (h : Relative P m B a) (p : Plugs F P u) :
    Silk S (sendFixed B (play u)) :=
  (Silk.play p.pack).send (h.machine p.order)

end Relative

variable [MaskTheory] [WickTheory]

namespace Relative

variable {B : FOp 3 I K} {a : MSym 3 I K}

lemma broadcast (h : Relative P 0 B a) (p : Plugs F P u) :
    Broadcast S F.tape (sendFixed B (play u)) (homCut a) where
  day := h.principal.day
  shade := by
    have g := h.principal.sings
    have k := veil_of_gap p.pack (mirror h.real) (mirror (g.real.comp p.real))
      (h.gap.cong_order (zero_sub _))
    have l := p.veil.send (g.machine .id)
    rw [map_sub] at l
    refine (k.add l).congr ?_
    have m : Machine 0 P := ⟨p.order.bd, mirror p.real⟩
    filter_upwards [(Silk.play p.pack).smooth] with t ht
    filter_upwards [m.replay ht] with _ eq
    let q := qt 0 (homCut a)
    let f := play u t
    change _ - playReel (q (P (reel f))) +
      (playReel (q (reel (action P f))) - _) = _
    rw [eq, sub_add_sub_cancel]
    rfl

lemma reading (h : Relative P 0 B a) (p : Plugs F P u) {c : Amp J (K → ℂ)}
    (e : Ev (∀ z, F.w z ≠ 0 → a (z.x, z.η) *ᵥ F.v z = c z)) :
    Reading F (sendFixed B (play u)) c :=
  ⟨_, h.broadcast p, by
    filter_upwards [e, h.principal.at_spot F] with _ e h z hz
    rw [h z hz, e z hz]⟩

variable {C : Amp J (K → ℝ)}

/-- Generate a high field (amplitude convention: imaginary). -/
public lemma high (h : Relative P 0 B a) (p : Plugs F P u)
    (e : Ev (∀ z, F.w z ≠ 0 → a (z.x, z.η) *ᵥ F.v z = Complex.I • toC (C z))) :
    F.High (sendFixed B (play u)) 0 C :=
  .of_ray (ray_iff.mpr (h.reading p (by simpa)))

/-- Generate a low field (amplitude convention: real). Use that
`Low` really amounts to `Ray` after raising by one order. -/
public lemma low (h : Relative P (-1) B a) (p : Plugs F P u)
    (e : Ev (∀ z, F.w z ≠ 0 → a (z.x, z.η) *ᵥ F.v z = toC (C z))) :
    F.Low (sendFixed B (play u)) 0 C := by
  refine .of_center (h.silk p).smooth
    ((ray_iff.mpr ((h.up p.order).reading p ?_)).change_field ?_)
  · filter_upwards [e] with _ e z hz
    simp [Matrix.smul_mulVec, e z hz]
  · filter_upwards [(Silk.play p.pack).smooth] with t ht
    exact (wind_play ((h.machine p.order).quick ht.vquick) 1).mono fun eq => eq.symm

end Relative

/-! ## Conversely, reading out through operators -/

variable {y : Shot (K → ℝ)}
variable {L : Type} [Fintype L] {A : FOp 3 K L} {a : MSym 3 K L}

omit [Harmony] [TorBoxAPI] [MaskTheory] [WickTheory] [QTAPI] in
lemma Reading.congr {y' : Shot (K → ℝ)} {c c' : Amp J (K → ℂ)} (h : Reading F y c)
    (e : ∀ᶠ t in S.hp, Ev (y t = y' t))
    (g : Ev (∀ z, F.w z ≠ 0 → c z = c' z)) :
    Reading F y' c' := by
  obtain ⟨_, h, r⟩ := h
  refine ⟨_, h.congr e (.of_forall rfl), ?_⟩
  filter_upwards [r, g] with _ r g z hz
  rw [r z hz, g z hz]

lemma Reading.onward {c} (h : Reading F y c) (g : Relative LinearMap.id 0 A a) :
    Reading F (sendFixed A y) (fun z => a (z.x, z.η) *ᵥ c z) := by
  obtain ⟨_, h, r⟩ := h
  refine ⟨_, h.onward F.good g.principal.day (mirror g.real)
    (g.gap.cong_order (zero_sub _)), ?_⟩
  filter_upwards [g.principal.at_spot F, r] with _ g r z hz
  rw [← Matrix.mulVec_mulVec, g z hz, r z hz]

variable {C : Amp J (K → ℝ)}

lemma Relative.play_high (g : Sings 0 A a) (h : F.High y 0 C) :
    Reading F (sendFixed A y) (fun z => Complex.I • (a (z.x, z.η) *ᵥ toC (C z))) := by
  simpa only [Pi.zero_apply, map_zero, zero_add, Matrix.mulVec_smul] using
    (ray_iff.mp h.center).onward g

lemma Relative.play_low (g : Sings 1 A a) (h : F.Low y 0 C) :
    Reading F (sendFixed A y) (fun z => a (z.x, z.η) *ᵥ toC (C z)) := by
  refine ((ray_iff.mp h.center).onward g.down).congr ?_ ?_
  · filter_upwards [h.smooth] with t ht
    filter_upwards [reel_wind ht 1] with _ eq
    change playReel (A (rise (-1) (reel (wind 1 (y t))))) = _
    rw [eq, rise_rise, neg_add_cancel, rise_zero]
    rfl
  · filter_upwards [F.far] with _ f z hz
    rw [Pi.zero_apply, map_zero, smul_zero, add_zero, map_smul, Matrix.smul_mulVec,
      Matrix.mulVec_smul, inv_smul_smul₀ (Film.eucl_nz (f z hz).1)]

end

/-! ## Plugging into the mail system -/

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {Y : Mfd 3} [Pack Y]
open Beam.Pack SmoothBranching.DeckStat.Rh.Signals.Pack

local notation "χ" => pcut Y

open Classical in
/-- One-box mask for obtaining a local tape. -/
@[expose] public def boxMask (i : Disk Y) : PM Y :=
  fun j => if i = j then pad Y 0.52 0.6 i else 0

public lemma boxMask_mask (i : Disk Y) : PMask 0.6 (boxMask i) := by
  have hp := pmask_pad Y (by norm_num : (0.52 : ℝ) < 0.6) (by norm_num)
  constructor
  · intro j; rw [boxMask]; split
    · exact hp.cd i
    · exact contDiff_const
  · intro j; rw [boxMask]; split
    · exact hp.per i
    · exact fun _ _ => rfl
  · intro j; rw [boxMask]; split
    · subst j; exact hp.supp i
    · simp

public lemma boxMask_one {i : Disk Y} {x} (hx : x ∈ orbit i 0.52) :
    boxMask i i x = 1 := by
  rw [boxMask, ite_eq_left rfl]
  exact pad_eq (by norm_num) (by norm_num) hx

public lemma boxMask_off {i j : Disk Y} (h : i ≠ j) : boxMask i j = 0 := by
  rw [boxMask, ite_eq_right h]

/-- Windowed projection into one box with the larger output mask. -/
@[expose] public def inbox (G : PBun Y I) (i : Disk Y) : FOp 3 I I :=
  G.glue (boxMask i) χ

/-- Multiplication is an operator with the expected principal symbol. -/
lemma sings_field [QTAPI] [DecidableEq I]
    {m : V 3 → ℝ} (hc : ContDiff ℝ ∞ m) (hp : TPer m) :
    Sings (I := I) 0 (byField m) (fun z => (m z.1 : ℂ) • 1) := by
  have k : HomGood 0 (fun (_ : ℝ) z => m z.1) := {
    hom := .of_forall (by simp)
    per := .of_forall fun _ _ _ => hp
    jet := fun _ _ => ShiftJet.id.snd.fst.post (jet_fixed hc hp _)
  }
  have t : HomGood 0 (fun (_ : ℝ) z => (m z.1 : ℂ) • (1 : Matrix I I ℂ)) :=
    k.map ((ContinuousLinearMap.id ℝ ℂ).smulRight 1 |>.comp Complex.ofRealCLM)
  refine ⟨⟨t, ?_⟩, byField_real m, ?_⟩
  · intro x ξ _ i j
    by_cases e : i = j <;> simp [e]
  · exact (t.leading 0 (leading_byField hc hp) (fun _ _ => .of_forall rfl)).sub_qt.ord

variable [DeliveryAPI] {F : PBun Y I} {G : PBun Y J}

lemma order_inbox (F : PBun Y I) (i) : OrdOp sharp 0 (inbox F i) :=
  F.glue_ord (boxMask_mask i) (pmask_pcut_wide Y)

lemma real_inbox (F : PBun Y I) (i) : RealOp (inbox F i) :=
  F.glue_real _ _

/-- Generate a localized profile by quantizing on the inbox. -/
public lemma after_inbox {s : ℝ} {a : MSym 3 I J} (F : PBun Y I) (i)
    (h : WaveSymbol s a) :
    Relative (inbox F i) s (qt 0 (homCut a) ∘ₗ inbox F i) a :=
  h.sings.after (order_inbox F i) (real_inbox F i)

/-- Generate a coherent collection of profiles by quantizing globally,
then delivering into each inbox. -/
public lemma before_inbox [FIO.API] {s : ℝ} {a : MSym 3 I J} (i)
    (h : WaveSymbol s a) (ha : Synced 0.7 F G a) :
    Relative (inbox F i) s (inbox G i ∘ₗ qt 0 (homCut a)) a :=
  ⟨h, (real_inbox G i).comp h.sings.real,
   (FIO.comm_glue_leading (r := .wide) (.qt_left h.symbol)
     (.of_homCut (.of_forall fun ho hz => ha (ho.mono Rad.wide_lt_buffer.le) hz) Rad.wide.lt_one.le)
     (boxMask_mask i) (pmask_pcut_wide Y)).ord.sub_symm⟩

lemma relative_window [QTAPI] (F : PBun Y I) (i)
    {a : MSym 3 I J} (h : WaveSymbol 0 a) :
    Relative (inbox F i) 0 ((qt 0 (homCut a) ∘ₗ byField (χ i)) ∘ₗ inbox F i)
      (fun z => χ i z.1 • a z) := by
  classical
  simpa only [LinearMap.comp_assoc, zero_add, Matrix.mul_smul, Matrix.mul_one,
    Complex.coe_smul] using h.sings.comp
      ((sings_field ((pmask_pcut_wide Y).cd i) ((pmask_pcut_wide Y).per i)).after
        (order_inbox F i) (real_inbox F i)) (order_inbox F i)

section
variable (F : PBun Y I) {f : V 3 → Arr I}

omit [DeliveryAPI] in
lemma inbox_value {i : Disk Y} {x} (hx : x ∈ orbit i 0.52) :
    F.glueView (boxMask i) χ f x = F.readAt χ f i x := by
  rw [F.glueView_at ((boxMask_mask i).mono (by norm_num)) _ _
    (orbit_mono (by norm_num) hx), boxMask_one hx, one_smul]

lemma sum_inbox (hc : Continuous f) (hp : TPer f) :
    ∑ i : Disk Y, byField (χ i) (inbox F i (vanalyze f)) =
      F.proj (vanalyze f) := by
  have e (i : Disk Y) :
      byField (χ i) (inbox F i (vanalyze f)) =
        vanalyze (fun x => χ i x • F.readAt χ f i x) := by
    rw [inbox, F.glue_vanalyze (boxMask_mask i) (pmask_pcut_wide Y) hc hp,
      byField_vanalyze ((pmask_pcut_wide Y).cd i).continuous
        (F.glueView_cont (boxMask_mask i) (pmask_pcut_wide Y) hc)]
    congr 1
    funext x
    by_cases hx : χ i x = 0
    · simp [hx]
    rw [inbox_value F (orbit_mono (by norm_num) ((pmask_pcut Y).mem hx))]
  simp_rw [e]
  rw [← map_sum, PBun.proj, F.glue_vanalyze (pmask_pcut_wide Y) (pmask_pcut_wide Y) hc hp]
  congr 1
  funext x
  rw [Finset.sum_apply]
  rfl

end

section

/-- Real coherence of the fields reconstructed from the different inboxes. -/
@[expose] public def Localizes (F : PBun Y I) (v : Disk Y → V 3 → I → ℝ) : Prop :=
  ∀ ⦃i j x⦄, Overlap i j 0.52 x →
    F.mat i j x *ᵥ v j (move i j x) = v i x

variable (F : PBun Y I)

omit [Fintype J] in
lemma sum_action {v : V 3 → I → ℝ} (hv : Smooth v) (A : FOp 3 I J) :
    ∑ i : Disk Y, action ((A ∘ₗ byField (χ i)) ∘ₗ inbox F i) v = action (A ∘ₗ F.proj) v := by
  change ∑ i : Disk Y, playReel (A (byField (χ i) (inbox F i (reel v)))) = _
  rw [← map_sum, ← map_sum]
  obtain ⟨p, c⟩ := smooth_const.mp hv
  exact congrArg (fun z => playReel (A z)) (sum_inbox F
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_pi_iff.mp c.continuous i))
    (p.map (fun y i => (y i : ℂ))))

public lemma localizes_comp [TorBoxAPI] {A : FOp 3 J I} {m : ℝ} (g : Machine m A)
    {w : V 3 → J → ℝ} (hw : Smooth w) :
    Localizes F (fun i => action (inbox F i ∘ₗ A) w) := by
  let f := A (reel w)
  have e (i) {x} (hx : x ∈ orbit i 0.52) (k) :
      action (inbox F i ∘ₗ A) w x k = (F.readAt χ (vsynth f) i x k).re := by
    change (vsynth (F.glue (boxMask i) χ f) x k).re = _
    rw [F.vsynth_glue (boxMask_mask i) (pmask_pcut_wide Y) (ev_const.mp ((g.quick hw.vquick).fits 2)),
      inbox_value F hx]
  intro i j x h
  have q := F.readAt_move ((pmask_pcut_wide Y).mono Rad.wide_ok) (vsynth f) (h.mono (by norm_num))
  funext k
  simp only [Matrix.mulVec, dotProduct, e i h.1, e j h.2]
  rw [← q]
  simp [Matrix.mulVec, dotProduct, PBun.cmat]

end

end

/-! ## Reading out initial data on a single disk -/

section

open Beam.Pack SmoothBranching.DeckStat.Rh.Signals.Pack SmoothBranching.DeckStat SmoothBranching.DeckStat.Rh SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat Filter SmoothBranching.Constraint
open scoped Topology

variable {Y : Mfd 3} [Pack Y]

local notation "M" => Mat 3 3

local notation "χ" => pcut Y

lemma local_position (i : Disk Y) :
    ∃ v : V 3 → V 3, Smooth v ∧ ∀ x, χ i x ≠ 0 → ∃ k, v x = x + grid k := by
  obtain ⟨m, d, s, e⟩ := exists_pad_disk (by norm_num : (0.5 : ℝ) < 1) i
  let g := fun x => m x • x
  have hs : tsupport g ⊆ disk i 1 := (tsupport_smul_subset_left ..).trans s
  refine ⟨periodSum g, smooth_const.mpr ⟨tper_periodSum _,
    contDiff_periodSum (compact_disk hs) (d.smul contDiff_id)⟩, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := (pmask_pcut Y).supp i (subset_closure hx)
  refine ⟨k, ?_⟩
  rw [← tper_periodSum g x k, periodSum_disk_cube hs le_rfl (disk_cube (by norm_num) hk)]
  simp [g, e hk]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Harmony] [TorBoxAPI]

omit [Harmony] in
public lemma macro_fixed {g : V 3 → E} (gp : TPer g) (gd : ContDiff ℝ ∞ g) : Macro g 1 :=
  (smooth_const.mpr ⟨gp, gd⟩).macro_one (.const _)

omit [FiniteDimensional ℝ E] [Harmony] [TorBoxAPI] in
lemma Along.split {c : V 3 × M → E} (g : Along c) (x h) :
    fderiv ℝ (fun d => c (x, d)) 0 h = fderiv ℝ c (x, 0) (0, h) := by
  have f := ((g.cd x).differentiableAt (by decide)).hasFDerivAt
  exact congrArg (fun L : M →L[ℝ] E => L h) (f.comp 0
    ((hasFDerivAt_const x 0).prodMk (hasFDerivAt_id _))).fderiv

variable [Freq] [Later] {S : Session} {I J : Type} [Fintype I] [Fintype J]

section

variable {b : Codec S} {F : Film b I J}

/-- Localized evaluation of the smooth (nonlinear!) part of the jet map.
To apply inherited chart calculus with x-dependence, feed a periodic
position variable valid where the mask is active. -/
lemma Along.window {c : V 3 × M → E} (g : Along c) (i : Disk Y)
    {y : Shot M} {A : Amp J M} (h : F.Low y 0 A) (hs : Velvet S y) :
    F.Low (fun t => fun x => χ i x • c (x, y t x))
      (fun x => χ i x • c (x, 0))
      (fun p => χ i p.x • fderiv ℝ (fun d => c (p.x, d)) 0 (A p))
    ∧ Velvet S (fun t => fun x => χ i x • c (x, y t x)) := by
  obtain ⟨v, v₀, vx⟩ := local_position i
  have k := v₀.macro_one (.const _)
  have r := (Film.Low.fixed k).prod h
  have u (x : Hy (V 3)) : Halo 2 (Set.univ ×ˢ {(0:M)}) (v x, 0) :=
    (Halo.univ_of_norm (k.bound x)).prod (.const rfl)
  have eq {x} (hx : χ i x ≠ 0) (d) : c (v x, d) = c (x, d) := by
    obtain ⟨n, e⟩ := vx x hx
    rw [e]
    exact g.per d x n
  have ee (x d) : χ i x • c (v x, d) = χ i x • c (x, d) := by
    by_cases hx : χ i x = 0
    · simp [hx]
    · rw [eq hx]
  have cd := (pmask_pcut Y).cd i
  constructor
  · have l := r.chart (φ := c) (by rintro ⟨x, d⟩ ⟨-, (e : d=0)⟩; subst d; exact g.cd x) u
    refine (l.smul (macro_fixed ((pmask_pcut Y).per i) cd)).congr
      (always fun _ _ => funext fun _ => ee ..)
      (.of_forall (funext fun _ => ee ..)) (.of_forall ?_)
    intro _ p _
    by_cases hx : χ i p.x = 0
    · simp [hx]
    · simp only [Pi.zero_apply, ← g.split, eq hx]
  · unfold Velvet
    filter_upwards [r.halo u, hs] with t a b
    have d : Ev (∀ x, ContDiffAt ℝ ∞ c (v x, y t x)) :=
      ev_forall.mpr fun x => (a x).ev (p := ContDiffAt ℝ ∞ c) (by
        rintro ⟨z, w⟩ ⟨-, (e : w=0)⟩; subst w; exact g.cd_near z)
    filter_upwards [d, b] with _ d b
    simp_rw [← ee]
    exact cd.smul (contDiff_iff_contDiffAt.mpr fun x => (d x).comp x
      ((smooth_const.mp v₀).2.prodMk b).contDiffAt)

end

omit [FiniteDimensional ℝ E] [Harmony] [TorBoxAPI] [Later] in
lemma silk_mk {y : Shot E} (h : ∀ᶠ t in S.hp, Smooth (y t)) (k : Velvet S y) : Silk S y :=
  (h.and k).mono fun _ p => p.1.per.and p.2

namespace Braid
open SmoothBranching.Extensions
open SmoothBranching.DeckStat.Rh.Signals

variable {K L H : Type} [Fintype K] [Fintype L] [Fintype H] (s : Braid K L H)

def bass (i : Disk Y) (δ : Pair) := fun x => χ i x • s.low δ x
def treble (i : Disk Y) (δ : Pair) := fun x => χ i x • s.high δ x

/-- One disk's launch contribution on Fourier side. -/
def spread (i : Disk Y) (δ : Pair) :=
  s.op₁ (reel (s.bass i δ)) + s.op₀ (reel (s.treble i δ))

/-- And on physical side. -/
def piece (i : Disk Y) (δ : Shot Stack) : Shot (K → ℝ) :=
  sendFixed s.op₁ (fun t => s.bass i (δ t)) + sendFixed s.op₀ (fun t => s.treble i (δ t))

section

omit [Fintype K] [Fintype L] [Harmony] [TorBoxAPI] [Freq] [Later]

lemma launch_eq (f : Folio Y) (d : Pair) :
    s.launch f d = ∑ i : Disk Y, s.spread i (d - f.base) := by
  let y := d - f.base
  simp only [spread, Finset.sum_add_distrib, ← map_sum]
  change s.op₁ (reel (fun x => joined χ x • s.low y x)) +
    s.op₀ (reel (fun x => joined χ x • s.high y x)) = _
  congr 3 <;> funext x <;>
    simp only [joined, Finset.sum_smul, Finset.sum_apply] <;> rfl

lemma spread_congr {i : Disk Y} {δ δ' : Pair}
    (e : Set.EqOn δ δ' (orbit i 0.5)) : s.spread i δ = s.spread i δ' := by
  have g (x) (hx : χ i x ≠ 0) :
      fst δ x = fst δ' x ∧ Change.jet δ x = Change.jet δ' x := by
    have hx := (pmask_pcut Y).supp i (subset_closure hx)
    have p : δ =ᶠ[𝓝 x] δ' := e.eventuallyEq_of_mem ((orbit_open ..).mem_nhds hx)
    have q : fst δ =ᶠ[𝓝 x] fst δ' := p.fun_comp Prod.fst
    exact ⟨q.eq_of_nhds, Prod.ext (e hx) (funext fun _ => q.pd_eq)⟩
  unfold spread
  congr 3
  · funext x
    by_cases hx : χ i x = 0
    · simp [bass, hx]
    simp only [bass, low, (g x hx).1]
  · funext x
    by_cases hx : χ i x = 0
    · simp [treble, hx]
    simp only [treble, high, (g x hx).1, (g x hx).2]

end

variable {s} {y : Shot Stack} {A : Amp J Stack}

namespace Tame

section
variable {b : Codec S} {F : Film b I J}

lemma bass (hs : s.Tame) (i : Disk Y) (h : F.Stave y 0 A) (g : Velvet S y) :
    F.Low (fun t => s.bass i (y t)) 0 (fun z => χ i z.x • s.lowBeam z.x (A z).1) ∧
      Velvet S (fun t => s.bass i (y t)) := by
  obtain ⟨l, v⟩ := hs.lo.window i h.low
    (g.mono fun _ ht => ht.mono fun e => e.fst)
  simp only [hs.lo_zero, smul_zero] at l
  exact ⟨l, v⟩

lemma treble (hs : s.Tame) (i : Disk Y) (h : F.Stave y 0 A) (g : Velvet S y) :
    F.High (fun t => s.treble i (y t)) 0
      (fun z => χ i z.x • s.highBeam z.x z.η (A z).1 (A z).2) ∧
    Velvet S (fun t => s.treble i (y t)) := by
  have gg : Velvet S (fun t => fst (y t)) :=
    g.mono fun _ ht => ht.mono fun e => e.fst
  obtain ⟨l, v⟩ := hs.bias.window i h.low gg
  obtain ⟨k, u⟩ := hs.lead.window i h.low gg
  have eq (δ : Pair) :
      s.treble i δ = fun x => χ i x • s.bias (x, fst δ x) +
        (χ i x • s.lead (x, fst δ x)) (Change.jet δ x) := by
    funext x
    rw [Braid.treble, high, smul_add]
    rfl
  simp only [eq]
  constructor
  · have t := l.high.add (k.touch h.jet_center)
    simp only [hs.bias_zero, Pi.zero_apply, map_zero, smul_zero, zero_add] at t
    simp only [← Pi.zero_def, add_zero] at t
    exact t
  · unfold Velvet
    filter_upwards [v, u, g] with t l k d
    filter_upwards [l, k, d] with _ l k d
    have j : ContDiff ℝ ∞ (Change.jet (y t)) :=
      d.prodMk (contDiff_pi.mpr fun i => d.fst.pd i (by decide))
    exact l.add (k.clm_apply j)

end

variable [AirAPI] [QTAPI] [WickTheory] [MaskTheory] {F : Film (air S) I J}

lemma piece (hs : s.Tame) (i : Disk Y) (h : F.Stave y 0 A) (g : Velvet S y) :
    Reading F (s.piece i y) (fun z => χ i z.x • s.oscillation z.x z.η (A z).1 (A z).2) ∧
    Silk S (s.piece i y) ∧
    ∀ᶠ t in S.hp, Ev (reel (s.piece i y t) = s.spread i (y t)) := by
  obtain ⟨l, v⟩ := hs.bass i h g
  obtain ⟨k, u⟩ := hs.treble i h g
  have d := hs.op₁.machine .id
  have e := hs.op₀.machine .id
  refine ⟨?_, ?_, ?_⟩
  · refine ((hs.op₁.play_low l).add (hs.op₀.play_high k)).congr (always fun _ _ => rfl)
      (.of_forall ?_)
    intro _ z _
    rw [Pi.add_apply, map_smul, map_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      smul_comm Complex.I, ← smul_add]
    rfl
  · unfold Silk
    filter_upwards [(silk_mk l.smooth v).send d, (silk_mk k.smooth u).send e] with t b c
    filter_upwards [b, c] with _ b c
    exact ⟨fun x n => congrArg₂ (·+·) (b.1 x n) (c.1 x n), b.2.add c.2⟩
  · filter_upwards [l.smooth, k.smooth] with t b c
    filter_upwards [d.replay b, e.replay c] with _ b c
    exact (map_add reel _ _).trans (congrArg₂ (·+·) b c)

end Tame
end Braid

end

/-!
## Preparation of the launch

The sweep solver has preserved all the disk film Staves. Assume a
synced symbol over noise is given for the Braid amplitude, reproducing
the predicted spectrum. We peel each disk reading back to an expression
on the unlocalized noise stock; summing, we can use the global launch
property of the noise.
-/

section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

open Beam.Pack SmoothBranching.DeckStat.Rh.Signals.Pack SmoothBranching.Constraint
variable [Freq] {S : Session}

lemma Seedable.of_reel [TorBoxAPI] {q : Spect I} {y : Shot (I → ℝ)}
    (r : Ready S q (fun t => reel (y t)))
    (h : ∀ᶠ t in S.hp, DeckStat.Rh.Active (y t) 1) (g : Silk S y)
    {u : Toss → Hy (FSeq 3 I)} (e : ∀ᶠ t in S.hp, Ev (reel (y t) = u t)) :
    Seedable S q u where
  ready := by
    obtain ⟨b, h⟩ := r
    refine ⟨b, ?_⟩
    filter_upwards [h, e] with _ a k
    obtain ⟨f, p, b⟩ := a
    exact ⟨f, p, b.congr (k.mono fun he => congrArg (· - _) he)⟩
  bounds := by
    filter_upwards [h, g.rapid, e] with t a r' k
    refine ⟨fun j => ?_, ?_⟩
    · simpa only [mul_one] using (a j).reel.congr k
    · filter_upwards [r', k] with _ r' he
      rw [← he]
      exact ⟨r', vflip_reel _⟩

variable [Later] [AirAPI] {Y : Mfd 3} [Pack Y]

/-- Noise and local tapes in one setup. -/
public structure Screen (S : Session) (F : PBun Y I) (q : Spect I) (u : Stock I)
    (T : Disk Y → Film (air S) I J) : Prop extends Casted S F q u where
  markers (i) : Marked (T i)
  localize (i) : Veil S (sendFixed (inbox F i) (play u) - play (T i).tape.run)

variable {L H : Type} [Fintype L] [Fintype H]

/-- A symbol on noise realizing the launch. -/
public structure Emits (F : PBun Y I) (q : Spect I) (T : Disk Y → Film (air S) I J)
    (A : Disk Y → Amp J Stack)
    (s : Braid K L H) (G : PBun Y K) (r : Spect K)
    (a : MSym 3 I K) : Prop extends WaveSymbol 0 a where
  sync : Synced 0.7 F G a
  power : Ev (∀ (i : Disk Y) (z : PS 3), z.1 ∈ orbit i 0.6 →
      a z * q z * (a z)ᴴ = r z)
  response (i : Disk Y) : Ev (∀ z, (T i).w z ≠ 0 →
    a (z.x, z.η) *ᵥ (T i).v z = s.oscillation z.x z.η (A i z).1 (A i z).2)

variable [DeliveryAPI]
  {F : PBun Y I} {q : Spect I} {u : Stock I} {T : Disk Y → Film (air S) I J}

namespace Screen

public lemma plugs (c : Screen S F q u T) (i) : Plugs (T i) (inbox F i) u :=
  ⟨c.pack, order_inbox F i, real_inbox F i, c.localize i⟩

variable [Harmony] [TorBoxAPI] [MaskTheory] [WickTheory] [QTAPI]
variable {s : Braid K L H} {G : PBun Y K} {r r' : Spect K} {a : MSym 3 I K}
  {A : Disk Y → Amp J Stack}

abbrev color (s : Braid K L H) (A : Disk Y → Amp J Stack) (i : Disk Y) :
    Amp J (K → ℂ) :=
  fun z => pcut Y i z.x • s.oscillation z.x z.η (A i z).1 (A i z).2

lemma veil (c : Screen S F q u T) (e : Emits F q T A s G r a)
    {y : Disk Y → Shot (K → ℝ)}
    (h : ∀ i, Reading (T i) (y i) (color s A i)) :
    Veil S ((fun t => ∑ i, y i t : Shot (K → ℝ)) -
      sendFixed (qt 0 (homCut a) ∘ₗ F.proj) (play u)) := by
  let B := qt 0 (homCut a)
  let U (i) := (B ∘ₗ byField (pcut Y i)) ∘ₗ inbox F i
  have g (i) : Veil S (y i - sendFixed (U i) (play u)) :=
    (c.markers i).veil (h i)
      ((relative_window F i e.toWaveSymbol).reading (c.plugs i) (by
        filter_upwards [e.response i] with _ g z hz
        rw [Matrix.smul_mulVec, g z hz]))
  refine (Veil.sum (s := .univ) fun i _ => g i).congr ?_
  filter_upwards [Silk.play c.pack] with t ht
  filter_upwards [ht] with _ ht
  simp only [Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply]
  exact congrArg (_ - ·) (sum_action F (smooth_const.mpr ht) B)

/-- Read out the launch from a solved sheet. -/
public theorem seedable (c : Screen S F q u T) (e : Emits F q T A s G r a)
    (hs : s.Tame) (fcast : Forecast G r r')
    {f : Folio Y} (w : f.Well) {d : Shot Stack}
    (g : Sweep.Made f T A d) :
    Seedable S r' (fun t => s.launch f (d t)) := by
  obtain ⟨v, h, k⟩ := g.model
  let z (i) : Shot Stack := fun t => v i t - f.base
  let u' (i) := s.piece i (z i)
  let y : Shot (K → ℝ) := fun t => ∑ i, u' i t
  have g (i) : Velvet S (z i) :=
    (h.velvet i).mono fun _ ht => ht.mono fun b => b.sub w.cd
  have j (i) := hs.piece i (h.stave i).fluct (g i)
  have read (i) : Reading (T i) (u' i) (color s A i) := (j i).1
  have wide (i) : ∀ᶠ t in S.hp, Wide (u' i t) 1 := (read i).wide
  refine Seedable.of_reel (y := y)
    (c.launch _ e.good e.parity e.sync e.power fcast (c.veil e read)) ?_ ?_ ?_
  · filter_upwards [eventually_all.mpr wide] with _ b
    exact .sum fun i _ => (b i).active
  · unfold Silk
    filter_upwards [eventually_all.mpr fun i => (j i).2.1] with t b
    filter_upwards [eventually_all.mpr b] with _ b
    rw [show y t = fun x => ∑ i, u' i t x from funext fun _ => Finset.sum_apply ..]
    exact ⟨fun x n => Finset.sum_congr rfl (fun i _ => (b i).1 x n),
      ContDiff.sum (fun i _ => (b i).2)⟩
  · filter_upwards [eventually_all.mpr k, eventually_all.mpr fun i => (j i).2.2] with t b l
    filter_upwards [eventually_all.mpr b, eventually_all.mpr l] with _ b l
    change reel (∑ i, u' i t) = s.launch f (d t)
    rw [map_sum, s.launch_eq]
    exact Finset.sum_congr rfl fun i _ => (l i).trans (s.spread_congr fun x hx =>
      congrArg (· - f.base x) (b i (orbit_mono (by norm_num) hx)).symm)

end Screen

end

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
