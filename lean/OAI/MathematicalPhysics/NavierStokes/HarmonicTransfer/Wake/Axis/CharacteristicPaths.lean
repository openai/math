module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.GeometryAndJets
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.RetardedMomentsForBroadWake
public import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportUniquenessOnStrip
import OAI.Analysis.AsymptoticField.RawContraction
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.DirectionalJets
import Mathlib.Analysis.Calculus.Deriv.Shift
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Point


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake.Axis
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

/-!
## Integration in delay

Primitive estimate for a source decaying like reciprocal width. For
derivatives we can apply the very same estimate by commutation.
-/

section
variable {p : Pt} {f g : Pt → 𝓡}

def step (r : 𝓡) (p : Pt) : Pt := (p.1, r * p.2)

/-- Average over delays from zero; includes the case of zero delay. -/
def avg (f : Pt → 𝓡) (p : Pt) : 𝓡 :=
  intervalIntegral 0 1 (fun r => f (step r p))

def prim (f : Pt → 𝓡) (p : Pt) : 𝓡 := p.2 * avg f p

lemma portion {r : 𝓡} (hr : r ∈ uIcc 0 1) (d : 𝓡) : r * d ∈ uIcc 0 d := by
  rw [uIcc_of_le zero_le_one] at hr
  simpa using (convex_uIcc (𝕜 := 𝓡) 0 d).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hr

/-- A domain closed towards zero delay. -/
class Roof (D : Set Pt) : Prop where
  isOpen : IsOpen D
  sub {p : Pt} (hp : p ∈ D) {d} (hd : d ∈ uIcc 0 p.2) : (p.1, d) ∈ D

instance : Roof domain where
  isOpen := openDomain
  sub hp _ hd := ⟨hp.1, shorter hp.2 hd⟩

section
variable {D : Set Pt} [Roof D]

lemma step_mem (hp : p ∈ D) {r} (hr : r ∈ uIcc 0 1) : step r p ∈ D :=
  Roof.sub hp (portion hr _)

lemma spread (hf : RegularOn f D) :
    RegularOn (fun x : Pt × 𝓡 => f (step x.2 x.1)) (D ×ˢ uIcc 0 1) :=
  hf.comp (by unfold step; fun_prop) (fun _ h => step_mem h.1 h.2)

lemma avg_reg (hf : RegularOn f D) : RegularOn (avg f) D :=
  (spread hf).intervalIntegral_const_open Roof.isOpen

lemma prim_reg (hf : RegularOn f D) : RegularOn (prim f) D :=
  RegularOn.id.snd.mul (avg_reg hf)

lemma avg_jet (hf : RegularOn f D) (hp : p ∈ D)
    {P : Set Site} {r} (hr : 0 ≤ r) (hz : 0 ∈ P) {M}
    (hj : ∀ s ∈ uIcc 0 1, JetBound (P ×ˢ ball r) f (step s p) M) :
    JetBound (P ×ˢ ball r) (avg f) p M := by
  rw [show M = ‖(1 : 𝓡) - 0‖ * M by simp]
  refine JetBound.ci (spread hf) Roof.isOpen hp (fun s hs => ?_)
  let l : Pt →L[𝓡] Pt := (ContinuousLinearMap.fst ..).prod (s • ContinuousLinearMap.snd ..)
  exact (hj s hs).comp (PositiveOrderJetBound.of_clm l ⟨hz, zero_ball hr⟩
    (fun _ h => ⟨h.1, um_mul_left (col_unit_le' hs) h.2⟩))

private lemma delayOrd {x} : OrdConnected {d | (x, d) ∈ D} where
  out' _ hd _ he x h := by
    rcases le_total x 0 with h' | h'
    · exact Roof.sub (D := D) hd (mem_uIcc.mpr (.inr ⟨h.1, h'⟩))
    · exact Roof.sub (D := D) he (mem_uIcc.mpr (.inl ⟨h', h.2⟩))

lemma along {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {h : Pt → Y} (hh : RegularOn h D) (hp : p ∈ D) :
    RegularOn (fun d => h (p.1, d)) (uIcc 0 p.2) :=
  hh.comp ((RegularOn.const _).prod .id) (fun _ => Roof.sub hp)

lemma prim_eq (hf : RegularOn f D) (hp : p ∈ D) :
    prim f p = intervalIntegral 0 p.2 (fun d => f (p.1, d)) := by
  simpa [prim, avg, step] using
    (intervalIntegral_unit (along hf hp).ni).symm

lemma prim_deriv (hf : RegularOn f D) (hp : p ∈ D) :
    HasDerivAt (fun d => prim f (p.1, d)) (f p) p.2 := by
  let S := {d | (p.1, d) ∈ D}
  have ni : NearlyInternalOn (fun d => f (p.1, d)) S :=
    hf.ni.comp ((NearlyInternalOn.const _).prod .id) (fun _ h => h)
  have hn : S ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt (Roof.isOpen.mem_nhds hp)
  have hd := hasDerivWithinAt_intervalIntegral delayOrd ni (Roof.sub hp left_mem_uIcc) hp
  exact (hd.hasDerivAt hn).congr_of_eventuallyEq
    (Eventually.mono hn (fun _ he => prim_eq hf he))

lemma fibers (hf : RegularOn f D) (hp : p ∈ D) :
    NearlyInternalOn (fun r => f (step r p)) (uIcc (0 : 𝓡) 1) :=
  (spread hf).ni.comp ((NearlyInternalOn.const _).prod .id) (fun _ h => ⟨hp, h⟩)

end

lemma along_deriv {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {h : Pt → Y} (hh : RegularAt h p) :
    HasDerivAt (fun d => h (p.1, d)) (dirDerivWithin univ ed h p) p.2 := by
  exact (hh.cdat ed).comp_hasDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

lemma expanse {d} (hd : d ∈ delays) (b : 𝓡) {g : 𝓡 → 𝓡}
    (hg : RegularOn g (uIcc 0 d)) {M}
    (h : ∀ s ∈ uIcc 0 d, ∃ c, HasDerivAt g c s ∧ ‖c‖ ≤ M / zSpan (b - s)) :
    ‖g d - g 0‖ ≤ M := by
  choose! D hdg hD using h
  have regD : NearlyInternalOn D (uIcc 0 d) := by
    rcases eq_or_ne 0 d with rfl | hne
    · rw [uIcc_self]; exact (NearlyInternalOn.const (D 0)).congr (by rintro _ rfl; exact rfl)
    have u := col_uniqueDiffOn_uIcc hne
    exact (hg.cd u 1).ni.congr fun s hs =>
      ((hdg s hs).hasDerivWithinAt.derivWithin (u s hs)).symm
  rw [← intervalIntegral_eq_sub hg.ni (fun s hs => (hdg s hs).hasDerivWithinAt)]
  exact intervalIntegral_zSpan (fun s => b - s) ((NearlyInternalOn.const _).sub .id)
    (fun s _ t _ => by rw [norm_sub_rev]; simp) (by simpa using hd.1) regD hD

/-- Separate short-delay corner bound and travel cost at *every* order. -/
lemma prim_jet (hf : RegularOn f domain) {M}
    (hj : ∀ p ∈ domain, JetBound cones f p (M / zSpan (z p.1 - p.2))) (hp : p ∈ domain) :
    JetBound cones (prim f) p M := by
  have hM : 0 ≤ M := by simpa using (le_div_iff₀ (zSpan_pos _)).mp (hj p hp).nonneg
  have corner : JetBound cones (prim f) (p.1, 0) M := by
    have hc : (p.1, 0) ∈ domain := ⟨hp.1, zeroMem⟩
    rw [← one_mul M]
    refine ((offsetD _ _ zero_le_one).cjet (by simp)).mul
      (avg_jet hf hc zero_le_one zero_cap (fun s hs => ?_))
    exact (hj _ (step_mem hc hs)).mono
      (div_le_self hM (one_le_zSpan _))
  have op := prim_reg hf
  have eq : EqOn (dirDerivWithin univ ed (prim f)) f domain := fun _ hx =>
    (along_deriv (op.regAt (openDomain.mem_nhds hx))).unique (prim_deriv hf hx)
  refine ⟨op.regAt (openDomain.mem_nhds hp), fun vs hv => ?_⟩
  refine um_pass ?_ (corner.bound vs hv)
  refine expanse hp.2 (z p.1) (along (op.cds_univ openDomain vs) hp) ?_
  intro s hs
  have hx : (p.1, s) ∈ domain := ⟨hp.1, shorter hp.2 hs⟩
  have h := op.regAt (openDomain.mem_nhds hx)
  refine ⟨_, along_deriv (h.cds vs), ?_⟩
  rw [← h.cds_dirDerivWithin, cds_congr_nhds (eq.eventuallyEq_of_mem (openDomain.mem_nhds hx)) vs]
  exact (hj _ hx).bound vs hv

lemma avg_sub_le (hf : RegularOn f domain) (hg : RegularOn g domain) (hp : p ∈ domain) {M}
    (h : ∀ d ∈ uIcc 0 p.2, ‖f (p.1, d) - g (p.1, d)‖ ≤ M) :
    ‖avg f p - avg g p‖ ≤ M := by
  rw [avg, avg, ← intervalIntegral_sub (fibers hf hp) (fibers hg hp)]
  exact norm_intervalIntegral_le_unit ((fibers hf hp).sub (fibers hg hp))
    (fun _ hr => h _ (portion hr _))

@[simp] lemma prim_zero (f) (x : Site) : prim f (x, 0) = 0 := by simp [prim]

lemma prim_sub_le (hf : RegularOn f domain) (hg : RegularOn g domain) (hp : p ∈ domain) {M}
    (h : ∀ d ∈ uIcc 0 p.2, ‖f (p.1, d) - g (p.1, d)‖ ≤ M / zSpan (z p.1 - d)) :
    ‖prim f p - prim g p‖ ≤ M := by
  have hr := along ((prim_reg hf).sub (prim_reg hg)) hp
  simpa using expanse hp.2 (z p.1) hr
    (fun s hs =>
      have hx : (p.1, s) ∈ domain := ⟨hp.1, shorter hp.2 hs⟩
      ⟨_, (prim_deriv hf hx).sub (prim_deriv hg hx), h s hs⟩)

end

/-!
## Variation inequalities for the ODE drift

Points matching in space coordinates and phase can vary in time
and speed. Speed variation has a strict weight (`k`) which pays
for its effect on the time drift; any long integral of speed-drift
differences will be harmless as we have a second weight factor
and axial decay to spare.
-/

section
abbrev k := Real.exp (-0.01)

omit [Scale] in
private lemma k_pos : 0 < k := by tfast
omit [Scale] in
private lemma k_lt : k < 1 := by tfast

structure Near (x x' : Site) (M : ℝ) : Prop where
  time : ‖t x - t x'‖ ≤ ‖emissionTimescale‖ * M
  axial : z x = z x'
  layer : y x = y x'
  speed : ‖q x - q x'‖ ≤ k * M
  phase : φ x = φ x'

variable {x x' : Site}

lemma nudge {a d} (ha : a ∈ qBand.dom) (hd : ‖d‖ ≤ E) (ho : Outer a → d = 0) :
    a + d ∈ qBand.dom := by
  by_cases h : Outer a
  · simpa [ho h]
  unfold Outer at h
  push Not at h
  apply qBand.Icc_dom
  change a + d ∈ Icc (1 / 2) 4
  exact Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num) (by norm_num)
    (near_Icc (show a ∈ Icc (2 / 3) 3 from h)
      (by simpa using hd.trans_lt (by tfast : E < 1))))

lemma q_jet {P : Set Site} (hx : x ∈ chart) (hq : ∀ v ∈ P, ‖q v‖ ≤ ‖B‖⁻¹) : JetBound P q x 1 :=
  (CJetOffset.of_clm q zero_le_one (fun v hv => (hq v hv).trans (by tfast))).cjet hx.norm.le

namespace Wind

variable (w : Wind)

lemma unorm (hx : x ∈ chart) : ‖w.u x‖ = 1 := by
  unfold u
  trop [hx.norm, (w.jetB x hx).norm]

lemma une (hx : x ∈ chart) : w.u x ≠ 0 :=
  norm_ne_zero_iff.mp ((w.unorm hx).trans_ne one_ne_zero)

lemma regU : RegularOn w.u chart := RegularOn.add (by fun_prop) w.regB

lemma regI : RegularOn w.i chart := w.regU.inv (fun _ => w.une)
lemma regJ : RegularOn w.j chart := (w.regW.mul w.regI).neg

lemma jetU (hx : x ∈ chart) : JetBound cap w.u x 1 :=
  ((q_jet (P := cap) hx (fun _ h => h.1.2)).add (w.jetB x hx)).mono (by trop)

lemma jetI (hx : x ∈ chart) : JetBound cap w.i x 1 :=
  (w.jetU hx).inv_unit (w.unorm hx)

lemma jetJ (hx : x ∈ chart) : JetBound cap w.j x (E / zSpan (z x)) :=
  ((w.jetW x hx).mul (w.jetI hx)).neg.mono (mul_one _).le

end Wind

variable {M : ℝ}

private lemma scale (h : Near x x' M) {s : 𝓡} (hs : ‖s‖ = (‖B‖ * M)⁻¹) (hM : 0 < M) :
    s • (x - x') ∈ cap := by
  let v := s • (x - x')
  change ((((‖t v‖ ≤ ξ ∧ ‖z v‖ ≤ 1) ∧ ‖y v‖ ≤ 1) ∧ ‖q v‖ ≤ ‖B‖⁻¹) ∧ ‖φ v‖ ≤ 1)
  simp only [v, map_smul, map_sub, h.axial, h.layer, h.phase, sub_self, smul_zero, norm_zero]
  exact ⟨⟨⟨⟨by trop [h.time, hs, hM], zero_le_one⟩, zero_le_one⟩,
    by trop [h.speed, hs, hM]⟩, zero_le_one⟩

private lemma seg (hx : x ∈ chart) (hx' : x' ∈ chart) {s} (hs : s ∈ Icc (0 : 𝓡) 1) :
    x' + s • (x - x') ∈ chart := by
  have priorOrd : prior.OrdConnected := ⟨fun _ _ _ hb _ h => earlier hb h.2⟩
  constructor <;> rw [map_add, map_smul, map_sub]
  · exact priorOrd.convex.add_smul_sub_mem hx'.time hx.time hs
  · exact yBand.ordConnected.convex.add_smul_sub_mem hx'.layer hx.layer hs
  · exact qBand.ordConnected.convex.add_smul_sub_mem hx'.speed hx.speed hs

private lemma lip {f : Site → 𝓡} (hf : RegularOn f chart)
    (hx : x ∈ chart) (hx' : x' ∈ chart) (h : Near x x' M) (hM : 0 < M)
    {A} (hj : ∀ y ∈ chart, z y = z x → JetBound cap f y A) :
    ‖f x - f x'‖ ≤ ‖B‖ * M * A := by
  have hp : 0 < ‖B‖ * M := mul_pos (by tfast) hM
  rw [mul_comm _ A]
  exact hf.step_to openChart (fun _ ht => seg hx hx' ht) (fun _ ht =>
    ((hj _ (seg hx hx' ht) (by simp [h.axial])).dirDerivWithin_of_cost _ hp (fun _ hs =>
      scale h hs hM)).norm)

lemma Wind.lipI (w : Wind) (hx : x ∈ chart) (hx' : x' ∈ chart) (h : Near x x' M) (hM : 0 < M) :
    ‖w.i x - w.i x'‖ ≤ k * M := by
  have b := lip w.regB hx hx' h hM (fun y hy _ => w.jetB _ hy)
  rw [Wind.i, Wind.i, inv_sub_inv (w.une hx) (w.une hx'), norm_div,
    norm_mul, w.unorm hx, w.unorm hx', one_mul, div_one, norm_sub_rev]
  rw [Wind.u, Wind.u, add_sub_add_comm]
  trop [h.speed, b, hM]

lemma Wind.lipJ (w : Wind) (hx : x ∈ chart) (hx' : x' ∈ chart) (h : Near x x' M) (hM : 0 < M) :
    ‖w.j x - w.j x'‖ ≤ k * (k * M) / zSpan (z x) :=
  (lip w.regJ hx hx' h hM (fun y hy e => show JetBound cap w.j y (E / zSpan (z x)) from
    e ▸ w.jetJ hy)).trans (by trop [hM, zSpan_pos (z x)])

end

/-!
## Backward characteristic with frozen phase
-/

section
open BroadInversion.Ray (dMax)

lemma long : dMax ∈ delays :=
  ⟨BroadInversion.Ray.norm_dMax.le, 0, by simp, BroadInversion.Ray.dMax_pos.le⟩

/-- Time correction (to mean passage rate) and speed correction,
parametrized by site and backward axial delay. -/
abbrev Trip := Pt → 𝓡 × 𝓡

namespace Trip

variable (r : Trip)

def tau (p : Pt) := (q p.1)⁻¹ + (r p).1

def foot (p : Pt) :=
  here (t p.1 - p.2 * r.tau p) (z p.1 - p.2) (y p.1) (q p.1 + (r p).2) (φ p.1)

/-- Invariants through the fixed point iteration. -/
structure Trial : Prop where
  reg : RegularOn r domain
  jet : ∀ p ∈ domain, JetBound cones r p E
  rim : ∀ p ∈ domain, Outer (q p.1) → (r p).2 = 0

def recip (w : Wind) (p : Pt) := w.i (r.foot p) - (q p.1)⁻¹
def drift (w : Wind) (p : Pt) := w.j (r.foot p)

def update (w : Wind) : Trip := fun p => (avg (r.recip w) p, prim (r.drift w) p)

structure Good (w : Wind) : Prop extends Trial r where
  equation : EqOn (r.update w) r domain

namespace Trial

lemma start : Trial (fun _ => 0) :=
  ⟨.const _, fun _ _ => (JetBound.const _).mono (by simp; tfast), fun _ _ _ => rfl⟩

private lemma reg_q_inv : RegularOn (fun p : Pt => (q p.1)⁻¹) domain :=
  RegularOn.inv (by fun_prop) (fun _ hp => hp.1.ne)

variable {r} (hr : Trial r) {p : Pt}
include hr

lemma regTau : RegularOn r.tau domain := reg_q_inv.add hr.reg.fst

lemma regFoot : RegularOn r.foot domain := by
  have h : RegularOn (fun p => p.1) domain := RegularOn.id.fst
  have u := h.fst.fst.fst
  exact ((((u.fst.sub (RegularOn.id.snd.mul hr.regTau)).prod (u.snd.sub RegularOn.id.snd)).prod
    h.fst.fst.snd).prod (h.fst.snd.add hr.reg.snd)).prod h.snd

lemma tau_norm (hp : p ∈ domain) : ‖r.tau p‖ = 1 := by
  have h : ‖(r p).1‖ ≤ E := (hr.jet p hp).fst.norm
  unfold tau
  trop [hp.1.norm, h]

lemma pace (hp : p ∈ domain) : 1 / 5 ≤ r.tau p :=
  (BroadInversion.Ray.tau_mem hp.1.speed (by
    simpa [tau] using (hr.jet p hp).fst.norm.trans (by tfast : E ≤ Real.exp (-0.25)))).1

lemma at_long {x} (hx : x ∈ chart) :
    t (r.foot (x, dMax)) < Time.start := by
  obtain ⟨_, hs, h⟩ := hx.time
  exact (tsub_le_tsub_right h _).trans_lt (BroadInversion.Ray.retarded_start hs
    (half_le_self BroadInversion.Ray.dMax_pos.le) (hr.pace (p := (x, dMax)) ⟨hx, long⟩))

lemma close (hp : p ∈ domain) : ‖q (r.foot p) - q p.1‖ ≤ E := by
  simpa [foot] using (hr.jet p hp).snd.norm

lemma maps : MapsTo r.foot domain chart := fun _ hp =>
  ⟨prior_delay hp.1.time hp.2 (le_trans (by norm_num) (hr.pace hp)) (hr.tau_norm hp).le,
    hp.1.layer, nudge hp.1.speed (hr.jet _ hp).snd.norm (hr.rim _ hp)⟩

omit hr in
private lemma offsetQi (hp : p ∈ domain) :
    CJetOffset cones (fun x => (q x.1)⁻¹) p ‖B‖⁻¹ := by
  have h := (offsetQ p).inv hp.1.ne (by trop [hp.1.norm])
  simpa only [hp.1.norm, inv_one, one_mul, mul_one] using h

lemma offsetTau (hp : p ∈ domain) : CJetOffset cones r.tau p ‖B‖⁻¹ :=
  ((offsetQi hp).add (hr.jet p hp).fst.toOffset).mono (by trop)

/-- A trial foot map is affordable. -/
lemma enters (hp : p ∈ domain) : PositiveOrderJetBound cones r.foot p cap := by
  have hd := offsetD p cap zero_le_one
  have X : PositiveOrderJetBound cones Prod.fst p cap :=
    positiveOrderJetBound_fst zero_cap fun _ h => h.1
  have ht : CJetOffset cones (fun p => t p.1) p ξ :=
    X.fst.fst.fst.fst.toOffset (by tfast)
  have hz : CJetOffset cones (fun p => z p.1) p 1 :=
    X.fst.fst.fst.snd.toOffset zero_le_one
  have ht := ht.sub_same ((hd.mul (hr.offsetTau hp)).mono (by trop [hr.tau_norm hp, hp.2.1]))
  have hz := hz.sub_same hd
  have hq := (offsetQ p).add_same ((hr.jet p hp).snd.toOffset.mono (by trop))
  exact (((ht.toMap.prod hz.toMap).prod X.fst.fst.snd).prod hq.toMap).prod X.snd

lemma regRecip (w : Wind) : RegularOn (r.recip w) domain :=
  (w.regI.comp hr.regFoot hr.maps).sub reg_q_inv

lemma regDrift (w : Wind) : RegularOn (r.drift w) domain :=
  w.regJ.comp hr.regFoot hr.maps

lemma velocityJet (w : Wind) (hp : p ∈ domain) :
    JetBound cones (fun p => w.u (r.foot p) - q p.1) p E := by
  have a := (hr.jet p hp).snd.add_same ((w.jetB _ (hr.maps hp)).comp (hr.enters hp))
  refine a.congr (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [Wind.u, foot, q_here, add_assoc, add_sub_cancel_left]

lemma jRecip (w : Wind) (hp : p ∈ domain) : JetBound cones (r.recip w) p E :=
  (hr.velocityJet w hp).inv_sub_unit (by tfast)
    (((offsetQ p).mono (by tfast)).cjet hp.1.norm.le) hp.1.norm

lemma next (w : Wind) : Trial (r.update w) where
  reg := (avg_reg (hr.regRecip w)).prod (prim_reg (hr.regDrift w))
  jet p hp := by
    rw [← max_self E]
    exact (avg_jet (hr.regRecip w) hp zero_le_one zero_cap
      (fun s hs => hr.jRecip w (step_mem hp hs))).prod
      (prim_jet (hr.regDrift w) (fun p hp => (w.jetJ (hr.maps hp)).comp (hr.enters hp)) hp)
  rim p hp ho := by
    change prim _ _ = _
    rw [prim_eq (hr.regDrift w) hp]
    trans intervalIntegral 0 p.2 (fun _ => (0 : 𝓡))
    · refine intervalIntegral_congr (fun s hs => ?_)
      have hx : (p.1, s) ∈ domain := ⟨hp.1, shorter hp.2 hs⟩
      have h : Outer (q (r.foot (p.1, s))) := by simpa [foot, hr.rim _ hx ho] using ho
      rw [drift, Wind.j, w.support _ (hr.maps hx) h, zero_mul, neg_zero]
    · simp

end Trial

variable {r} {s : Trip} {M : ℝ}

-- Sup norm, with a tighter budget for the speed correction.
private def Gap (r : Trip) (M : ℝ) : Prop :=
  0 < M ∧ ∀ p ∈ domain, ‖(r p).1‖ ≤ M ∧ ‖(r p).2‖ ≤ k * M

private lemma improves (w : Wind) (hr : r.Trial) (hs : s.Trial)
    (h : Gap (r - s) M) : Gap (r.update w - s.update w) (k * M) := by
  obtain ⟨hM, h⟩ := h
  refine ⟨mul_pos k_pos hM, ?_⟩
  have close x (hx : x ∈ domain) : Near (r.foot x) (s.foot x) M := by
    refine ⟨?_, Eq.refl (z x.1 - x.2), Eq.refl (y x.1), ?_, Eq.refl (φ x.1)⟩
    · simp only [foot, t_here]
      rw [norm_sub_rev, sub_sub_sub_cancel_left,
        ← mul_sub, tau, tau, add_sub_add_left_eq_sub]
      exact norm_mul_le_of_le hx.2.1 (h x hx).1
    · simp only [foot, q_here]
      rw [add_sub_add_left_eq_sub]
      exact (h x hx).2
  intro p hp
  refine ⟨avg_sub_le (hr.regRecip w) (hs.regRecip w) hp ?_,
    prim_sub_le (hr.regDrift w) (hs.regDrift w) hp ?_⟩
  · intro d hd
    have hx : (p.1, d) ∈ domain := ⟨hp.1, shorter hp.2 hd⟩
    rw [recip, recip, sub_sub_sub_cancel_right]
    exact w.lipI (hr.maps hx) (hs.maps hx) (close _ hx) hM
  · intro d hd
    have hx : (p.1, d) ∈ domain := ⟨hp.1, shorter hp.2 hd⟩
    exact w.lipJ (hr.maps hx) (hs.maps hx) (close _ hx) hM

/-- Picard iteration in a trial space closed under uniform convergence on-domain. -/
lemma exists_good (w : Wind) : ∃ r : Trip, r.Good w := by
  have start : Gap ((0 : Trip).update w) 1 := by
    refine ⟨zero_lt_one, fun p hp => ?_⟩
    have h := (Trial.start.next w).jet p hp
    exact ⟨h.fst.norm.trans (by tfast), h.snd.norm.trans (by tfast)⟩
  suffices ∃ r : Trip, r.Trial ∧ Gap r 1 ∧ EqOn (r.update w) r domain by
    obtain ⟨r, hr, -, e⟩ := this
    exact ⟨r, hr, e⟩
  refine raw_contraction (C := 1) (F := fun r : Trip => r.update w) ?_ ?_ ?_ Trial.start
    (fun _ h => h.next w) ?_ zero_le_one start k_pos.le k_lt
    (fun _ _ _ hr hs _ h => mul_comm k _ ▸ improves w hr hs h)
  · rintro _ _ _ _ ⟨ha, h⟩ ⟨_, g⟩ e
    refine ⟨ha, fun p hp => ⟨um_sub (h p hp).1 ((g p hp).1.trans e), um_sub (h p hp).2
      ((g p hp).2.trans (mul_le_mul_of_nonneg_left e k_pos.le))⟩⟩
  · rintro _ _ ha ⟨_, h⟩ p hp
    rw [one_mul]
    exact max_le (h p hp).1 ((h p hp).2.trans (mul_le_of_le_one_left ha k_lt.le))
  · exact fun _ _ _ h ht => ⟨(h 0).1, fun p hp =>
      ⟨le_of_tendsto' (Tendsto.fst_nhds (ht.tendsto_at hp)).norm (fun n => ((h n).2 p hp).1),
       le_of_tendsto' (Tendsto.snd_nhds (ht.tendsto_at hp)).norm (fun n => ((h n).2 p hp).2)⟩⟩
  · intro _ hu _ _ _ ht
    obtain ⟨reg, jet⟩ := limit (fun n => (hu n).reg) (fun n => (hu n).jet) ht
    exact ⟨reg, jet, fun p hp h => tendsto_nhds_unique (Tendsto.snd_nhds (ht.tendsto_at hp))
      (by simp [fun n => (hu n).rim p hp h])⟩

end Trip

end

/-!
## Properties of the characteristic
-/

section
namespace Wind

/-- A solution on a fixed delay interval. -/
structure Arc (w : Wind) (x : Site) (d : 𝓡) (g : 𝓡 → Site) : Prop where
  start : g 0 = x
  reg : RegularOn g (uIcc 0 d)
  maps : MapsTo g (uIcc 0 d) chart
  deriv : ∀ s ∈ uIcc 0 d, HasDerivAt g (-(w.V (g s))) s

namespace Arc

variable {w : Wind} {x : Site} {d : 𝓡} {f g : 𝓡 → Site}

private lemma project (hf : w.Arc x d f) (l : Site →L[𝓡] 𝓡) {s} (hs : s ∈ uIcc 0 d) :
    HasDerivAt (fun t => l (f t)) (-(l (w.V (f s)))) s := by
  rw [← map_neg]
  exact l.hasFDerivAt.comp_hasDerivAt _ (hf.deriv _ hs)

-- Constant drifts
private lemma line (hf : w.Arc x d f) (l : Site →L[𝓡] 𝓡) (a : 𝓡)
    (e : ∀ y, l (w.V y) = a) {s} (hs : s ∈ uIcc 0 d) :
    l (f s) = l x - s * a := by
  have h := intervalIntegral_eq_sub_of_deriv ordConnected_uIcc (hf.reg.ni.clm l) (g := fun _ => -a)
    (fun t ht => by rw [← e (f t)]; exact hf.project l ht) left_mem_uIcc hs
  simp [hf.start] at h
  linear_combination -h

private lemma deriv_gap (hf : w.Arc x d f) (hg : w.Arc x d g) (l : Site →L[𝓡] 𝓡)
    {s} (hs : s ∈ uIcc 0 d) :
    HasDerivAt (fun t => l (f t) - l (g t)) (-(l (w.V (f s)) - l (w.V (g s)))) s := by
  rw [neg_sub']
  exact (hf.project l hs).sub (hg.project l hs)

private lemma axis (hf : w.Arc x d f) {s} (hs : s ∈ uIcc 0 d) : z (f s) = z x - s := by
  simpa using hf.line z 1 (fun _ => rfl) hs

private lemma closes (hd : d ∈ delays) (hf : w.Arc x d f) (hg : w.Arc x d g)
    {M : ℝ}
    (hi : ∀ s ∈ uIcc 0 d, ‖w.i (f s) - w.i (g s)‖ ≤ M)
    (hj : ∀ s ∈ uIcc 0 d, ‖w.j (f s) - w.j (g s)‖ ≤ k * M / zSpan (z (f s))) :
    ∀ s ∈ uIcc 0 d, Near (f s) (g s) M := by
  intro s hs
  have pay (l : Site →L[𝓡] 𝓡) {R : ℝ}
      (h : ∀ s ∈ uIcc 0 d, ‖l (w.V (f s)) - l (w.V (g s))‖ ≤ R / zSpan (z (f s))) :
      ‖l (f s) - l (g s)‖ ≤ R := by
    have hm := uIcc_subset_uIcc left_mem_uIcc hs
    simpa only [hf.start, hg.start, sub_self, sub_zero] using expanse (shorter hd hs)
      (z x) (((hf.reg.clm l).sub (hg.reg.clm l)).mono hm) (M := R) fun a ha =>
        ⟨_, hf.deriv_gap hg l (hm ha), by rw [norm_neg, ← hf.axis (hm ha)]; exact h a (hm ha)⟩
  refine ⟨pay t ?_, (hf.axis hs).trans (hg.axis hs).symm, ?_, pay q ?_, ?_⟩
  · intro a ha
    exact (hi a ha).trans ((le_div_iff₀' (zSpan_pos _)).mpr
      (mul_le_mul_of_nonneg_right (zSpan_le _) ((norm_nonneg _).trans (hi a ha))))
  · rw [hf.line _ _ (fun _ => rfl) hs, hg.line _ _ (fun _ => rfl) hs]
  · intro a ha
    simpa only [V, q_here, ← neg_sub', norm_neg] using hj a ha
  · rw [hf.line _ _ (fun _ => rfl) hs, hg.line _ _ (fun _ => rfl) hs]

lemma unique (hd : d ∈ delays) (hf : w.Arc x d f) (hg : w.Arc x d g) :
    f d = g d := by
  have all n : ∀ s ∈ uIcc 0 d, Near (f s) (g s) (k ^ (n : ℕ)) := by
    induction n with
    | zero =>
      rw [pow_zero]
      refine closes hd hf hg (fun s hs =>
        um_sub (w.jetI (hf.maps hs)).norm (w.jetI (hg.maps hs)).norm) ?_
      intro s hs
      have b := (w.jetJ (hg.maps hs)).norm
      rw [(hg.axis hs).trans (hf.axis hs).symm] at b
      exact (um_sub (w.jetJ (hf.maps hs)).norm b).trans
        (div_le_div_of_nonneg_right (by tfast) (zSpan_pos _).le)
    | succ n ih =>
      rw [pow_succ']
      exact closes hd hf hg
        (fun s hs => w.lipI (hf.maps hs) (hg.maps hs) (ih s hs) (pow_pos k_pos _))
        (fun s hs => w.lipJ (hf.maps hs) (hg.maps hs) (ih s hs) (pow_pos k_pos _))
  have hi := all 0 d right_mem_uIcc
  have lim (a : ℝ) : Tendsto (fun n : ℕ => a * k ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one k_pos.le k_lt).const_mul a
  have ht := ge_of_tendsto (lim _) (Eventually.of_forall
    (fun n => (all n d right_mem_uIcc).time))
  have hq := ge_of_tendsto (lim _) (Eventually.of_forall
    (fun n => (all n d right_mem_uIcc).speed))
  simp only [norm_le_zero_iff, sub_eq_zero] at ht hq
  exact Prod.ext (Prod.ext (Prod.ext (Prod.ext ht hi.axial) hi.layer) hq) hi.phase

end Arc
end Wind

namespace Trip.Good

variable {w : Wind} {r : Trip} (hr : r.Good w)
include hr

lemma avg_eq {p} (hp : p ∈ domain) :
    r.tau p = avg (fun p => w.i (r.foot p)) p := by
  rw [tau, ← hr.equation hp]
  change _ + avg (r.recip w) p = _
  have h := fibers (w.regI.comp hr.regFoot hr.toTrial.maps) hp
  rw [avg, avg]
  change _ + intervalIntegral 0 1 (fun s => w.i (r.foot (step s p)) - (q p.1)⁻¹) = _
  rw [intervalIntegral_sub h (.const _), intervalIntegral_const, sub_zero, one_smul, add_sub_cancel]

lemma foot_eq {p} (hp : p ∈ domain) :
    r.foot p = here (t p.1 - prim (fun p => w.i (r.foot p)) p)
      (z p.1 - p.2) (y p.1) (q p.1 + prim (r.drift w) p) (φ p.1) := by
  rw [foot, hr.avg_eq hp, ← hr.equation hp]; rfl

lemma zero {x} (hx : x ∈ chart) : r.foot (x, 0) = x := by
  rw [hr.foot_eq (p := (x, 0)) ⟨hx, zeroMem⟩]
  simp only [prim_zero, sub_zero, add_zero]
  rfl

lemma deriv {p} (hp : p ∈ domain) :
    HasDerivAt (fun d => r.foot (p.1, d)) (-(w.V (r.foot p))) p.2 := by
  have ht := (prim_deriv (w.regI.comp hr.regFoot hr.toTrial.maps) hp).const_sub (t p.1)
  have hz := (hasDerivAt_id' p.2).const_sub (z p.1)
  have hq := (prim_deriv (hr.regDrift w) hp).const_add (q p.1)
  simp only [Wind.V, here, Prod.neg_mk, neg_zero, neg_neg]
  exact ((((ht.prodMk hz).prodMk (hasDerivAt_const _ (y p.1))).prodMk hq).prodMk
    (hasDerivAt_const _ (φ p.1))).congr_of_eventuallyEq
      (Eventually.mono (openDelay.mem_nhds hp.2) fun _ hd =>
        hr.foot_eq (p := (p.1, _)) ⟨hp.1, hd⟩)

lemma arc {x d} (hx : x ∈ chart) (hd : d ∈ delays) :
    w.Arc x d (fun s => r.foot (x, s)) :=
  ⟨hr.zero hx,
    (along hr.regFoot (p := (x, d)) ⟨hx, hd⟩),
    fun _ hs => hr.toTrial.maps ⟨hx, shorter hd hs⟩,
    fun s hs => hr.deriv (p := (x, s)) ⟨hx, shorter hd hs⟩⟩

lemma semigroup {x d a} (hx : x ∈ chart) (hd : d ∈ delays) (ha : ‖a‖ ≤ 1) :
    r.foot (r.foot (x, a), d) = r.foot (x, d + a) := by
  have hxa := hr.toTrial.maps (x := (x, a)) ⟨hx, short ha⟩
  refine Wind.Arc.unique (g := fun s => r.foot (x, s + a)) hd (hr.arc hxa hd) ?_
  have h {s} (hs : s ∈ uIcc 0 d) : (x, s + a) ∈ domain := ⟨hx, delay_add (shorter hd hs) ha⟩
  exact ⟨by simp, hr.regFoot.comp ((RegularOn.const _).prod (RegularOn.id.add (.const _))) (fun _ => h),
    fun _ hs => hr.toTrial.maps (h hs), fun s hs => (hr.deriv (h hs)).comp_add_const s a⟩

/-- Varying the later endpoint, keeping the earlier fixed. -/
lemma shift {p} (hp : p ∈ domain) :
    HasDerivAt (fun a => (r.foot (p.1, -a), p.2 + a)) (w.V p.1, 1) 0 := by
  have hx : (p.1, 0 - 0) ∈ domain := ⟨hp.1, by rw [sub_zero]; exact zeroMem⟩
  refine HasDerivAt.prodMk ?_ ((hasDerivAt_id' _).const_add _)
  simpa only [zero_sub, neg_zero, hr.zero hp.1, neg_neg] using (hr.deriv hx).comp_const_sub 0 0

lemma endpoint {p} (hp : p ∈ domain) :
    HasRegularDerivAlongAt p (w.V p.1, 1) r.foot 0 := by
  have h := hr.regFoot.regAt (openDomain.mem_nhds hp)
  refine ⟨h, ?_⟩
  simp only [dirDerivWithin_univ]
  apply HasDerivAt.unique (h.diff.hasFDerivAt.comp_hasDerivAt_of_eq _ (hr.shift hp)
    (by simp [hr.zero hp.1]))
  apply (hasDerivAt_const 0 (r.foot p)).congr_of_eventuallyEq
  filter_upwards [um_box_mem_nhds (X := 𝓡) one_pos] with a ha
  simp only [Function.comp_apply]
  rw [hr.semigroup hp.1 (delay_add hp.2 ha) (by rw [norm_neg]; exact ha),
    add_neg_cancel_right]

end Trip.Good

/-- Advance independent phase. -/
def turn (x : Site) (e : 𝓡) : Site := (x.1, φ x + e)

lemma turn_mem {x} (hx : x ∈ chart) (e : 𝓡) : turn x e ∈ chart := ⟨hx.time, hx.layer, hx.speed⟩

lemma Trip.Good.turnFoot {w : Wind} {r : Trip} (hr : r.Good w) {p} (hp : p ∈ domain)
    {e : 𝓡} (h : ∀ d ∈ uIcc 0 p.2,
      w.V (turn (r.foot (p.1, d)) e) = w.V (r.foot (p.1, d))) :
    r.foot (turn p.1 e, p.2) = turn (r.foot p) e := by
  refine Wind.Arc.unique (g := fun d => turn (r.foot (p.1, d)) e) hp.2
    (hr.arc (turn_mem hp.1 _) hp.2) ?_
  have base := hr.arc hp.1 hp.2
  refine ⟨congrArg (turn · e) base.start, ?_, fun s hs => turn_mem (base.maps hs) e, ?_⟩
  · exact base.reg.fst.prod (base.reg.snd.add (.const _))
  · intro s hs
    rw [h s hs]
    exact (base.deriv s hs).fst.prodMk ((base.deriv s hs).snd.add_const e)

end

end HarmonicTransfer.Wake.Axis
end

end OAI.MathematicalPhysics.NavierStokes
