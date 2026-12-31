module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.ConstructionOnSequenceOfRegimes
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.AsymptoticField.Step


open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative Calculus.JetBounds
open Harmonic.SolidHarmonic NormEstimates VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.PhysicalTransfer.Layer

open AsymptoticField Function Set

@[expose] public section
open Transfer Slot

variable [Scale]

class Weather where
  v : ℕ → ℝ → R3 → R3
  vc : 𝓡 → AsymptoticVector3 → AsymptoticVector3

open Weather
variable [Params] [Capacity] [Nominal] [Event] [PreludeSeq] [PortsSeq] [Weather]

/-- A smooth representative for the incident. Notice that `vc` itself
need only match `ambient` with clearance. -/
class WeatherLaw : Prop where
  sm : RepField v vc (Icc Nominal.launch last)
  agree : ∀ s ∈ Icc Nominal.launch last, ∀ x, clearance s x → vc s x = Event.ambient s x
  real : Ev i, Prescribed (tempos i) (plans i) (ports i) (v i)

end

namespace Weather

open Filter
open scoped ContDiff Topology FastNormed FastVector FastRealJet FastCol FastVJet

-- Point (and representative) by point: tameness in all orders, and the correct value.
theorem sm_local [Scale] {X Y V W : Type}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ V] [NormedSpace ℝ W]
    [Model X (fun _ => V)] [Model Y (fun _ => W)]
    {f : ℕ → V → W} {F : X → Y} {S : Set X}
    (h : ∀ x z, z ∈ S → Represents x z → TameAt f x ∧ Represents (fun i => f i (x i)) (F z)) :
    SMRepOn f F S :=
  ⟨fun x z hz hx => (h x z hz hx).1, fun x z hz hx => (h x z hz hx).2⟩

/-! ## Splice of the two regular commands, both zero near tBack

Physical vanishing on some neighborhood suffices; no uniform margin
needed as either side has the required smoothness.
-/

section Splice

theorem left {E : Type} {t s : ℝ} {f g : ℝ → E}
    (h : s ≤ t) (hn : f =ᶠ[𝓝 t] g) :
    (fun r => if r ≤ t then f r else g r) =ᶠ[𝓝 s] f := by
  rcases h.eq_or_lt with rfl | h
  · filter_upwards [hn] with r hr
    simp [hr]
  · filter_upwards [gt_mem_nhds h] with r hr
    exact ite_eq_left hr.le

theorem right {E : Type} {t s : ℝ} (f g : ℝ → E) (h : t < s) :
    (fun r => if r ≤ t then f r else g r) =ᶠ[𝓝 s] g := by
  filter_upwards [lt_mem_nhds h] with r hr
  exact ite_eq_right hr.not_ge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_splice {f g : ℝ → E} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hn : f =ᶠ[𝓝 t] g) :
    ContDiff ℝ ∞ (fun r => if r ≤ t then f r else g r) := by
  refine contDiff_iff_contDiffAt.mpr fun s => ?_
  rcases le_or_gt s t with h | h
  · exact hf.contDiffAt.congr_of_eventuallyEq (left h hn)
  · exact hg.contDiffAt.congr_of_eventuallyEq (right _ _ h)

theorem sm_splice [Scale] {f g : ℕ → ℝ → E} {F G : 𝓡 → Col E}
    {t : ℕ → ℝ} {u : 𝓡} {I : Set 𝓡}
    (hf : SMRepOn f F I) (hg : SMRepOn g G I) (ht : Represents t u)
    (hn : Ev i, f i =ᶠ[𝓝 (t i)] g i) :
    SMRepOn (fun i r => if r ≤ t i then f i r else g i r)
      (fun s => if s ≤ u then F s else G s) I := by
  refine sm_local fun r s hs hr => ?_
  rcases ultra.eventually_or.mp (Eventually.of_forall (fun i => le_or_gt (r i) (t i))) with h | h
  · rw [ite_eq_left (hr.le ht h)]
    exact ⟨(hf.tameOn hs hr).congr ((h.and hn).mono fun _ ⟨a, b⟩ => left a b),
      (hf.repOn hs hr).congr (h.mono fun _ a => (ite_eq_left a).symm)⟩
  · have h' := ht.le hr (h.mono fun _ a => a.le)
    have e : (if s ≤ u then F s else G s) = G s := by
      rcases h'.eq_or_lt with rfl | h'
      · simpa using (hf.repOn hs ht).eq_of_eq (hg.repOn hs ht)
          (hn.mono fun _ a => a.eq_of_nhds)
      · exact ite_eq_right h'.not_ge
    rw [e]
    exact ⟨(hg.tameOn hs hr).congr (h.mono fun _ a => right _ _ a),
      (hg.repOn hs hr).congr (h.mono fun _ a => (ite_eq_right a.not_ge).symm)⟩

end Splice

/-! ## Cutting the singular field in the bore core -/

section Chop

variable {d : ℕ}

def chop (j : VJet d) (x : R3) : R3 :=
  Real.smoothTransition (‖x‖ ^ 2 - 1) • j.outer x

theorem chop_zero (x : R3) : chop (0 : VJet d) x = 0 := by
  simp [chop, VJet.outer]

theorem chop_eq (j : VJet d) (x : R3) (hx : 2 ≤ ‖x‖) : chop j x = j.outer x := by
  rw [chop, Real.smoothTransition.one_of_one_le, one_smul]
  nlinarith

theorem chop_small {p : VJet d × R3} (hp : ‖p.2‖ ^ 2 < 1) :
    uncurry chop =ᶠ[𝓝 p] 0 := by
  filter_upwards [(continuous_snd.norm.pow 2).continuousAt.eventually
    (gt_mem_nhds hp)] with q h
  change ‖q.2‖ ^ 2 < 1 at h
  change chop _ _ = 0
  rw [chop, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt h)), zero_smul]

theorem smooth_chop [HarmEvalTheory] : ContDiff ℝ ∞ (uncurry (chop (d := d))) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p.2 = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (chop_small (by simp [hp]))
  · have h : ContDiff ℝ ∞ (fun q : VJet d × R3 => Real.smoothTransition (‖q.2‖ ^ 2 - 1)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_snd.norm_sq (𝕜 := ℝ)).sub contDiff_const)
    exact h.contDiffAt.smul (HarmEvalTheory.smooth_outer hp)

variable [Scale]

def chopped (j : Col (VJet d)) (x : CEu 3) : CEu 3 :=
  cstep ((cmag x) ^ 2 - 1) • CEu.ofVc (VJet.couter j x.toVc)

theorem sm_chop [HarmEvalTheory] :
    SMRep (fun _ => uncurry (chop (d := d))) (uncurry chopped) := by
  have h1 : SMRep (fun _ (x : R3) => Real.smoothTransition (‖x‖ ^ 2 - 1))
      (fun x : CEu 3 => cstep ((cmag x) ^ 2 - 1)) :=
    sm_cstep.comp_univ (CEu.sm_sq.sub SMRepOn.one)
  have h2 : SMRepOn (fun _ => uncurry (chop (d := d))) (uncurry chopped) {p | p.2 ≠ 0} :=
    (h1.comp_univ SMRepOn.id.snd).smul (HarmEvalTheory.rep_outer d)
  refine sm_local fun q p _ h => ?_
  by_cases hp : p.2 = 0
  · have e : Ev i, uncurry chop =ᶠ[𝓝 (q i)] 0 :=
      ((h.snd.cmag.pow 2).lt Represents.one (by simp [hp])).mono fun _ hh => chop_small hh
    refine ⟨(TameAt.const PolyGrowth.zero).congr e, ?_⟩
    have : uncurry chopped p = 0 := by
      change chopped p.1 p.2 = 0
      rw [chopped, hp, cmag_zero, cstep_zero_of_nonpos (by norm_num), zero_smul]
    rw [this]
    exact Represents.zero.congr (e.mono fun _ hi => hi.eq_of_nhds.symm)
  · exact ⟨h2.tameOn hp h, h2.repOn hp h⟩

end Chop

/-! ## Extension as an ordinary smooth field -/

section Extension

variable [Params] [Capacity]

/-- Physical incident field, before the far cutoff. -/
def localField (u : Regime) (m : Prelude) (p : Ports) (s : ℝ) (x : R3) : R3 :=
  u.eval (if s ≤ u.tBack then m.main s else p.H s) x +
    u.n • chop (p.J (u.psi s)) (u.n • (x - u.center s))

def horizon (u : Regime) : ℝ := max u.readRad (u.T ^ u.T + 1)

/-- Extended physical incident field. -/
def extend (u : Regime) (m : Prelude) (p : Ports) (s : ℝ) (x : R3) : R3 :=
  cutBall 0 (horizon u) (horizon u + 1) x • localField u m p s x

structure OpenJoins (u : Regime) (m : Prelude) (p : Ports) : Prop where
  main : ContDiff ℝ ∞ m.main
  main_zero : ∀ s, 0.30 ≤ s → m.main s = 0
  regular : ContDiff ℝ ∞ p.H
  gap : ∀ᶠ s in 𝓝 u.tBack, p.H s = 0
  singular : ContDiff ℝ ∞ p.J
  negative : ∀ s, s ≤ aStar → p.J s = 0

variable {u : Regime} {m : Prelude} {p : Ports}

theorem OpenJoins.near (h : OpenJoins u m p) : m.main =ᶠ[𝓝 u.tBack] p.H := by
  have hu := u.reset_lt_place.trans u.place_lt_back
  filter_upwards [lt_mem_nhds hu, h.gap] with s hs hs'
  exact (h.main_zero s (le_of_lt hs)).trans hs'.symm

theorem smooth [HarmEvalTheory] (h : OpenJoins u m p) :
    ContDiff ℝ ∞ (uncurry (extend u m p)) := by
  have hcut : ContDiff ℝ ∞ (fun r : ℝ × R3 =>
      cutBall 0 (horizon u) (horizon u + 1) r.2) :=
    contDiff_cutBall.comp contDiff_snd
  have hreg := smooth_splice h.main h.regular h.near
  have hpair : ContDiff ℝ ∞ (fun r : ℝ × R3 =>
      (p.J (u.psi r.1), u.n • (r.2 - u.center r.1))) :=
    (h.singular.comp (u.psi_cd.comp contDiff_fst)).prodMk
      ((contDiff_snd.sub (u.center_cd.comp contDiff_fst)).const_smul _)
  have hcore : ContDiff ℝ ∞ (fun r : ℝ × R3 =>
      u.n • chop (p.J (u.psi r.1)) (u.n • (r.2 - u.center r.1))) :=
    (smooth_chop.comp hpair).const_smul _
  have hfield : ContDiff ℝ ∞ (uncurry (localField u m p)) :=
    (u.smooth_eval.comp ((hreg.comp contDiff_fst).prodMk contDiff_snd)).add hcore
  exact hcut.smul hfield

omit [Capacity] in
theorem nhds_workspace {s : ℝ} {x : R3} (hx : u.workspace s x) :
    ∀ᶠ y in 𝓝 x, u.workspace s y := by
  have hnear : ∀ᶠ y in 𝓝 x, ‖y‖ < u.readRad :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hx.1)
  by_cases h : u.issue ≤ s
  · have hfar : ∀ᶠ y in 𝓝 x, 0.2 * u.rStar < ‖y - u.center s‖ :=
      (continuous_id.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds (hx.2 h))
    exact (hnear.and hfar).mono fun _ hy => ⟨hy.1, fun _ => hy.2⟩
  · exact hnear.mono fun _ hy => ⟨hy, fun g => (h g).elim⟩

omit [Capacity] in
theorem workspace_far {s : ℝ} {x : R3} (hR : 10 ≤ u.Rc)
    (hx : u.workspace s x) (h : u.issue ≤ s) :
    2 ≤ ‖u.n • (x - u.center s)‖ := by
  have hy := hx.2 h
  rw [Regime.rStar, ← mul_div_assoc, div_lt_iff₀ u.n_pos] at hy
  rw [norm_smul, Real.norm_of_nonneg u.n_pos.le]
  linarith

theorem prescribed [HarmEvalTheory] [HarmTheory] (hp : OpenJoins u m p) (hR : 10 ≤ u.Rc) :
    Prescribed u m p (extend u m p) := by
  have hb : 0 < horizon u := u.readRad_pos.trans_le (le_max_left _ _)
  have h1 := lt_add_one (horizon u)
  have he : ∀ s x, u.workspace s x → extend u m p s x = u.incident m p s x := by
    intro s x hx
    have hx' : dist x 0 ≤ horizon u := by rw [dist_zero_right]; exact hx.1.le.trans (le_max_left ..)
    rw [extend, cutBall_one h1 hx', one_smul, localField, Regime.incident]
    refine congrArg₂ (· + ·) (by split <;> rfl) ?_
    by_cases h : u.issue ≤ s
    · rw [ite_eq_left h, chop_eq _ _ (workspace_far hR hx h)]
    · have : u.psi s ≤ aStar :=
        (u.psi_strictMono.monotone (le_of_not_ge h)).trans_eq u.psi_issue
      rw [ite_eq_right h, hp.negative _ this, chop_zero, smul_zero]
  refine ⟨smooth hp, ⟨horizon u + 1, ?_⟩, ?_, he⟩
  · intro s x hx
    by_contra! hy
    apply hx
    rw [extend, cutBall_zero hb.le h1 (by rw [dist_zero_right]; exact hy.le), zero_smul]
  intro s x hx
  have hr (j : VJet degree) : IsPotentialAt (u.eval j) x :=
    IsPotentialAt.comp_smul (VJet.pot_eval j _)
  refine IsPotentialAt.congr (v := u.incident m p s) ?_ ((nhds_workspace hx).mono (he s))
  unfold Regime.incident
  apply IsPotentialAt.add
  · by_cases hs : s ≤ u.tBack
    · simp only [ite_eq_left hs]; exact hr _
    · simp only [ite_eq_right hs]; exact hr _
  by_cases h : u.issue ≤ s
  · simp only [ite_eq_left h]
    have hy := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2).trans_le (workspace_far hR hx h))
    simp_rw [sub_eq_neg_add] at hy ⊢
    exact IsPotentialAt.smul (IsPotentialAt.comp_add_left
      (IsPotentialAt.comp_smul (VJet.pot_outer _ hy))) _
  · simp only [ite_eq_right h]
    exact IsPotentialAt.const _ _

theorem extended_eq [Scale] [PreludeSeq] [PortsSeq] {q : ℕ → ℝ × R3}
    {p : 𝓡 × CEu 3} (hq : Represents q p) :
    Ev i, uncurry (extend (tempos i) (plans i) (ports i)) =ᶠ[𝓝 (q i)]
      uncurry (localField (tempos i) (plans i) (ports i)) := by
  obtain ⟨a, h⟩ := polyGrowth_iff_le_scalePower.mp hq.snd.poly
  refine (h.and (Scale.huge a)).mono fun i ⟨hq', ha⟩ => ?_
  have hx : ‖(q i).2‖ < horizon (tempos i) :=
    lt_of_lt_of_le ((hq'.trans (scalePower_mono ha i)).trans_lt (lt_add_one _)) (le_max_right ..)
  filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hx)] with r hr
  change extend .. = _
  rw [extend, cutBall_one (lt_add_one _) (by rw [dist_zero_right]; exact le_of_lt hr), one_smul]
  rfl

end Extension

/-! ## On the material region this represents exactly the Col incident -/

open Transfer Slot

section Agreement

variable [Scale] [p : Params]

theorem large : 1 < ‖Rc‖ := by
  rw [Rc, norm_cpowN, Real.one_lt_exp_iff]
  exact mul_pos (by norm_num [Ex.N]) (p.S_pos 220)

theorem ev_large : Ev i, 10 ≤ (tempos i).Rc := by
  have h : 10 < Rc := col_lt Rc_pos.le (by rw [norm_ofNat_col]; exact large)
  have ht : Represents (fun _ => 10) (10 : 𝓡) := by simpa using (Represents.natCast (𝕜 := ℝ) 10)
  exact (ht.lt represents_Rc h).mono fun _ g => g.le

theorem bore {x : AsymptoticVector3} (h : rStar / 4 ≤ cmag x) : ‖rStar‖ ≤ ‖x‖ := by
  have g := AsymptoticField.norm_mono (div_nonneg rStar_pos.le (by norm_num)) h
  rwa [norm_div, norm_ofNat_col, div_one, norm_cmag] at g

variable [Capacity] [Nominal] [Event]

def feed (s : 𝓡) := if s ≤ TwoRegionControl.tBack then raised s else Event.H s

def field (s : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  regField (feed s) x +
    Nscl • (chopped (Event.J (psi s)) (Nscl • CEu.ofVc (x - center s))).toVc

theorem agrees [Capacity.PortLaw] [Commission] [Stress] [Echo]
    [HarmCol] [HarmColShift] {s : 𝓡} {x : AsymptoticVector3}
    (h : 1 ≤ s → ‖rStar‖ ≤ ‖x - center s‖) :
    field s x = incident s x := by
  rw [field, incident]
  congr 1
  · rw [feed]
    split
    · rw [regField, raised, VJet.ceval_ccut _ TwoRegionControl.two_le_degree, VJet.ceval_cscale,
        smul_inv_smul₀ Rc_pos.ne']
    · rfl
  rw [chopped]
  split
  · rename_i hs
    let z := CEu.ofVc (x - center s)
    have hz : 1 < ‖Nscl • z‖ := by
      rw [norm_smul]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (h hs) (norm_nonneg _))
      rw [← norm_mul, rStar, mul_div_cancel₀ _ Nscl_pos.ne']
      exact large
    rw [cstep_one_of_one_le, one_smul]
    · rfl
    · have hc : 2 < cmag (Nscl • z) ^ 2 := by
        refine col_lt (sq_nonneg _) ?_
        rw [norm_ofNat_col, norm_pow, norm_cmag]
        exact one_lt_pow₀ hz (by decide)
      exact le_sub_iff_add_le.mpr ((one_add_one_eq_two).le.trans hc.le)
  · rename_i hs
    have ht : psi s ≤ 0 := (psi_mono (le_of_not_ge hs)).trans_eq psi_one
    rw [Echo.negative _ ht, VJet.couter_zero, show CEu.ofVc 0 = (0 : CEu 3) from rfl,
      smul_zero, show CEu.toVc 0 = (0 : AsymptoticVector3) from rfl, smul_zero]

end Agreement

/-! ## Representative proof and wiring -/

section Representative

theorem launch_margin [Scale] [Params] [Capacity] [Nominal] [Proper] :
    (0.013 : 𝓡) < Nominal.launch :=
  lt_trans (by norm_num) Proper.birth

wvariable PreludeRep PortsRep

theorem ev_joins [Proper] : Ev i, OpenJoins (tempos i) (plans i) (ports i) := by
  filter_upwards [PreludeRep.smooth_main, PreludeRep.late, PortsRep.smooth_H, PortsRep.gap,
    PortsRep.smooth_J, PortsRep.early_J,
    represents_aStar.lt PreludeRep.launch launch_margin] with i a b c d e f g
  exact ⟨a, b, c, d, e, fun s h => f s (h.trans g.le)⟩

abbrev forecast : Weather where
  v i := extend (tempos i) (plans i) (ports i)
  vc := field

theorem rep_field [Proper] [HarmEvalTheory] :
    RepField forecast.v field (Icc Nominal.launch last) := by
  let I := Icc Nominal.launch last
  let B := I ×ˢ (univ : Set (CEu 3))
  have hi : I ⊆ slotSpan := Icc_subset_Icc_left launch_margin.le
  have hr : SMRepOn (fun i s =>
      if s ≤ (tempos i).tBack then (plans i).main s else (ports i).H s) feed I :=
    sm_splice (PreludeRep.main.mono (subset_univ _)) (PortsRep.H.mono hi) represents_tBack
      (ev_joins.mono fun _ h => h.near)
  have hiw : SMRepOn (fun _ (p : ℝ × R3) => p) id B := SMRepOn.id
  have hc := repEval.comp_univ
    ((hr.comp hiw.fst (fun _ h => h.1)).prodMk hiw.snd)
  have hz := PortsRep.J.comp (sm_psi.comp_univ hiw.fst)
    (fun _ h => show _ ≤ last from (psi_mono h.1.2).trans_eq psi_last)
  have hx := (SMRepOn.const represents_n).smul (hiw.snd.sub (sm_center.comp_univ hiw.fst))
  have hg := hc.add ((SMRepOn.const represents_n).smul (sm_chop.comp_univ (hz.prodMk hx)))
  have hf : RepField (fun i => localField (tempos i) (plans i) (ports i)) field I := hg
  exact hf.congr_represents (fun _ _ _ h => extended_eq h)

end Representative

public theorem weatherStep [HarmTheory] [HarmEvalTheory] [HarmCol] [HarmColShift] :
    WStep (Capacity.PortLaw Proper Foundation Echo PreludeRep PortsRep) (Weather : WeatherLaw) := by
  filter_upwards with p
  intros
  let := forecast
  refine ⟨forecast, rep_field, ?_, ?_⟩
  · rintro s hs x ⟨hx, he⟩
    have hb := fun h => bore (he h)
    exact (agrees hb).trans (Foundation.ambient_eq s hs x hx hb).symm
  · filter_upwards [ev_joins, ev_large] with i h g
    exact prescribed h g

end Weather
end HarmonicTransfer.PhysicalTransfer.Layer

end

end OAI.MathematicalPhysics.NavierStokes
