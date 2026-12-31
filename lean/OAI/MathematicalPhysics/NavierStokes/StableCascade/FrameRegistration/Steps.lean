module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Player
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Ribbon
public import OAI.Analysis.AsymptoticField.Flow.FlowDerivativeBounds
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Survey
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Rest
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Jet propagation on a band

For GT. We want Silk of records driven by an ODE on a given reel.
Rather than duplicating propagation estimates at the tiny interior
scale:

* Read the primitive onto reel time, deriving interior regularity there.
* At the test time, apply joint-jet propagation for trajectories. No
  spatial jet required as initial data (dummy parameter).
* Keep a tiny price for positive jets (also for moving positions;
  grouped here with Silk as `Quiet`).

This treats the registrations with their own feedback; no assumption of
smoothness of translations across band endpoints is needed.
-/

namespace StableCascade.FrameRegistration.Lacing

open Analysis.AsymptoticField ExchangeMoments Set Metric
open scoped FastCol FastNormed FastRealJet

variable [Scale]

abbrev window (n) := Ico (lo n) (hi n)
abbrev track (n) := Icc (lo n).col (hi n).col
abbrev interiorBand (n) := Ioo (lo n).col (hi n).col

variable {n : ℕ}

lemma track_limited {t} (ht : t ∈ track n) : ‖t‖ ≤ 1 := by
  obtain ⟨h, e⟩ := (span n).bead_spec ht
  rw [← e]
  exact (Age.slow_of_life (band_life n (Ico_subset_Icc_self h))).norm_col

variable [Params]

noncomputable abbrev probes (n) := taps (lo n) (hi n) rateGT

omit [Scale] in
lemma liftGT_nonneg : 0 ≤ liftGT := (inv_pos.mpr (Real.exp_pos _)).le

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]

variable {f g : Tm → X}

/-- Also quiet (small positive jets). -/
structure Quiet (n) (f : Tm → X) : Prop where
  silk : Silk (lo n) (hi n) rateGT f
  calm : ExchangeMoments.Calm (lo n) (hi n) f

namespace Quiet

lemma const (c : X) : Quiet n (fun _ => c) :=
  ⟨Silk.const c, fun _ _ => PositiveOrderJetBound.const c (by simpa using liftGT_nonneg)⟩

lemma prod {p : Tm → Y} (hf : Quiet n f) (hp : Quiet n p) :
    Quiet n (fun t => (f t, p t)) :=
  ⟨hf.silk.prod hp.silk, fun _ ht => ((hf.calm _ ht).prod (hp.calm _ ht)).mono
    (fun x hv => show max ‖x.1‖ ‖x.2‖ ≤ _ from max_le hv.1 hv.2)⟩

variable [ModelVectorSpace X X₀]

lemma sub (hf : Quiet n f) (hg : Quiet n g) : Quiet n (fun t => f t - g t) :=
  ⟨hf.silk.sub hg.silk, fun _ ht => (hf.calm _ ht).sub (hg.calm _ ht) (by
    have : IsUltrametricDist X := ModelVectorSpace.ultraDist
    exact fun _ ha _ hb => um_sub ha hb)⟩

lemma mul (hf : Quiet n f) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    Quiet n (fun t => c • f t) :=
  ⟨hf.silk.const_smul c, fun _ ht => (hf.calm _ ht).const_smul c (fun _ => um_smul_left hc)⟩

omit [ModelVectorSpace X X₀] in
lemma congr (hf : Quiet n f) (h : EqOn g f (window n)) : Quiet n g :=
  ⟨hf.silk.congr (span n) h, fun _ ht => (hf.calm _ ht).congr
    ((isOpen_Ioo.eventually_mem ht).mono
      (fun _ hu => h ((span n).bead_spec (Ioo_subset_Icc_self hu)).1))⟩

lemma trace {F : 𝓡 → X} (hp : ∀ t ∈ window n, F t.col = f t)
    (ni : NearlyInternalOn F (track n)) (reg : RegularOn F (interiorBand n))
    (jet : ∀ t ∈ interiorBand n, PositiveOrderJetBound (probes n t) F t {x | ‖x‖ ≤ liftGT}) :
    Quiet n f := by
  have u := uIcc_of_le (span n).pos.le
  obtain ⟨C, hC⟩ := NearlyInternalOn.interval_bounded (ni.mono (subset_of_eq u))
  rw [u] at hC
  refine ⟨(silkFee_mk (span n) hp ni reg (M := max liftGT C) ?_).silk, fun _ ht => ?_⟩
  · exact fun _ ht => ((jet _ ht).mono (fun _ hv => le_trans hv (le_max_left liftGT C))).cjet
      ((hC _ (Ioo_subset_Icc_self ht)).trans (le_max_right ..))
  · apply (jet _ ht).congr
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    obtain ⟨h, e⟩ := (span n).bead_spec (Ioo_subset_Icc_self hu)
    exact (hp _ h).symm.trans (congrArg F e)

lemma slope (v c : X) (hv : rateGT * ‖v‖ ≤ liftGT) :
    Quiet n (fun t => t.col • v + c) := by
  have hr : Regular (fun t : 𝓡 => t • v + c) :=
    (RegularOn.id.smul (RegularOn.const v)).add (RegularOn.const c)
  refine trace (fun _ _ => rfl) (hr.ni.mono (subset_univ _)) (hr.mono (subset_univ _))
    (fun t ht => ?_)
  let L : 𝓡 →L[𝓡] X := .toSpanSingleton 𝓡 v
  refine PositiveOrderJetBound.affine L c (by simpa using liftGT_nonneg) (fun w hw => ?_)
  change ‖w • v‖ ≤ _
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (le_trans hw (tiny_band (Ioo_subset_Icc_self ht)))
    (norm_nonneg _)).trans hv

end Quiet

/-! ### The ODE -/

section

omit [Params]

variable [ModelVectorSpace X X₀] {I : Set 𝓡} {y : 𝓡 → X} {v : 𝓡 × X → X}

lemma timeJets
    (ho : IsOpen I) (hy : RegularOn y I) (eqn : ∀ t ∈ I, HasDerivAt y (v (t, y t)) t)
    {T B V : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ B) (price : T * V ≤ B) {t} (h : t ∈ I)
    (field : JetBound (closedBall 0 T ×ˢ closedBall 0 B) v (t, y t) V) :
    PositiveOrderJetBound (closedBall 0 T) y t (closedBall 0 B) := by
  have z : (0 : 𝓡) ∈ closedBall 0 T := mem_closedBall_self ht
  have w : (0 : X) ∈ closedBall 0 B := mem_closedBall_self hb
  have q := CFlowJetTheory.joint
    (y := fun s (_ : 𝓡) => y s) (v := fun s p => v (s, p.2)) (ho.prod isOpen_univ)
    (hy.comp RegularOn.id.fst (fun _ h => h.1)) (fun s _ hs => eqn s hs.1)
    (D := univ) trivial (show (t, 0) ∈ _ from ⟨h, trivial⟩) hb ht (PositiveOrderJetBound.const _ w)
    (field.comp (f := fun p : 𝓡 × 𝓡 × X => (p.1, p.2.2)) (x := (t, 0, y t)) (by
      have id := PositiveOrderJetBound.refl (t, (0 : 𝓡), y t)
        (show 0 ∈ _ ×ˢ univ ×ˢ _ from ⟨z, trivial, w⟩)
      exact id.fst.prod id.snd.snd)) price
  exact q.comp_const_fderiv (f := fun s => (s, 0)) (.inl ..) (RegularAt.id.prod (.const 0))
    (fun _ => hasFDerivAt_prodMk_left ..) (fun _ h => ⟨h, trivial⟩)

end

/-- Interior time jet argument for a recorded translation. -/
theorem prime
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [ModelNorm X X₀] [∀ i, CompleteSpace (X₀ i)]
    {x d : MCad X} {v : 𝓡 × X → X} {V : ℝ}
    (hx : x.PrimOn d (window n)) (ode : ∀ t ∈ window n, d t = v (t.col, x t))
    (reg : RegularOn v (interiorBand n ×ˢ univ))
    (jet : ∀ t ∈ interiorBand n,
      JetBound (probes n t ×ˢ {z | ‖z‖ ≤ liftGT}) v (t, x (bead (lo n) (hi n) t)) V)
    (price : rateGT * V ≤ liftGT) :
    Quiet n x ∧ Silk (lo n) (hi n) rateGT d := by
  let y t := x (lo n) + MCad.ii (lo n).col t d
  let dy t := v (t, y t)
  have here : lo n ∈ window n := ⟨le_rfl, (span n).lt⟩
  have payoff t (ht : t ∈ window n) : y t.col = x t := by
    simp [y, ← hx _ here _ ht]
  have tr : MCad.Traces d dy (window n) :=
    fun t ht => by simp only [ode _ ht, dy, payoff _ ht]
  have join : MapsTo (fun s => (s, y s)) (interiorBand n) (interiorBand n ×ˢ univ) :=
    fun _ h => ⟨h, trivial⟩
  have via {a : MCad X} {b : 𝓡 → X} (t : MCad.Traces a b (window n)) :
    NearlyInternalOn b (track n) := by
    obtain ⟨hu, e⟩ := (span n).bead_spec (right_mem_Icc.mpr (span n).pos.le)
    have h := (t.mono (ordConnected_Ico.uIcc_subset here hu)).niOn
      ((span n).mod here) ((span n).mod hu)
    rwa [e, uIcc_of_le (span n).pos.le] at h
  have ni : NearlyInternalOn y (track n) := via (a := x) fun _ h => (payoff _ h).symm
  have hi := via tr

  -- Read the ODE
  have eqn t (ht : t ∈ interiorBand n) : HasDerivAt y (dy t) t := by
    have e : EqOn y (fun s => x (lo n) + intervalIntegral (lo n).col s dy) (track n) := by
      intro s hs
      obtain ⟨h, g⟩ := (span n).bead_spec hs
      exact congrArg (x (lo n) + ·)
        (g ▸ ((tr.mono (ordConnected_Ico.uIcc_subset here h)).ii_eq_intervalIntegral
        (span n).left ((span n).mod h)))
    exact (((hasDerivWithinAt_intervalIntegral ordConnected_Icc hi ((span n).icc here)
      (Ioo_subset_Icc_self ht)).const_add _).congr_of_mem e (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
  have sy := (ni.mono Ioo_subset_Icc_self).regularOn_ode reg (fun _ h => (eqn _ h).hasDerivWithinAt)
  have sj t (ht : t ∈ interiorBand n) :
      JetBound (probes n t ×ˢ {z | ‖z‖ ≤ liftGT}) v (t, y t) V := by
    obtain ⟨h, g⟩ := (span n).bead_spec (Ioo_subset_Icc_self ht)
    rw [show y t = _ from (congrArg y g).symm.trans (payoff _ h)]
    exact jet t ht

  -- Lift to time jets
  have jy t (ht : t ∈ interiorBand n) :
      PositiveOrderJetBound (probes n t) y t {z | ‖z‖ ≤ liftGT} := by
    have A : probes n t = closedBall 0 (tiny (lo n) (ExchangeMoments.hi n) rateGT t) := by
      ext; simp [probes, taps]
    have B : {z : X | ‖z‖ ≤ liftGT} = closedBall 0 liftGT := by ext; simp
    rw [A, B]
    refine timeJets isOpen_Ioo sy eqn (tiny_nonneg rateGT_pos.le) liftGT_nonneg ?_ ht
      (A ▸ B ▸ sj t ht)
    exact (mul_le_mul_of_nonneg_right (tiny_band (Ioo_subset_Icc_self ht))
      (sj t ht).nonneg).trans price

  refine ⟨Quiet.trace payoff ni sy jy,
    (silkFee_mk (span n) (fun t ht => (tr _ ht).symm) hi (reg.comp (RegularOn.id.prod sy) join)
      (fun t ht => (sj t ht).comp (f := fun s => (s, y s))
        ((PositiveOrderJetBound.refl _ ?_).prod (jy t ht)))).silk⟩
  change ‖(0 : 𝓡)‖ ≤ _
  rw [norm_zero]
  exact tiny_nonneg rateGT_pos.le

end StableCascade.FrameRegistration.Lacing

/-!
## Silk of frame translations

Inside GT's replay windows in cavity. A primitive argument on each
window, using the registration equations against the anchor and the
primer jet bound. Uniform width of the tap directions relative to
distance from window endpoints; no rates from the impulse response on
the whole seal interval needed here.
-/

namespace StableCascade.FrameRegistration.Lacing
open Analysis.AsymptoticField ExchangeMoments Set StableCascade Score Registry View VJet
open scoped FastCol FastNormed FastRealJet

variable [Scale] [pr : Params] [FarApart] {n : ℕ}

/-! ### Anchor jets on a cavity band -/

omit pr [FarApart] in
lemma late {t} (ht : t ∈ window (n + 1)) : 1 ≤ t :=
  (one_le_lo n).trans ht.1

omit pr [FarApart] in
lemma cavity : window (n + 1) ⊆ stamp := by
  intro t ht
  have h := band_life (n + 1) (Ico_subset_Icc_self ht)
  exact ⟨le_trans (by norm_num) (late ht), h.2⟩

variable [Anchor] [Anchor.Afford]

lemma pinned {t} (ht : t ∈ interiorBand (n + 1)) :
    JetBound (probes (n + 1) t) Anchor.p t ‖Rc‖ := by
  obtain ⟨e, r⟩ := (span (n + 1)).bead_spec (Ioo_subset_Icc_self ht)
  have u := on_strip (cavity e)
  rw [r] at u
  refine ((Anchor.Afford.jet_near _ u).mono (by trop)).mono_ball ?_
  have rt := hi_life (n + 1)
  have h : (hi (n + 1)).col ≤ Age.C.last :=
    (span (n + 1)).right.represents.le Age.projectsTo_last rt.2.le
  have g : ‖t - (hi (n + 1)).col‖ ≤ ‖Age.C.last - t‖ := by
    rw [norm_sub_rev]
    exact norm_mono (sub_nonneg.mpr ht.2.le) (sub_le_sub_right h _)
  rw [div_eq_inv_mul]
  exact mul_le_mul (by trop) ((min_le_right ..).trans g)
    (le_min (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr (Real.exp_pos _).le)

/-! ### Applying the primer -/

variable [Score] [Valid] [Scores] [HarmCol]

/-- RHS of the anchoring ODE for the translation on this band. -/
noncomputable def reelField (n : ℕ) (θ : Θ) (k : Fields) (p : 𝓡 × AsymptoticVector3) :=
  View.take (Anchor.p p.1)
    (reel (lo n) (hi n) k p.1 + ticket p.1 (reel (lo n) (hi n) H p.1)
      (reel (lo n) (hi n) H' p.1) θ p.2)

section

variable {θ : Θ} {k : Fields}
variable (hn : n + 1 ≤ Budget.width + 1) (hk : Band (n + 1) k)
include hn hk

/-- Joint time-translation jet of this ODE field. -/
theorem yearly (hk' : ‖k‖ ≤ 1) (hθ : ‖θ‖ ≤ 1)
    {t} (ht : t ∈ interiorBand (n + 1)) {w} (hw : ‖w‖ ≤ stepFee 547) :
    JetBound (probes (n + 1) t ×ˢ {z | ‖z‖ ≤ liftGT})
      (reelField (n + 1) θ k) (t, w) (stepFee 600) := by
  have base : ‖(0 : 𝓡)‖ ≤ tiny (lo (n + 1)) (hi (n + 1)) rateGT t := by
    rw [norm_zero]
    exact tiny_nonneg rateGT_pos.le
  have zero : (0 : AsymptoticVector3) ∈ {z | ‖z‖ ≤ liftGT} := by simpa using liftGT_nonneg
  have q := PositiveOrderJetBound.refl (t, w)
    (show 0 ∈ probes (n + 1) t ×ˢ {z | ‖z‖ ≤ liftGT} from ⟨base, zero⟩)
  have small := (tiny_band (Ioo_subset_Icc_self ht)).trans rateGT_le
  have time := (q.fst.mono (fun _ h => le_trans h small)).cjet
    (track_limited (Ioo_subset_Icc_self ht))
  have y := (q.snd.mono (fun _ h => le_trans h (show liftGT ≤ stepFee 547 by trop))).cjet hw

  have via (g : Fields) {C : ℝ} (hg : Band (n + 1) g) (ng : ‖g‖ ≤ C) :=
    ((hg.silk.reprice (span (n + 1)) ⟨rateGT_pos, rateGT_le⟩
      (fun t _ => (g.norm_apply_le t).trans ng)).jet ht).comp (f := Prod.fst) q.fst
  have r := via k hk hk'
  have h := via H (Scores.H _ hn) Valid.H_norm
  have g := via H' (Scores.dH _ hn) Valid.H'_norm

  have gauge := (JetBound.const θ.ell).prod
    ((JetBound.const θ.spin).prod ((JetBound.const Rc⁻¹).smul y))
  have a := ((JetBound.const (2 * θ.lam)).mul time).add (JetBound.const θ.beta)
  have drive := (a.smul g).add ((JetBound.const (2 * θ.lam)).smul h)
  have j := (r.add (drive.sub (gauge.bilinear h cgen))).mono (show _ ≤ stepFee 600 by
    unfold Θ.ell Θ.spin Θ.lam Θ.beta Θ.sigma
    trop [hθ, norm_cgen (pr.K 1070)])
  exact NearlyInternal.CJet.ceval j (((JetBound.const Rc⁻¹).smul
    ((pinned ht).comp (f := Prod.fst) q.fst)).mono
    (by rw [norm_inv, inv_mul_cancel₀ (by trop)]))

lemma translation {x d : Trail}
    (hk' : ‖k‖ ≤ 1) (hθ : ‖θ‖ ≤ 1)
    (hx : x.PrimOn d stamp) (cost : ‖x‖ ≤ stepFee 547)
    (ode : ∀ t ∈ stamp, d t =
      View.take (Anchor.p t.col) (k t + ticket t.col (H t) (H' t) θ (x t))) :
    Quiet (n + 1) x ∧ Band (n + 1) d := by
  have a := (Scores.H _ hn).silk
  have b := (Scores.dH _ hn).silk
  refine prime (hx.mono cavity) (v := reelField (n + 1) θ k) (V := stepFee 600)
    ?_ ?_ ?_ (by trop)
  · intro t ht
    rw [ode _ (cavity ht), reelField]
    simp only [hk.silk.pay ht, a.pay ht, b.pay ht]
  · let D := interiorBand (n + 1) ×ˢ (univ : Set AsymptoticVector3)
    have id : RegularOn (fun p => p) D := RegularOn.id
    have maps : MapsTo Prod.fst D (interiorBand (n + 1)) := fun _ h => h.1
    have h := a.reg.comp id.fst maps
    have g := b.reg.comp id.fst maps
    have t := ((RegularOn.const (2 * θ.lam)).mul id.fst).add (RegularOn.const θ.beta)
    have r := (t.smul g).add ((RegularOn.const (2 * θ.lam)).smul h)
    have frame := (RegularOn.const θ.ell).prod
      ((RegularOn.const θ.spin).prod ((RegularOn.const Rc⁻¹).smul id.snd))
    exact
      NearlyInternal.RegOn.ceval ((hk.silk.reg.comp id.fst maps).add (r.sub (frame.bilinear h cgen)))
      ((RegularOn.const Rc⁻¹).smul (Anchor.Afford.regular_p.after id.fst))
  · exact fun _ ht => yearly hn hk hk' hθ ht ((x.norm_apply_le _).trans cost)

end

variable [Beacon] [Registry] [Law]

lemma companion (hn : n + 1 ≤ Budget.width + 1) :
    Quiet (n + 1) Z ∧ Band (n + 1) Z' := by
  have silk : Band (n + 1) (0 : Fields) :=
    (Band.const (0 : FieldsAt)).congr (fun _ _ => MCad.zero_apply _)
  have hθ : ‖imagine‖ ≤ 1 := by simp [imagine]
  refine translation hn silk (by simp) hθ Law.Z_prim Law.Z_norm ?_
  intro t ht
  have e : View.take (Anchor.p t.col) (specimen t) = 0 := Law.specimen_anchor _ ht
  rw [Law.specimen_spec t ht, map_add, take_constant] at e
  rw [MCad.zero_apply, zero_add, ticket_imagine, map_neg]
  exact eq_neg_of_add_eq_zero_right e

lemma carriage (hn : n + 1 ≤ Budget.width + 1) {k : Fields} (hk : Band (n + 1) k)
    (h : ‖k‖ ≤ 1) (hθ : ‖Beacon.beat k‖ ≤ 1) :
    Quiet (n + 1) (T k) ∧ Band (n + 1) (T' k) := by
  refine translation hn hk h hθ (Law.T_prim k) (by trop [h, Law.T_norm]) ?_
  intro t ht
  have e : View.take (Anchor.p t.col) (y k t) = 0 := Law.y_anchor _ _ ht
  rw [Law.y_spec _ t ht, map_sub, take_constant, sub_eq_zero] at e
  simp only [ticket, ← add_sub_assoc, ← add_assoc]
  exact e.symm

end StableCascade.FrameRegistration.Lacing

/-!
## Assembly
-/

namespace StableCascade.FrameRegistration.Lacing
open Analysis.AsymptoticField ExchangeMoments Set Score Registry Mask StableCascade
open Beacon hiding span
open scoped FastCol FastNormed FastRealJet

noncomputable section
variable [Scale] [Params] {n : ℕ}

/-! ### Fields to watch (besides Minus regular) -/

/-- Observation record to prove `Imprint`, pointwise on a replay. `angles`
includes both frame/placement angles and a child position. -/
structure Ink where
  excess : 𝓡
  warp : 𝓡
  regular : FieldsAt
  rush : 𝓡
  pos : AsymptoticVector3
  j : FieldsAt
  angles : PortObservation.Angles × AsymptoticVector3
  current : FieldsAt

def ink (b : BundleAt 𝓡 FieldsAt) : Ink :=
  let s := b.1.1.1
  let f := b.1.1.2
  let p := b.1.2.1
  ⟨s.2.1, s.2.2, f.1.2, f.2.1.1, f.2.2.1, f.2.2.2.1,
    (PortObservation.anglesOfNote p, p.2.2.1), p.1.1⟩

structure Pattern (n) (f : Tm → Ink) : Prop where
  rate : ∃ c, ∀ t ∈ window n, (f t).excess = c
  warp : Band n (fun t => (f t).warp)
  regular : Band n (fun t => (f t).regular)
  rush : ∃ c, ∀ t ∈ window n, (f t).rush = c
  pos : Quiet n (fun t => (f t).pos)
  j : Band n (fun t => (f t).j)
  angles : Quiet n (fun t => (f t).angles)
  current : Band n (fun t => (f t).current)

lemma Pattern.congr {f g} (h : Pattern n f) (e : EqOn g f (window n)) : Pattern n g := by
  obtain ⟨⟨_, a⟩, w, b, ⟨_, r⟩, p, j, u, v⟩ := h
  refine ⟨⟨_, fun _ ht => (congrArg _ (e ht)).trans (a _ ht)⟩, w.congr ?_, b.congr ?_,
    ⟨_, fun _ ht => (congrArg _ (e ht)).trans (r _ ht)⟩,
      p.congr ?_, j.congr ?_, u.congr ?_, v.congr ?_⟩
  all_goals exact fun _ ht => congrArg _ (e ht)

lemma Pattern.const (c : Ink) : Pattern n (fun _ => c) :=
  ⟨⟨_, fun _ _ => rfl⟩, .const _, .const _,
    ⟨_, fun _ _ => rfl⟩, .const _, .const _, .const _, .const _⟩

lemma imprint {b : Bundle.X} (h : Band 0 b.2.1.1)
    (p : ∀ n, n ≤ Budget.width + 1 → Pattern n (fun t => ink (look b t))) : Imprint b :=
  ⟨h, fun n hn => (p n hn).rate, fun n hn => (p n hn).warp,
    ⟨fun n hn => (p n hn).regular, fun n hn => (p n hn).rush,
     fun n hn => (p n hn).pos.silk, fun n hn => (p n hn).pos.calm,
     fun n hn => (p n hn).j⟩,
    fun n hn => ⟨(p n hn).angles.silk, (p n hn).angles.calm,
      (p n hn).current, (p n hn).j⟩⟩

variable {t : Tm}

lemma past (ht : t ∈ window (n + 1)) : Tests.right ≤ t :=
  Tests.right_lt.le.trans (le_trans (by norm_num) (late ht))

omit [Params] in
lemma live (ht : t ∈ window n) : t ∈ Age.life := band_life n (Ico_subset_Icc_self ht)

omit [Params] in
lemma head (ht : t ∈ window 0) : t ∈ Ico 0 0.055 := ⟨(live ht).1, ht.2⟩

section
variable [Score] [Beacon] [Registry] {x : Input.X}

lemma beginning (x : Input.X) : Pattern 0 (fun t => ink (display x t)) := by
  let c : Ink := ⟨0, 0, 0, 0, 0, 0, (((0, 1, 0), 1, 0), 0), 0⟩
  apply (Pattern.const c).congr
  intro t ht
  have b := (head ht).2
  have g : ¬ Tests.right ≤ t :=
    not_le.mpr ((b.trans (by norm_num [Tests.left])).trans Tests.left_lt_right)
  have f : ¬ 0.129 ≤ t := not_le.mpr (b.trans (by norm_num))
  have l : ¬ 1 ≤ t := not_le.mpr (b.trans (by norm_num))
  simp only [ink, display, Sample.print, bundle, Sample.gear, Player.early (head ht)]
  simp [Sample.feed, feed, Sample.note, Sample.one, shoot,
    cut, patch, c, g, f, l, (live ht).1, (live ht).2]

lemma minus [Scores] (hk : Band 0 x.1) :
    Band 0 (fun t => (display x t).2.1.1) := by
  refine ((Scores.H 0 (by omega)).silk.add hk.silk).congr (span 0) ?_
  intro t ht
  change cut 0.02 0.055 t (shoot x t).slotting.1 = _
  rw [Player.early (head ht)]
  exact ite_eq_left ht

end

/-! ### Clock on replay -/

open MCad in
omit [Params] in
lemma lag_step {d : Rate.X} {r : 𝓡} (hd : ∀ u ∈ window n, d u = r)
    {s} (hs : s ∈ window (n + 1)) (ht : t ∈ window (n + 1)) :
    lag d t = lag d s + (t.col - s.col) * r := by
  have a := (up_band n s).mpr hs
  have b := (up_band n t).mpr ht
  have h : Traces d (fun _ => r) (uIcc (Age.up s) (Age.up t)) :=
    fun _ hu => hd _ (ordConnected_Ico.uIcc_subset a b hu)
  rw [lag, lag, ite_eq_left (late ht), ite_eq_left (late hs), ← ii_add _ (Age.up s).col, add_div,
      h.ii_eq_intervalIntegral ((span n).mod a) ((span n).mod b), intervalIntegral_const, smul_eq_mul,
      (Age.projectsTo_up ((span (n + 1)).mod hs).represents).col,
      (Age.projectsTo_up ((span (n + 1)).mod ht).represents).col]
  congr 1
  unfold Age.C.up IV.Age.Clock.up Age.C.n
  have : Nscl ≠ 0 := (cpowN_pos _).ne'
  field_simp
  ring

variable [Score] [Beacon] [Registry] {x : Input.X}

structure RegularClock (n : ℕ) (x : Input.X) (r : 𝓡) : Prop where
  rush {t : Tm} : t ∈ window n → (shoot x t).rush = r
  rate : ∃ c, ∀ t ∈ window n, (shoot x t).excess = c
  warp : Band n (fun t => (shoot x t).warp)
  pos : Quiet n (fun t => (shoot x t).Cpos)

omit [Score] [Beacon] [Registry] in
lemma affine [FarApart] (v c : 𝓡) : Band n (fun t => t.col * v + c) := by
  have time : Quiet n (fun t => t.col) := by
    simpa using Quiet.slope (n := n) (1 : 𝓡) 0 (by trop)
  exact (time.silk.smul (Silk.const _)).add (Silk.const _)

lemma clocked [FarApart] {r} (hr : ‖r‖ ≤ 1)
    (hd : ∀ t ∈ window n, x.2.1 t = r) : RegularClock (n + 1) x r := by
  let s := lo (n + 1)
  let p := shoot x s
  have hrush {t} (ht : t ∈ window (n + 1)) : (shoot x t).rush = r := by
    rw [Survey.rush_eq (live ht), rush, ite_eq_left (late ht)]
    exact hd _ ((up_band ..).mpr ht)
  have step {t} (ht : t ∈ window (n + 1)) :
      (shoot x t).step = 1 ∧ (shoot x t).step' = 0 := by
    rw [Sample.step, Sample.step', Survey.age_eq (live ht)]
    have h : 1 ≤ t.col := by
      rw [← Hyper.col_one]
      exact Hyper.slow_one.moderate.col_le ((span _).mod ht) (late ht)
    exact Ramp.rise_full (by norm_num) (le_trans (by norm_num) h)
  let b := lag x.2.1 s - s.col * r
  have affineLag {t} (ht : t ∈ window (n + 1)) : (shoot x t).lag = t.col * r + b := by
    rw [Survey.lag_eq (live ht), lag_step hd (s := s) ⟨le_rfl, (span _).lt⟩ ht]
    dsimp [b]
    ring

  refine ⟨hrush, ⟨p.gain + p.l ^ 2 * r, fun t ht => ?_⟩, ?_, ?_⟩
  · rw [Sample.excess, (step ht).1, (step ht).2, one_mul, zero_mul, add_zero, hrush ht]
    rfl
  · apply (affine (p.gain + p.l ^ 2 * r) (p.beta + p.l ^ 2 * b)).congr
    intro t ht
    change (shoot x t).warp = t.col * _ + _
    rw [Sample.warp, (step ht).1, affineLag ht, Sample.q, Survey.age_eq (live ht)]
    change 1 * (p.gain * t.col + p.beta) + p.l ^ 2 * _ = _
    ring
  · have cost : rateGT * ‖(1 + r) • -Slot.boost‖ ≤ liftGT := by trop [hr, Rest.boost_cost]
    refine (Quiet.slope _ ((b - 1) • -Slot.boost) cost).congr ?_
    intro t ht
    change (shoot x t).Cpos = t.col • _ + _
    rw [Sample.Cpos, Survey.age_eq (live ht), affineLag ht, smul_smul, ← add_smul]
    exact congrArg (· • -Slot.boost) (by ring)

/-! ### Frames -/

structure Framed (n : ℕ) (x : Input.X) : Prop where
  pos : Quiet n (fun t => (shoot x t).TF)
  z : Quiet n (fun t => (shoot x t).z)
  F : Band n (fun t => (shoot x t).F)
  M : Band n (fun t => (shoot x t).M)

lemma similar (ht : t ∈ window (n + 1)) :
    (shoot x t).similarity = (beat x.1).sigma + x.2.2.2.1 := by
  change _ + (if 0.145 ≤ t then x.2.2.2.1 else 0) = _
  rw [ite_eq_left (le_trans (by norm_num) (late ht))]
  rfl

lemma scale (ht : t ∈ window (n + 1)) :
    (shoot x t).m = length ((beat x.1).sigma + x.2.2.2.1) :=
  congrArg length (similar ht)

variable [FarApart] {r : 𝓡}

section
variable [Anchor] [Anchor.Afford] [Valid] [Scores] [Price] [Law]
variable [HarmCol]

lemma framed (hn : n + 1 ≤ Budget.width + 1) (hk : Band (n + 1) x.1) (hx : x ∈ bench)
    (clock : RegularClock (n + 1) x r) : Framed (n + 1) x := by
  let s := (beat x.1).sigma + x.2.2.2.1
  let l := length (beat x.1).lam
  have small := ((Survey.readBeat x).cheap.jet x hx).norm
  have hsigma := ((Survey.readBeat x).snd.fst.fst.cheap.jet x hx).norm
  have h₁ : ‖x.1‖ ≤ 1 := by trop [show ‖x‖ ≤ _ from hx]
  have hs : ‖s‖ ≤ 1 := by
    rw [show s = _ from (similar (x := x) (n := n) ⟨le_rfl, (span _).lt⟩).symm]
    exact ((Survey.similarity x _).cheap.jet x hx).norm
  obtain ⟨a, b⟩ := companion hn
  obtain ⟨c, d⟩ := carriage hn hk h₁ small

  have pos : Quiet (n + 1) (fun t => (shoot x t).TF) := by
    apply (c.sub (a.mul hsigma)).congr
    intro t ht
    exact (show _ = TF x.1 t from ite_eq_left (cavity ht)).trans (by simp [TF, Θ.sigma])
  have vel : Band (n + 1) (fun t => (shoot x t).TF') := by
    apply (d.silk.sub (b.silk.const_smul (beat x.1).sigma)).congr (span _)
    intro t ht
    exact (show _ = TF' x.1 t from ite_eq_left (cavity ht)).trans (by simp [TF'])
  have z : Quiet (n + 1) (fun t => (shoot x t).z) := by
    apply (a.mul hs).congr
    intro t ht
    exact congrArg₂ (· • ·) (similar ht) (ite_eq_left (cavity ht))
  refine ⟨pos, z, ?_, ?_⟩
  · have boost : Band (n + 1) (fun t => (shoot x t).boost) := by
      apply (vel.silk.const_smul (l⁻¹ ^ 2 * period r)).congr (span _)
      intro t ht
      exact congrArg (fun r => (l⁻¹ ^ 2 * period r) • (shoot x t).TF') (clock.rush ht)
    exact (Silk.const (beat x.1).spin).prod ((Silk.const l).prod (pos.silk.prod boost.silk))
  · have m := (Band.const (length s)).congr (n := n + 1) (g := fun t => (shoot x t).m)
      (fun _ ht => scale ht)
    have vel' := (b.silk.const_smul s).const_smul (period r)
    have boost : Band (n + 1) (fun t => (shoot x t).zBoost) := by
      apply vel'.congr (span _)
      intro t ht
      exact congrArg₂ (· • ·) (congrArg period (clock.rush ht))
        (congrArg₂ (· • ·) (similar ht) (ite_eq_left (cavity ht)))
    exact m.silk.prod (z.silk.prod boost.silk)

end

/-! ### Velocity coefficients -/

omit [Score] [Beacon] [Registry] in
lemma turn [HarmColAlgebra] [HarmColShift] {p : Tm → FrameAt 𝓡} {j : Tm → FieldsAt}
    (hp : Band n p) (hj : Band n j) (cost : ∀ t ∈ window n, ‖p t‖ ≤ 1) :
    Band n (fun t => reorient Rc⁻¹ (p t) (j t)) := by
  have a := hp.silk.reprice (span _) ⟨rateGT_pos, rateGT_le⟩ cost
  obtain ⟨B, b⟩ := hj.silk
  have g := regular_reorient Rc⁻¹
  have ni := g.ni.after (a.ni.prod b.ni)
  have reg := g.after (a.reg.prod b.reg)
  refine ⟨max 1 B, fun ht => congrArg₂ (reorient Rc⁻¹) (a.pay ht) (b.pay ht), ni, reg, fun ht => ?_⟩
  exact jet_reorient (le_max_left 1 B) (show ‖Rc⁻¹‖ ≤ 1 by trop)
    (a.jet ht) ((b.jet ht).mono (le_max_right ..))

variable [Anchor] [Scores] [Price] [Law] [HarmColAlgebra] [HarmColShift]

lemma velocities (hn : n + 1 ≤ Budget.width + 1) (hk : Band (n + 1) x.1) (hx : x ∈ bench)
    (clock : RegularClock (n + 1) x r) (frames : Framed (n + 1) x) :
    Band (n + 1) (fun t => (shoot x t).current) ∧ Band (n + 1) (fun t => (shoot x t).wide) := by
  have regular : Band (n + 1) (fun t => (shoot x t).regular) :=
    ((Scores.H _ hn).silk.add hk.silk).add (clock.warp.silk.smul (Scores.dH _ hn).silk)
  have curr := turn frames.F regular (fun _ ht => ((Survey.pose x (cavity ht)).jet x hx).norm)
  have K : Band (n + 1) (fun t => (shoot x t).current) :=
    curr.silk.const_smul (length (beat x.1).lam)
  have M0 : Band (n + 1) (fun t => ((0 : AsymptoticVector3), (shoot x t).M)) :=
    (Silk.const _).prod frames.M.silk
  have rotated := turn M0 K (fun _ ht =>
    max_le (show ‖(0 : AsymptoticVector3)‖ ≤
      1 by simp) ((Survey.intrinsic x (cavity ht)).jet x hx).norm)
  refine ⟨K, (rotated.silk.const_smul (length ((beat x.1).sigma + x.2.2.2.1))⁻¹).congr
    (span _) ?_⟩
  intro t ht
  have h : (shoot x t).φ = 0 := Tests.φ_off (fun h => (not_lt_of_ge (past ht)) h.2)
  change (shoot x t).wide = _
  rw [Sample.wide, scale ht, h, zero_mul, zero_smul, add_zero]
  rfl

lemma replay (hn : n + 1 ≤ Budget.width + 1) (hk : Band (n + 1) x.1)
    (hj : Band n x.2.2.1) (hx : x ∈ bench)
    (clock : RegularClock (n + 1) x r) (frames : Framed (n + 1) x) :
    Pattern (n + 1) (fun t => ink (display x t)) := by
  -- Explicitly evaluate `ink` on this window.
  let wet (t : Tm) : Ink :=
    let s := shoot x t
    ⟨s.excess, s.warp, s.wide, s.rush, s.Cpos - s.z, J (Age.up t) + x.2.2.1 (Age.up t),
      (((s.spin, s.l, s.TF), s.m, s.z), s.Cpos), s.current⟩
  have e : EqOn (fun t => ink (display x t)) wet (window (n + 1)) := by
    intro t ht
    have late' : 0.129 ≤ t := le_trans (by norm_num) (late ht)
    have ht0 : (shoot x t).t = t := rfl
    have he : (shoot x t).last = Age.last := rfl
    have hr : (shoot x t).switchWide = Tests.right := rfl
    simp [ink, display, Sample.print, bundle, Sample.gear, Sample.slotting, Sample.feed,
      feed, Sample.note, foreign, cut, patch, ht0, he, hr,
        (live ht).1, (live ht).2, late ht, past ht, late']
    rfl
  obtain ⟨a, b⟩ := velocities hn hk hx clock frames
  refine Pattern.congr (f := wet) ⟨clock.rate, clock.warp, b, ⟨r, fun _ ht => clock.rush ht⟩,
    clock.pos.sub frames.z, (Scores.J n (by omega)).up.silk.add hj.up.silk, ?_, a⟩ e
  -- Quiet angles
  have F := (Quiet.const (beat x.1).spin).prod
    ((Quiet.const (length (beat x.1).lam)).prod frames.pos)
  have m : Quiet (n + 1) (fun t => (shoot x t).m) :=
    (Quiet.const (length ((beat x.1).sigma + x.2.2.2.1))).congr (fun _ ht => scale ht)
  exact (F.prod (m.prod frames.z)).prod clock.pos

variable [Anchor.Afford] [Valid] [HarmCol]
variable [Ops] [Stage] [Plays]

theorem assembly : Overprint := by
  constructor
  intro x hx hk hd hj
  have price := (Stage.ok _).mp hx
  have ok : x ∈ bench := price.trans (by trop)
  apply imprint
  · change Band 0 (fun t => (look (Ops.pose.out x) t).2.1.1)
    simp only [Plays.look]
    exact minus (hk 0 (by omega))
  intro n hn
  simp only [Plays.look]
  cases n with
  | zero => exact beginning x
  | succ n =>
    have h : n ≤ Budget.width + 1 := by omega
    obtain ⟨r, hd⟩ := hd n h
    have hr : ‖r‖ ≤ 1 := by
      rw [← hd (lo n) ⟨le_rfl, (span _).lt⟩]
      exact (x.2.1.norm_apply_le _).trans (by trop [price])
    have c := clocked hr hd
    exact replay hn (hk _ hn) (hj n h) ok c (framed hn (hk _ hn) ok c)

end

end StableCascade.FrameRegistration.Lacing

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField StableCascade

public theorem pose_silk [HarmCol] [HarmColAlgebra] [HarmColShift] :
    WStep (FarApart Stage Plays ExchangeMoments.Scores Score.Valid Beacon.Price
           Anchor.Afford Registry.Law)
      (: ExchangeMoments.Overprint) := by
  filter_upwards
  intros
  exact Lacing.assembly

end StableCascade.FrameRegistration

end OAI.MathematicalPhysics.NavierStokes
