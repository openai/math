module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIBulkIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIBulkTerms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIFGInterface
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Diamond tree: the particular solution

For the tree computation (ADS), direct metric route.
On a patch in the good domain we can build a flat particular solution to
the *pair* equation (a mixed second order correction to the metric).
We take a packet integrated against the product amplitude of two external
waves; the profile is given by the plane-wave pair calculation.

The solution is:

* smooth, tangential symmetric, and even in radial coordinate;
* rapidly decreasing jointly in all four coordinates: polynomial times
  Fourier integral with smooth compactly supported amplitude by submersion;
* not normalizable here — its wall value is the Fourier integral of the
  vertex times the product amplitude.

More precisely "not normalizable" is a warning that the boundary
condition is not imposed; we're not claiming the wall value is *always*
nonzero. And "even" uses the vanishing radial components; both parity
and wall value are checked in physical variables, not sheet variables.

This file also reduces the third order density with this particular
solution to a mode integral. We use the multilinearity in the weighted
jets to compute directly with plane waves under all the integral signs.
We then give the half-space integral, assuming integrability. This
step includes removing singular radial powers by integration by
parts, doubling by parity, and writing full-space integrals as moments
on a momentum conservation sheet, precisely the `bulkTerm` formula up
to Fourier normalization.

Finally, we account for the wall terms needed because this particular
solution need not be normalizable. In replacing a pair from the
Ward bulk expression by our particular solution, the difference is
a free field. By a Green symmetry we can transfer it to the testing slot
against the source from the *other* pair. We evaluate via exchange
against that pair's particular solution. This completes the decomposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory
open scoped CartVolume

namespace Plane

open WAction

/-! ## Multilinearity and packets -/

section

variable {S T U : Type} {A B C : Type}
    [Fintype S] [Fintype T] [Fintype U]
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]

def JetRep (p : S → A → ℂ) (h : Field4) (f : S → A → Field4) : Prop :=
  ∀ X, Rep p (wjet r h X) (fun i a ↦ wjet r (f i a) X)

namespace JetRep

section

variable [NormedAddCommGroup A] [NormedSpace ℝ A]
    [OpensMeasurableSpace A]
    [IsFiniteMeasureOnCompacts (volume : Measure A)]

private theorem jet_smul {h : Field4} (hh : ContDiff ℝ ∞ h) (c : ℂ) (X) :
    wjet r (c • h) X = c • wjet r h X :=
  (wjet_slot r X).smul c (Cal.niceM_real.mpr (.of_contDiff hh))

private theorem jet_sum {h : S → Field4} (hh : ∀ i, ContDiff ℝ ∞ (h i)) (X) :
    wjet r (fun Y ↦ ∑ i, h i Y) X = ∑ i, wjet r (h i) X := by
  rw [show (fun Y ↦ ∑ i, h i Y) = ∑ i, h i from funext fun _ ↦ (Finset.sum_apply ..).symm]
  exact (wjet_slot r X).sum _ h (fun i ↦ Cal.niceM_real.mpr (.of_contDiff (hh i)))

theorem mk {p : S → A → ℂ} {f : S → A → Field4}
    (hw : ∀ i, WaveIntegral (fun a X ↦ p i a • f i a X))
    (hf : ∀ i a, ContDiff ℝ ∞ (f i a)) :
    JetRep p (fun X ↦ ∑ i, ∫ a, p i a • f i a X) f := by
  intro X
  let g i Y := ∫ a, p i a • f i a Y
  have hm (i) : Mixed volume (wjet r (g i) X)
      (fun a ↦ p i a • wjet r (f i a) X) := by
    simp only [← jet_smul (hf _ _)]
    exact (hw i).mixed_wjet volume r X
  refine ⟨fun i ↦ (hm i).integrable, ?_⟩
  exact (jet_sum (h := g) (fun i ↦ (hw i).contDiff volume) X).trans
    (Finset.sum_congr rfl fun i _ ↦ (hm i).eq)

end

variable {p : S → A → ℂ} {q : T → B → ℂ} {m : U → C → ℂ}
    {u v w : Field4}
    {f : S → A → Field4} {g : T → B → Field4} {h : U → C → Field4}

theorem eval (hf : JetRep p u f) (X) :
    Rep p (u X) (fun i a ↦ f i a X) :=
  (hf X).post (.fst ℂ _ _)

theorem dS (hf : JetRep p u f) (X) :
    Rep p (dS r 1 bg u X) (fun i a ↦ dS r 1 bg (f i a) X) :=
  (hf X).map (Raw.dS (data r 1 bg X)) (Raw.dT_linear _ _)

variable [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]

theorem swap {F} (hf : JetRep (joinAmp p q) u F) :
    JetRep (joinAmp q p) u (fun i a ↦ F i.swap a.swap) :=
  fun X ↦ (hf X).swap

theorem d2S (hf : JetRep p u f) (hg : JetRep q v g) (X) :
    Rep (joinAmp p q) (d2S r 1 bg u v X)
      (fun i a ↦ d2S r 1 bg (f i.1 a.1) (g i.2 a.2) X) :=
  (hf X).map₂ (hg X) (Raw.d2S (data r 1 bg X))
    (Raw.d2T_linear1 _ _) (Raw.d2T_linear2 _ _)

theorem d3S [SFinite (volume : Measure C)]
    (hf : JetRep p u f) (hg : JetRep q v g) (hh : JetRep m w h) (X) :
    Rep (joinAmp (joinAmp p q) m) (d3S r 1 bg u v w X)
      (fun i a ↦ d3S r 1 bg (f i.1.1 a.1.1) (g i.1.2 a.1.2) (h i.2 a.2) X) :=
  (hf X).map₃ (hg X) (hh X) (Raw.d3S (data r 1 bg X))
    (Raw.d3T_linear1 _ _) (Raw.d3T_linear2 _ _) (Raw.d3T_linear3 _ _)

theorem paired {n : CM 4} {N : S → A → CM 4}
    (hg : JetRep q v g) (hn : Rep p n N) (X) :
    Rep (joinAmp p q) (Ext.EE.pair (v X) n)
      (fun i a ↦ Ext.EE.pair (g i.2 a.2 X) (N i.1 a.1)) :=
  hn.map₂ (hg.eval X) (fun l k ↦ Ext.EE.pair k l)
    (fun _ ↦ ⟨by simp [Ext.EE.pair, mul_add, Finset.sum_add_distrib],
      by simp [Ext.EE.pair, Finset.mul_sum, mul_left_comm]⟩)
    (fun _ ↦ ⟨by simp [Ext.EE.pair, add_mul, Finset.sum_add_distrib],
      by simp [Ext.EE.pair, Finset.mul_sum, mul_assoc]⟩)

end JetRep

end

/-! ## Particular solution -/

def sheetAmp (o : Bool) (a : GravOsc) (e : Bool) (x : V 4) : ℂ :=
  amp o a (mirror e x)

def profile [AlgAPI] (o p : Bool) (e : Signs) (C : Pr) : Field4 :=
  channel solve (plane o e.1 C.1) (plane p e.2 C.2)

/-- Mixed second order solution. Like the single external packet, we
use sheet variables, so the two amplitude factors are composed with
the respective flips. -/
def particular [AlgAPI] (o p : Bool) (a b : GravOsc) : Field4 := fun X ↦
  ∑ e : Signs, ∫ C : Pr,
    joinAmp (sheetAmp o a) (sheetAmp p b) e C • profile o p e C X

variable {a b : GravOsc}

theorem test_sheetAmp (h : Test {x | rad x ≠ 0} a) (o e : Bool) :
    Test {x | rad x ≠ 0} (sheetAmp o a e) :=
  ((test_amp h o).pre (ortho_mirror e).equiv).mono fun x (hx : rad (mirror e x) ≠ 0) ↦ by
    rwa [← abs_ne_zero, abs_rad_mirror, abs_ne_zero] at hx

theorem test_pairAmp (h : PairPatch a b) (o p : Bool) (e : Signs) :
    Test {C | Clear C} (joinAmp (sheetAmp o a) (sheetAmp p b) e) :=
  ((h.test o p).pre (ortho_flips e).equiv).mono fun C (hC : Clear (flips e C)) ↦ by
    change Clear C
    simpa only [flips_flips] using hC.flips e

theorem jetRep_packet (h : Test {x | rad x ≠ 0} a) (o : Bool) :
    JetRep (sheetAmp o a) (packet o a) (fun e x ↦ wave (plane o e x)) := by
  refine JetRep.mk (fun e ↦ ?_) (fun _ _ ↦ smooth_wave_right _)
  have he := test_sheetAmp h o e
  exact .of_smul he.smooth he.compact fun x hx X ↦
    smooth_uncurry_comp_at (f := wave) (g := Prod.snd) smooth_wave.contDiffAt
      ((smooth_plane o e (he.sub hx)).comp (g := plane o e) (x, X) contDiff_fst.contDiffAt)
      contDiff_snd.contDiffAt

/-! ## Fourier notation -/

def split (X : V 4) : Mom4 := (y X, r X)

def phase (P : Mom4) (X : V 4) : ℂ := mode P.1 P.2 X

theorem phase_pairing (P : Mom4) (X : V 4) : phase P X = cis (pairing P (split X)) := by
  rw [phase, mode, cis, split, pairing_prod, pairing_pi, pairing_real, s,
    Complex.ofReal_add, Complex.ofReal_mul, mul_add, mul_left_comm]

theorem smooth_phase : ContDiff ℝ ∞ (uncurry phase) :=
  smooth_mode contDiff_fst.fst (lin_cast.contDiff.comp contDiff_fst.snd) contDiff_snd

theorem lin_split : Lin split := lin_y.prod lin_r

theorem split_inj : Injective split :=
  (show LeftInverse (fun Z ↦ pt Z.2 Z.1) split from pt_r_y).injective

theorem temp_s : HasTemperateGrowth s := lin_s.clm.hasTemperateGrowth

/-! ## Profile coefficients -/

abbrev Three := CM 3 × CM 3 × CM 3

def pieces [AlgAPI] (o p : Bool) (e : Signs) (C : Pr) : Three :=
  let uv := solve (plane o e.1 C.1) (plane p e.2 C.2)
  (uv.1, (pairMom o p C).2 • uv.1, uv.2)

def synth (X : V 4) : Three →L[ℂ] CM 4 :=
  embedL.comp (.fst ℂ _ _ - s X • (ContinuousLinearMap.fst ℂ _ _).comp (.snd ℂ _ _) +
    s X ^ 2 • (ContinuousLinearMap.snd ℂ _ _).comp (.snd ℂ _ _))

theorem synth_eq (X : V 4) (d : Three) :
    synth X d = embed (d.1 - s X • d.2.1 + s X ^ 2 • d.2.2) := rfl

theorem smooth_synth : ContDiff ℝ ∞ (fun a : V 4 × Three ↦ synth a.1 a.2) :=
  let hs := (lin_s.contDiff (n := ∞)).comp (contDiff_fst (F := Three))
  lin_embed.contDiff.comp ((contDiff_snd.fst.sub (hs.smul contDiff_snd.snd.fst)).add
    ((hs.pow 2).smul contDiff_snd.snd.snd))

theorem rapid_synth [SchAPI] {d : V 4 → Three} (hd : Rapid d) :
    Rapid (fun X ↦ synth X (d X)) :=
  let h₁ := hd.post (.fst ℝ _ _)
  let h₂ := hd.post (.snd ℝ _ _)
  let B := ContinuousLinearMap.lsmul ℝ ℂ (E := CM 3)
  ((h₁.sub ((rapOp_bilin_left B temp_s).rapid (h₂.post (.fst ℝ _ _)))).add
    ((rapOp_bilin_left B (temp_s.pow 2)).rapid (h₂.post (.snd ℝ _ _)))).post lin_embed.clm

theorem pair_snd (o p : Bool) (C : Pr) :
    (pairMom o p C).2 = negate o (rad C.1) + negate p (rad C.2) := by
  cases o <;> cases p <;> rfl

variable [AlgAPI]

theorem smooth_pieces (o p : Bool) (e : Signs) {C} (h : Clear C) :
    ContDiffAt ℝ ∞ (pieces o p e) C :=
  let h₀ := smooth_solve_plane o p e h
  h₀.fst.prodMk ((((qua_pairMom o p).contDiff.contDiffAt).snd.smul h₀.fst).prodMk h₀.snd)

theorem profile_eq (o p : Bool) (e : Signs) (C : Pr) (X : V 4) :
    profile o p e C X =
      phase (pairMom o p C) X • synth X (pieces o p e C) := by
  rw [profile, channel, plane_b, plane_b, ← Complex.ofReal_add, ← pair_snd,
    phase, pair_fst, synth_eq]
  let b := (pairMom o p C).2
  have h (u : CM 3) :
      (1 - (b : ℂ) * s X) • u = u - s X • b • u := by
    rw [sub_smul, one_smul, mul_comm, mul_smul, Complex.coe_smul]
  rw [h]
  rfl

theorem smooth_profile (o p : Bool) (e : Signs) {C} (h : Clear C) (X : V 4) :
    ContDiffAt ℝ ∞ (uncurry (profile o p e)) (C, X) := by
  unfold uncurry
  simp only [profile_eq]
  have hs := smooth_synth.contDiffAt.comp (C, X)
    (contDiff_snd.contDiffAt.prodMk
      ((smooth_pieces o p e h).comp (C, X) contDiff_fst.contDiffAt))
  exact (smooth_uncurry_comp smooth_phase ((qua_pairMom o p).contDiff.comp contDiff_fst)
    contDiff_snd).contDiffAt.smul hs

/-! ## Jets, equations and density -/

theorem waveIntegral_profile (h : PairPatch a b) (o p : Bool) (e : Signs) :
    WaveIntegral (fun C X ↦ joinAmp (sheetAmp o a) (sheetAmp p b) e C • profile o p e C X) :=
  let he := test_pairAmp h o p e
  .of_smul he.smooth he.compact fun _ hC X ↦ smooth_profile o p e (he.sub hC) X

theorem jetRep_particular (h : PairPatch a b) (o p : Bool) :
    JetRep (joinAmp (sheetAmp o a) (sheetAmp p b)) (particular o p a b) (profile o p) :=
  JetRep.mk (waveIntegral_profile h o p) fun _ _ ↦ smooth_channel_right ..

theorem particular_solves (h : PairPatch a b) (o p : Bool) (X : V 4) :
    dS r 1 bg (particular o p a b) X +
      d2S r 1 bg (packet o a) (packet p b) X = 0 := by
  have hu := (jetRep_particular h o p).dS X
  have hw := (jetRep_packet h.ha o).d2S (jetRep_packet h.hb p) X
  refine (hu.add hw).vanish fun e C hC ↦ ?_
  have hc := (test_pairAmp h o p e).sub (subset_closure hC)
  exact AlgAPI.channel_eq (goodLeg_plane ..) (goodLeg_plane ..)
    (compatible_plane hc.transverse ..) X

def interior (a b c d : GravOsc) : V 4 → ℂ :=
  cubicDensity (packet false a) (packet false b) (packet true c) (packet true d)
    (particular false false a b) (particular false true a c) (particular false true b c)

omit [AlgAPI] in
private theorem tile_amp (a b c d : GravOsc) :
    (fun e C ↦ tile (tensor a b) (tensor c d) (quadFlips e C)) =
      joinAmp (joinAmp (sheetAmp false a) (sheetAmp false b))
        (joinAmp (sheetAmp true c) (sheetAmp true d)) := by
  funext e C
  rw [tile, tensor, tensor, map_mul]; rfl

/-- Interior density passes to a quadruple integral. -/
theorem rep_interior {c d} (h : Patch a b c d) (X : V 4) :
    Rep (fun e C ↦ tile (tensor a b) (tensor c d) (quadFlips e C))
      (interior a b c d X) (fun e C ↦ treeDensity solve e C X) := by
  rw [tile_amp]
  have h₁ := jetRep_packet h.first false
  have h₂ := jetRep_packet h.second false
  have h₃ := jetRep_packet h.third true
  have h₄ := jetRep_packet h.fourth true
  have h₁₂ := jetRep_particular h.pair12 false false
  have h₁₃ := jetRep_particular h.pair13 false true
  have h₂₃ := jetRep_particular h.pair23 false true
  have cubic := (((h₁.d3S h₂ h₃ X).add
    (h₁₂.d2S h₃ X)).add
    (h₁₃.swap.d2S h₂ X).assoc.swap).add
    (h₂₃.d2S h₁ X).swap.unassoc
  exact (h₄.paired cubic X).assoc

/-! ## Parity and wall value -/

variable (o p : Bool)

theorem profile_symm (e : Signs) (C : Pr) (X : V 4) : (profile o p e C X).IsSymm :=
  let h := AlgAPI.solve_symm (goodLeg_plane o e.1 C.1) (goodLeg_plane p e.2 C.2)
  (embed_symm ((h.1.smul _).add (h.2.smul _))).smul _

theorem particular_symm (h : PairPatch a b) (X : V 4) :
    (particular o p a b X).IsSymm := by
  have tu := (jetRep_particular h o p).eval X
  rw [Matrix.IsSymm, ← sub_eq_zero]
  exact (tu.post ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap -
    LinearMap.id).toContinuousLinearMap).vanish fun _ _ _ ↦
      sub_eq_zero.mpr (profile_symm ..).eq

theorem particular_tangent (h : PairPatch a b) (X : V 4) (i) :
    particular o p a b X 0 i = 0 :=
  (((jetRep_particular h o p).eval X).post
    (entryLinearMap ℂ ℂ 0 i).toContinuousLinearMap).vanish fun e C _ ↦ by
      change profile o p e C X 0 i = 0
      rw [profile, channel, Matrix.smul_apply, embed_zero_left, smul_zero]

private theorem channel_rev (l m : Leg) (ρ : ℝ) (x : V 3) :
    channel solve l.rev m.rev (pt (-ρ) x) = channel solve l m (pt ρ x) := by
  simp only [channel, Leg.rev_k, Leg.rev_b, AlgAPI.solve_rev, mode, s, y_pt, r_pt,
    ← neg_add, Complex.ofReal_neg, mul_neg, neg_sq, neg_mul, neg_neg]

omit [AlgAPI] in
private theorem plane_physical_rev (o e : Bool) (x : V 4) :
    plane o (!e) (mirror (!e) x) = (plane o e (mirror e x)).rev := by
  rw [← plane_rev, ← mirror_xor]
  cases e <;> rfl

/-- The summed profile in physical variables. -/
def profiles (C : Pr) (X : V 4) : CM 4 :=
  ∑ e : Signs, profile o p e (flips e C) X

theorem profiles_even (C : Pr) (ρ : ℝ) (x : V 3) :
    profiles o p C (pt (-ρ) x) = profiles o p C (pt ρ x) := by
  let σ : Signs ≃ Signs := (show Involutive signsCompl from signsCompl_signsCompl).toPerm
  rw [profiles, ← σ.sum_comp, profiles]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change channel _ (plane o (!e.1) (mirror (!e.1) C.1))
    (plane p (!e.2) (mirror (!e.2) C.2)) _ = _
  rw [plane_physical_rev, plane_physical_rev, channel_rev]
  rfl

theorem profiles_wall (C : Pr) (x : V 3) :
    profiles o p C (pt 0 x) = cis (side o p C ⬝ᵥ x) • embed (vertex o p C) := by
  rw [profiles, vertex, wallMatrix, ← embedL_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [profile, channel, s, r_pt, mode, Complex.ofReal_zero, mul_zero,
    zero_pow (OfNat.ofNat_ne_zero _), sub_zero, one_smul, zero_smul, add_zero,
    plane_k, flips, tang_mirror]
  rfl

theorem particular_physical (h : PairPatch a b) (X : V 4) :
    particular o p a b X = ∫ C : Pr, dyad o p a b C • profiles o p C X := by
  let f (e : Signs) (C : Pr) :=
    joinAmp (sheetAmp o a) (sheetAmp p b) e C • profile o p e C X
  have eq (e C) : dyad o p a b C • profile o p e (flips e C) X =
      f e (flips e C) := by
    simp only [f, joinAmp, flips, sheetAmp, mirror_mirror]; rfl
  have hi (e) : Integrable (fun C ↦ f e (flips e C)) := by
    have hi : Integrable (f e) := ((jetRep_particular h o p).eval X).integrable e
    exact ((ortho_flips e).mp.integrable_comp hi.1).mpr hi
  simp only [profiles, Finset.smul_sum, eq, integral_finsetSum _ (fun e _ ↦ hi e)]
  exact Finset.sum_congr rfl fun e _ ↦ ((ortho_flips e).integral (f e)).symm

theorem particular_even (h : PairPatch a b) (ρ : ℝ) (x : V 3) :
    particular o p a b (pt (-ρ) x) = particular o p a b (pt ρ x) := by
  rw [particular_physical o p h, particular_physical o p h]
  simp only [profiles_even]

theorem particular_wall [SchAPI] (h : PairPatch a b) (x : V 3) :
    particular o p a b (pt 0 x) = embed (∫ k, cis (k ⬝ᵥ x) • link o p a b k) := by
  rw [particular_physical o p h]
  simp only [profiles_wall]
  let m (k : V 3) := cis (k ⬝ᵥ x)
  have hm : ContDiff ℝ ∞ m :=
    contDiff_cis.comp (bil_dot.left x).contDiff
  have hi : Integrable (fun k ↦ m k • link o p a b k) :=
    ((h.test_link o p).smul_left (fun _ _ ↦ hm.contDiffAt)).integrable
  let L (k : V 3) := m k • (embedL.restrictScalars ℝ)
  have hL : Continuous L := hm.continuous.smul continuous_const
  rw [← embedL_apply (∫ k, m k • link o p a b k), ← embedL.integral_comp_comm hi]
  simp only [map_smul]
  change _ = ∫ k, L k (pushD (side o p) (vertexAmp o p a b) k)
  rw [← (sub_side ..).dual_clm (h.test_vertex ..) hL]
  exact integral_congr_ae (Eventually.of_forall fun C ↦ by
    change _ = m (side o p C) • embedL (vertexAmp o p a b C)
    rw [vertexAmp, map_smul, smul_comm]
    rfl)

end Plane

namespace Plane

/-! ## Decay and moment integrals -/

def splitMeas : V 4 ≃ᵐ Mom4 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans .prodComm

theorem splitMeas_apply (X) : splitMeas X = split X := by rfl

theorem mp_split : MeasurePreserving splitMeas :=
  Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ _)

theorem splitMeas_symm (Z) : splitMeas.symm Z = pt Z.2 Z.1 :=
  splitMeas.injective ((splitMeas.apply_symm_apply Z).trans rfl)

section

variable {A F : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    {U : Set A} {k : A → Mom4} {f : A → F}

theorem waveIntegral_phase [IsScalarTower ℝ ℂ F]
    (hk : ContDiff ℝ ∞ k) (hf : Test U f) :
    WaveIntegral (fun a X ↦ phase (k a) X • f a) where
  smooth := (smooth_uncurry_comp smooth_phase (hk.comp contDiff_fst) contDiff_snd).smul
    (hf.smooth.comp contDiff_fst)
  compact := ⟨_, hf.compact, fun a ha ↦ by funext; simp [hf.on_tsupport.out ha]⟩

variable [MeasureSpace A]

def radiate (k : A → Mom4) (f : A → F) (X : V 4) : F :=
  ∫ a, phase (k a) X • f a

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
theorem radiate_eq : radiate k f = fun X ↦ waveD k f (split X) := by
  funext X
  simp only [radiate, phase_pairing]
  rfl

variable [FiniteDimensional ℝ A] [BorelSpace A] [(volume : Measure A).IsAddHaarMeasure]
    [FiniteDimensional ℝ F] [DistAPI]

theorem rapid_radiate [SchAPI] (hk : Submerses U k) (hf : Test U f) : Rapid (radiate k f) := by
  rw [radiate_eq]
  exact (hk.rapid_waveD hf).comp_inj (L := lin_split.clm) split_inj

theorem moment_radiate (hk : Submerses U k) (hf : Test U f) (j : ℕ) :
    (∫ X, s X ^ j • radiate k f X) =
      (2 * Real.pi) ^ 4 • deltaD k (0, 1) j f := by
  have m := hk.moment_delta hf (0, 1) j
  have e : Module.finrank ℝ Mom4 = 4 := by simp [Mom4, Module.finrank_prod, V]
  rw [e, ← mp_split.integral_comp splitMeas.measurableEmbedding] at m
  rw [← m, radiate_eq]
  simp [splitMeas_apply, split, pairing_prod, pairing_real, s]

end

variable [AlgAPI] [SchAPI] [DistAPI]

/-- Rapid spacetime decay. Each term is a polynomial times the Fourier
transform of a smooth compactly supported push. -/
theorem rapid_particular (o p : Bool) {a b : GravOsc} (h : PairPatch a b) :
    Rapid (particular o p a b) := by
  unfold particular
  refine rapid_sum' fun e _ ↦ ?_
  let m := joinAmp (sheetAmp o a) (sheetAmp p b) e
  let f C := m C • pieces o p e C
  have hf : Test {C | Clear C} f :=
    (test_pairAmp h o p e).smul_right (fun _ hC ↦ smooth_pieces o p e hC)
  have he : (fun X ↦ ∫ C, m C • profile o p e C X) =
      fun X ↦ synth X (radiate (pairMom o p) f X) := by
    funext X
    rw [radiate, ← (synth X).integral_comp_comm
      ((waveIntegral_phase (qua_pairMom o p).contDiff hf).integrable volume X)]
    exact integral_congr_ae (Eventually.of_forall fun C ↦ by
      dsimp only [f]
      rw [profile_eq, map_smul, map_smul, smul_comm])
  rw [he]
  exact rapid_synth (rapid_radiate (sub_pairMom o p) hf)

end Plane

namespace Plane

/-! ## Removing the Laurent singularity

After applying the plane-wave formula, the potentially singular
part of the density is a radial derivative, with primitive of the
form `W / r`. Our goal is only to integrate, and we will already
know integrability by change of charts. Therefore we can argue on
almost every radial slice. Finite integral of the derivative implies
a finite limit of `W / r` at zero. This forces `W` to vanish there,
so if also `W` has zero derivative there (in our application by
parity) then the integral is zero.
-/

open Set

private theorem integral_pole_slice {f W : ℝ → ℂ} {C : ℝ}
    (hi : IntegrableOn f (Ioi 0))
    (hd : ∀ x, 0 < x → HasDerivAt (fun t ↦ W t / (t : ℂ)) (f x) x)
    (hW : HasDerivAt W 0 0) (hb : ∀ t, ‖W t‖ ≤ C) :
    (∫ x in Ioi 0, f x) = 0 := by
  let F t := W t / (t : ℂ)
  have ht : Tendsto F atTop (𝓝 0) := by
    simp only [F, div_eq_inv_mul, ← Complex.ofReal_inv]
    apply Tendsto.zero_mul_isBoundedUnder_le
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
    · exact ⟨C, eventually_map.mpr (Eventually.of_forall hb)⟩
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] 0) Ioi :=
    ⟨(ae_restrict_mem measurableSet_Ioi).mono
        (fun _ hx ↦ mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)),
      fun _ ↦ measurableSet_Ioi⟩
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (-(∫ x in Ioi 0, f x))) := by
    refine (hc.integral_tendsto_of_countably_generated hi).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hs := Ioi_subset_Ioi ha.le
    rw [Measure.restrict_restrict_of_subset hs,
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x hx ↦ hd x (ha.trans_le hx)) (hi.mono_set hs) ht, zero_sub, neg_neg]
  have hz : W 0 = 0 := by
    apply tendsto_nhds_unique (hW.continuousAt.continuousWithinAt (s := Ioi 0))
    have hl' := hl.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).ofReal
    rw [Complex.ofReal_zero, mul_zero] at hl'
    refine hl'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')
  have hl₀ : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, hz, sub_zero, Complex.real_smul, Complex.ofReal_inv,
      ← div_eq_inv_mul] using hW.tendsto_slope_zero_right
  exact neg_eq_zero.mp (tendsto_nhds_unique hl hl₀)

def positive : Set (V 4) := {X | 0 < r X}

private theorem mp_positive :
    MeasurePreserving splitMeas.symm (volume.prod (volume.restrict (Ioi 0)))
      (volume.restrict positive) := by
  have h : MeasurableSet positive := measurableSet_lt measurable_const lin_r.continuous.measurable
  have hp := mp_split.symm.restrict_preimage h
  have he : splitMeas.symm ⁻¹' positive = univ ×ˢ Ioi 0 := by
    ext Z
    simp [positive, splitMeas_symm]
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hp
  exact hp

private theorem radial_pos {f : V 4 → ℂ} (hi : IntegrableOn f positive) :
    (∫ X in positive, f X) = (∫ x, ∫ t in Ioi 0, f (pt t x)) ∧
    ∀ᵐ x ∂volume, IntegrableOn (fun t ↦ f (pt t x)) (Ioi 0) := by
  have hp := (mp_positive.integrable_comp_emb splitMeas.symm.measurableEmbedding).mpr hi
  rw [← mp_positive.integral_comp splitMeas.symm.measurableEmbedding]
  simp only [comp_def, splitMeas_symm] at hp ⊢
  exact ⟨integral_prod _ hp, hp.prod_right_ae⟩

private theorem integral_double {f : V 4 → ℂ} (hi : Integrable f)
    (he : ∀ t x, f (pt (-t) x) = f (pt t x)) :
    2 * (∫ X in positive, f X) = ∫ X, f X := by
  have hp := (mp_split.symm.integrable_comp_emb splitMeas.symm.measurableEmbedding).mpr hi
  rw [(radial_pos hi.integrableOn).1,
    ← mp_split.symm.integral_comp splitMeas.symm.measurableEmbedding]
  simp only [comp_def, splitMeas_symm] at hp ⊢
  rw [Measure.volume_eq_prod] at hp ⊢
  rw [integral_prod _ hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp.prod_right_ae] with x hx
  have hu := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hx
  have hl := integral_comp_neg_Ioi 0 (fun t ↦ f (pt t x))
  simp only [he, neg_zero] at hl
  rw [compl_Ioi, ← hl, ← two_mul] at hu
  exact hu

private theorem integral_pole {f W : V 4 → ℂ}
    (hi : IntegrableOn f positive) (hw : Rapid W)
    (hd : ∀ x t, 0 < t → HasDerivAt (fun ρ ↦ W (pt ρ x) / (ρ : ℂ)) (f (pt t x)) t)
    (hz : ∀ x, HasDerivAt (fun t ↦ W (pt t x)) 0 0) :
    (∫ X in positive, f X) = 0 := by
  rw [(radial_pos hi).1]
  apply integral_eq_zero_of_ae
  filter_upwards [(radial_pos hi).2] with x hx
  exact integral_pole_slice hx (hd x) (hz x) (fun _ ↦ hw.norm_le 0 _)

/-! ## Interior formula -/

open _root_.Complex (I)
variable [AlgAPI]

def band (φ : Quad → ℂ) (j : ℕ) (e : Branch) : V 4 → ℂ :=
  radiate fault (fun C ↦ coeff j e C * φ (quadFlips e C))

def tone (φ : Quad → ℂ) (j : ℕ) (X : V 4) : ℂ :=
  ∑ e, band φ j e X

/-- The regular part: radial powers from density coefficients
of degree at least two. -/
def regular (φ : Quad → ℂ) (X : V 4) : ℂ :=
  ∑ j ∈ Finset.range 3, s X ^ j * tone φ (j+2) X

variable {φ : Quad → ℂ}

private theorem expand (h : Test good φ) (e : Branch) (X : V 4) :
    (∫ C, φ (quadFlips e C) • treeDensity solve e C X) =
      (-2 * (r X : ℂ) ^ 2) * ∑ j ∈ Finset.range 5, s X ^ j * band φ j e X := by
  let f j C := phase (fault C) X * (coeff j e C * φ (quadFlips e C))
  have hi (j) : Integrable (fun C ↦ s X ^ j * f j C) :=
    ((waveIntegral_phase qua_fault.contDiff (test_coeff h j e)).integrable volume X).const_mul _
  change _ = _ * ∑ j ∈ _, s X ^ j * (∫ C, f j C)
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ ↦ hi j), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun C ↦ ?_)
  dsimp only [f, phase, fault]
  by_cases hc : Good C
  · rw [AlgAPI.density hc, smul_eq_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl
  · rw [(test_quad h e).out hc]
    simp

theorem interior_eq {a b c d} (h : Patch a b c d) (X : V 4) :
    let ψ := tile (tensor a b) (tensor c d)
    interior a b c d X = (-2 * (r X : ℂ) ^ 2) *
      (tone ψ 0 X + s X * tone ψ 1 X + s X ^ 2 * regular ψ X) := by
  let ψ := tile (tensor a b) (tensor c d)
  have he :
      (∑ e, ∑ j ∈ Finset.range 5, s X ^ j * band ψ j e X) =
        ∑ j ∈ Finset.range 5, s X ^ j * tone ψ j X := by
    simp only [tone, Finset.mul_sum]
    exact Finset.sum_comm
  rw [(rep_interior h X).eq]
  simp only [expand h.test]
  rw [← Finset.mul_sum, he, Finset.sum_range_add _ 2 3]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, one_mul, regular, Finset.mul_sum]
  refine congrArg (_ * ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [pow_add, mul_assoc, Nat.add_comm 2 j]

theorem band_physical (φ : Quad → ℂ) (j : ℕ) (e : Branch) (X : V 4) :
    band φ j e X =
      ∫ C, mode (balance C) (radial (quadFlips e C)) X *
        (coeff j e (quadFlips e C) * φ C) := by
  rw [band, radiate, ← (ortho_quadFlips e).integral]
  simp only [quadFlips_quadFlips, phase, fault, balance_quadFlips, smul_eq_mul]

theorem tone_parity (φ : Quad → ℂ) (j : ℕ) (t : ℝ) (x : V 3) :
    tone φ j (pt (-t) x) = (-1) ^ j * tone φ j (pt t x) := by
  let σ : Branch ≃ Branch := (show Involutive branchCompl from branchCompl_branchCompl).toPerm
  rw [tone, ← σ.sum_comp, tone, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change band φ j (branchCompl e) _ = _
  rw [band_physical, band_physical, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun C ↦ ?_)
  dsimp only
  rw [AlgAPI.parity, radial_quadFlips_compl]
  simp only [mode, s, y_pt, r_pt, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  ac_rfl

theorem regular_even (φ : Quad → ℂ) (t : ℝ) (x : V 3) :
    regular φ (pt (-t) x) = regular φ (pt t x) :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [tone_parity, pow_add, neg_one_sq, mul_one, ← mul_assoc, ← mul_pow]
    simp [s]

omit [AlgAPI] in
private theorem phase_deriv (P : Mom4) (t : ℝ) (x : V 3) :
    HasDerivAt (fun ρ ↦ phase P (pt ρ x)) (phase P (pt t x) * (P.2 * I)) t := by
  simp only [phase, mode, s, r_pt, y_pt]
  refine HasDerivAt.cexp ?_
  apply HasDerivAt.const_add
  apply HasDerivAt.const_mul
  simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul I

theorem band_deriv (h : Test good φ) (e : Branch) (t : ℝ) (x : V 3) :
    HasDerivAt (fun ρ ↦ band φ 0 e (pt ρ x)) (-I * band φ 1 e (pt t x)) t := by
  have hs : ContDiff ℝ ∞ (fun t ↦ pt t x) :=
    lin_pt.contDiff.comp₂ contDiff_id contDiff_const
  have hw := (waveIntegral_phase qua_fault.contDiff (test_coeff h 0 e)).pre hs
  have hd := (hw.differentiable volume t).hasDerivAt
  rw [deriv, hw.fderiv_apply volume] at hd
  unfold band radiate
  rw [← integral_const_mul]
  refine hd.congr_deriv (integral_congr_ae (Eventually.of_forall fun C ↦ ?_))
  dsimp only
  rw [← deriv, AlgAPI.coeff_one]
  simp only [smul_eq_mul]
  rw [((phase_deriv (fault C) t x).mul_const _).deriv]
  dsimp only [fault]
  ring

theorem tone_deriv (h : Test good φ) (t : ℝ) (x : V 3) :
    HasDerivAt (fun ρ ↦ tone φ 0 (pt ρ x)) (-I * tone φ 1 (pt t x)) t := by
  unfold tone
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun e _ ↦ band_deriv h e t x

variable [SchAPI] [DistAPI]

theorem rapid_band (h : Test good φ) (j : ℕ) (e : Branch) : Rapid (band φ j e) :=
  rapid_radiate sub_fault (test_coeff h j e)

theorem rapid_tone (h : Test good φ) (j : ℕ) : Rapid (tone φ j) :=
  rapid_sum' (fun e _ ↦ rapid_band h j e)

theorem rapid_regular (h : Test good φ) : Rapid (regular φ) :=
  rapid_sum' (fun j _ ↦ (rapid_tone h (j+2)).temp_mul (temp_s.pow j))

theorem integral_regular (h : Test good φ) :
    (∫ X, regular φ X) = (2 * Real.pi) ^ 4 • bulkTerm φ := by
  unfold regular bulkTerm
  have hp (j : ℕ) : HasTemperateGrowth (fun X ↦ s X ^ j) := temp_s.pow j
  rw [integral_finsetSum _ (fun j _ ↦
    ((rapid_tone h (j+2)).temp_mul (hp j)).integrable),
    Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tone, Finset.mul_sum]
  rw [integral_finsetSum _ (fun e _ ↦
    ((rapid_band h (j+2) e).temp_mul (hp j)).integrable), Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ moment_radiate sub_fault (test_coeff h (j+2) e) j

def weighted (a b c d : GravOsc) (X : V 4) : ℂ :=
  ((r X : ℂ) ^ 4)⁻¹ * interior a b c d X

omit [AlgAPI] [SchAPI] [DistAPI] in
private theorem derivative_algebra {z : ℂ} (hz : z ≠ 0) (u v T : ℂ) :
    ((2 * (-I * v)) * z - 2 * u * 1) / z ^ 2 =
      (z ^ 4)⁻¹ * ((-2 * z ^ 2) *
        (u + (I * z) * v + (I * z) ^ 2 * T)) - 2 * T := by
  rw [mul_pow I, Complex.I_sq]
  field_simp
  ring

omit [SchAPI] [DistAPI] in
private theorem pole_deriv {a b c d} (h : Patch a b c d)
    (x : V 3) (t : ℝ) (ht : 0 < t) :
    let ψ := tile (tensor a b) (tensor c d)
    HasDerivAt (fun ρ ↦ 2 * tone ψ 0 (pt ρ x) / (ρ : ℂ))
      (weighted a b c d (pt t x) - 2 * regular ψ (pt t x)) t := by
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hd : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
  refine (((tone_deriv h.test t x).const_mul 2).div hd hz).congr_deriv ?_
  rw [derivative_algebra hz, weighted, interior_eq h]
  rfl

/-- The absolutely integrable upper half-space density reduces to a
distribution on momentum conservation. -/
theorem integral_weighted {a b c d} (h : Patch a b c d)
    (hi : IntegrableOn (weighted a b c d) positive) :
    (∫ X in positive, weighted a b c d X) =
      (2 * Real.pi) ^ 4 • bulkTerm (tile (tensor a b) (tensor c d)) := by
  let ψ := tile (tensor a b) (tensor c d)
  have hr := (rapid_regular h.test).integrable (μ := volume)
  rw [← integral_regular h.test, ← integral_double hr (regular_even ψ),
    ← integral_const_mul, ← sub_eq_zero, ← integral_sub hi (hr.integrableOn.const_mul _)]
  refine integral_pole (hi.sub (hr.integrableOn.const_mul _))
    (W := fun X ↦ 2 * tone ψ 0 X) ((rapid_tone h.test 0).smul (2 : ℂ))
    (pole_deriv h) (fun x ↦ ?_)
  have hodd := tone_parity ψ 1 0 x
  rw [neg_zero, pow_one, neg_one_mul] at hodd
  refine ((tone_deriv h.test 0 x).const_mul 2).congr_deriv ?_
  change 2 * (-I * tone ψ 1 (pt 0 x)) = 0
  rw [mul_left_comm, two_mul, add_eq_zero_iff_eq_neg.mpr hodd, mul_zero]

end Plane

namespace BulkStep

/-! ## The decomposition: accounting for the wall terms -/

open scoped Real
open Plane RSec Ward

private theorem slab_pos : ∀ᵐ x ∂volume.restrict Dia.slab, 0 < defZ x := by
  have hc : Continuous defZ :=
    ((sph.contDiff_factor ∞).continuous.comp continuous_sp).sub continuous_const
  have hm : MeasurableSet Dia.slab :=
    (measurableSet_Ioc.preimage (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const hc.measurable)
  exact (ae_restrict_mem hm).mono fun _ hx => hx.2

private theorem inside {x} (hx : 0 < defZ x) : x ∈ tube := by
  have h : 0 ≤ sp x ⬝ᵥ sp x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [defZ, sub_pos, sph.factor, lt_div_iff₀ (by linarith)] at hx
  change sp x ⬝ᵥ sp x ≤ 1
  linarith

private theorem sub_even {P Q} (h : PEven P) (k : PEven Q) : PEven (P - Q) := by
  intro x hx
  rw [Pi.sub_apply, ← h hx, ← k hx]
  simp only [invert, rotate, shiftT, Pi.sub_apply, mul_sub, sub_mul]

private theorem M_comm (P Q) : M P Q = M Q P :=
  WAction.d2T_comm ..

private theorem M_sub {P Q} (h : Normal P) (k : Gentle Q)
    (H) {x} (hx : 0 < defZ x) :
    M (P - Q) H x = M P H x - M Q H x :=
  (WAction.d2S_slot1 Collar.z volB baseB x H).sub
    (h.nice x (inside hx)) (k.nice x (inside hx))

private theorem vote_three {x} {H F A B C D} (h : F x = A x - B x - C x - D x) :
    vote H F x = vote H A x - vote H B x - vote H C x - vote H D x := by
  simp only [vote, h]
  simp only [Ext.EE.pair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, smul_sub]

private theorem vote_neg {x} {H F A} (h : F x = -A x) :
    vote H F x = -vote H A x := by
  rw [vote, vote, h]
  simp only [Ext.EE.pair, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, smul_neg]

private structure Int (f : V 4 → ℂ) (z : ℂ) : Prop where
  integrable : IntegrableOn f Dia.slab
  eq : (∫ x in Dia.slab, f x) = z

private theorem Int.sub {f g x y} (hf : Int f x) (hg : Int g y) : Int (fun t => f t - g t) (x - y) :=
  ⟨hf.integrable.sub hg.integrable, by rw [integral_sub hf.integrable hg.integrable, hf.eq, hg.eq]⟩

private theorem Int.congr {f g x} (hf : Int f x)
    (h : ∀ t, 0 < defZ t → g t = f t) : Int g x := by
  have ae : g =ᵐ[volume.restrict Dia.slab] f := slab_pos.mono h
  exact ⟨hf.integrable.congr ae.symm, (integral_congr_ae ae).trans hf.eq⟩

/-- Disk-side properties actually needed from a particular pair. -/
private structure Pair (H K Q : TDisk) (a : V 3 → CM 3) : Prop where
  soft : Gentle Q
  even : PEven Q
  corner_zero : corner Q = 0
  eqn : PairEq H K Q
  wall : wallOf Q a
  test : Test {p | p ≠ 0} a
  symm (p) : (a p).IsSymm

private theorem gap_free {H K P Q a} (hp : PairLeg H K P) (hq : Pair H K Q a) : Free (P - Q) := by
  intro x hx
  have e : L (P - Q) x = L P x - L Q x :=
    (WAction.dS_slot Collar.z volB baseB x).sub
      (hp.nice x (inside hx)) (hq.soft.nice x (inside hx))
  rw [e, sub_eq_zero]
  exact add_right_cancel ((hp.eqn x hx).trans (hq.eqn x hx).symm)

private def factor : ℂ := -(2 * (2 * (π : ℂ)) ^ 3)

private def term (a b : V 3 → CM 3) : ℂ :=
  ∫ p, dot (a p) (response p (b (-p)))

private theorem arithmetic (c z f a b d e t : ℂ) (hd : d = 0)
    (h : z - f * d - f * a - f * b = 2 * (t * e)) :
    c * z = (c * (2 * t)) * e + (c * f) * (a + b) := by
  rw [hd] at h
  linear_combination c * h

variable [FGAPI] [GreenTheory]

/-- Wall contribution of changing one channel from particular to normal. -/
private theorem change_pair {H K X Y P Q R a b}
    (hx : Normal X) (hy : Normal Y)
    (hp : PairLeg H K P) (hq : Pair H K Q a) (hr : Pair X Y R b) :
    Int (vote Y (M (P - Q) X)) (factor * term a b) := by
  have hs := GreenTheory.gentle_sub (GreenTheory.normal_gentle hp.toNormal) hq.soft
  have hf := gap_free hp hq
  have he := sub_even hp.even hq.even
  have hw := FGAPI.wallOf_gap hq.wall hp.toNormal
  refine ⟨GreenTheory.integrableMv' hs hy hx, ?_⟩
  have ae : ∀ᵐ t ∂volume.restrict Dia.slab, vote (P - Q) (M X Y) t = -vote (P - Q) (L R) t :=
    slab_pos.mono fun t ht => vote_neg (eq_neg_of_add_eq_zero_right (hr.eqn t ht))
  rw [← GreenTheory.greenM hs hy hx, M_comm Y X, integral_congr_ae ae, integral_neg,
    (GreenTheory.greenPair hs hr.soft hf hr.corner_zero hx hy hr.eqn).2,
    FGAPI.exchange hr.test hq.test.neg hr.symm hs he hf hw hr.soft hr.even hr.wall]
  simp only [factor, term, Pi.neg_apply, dot, tr, neg_mul, mul_neg, trace_neg, integral_neg]
  ring

private theorem change_all {H K X Y P₁ P₂ P₃ Q₁ Q₂ Q₃ R₁ R₂ R₃ a₁ a₂ a₃ b₁ b₂ b₃ z}
    (hh : Normal H) (hk : Normal K) (hx : Normal X) (hy : Normal Y)
    (p₁ : PairLeg H K P₁) (p₂ : PairLeg H X P₂) (p₃ : PairLeg K X P₃)
    (q₁ : Pair H K Q₁ a₁) (q₂ : Pair H X Q₂ a₂) (q₃ : Pair K X Q₃ a₃)
    (r₁ : Pair X Y R₁ b₁) (r₂ : Pair K Y R₂ b₂) (r₃ : Pair H Y R₃ b₃)
    (hi : Int (vote Y (obstruction H K X P₁ P₂ P₃)) z) :
    Int (vote Y (obstruction H K X Q₁ Q₂ Q₃))
      (z - factor * term a₁ b₁ - factor * term a₂ b₂ - factor * term a₃ b₃) := by
  have h₁ := hi.sub (change_pair hx hy p₁ q₁ r₁)
  have h₂ := h₁.sub (change_pair hk hy p₂ q₂ r₂)
  have h₃ := h₂.sub (change_pair hh hy p₃ q₃ r₃)
  refine h₃.congr fun t ht => vote_three ?_
  rw [M_sub p₁.toNormal q₁.soft X ht, M_sub p₂.toNormal q₂.soft K ht,
    M_sub p₃.toNormal q₃.soft H ht]
  simp only [obstruction, Pi.add_apply]
  abel

omit [GreenTheory] [FGAPI] in
private theorem term_zero {a b} (ha : Test {k | minkSq k < 0} a) : term a b = 0 := by
  have h (p) : dot (a p) (response p (b (-p))) = 0 := by
    by_cases hn : a p = 0
    · simp [hn, dot, tr]
    · have hp : minkSq p < 0 := ha.sub (subset_tsupport _ hn)
      simp [response, Real.sqrt_eq_zero_of_nonpos hp.le, dot, tr]
  simp only [term, h, integral_zero]

variable [AlgAPI] [SchAPI] [DistAPI]

omit [GreenTheory] in
private theorem buildPair {o p a b H K}
    (h : Linked true (packet o a) H) (k : Linked true (packet p b) K)
    (hp : PairPatch a b) :
    ∃ Q, Pair H K Q (link o p a b) ∧ Linked false (particular o p a b) Q := by
  obtain ⟨Q, hs, he, hc, hl, hw⟩ := FGAPI.fast (a := link o p a b)
    (rapid_particular o p hp) (particular_symm o p hp) (particular_tangent o p hp)
    (particular_even o p hp) (particular_wall o p hp)
  have eqn := FGAPI.solve h k hl fun t _ => particular_solves hp o p t
  exact ⟨Q, ⟨hs, he, hc, eqn, hw, hp.test_link o p, hp.link_symm o p⟩, hl⟩

variable [SecNorm] [BulkTheory]

theorem bulkAPI : BulkAPI where
  integrable ha hb := FGAPI.integrable_response hb.test_edge ha.test_edge.continuous
  decomp := by
    obtain ⟨s, hs⟩ := BulkTheory.bulk
    refine ⟨s * (2 * (((2 * π) ^ 4 : ℝ) : ℂ)), s * factor, ?_⟩
    intro a b c d h
    obtain ⟨H, ma, la⟩ := FGAPI.incoming h.first
    obtain ⟨K, mb, lb⟩ := FGAPI.incoming h.second
    obtain ⟨X, mc, lc⟩ := FGAPI.outgoing h.third
    obtain ⟨Y, md, ld⟩ := FGAPI.outgoing h.fourth
    obtain ⟨P₁, P₂, P₃, p₁, p₂, p₃, hi, eqn⟩ :=
      hs h.ha.rapid h.hb.rapid h.hc.rapid h.hd.rapid ma mb mc md
    obtain ⟨Q₁, q₁, l₁⟩ := buildPair la lb h.pair12
    obtain ⟨Q₂, q₂, l₂⟩ := buildPair la lc h.pair13
    obtain ⟨Q₃, q₃, l₃⟩ := buildPair lb lc h.pair23
    obtain ⟨_, r₁, _⟩ := buildPair lc ld h.pair34
    obtain ⟨_, r₂, _⟩ := buildPair lb ld h.pair24
    obtain ⟨_, r₃, _⟩ := buildPair la ld h.pair14
    have hx := change_all ma.toNormal mb.toNormal mc.toNormal md.toNormal p₁ p₂ p₃
      q₁ q₂ q₃ r₁ r₂ r₃ ⟨hi, rfl⟩
    obtain ⟨hi', hv⟩ := FGAPI.volume la lb lc ld l₁ l₂ l₃ hx.integrable
    have hm := integral_weighted h hi'
    rw [Complex.real_smul] at hm
    exact eqn.trans (arithmetic _ _ _ _ _ _ _ _ (term_zero (h.pair12.test_link_like false))
      (hx.eq.symm.trans (hv.trans (congrArg (2 * ·) hm))))

end BulkStep

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.BulkStep.bulkAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
