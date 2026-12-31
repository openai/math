module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Close
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Tracks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ

/-!
# Narrow bandwidth and pricing at low exchange

Proves `KernelAPI` in `Diag.Kernel`. Basic current and response estimates
and identities; then analyze angular bandwidth and Lipschitz costs.
Most of this file concerns low exchanges: frequency times tile radius
rather small, so the losses in coarse estimates are acceptable, and
we can use them even for individual point sources. For estimates up
to subpower losses we will have to rely instead on extended sources.
In particular the one- and two-ray estimates are handled separately.

A band-limited field up to frequency `p` which is rapidly localized to
angular-width region `width ≤ l/p` has bandwidths `l, p` even in full
regularity. We apply this to current and response kernels etc. for low
exchanges in the ADS Xray estimates.

The derivatives in the ordinary frame cost `p` each. To differentiate
many times with angular generators (vanishing like `width`) we can thus
pay roughly `1 + width*p` per derivative. For L² estimates we pair twice
as many derivatives with an undifferentiated field, so we do not need to
propagate localization to differentiated fields.

The file also sets up basic estimates on these kernels in the general
(not only low) regime, and exact kernel algebra to be used in one- and
two-ray estimates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix DecArith RealArith Ultra.Grow

section

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Null.Diag Leak

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth functions with pointwise derivative cost. -/
structure Focus (b : Budget) (p A : Hy ℝ) (f : Hy (ESU → E)) (x : Hy ESU) : Prop where
  smooth : Ev (Cm ESU ∞ f)
  bound (w : List (Fin 4)) : ‖Ederivs w f x‖ ≲[b] p ^ w.length * A

namespace Focus

variable {b : Budget} {p A B : Hy ℝ} {f g : Hy (ESU → E)} {x : Hy ESU}

lemma size (h : Focus b p A f x) : ‖f x‖ ≲[b] A := by simpa using h.bound []

lemma weaken (h : Focus b p A f x) (hle : A ≲[b] B) : Focus b p B f x :=
  ⟨h.smooth, fun w => (h.bound w).trans (.mul .rfl hle)⟩

lemma deriv (h : Focus b p A f x) (i : Fin 4) : Focus b p (p * A) (Ederiv i f) x where
  smooth := h.smooth.mono fun hh => hh.Ederiv i
  bound w := by
    simpa only [Ederivs, frDs_append, List.length_append, List.length_singleton,
      pow_succ, mul_assoc] using! h.bound (w ++ [i])

lemma at_nat (h : Focus b p A f x) (n : ℕ) : Ev (CmAt ESU n f x) :=
  h.smooth.mono fun hh => (hh _).of_le (WithTop.coe_le_coe.mpr le_top)

lemma congr (h : Focus b p A f x) (he : Ev (f = g)) : Focus b p A g x where
  smooth := by filter_upwards [h.smooth, he] with i h he; rwa [← he]
  bound w := by
    vgrow [h.bound w, he.mono fun hh => show Ederivs w f x = Ederivs w g x by rw [hh]]

lemma map (h : Focus b p A f x) (L : E →L[ℝ] F) :
    Focus b p A (fun z => L (f z)) x where
  smooth := h.smooth.mono fun hh => hh.postcomp L.contDiff
  bound w := by vgrow [h.bound w, (h.at_nat w.length).mono fun hh =>
    ESU.isDFrame.frDs_clm w hh L]

lemma zero : Focus b p A (fun _ => (0 : E)) x where
  smooth := .of_forall cm_const
  bound _ := by simp only [Ederivs, ← Pi.zero_def, frDs_zero, Pi.zero_apply]
                vgrow []

lemma add (h : Focus b p A f x) (h' : Focus b p A g x) :
    Focus b p A (fun z => f z + g z) x where
  smooth := (h.smooth.and h'.smooth).mono fun hh => hh.1.add hh.2
  bound w := by
    vgrow [h.bound w, h'.bound w,
      ((h.at_nat w.length).and (h'.at_nat w.length)).mono fun hh =>
        ESU.isDFrame.frDs_add w hh.1 hh.2]

lemma sum {ι : Type} (s : Finset ι) {u : Hy (ι → ESU → E)}
    (h : ∀ i, Focus b p A (u i) x) :
    Focus b p A (fun z => ∑ i ∈ s, u i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s h' ih => simp only [Finset.sum_insert h']; exact (h i).add ih

omit [NormedSpace ℝ E] in
lemma sum_bound {ι : Type} (s : Finset ι) {u : Hy (ι → E)} (h : ∀ i, ‖u i‖ ≲[b] A) :
    ‖∑ i ∈ s, u i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; vgrow []
  | @insert i s h' ih => simp only [Finset.sum_insert h']; vgrow [h i, ih]

lemma smul {q : Hy (ESU → ℝ)} (hq : Focus b p B q x) (h : Focus b p A f x) :
    Focus b p (B * A) (fun z => q z • f z) x where
  smooth := (hq.smooth.and h.smooth).mono fun hh => hh.1.smul hh.2
  bound w := by
    have he := ((hq.at_nat w.length).and (h.at_nat w.length)).mono fun hh =>
      ESU.isDFrame.frDs_smul w hh.1 hh.2
    have hb :
        ‖∑ s : FrSplit w, Ederivs s.left q x • Ederivs s.right f x‖ ≲[b]
          p ^ w.length * (B * A) := by
      apply sum_bound
      intro s
      rw [← s.length_add]
      simp only [pow_add]
      vgrow [hq.bound s.left, h.bound s.right]
    vgrow [he, hb]

lemma mom [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {v : Hy (ESU → V 4)}
    (hv : Focus b p B v x) (h : Focus b p A f x) :
    Focus b p (p * B * A) (vfMom v f) x := by
  have hg (i : Fin 4) : Focus b p B (fun z => v z i) x :=
    hv.map (ContinuousLinearMap.proj i)
  have hd : Focus b p (p * B) (vfDiv v) x := by
    unfold vfDiv
    exact sum _ fun i => (hg i).deriv i
  have hd' : Focus b p (p * B) (fun z => vfDiv v z / 2) x := by
    simp only [div_eq_inv_mul]
    exact hd.map (ContinuousLinearMap.mul ℝ ℝ (2 : ℝ)⁻¹)
  have hu : Focus b p (p * B * A) (vfDer v f) x := by
    unfold vfDer
    exact sum _ fun i => ((hg i).smul (h.deriv i)).weaken (by vgrow [])
  exact (hu.add (hd'.smul h)).map (ContinuousLinearMap.lsmul ℝ ℂ (-Complex.I))

end Focus
end

lemma mom_per [Period] {I : Type} [Fintype I]
    {v : ESU → V 4} {f : ESU → Arr I}
    (hv : Per v) (hf : Per f) : Per (vfMom v f) := by
  have hp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ESU → E}
      (h : Per g) (i) : Per (Ederiv i g) := by
    intro y
    rw [← Ederiv_shift]
    congr 2
    exact funext h
  have hd (i : Fin 4) : Per (Ederiv i (fun x => v x i)) :=
    hp (fun x => congrFun (hv x) i) i
  intro x
  simp only [vfMom, vfDiv, vfDer, hd _ x, hf x, hv x, hp hf _ x]

/-! ## Words in angular derivatives -/

section

variable [Request] [Design] [Scene]

def zCost (p : ℝ) (x : ESU) : ℝ := 1 + width x * p

lemma z_focus [ZAPI] [Rays.Stripe] {p : Hy ℝ} (hp : Ev (1 ≤ p)) (x : Hy ESU) (i : ZIdx) :
    Focus faint p (zCost p x / p) (Z i) x where
  smooth := .of_forall (ZAPI.cm i)
  bound w := by
    unfold zCost
    have hw : Ev (0 ≤ width x) := .of_forall (Rays.Stripe.width_nonneg _)
    cases w with
    | nil =>
      have h : Ev (‖Z i x‖ ≤ 10 * width x) := .of_forall (Rays.Stripe.Z_width ..)
      simp only [Ederivs_nil, List.length_nil]
      vgrow [hp, h, hw]
    | cons j w =>
      simp only [List.length_cons, pow_succ]
      have h := (ZAPI.coeff (b := faint) i).bound (j :: w) x
      have h' : Ev (1 ≤ p ^ w.length) := hp.mono fun h => one_le_pow₀ h
      vgrow [hp, h, hw, h']

variable {I : Type} [Fintype I] [RoughAPI] [ZAPI]
  {p A : Hy ℝ} {X Y : Hy (CField I)}

lemma z_ready (i : ZIdx) : RM.Ready Full Full (zOp (I := I) i) :=
  (ZAPI.coeff (b := faint) i).smooth_momOp.ready

lemma zw_ready (w : List ZIdx) : RM.Ready Full Full (wordsOp (w.map (zOp (I := I)))) :=
  ready_wordsOp Full.testDom z_ready w

lemma zw_cons (hX : Full X) (i : ZIdx) (w : List ZIdx) :
    Ev (wordsOp ((i :: w).map zOp) X = zOp i (wordsOp (w.map zOp) X)) := by
  simp only [List.map_cons, wordsOp_cons]
  exact (z_ready i).mul_ap (zw_ready w) hX

lemma zw_pair (hX : Full X) (hY : Full Y) (w v : List ZIdx) :
    Ev (pair (wordsOp (w.map zOp) X) (wordsOp (v.map zOp) Y) =
      pair X (wordsOp ((w.reverse ++ v).map zOp) Y)) := by
  induction w generalizing v with
  | nil => exact .of_forall (by intro; simp)
  | cons i w ih =>
    have h := (z_ready i).law ((zw_ready w).ap hX) ((zw_ready v).ap hY)
    have he : Ev ((zOp (I := I) i)† = zOp i) := .of_forall (dag_momOp _)
    filter_upwards [zw_cons hX i w, zw_cons hY i v, h, he, ih (i :: v)] with _ hw hv h he ih
    rw [hw, h, he, ← hv, ih, List.reverse_cons, List.append_assoc]
    rfl

variable [BaseAPI] [Rays.Stripe]

lemma z_action (hp : Ev (1 ≤ p)) (hX : Full X) {x : Hy ESU}
    (h : Focus faint p A (toFn X) x) (i : ZIdx) :
    Focus faint p (zCost p x * A) (toFn (zOp i X)) x := by
  have H := (z_focus hp x i).mom h
  refine (H.weaken (by vgrow [hp])).congr ?_
  have hv := ZAPI.coeff (b := faint) i
  filter_upwards [hv.per, hv.cm 1, hX.l2, hX.cm 1, H.smooth] with _ hv hv' hl hf hc
  have he := momOp_coeff hv hv' (toFn_per X) hf
  rw [coeff_toFn hl] at he
  rw [zOp, he, toFn_coeff (mom_per hv (toFn_per X)) hc.continuous]

lemma zw_action (hp : Ev (1 ≤ p)) (hX : Full X) {x : Hy ESU}
    (h : Focus faint p A (toFn X) x) (w : List ZIdx) :
    Focus faint p (zCost p x ^ w.length * A) (toFn (wordsOp (w.map zOp) X)) x := by
  induction w with
  | nil => simpa
  | cons i w ih =>
    simp only [List.length_cons, pow_succ', mul_assoc]
    exact (z_action hp ((zw_ready w).ap hX) ih i).congr
      ((zw_cons hX i w).mono fun he => congrArg _ he.symm)

end

/-! ## Integration of localized fields -/

lemma dot_cost {I : Type} [Fintype I] (z w : Hy (I → ℂ)) :
    ‖z ⬝ᵥ w‖ ≲[Budget.base] ‖z‖ * ‖w‖ := by
  unfold dotProduct
  apply Focus.sum_bound
  intro i
  have h : Ev (‖z i‖ ≤ ‖z‖ ∧ ‖w i‖ ≤ ‖w‖) :=
    .of_forall ⟨norm_le_pi_norm .., norm_le_pi_norm ..⟩
  vgrow [h]

section

variable [Request] [Design] [Scene] [Sparse]

open scoped Years.TimePrice

lemma M_faint : M⁻¹ ≲[faint] 1 := by
  refine huge.bound_subpow_iff.mpr fun r hr hp => ?_
  obtain ⟨c, hc⟩ := std_zero_iff.mp hr
  price [hc, hp]

lemma period_faint : Yperiod ≲[faint] 1 := by price [Yperiod_bounds, M_faint]

lemma cyl_faint : cylVol.real univ ≲[faint] 1 := by
  have hh [UIdx] := ENNReal.toReal_ofReal Period.len_pos.le
  simp only [cylVol, measureReal_def]
  rw [← univ_prod_univ]
  simp only [Measure.prod_prod, timeVol, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_mul, hh]
  simp only [len_eq]
  vgrow [period_faint]

lemma cyl_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ESU → E)} {A : Hy ℝ} (h : ∀ x : Hy ESU, ‖f x‖ ≲[faint] A) :
    ‖∫ x, f x ∂cylVol‖ ≲[faint] A :=
  .norm_integral (s := univ) (.of_forall (measure_lt_top ..)) (.of_forall (by simp))
    (fun x _ => cyl_faint.mul_left (h x))

variable [BaseAPI] [RoughAPI] {I : Type} [Fintype I] {X Y : Hy (CField I)}

lemma pair_bound (hX : Full X) (hY : Full Y) {A : Hy ℝ}
    (h : ∀ x : Hy ESU, ‖toFn X x‖ * ‖toFn Y x‖ ≲[faint] A) :
    ‖pair X Y‖ ≲[faint] A := by
  have he := (hX.rep.and hY.rep).mono fun hh => hh.1.pair_eq hh.2
  refine (Budget.Bound.of_ev_eq (he.mono fun h => congrArg norm h)).trans (cyl_integral fun x => ?_)
  vgrow [dot_cost (star (toFn X x)) (toFn Y x),
    show Ev (‖star (toFn X x)‖ = _) from .of_forall (norm_star _), h x]

lemma word_width [ZAPI] [Rays.Stripe] (hX : Full X)
    {p l A : Hy ℝ} (hp : Ev (1 ≤ p))
    (hf : ∀ x : Hy ESU, Focus faint p A (toFn X) x)
    (hl : ∀ (n : ℕ) (x : Hy ESU),
      zCost p x ^ n * ‖toFn X x‖ ≲[faint] l ^ n * A) :
    Width faint A (zFamily l) X := by
  apply Width.of_word
  intro w
  let n := w.length
  let v := w.reverse ++ w
  have hn : v.length = n + n := by simp [v, n]
  have hb := (zw_ready w).ap hX
  have hc : ‖pair X (wordsOp (v.map zOp) X)‖ ≲[faint] (l ^ n * A) ^ 2 := by
    apply pair_bound hX ((zw_ready v).ap hX)
    intro x
    have hz := (zw_action hp hX (hf x) v).size
    have h' := hl v.length x
    simp only [hn, pow_add] at hz h'
    vgrow [hz, h']
  have he := zw_pair hX hX w w
  refine RBall.iff.mpr ⟨hb.l2, ?_⟩
  vgrow [hc, he, hb.l2.mono fun h => h.pair_self]

end

/-! ## Spectral band -/

structure Window [Period] {I : Type} (p : ℝ) (X : CField I) : Prop where
  fin : FinSupp X
  band {i} (h : X i ≠ 0) : lam i.1 ∈ Icc (p / 16) (16 * p)

lemma cut_window [CutAPI] [Period] {p : ℝ} (hp : 1 ≤ p) (x : RawField) :
    Window p (cut p x) := by
  have h := cut_laws hp
  refine ⟨h.finite.ap _, ?_⟩
  intro j hj
  obtain ⟨i, hi, _⟩ := exists_of_ap_ne hj
  exact ⟨h.lower (h.symm hi), h.upper (h.symm hi)⟩

namespace Window

variable {I : Type}

lemma cost [Period] {p : ℝ} {x : CField I} (h : Window p x) (hp : 1 ≤ p) (n : ℕ) :
    wnorm (full n) x ≤ (16 * p) ^ n * wnorm 1 x := by
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  refine Ball.wnorm_le ((h.fin.fits 1).self.dom_mul (by positivity) fun i => ?_)
  by_cases hi : x i = 0
  · simp [hi]
  change lam i.1 ^ (n : ℝ) * _ ≤ _ * (1 * _)
  rw [one_mul, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (lam_pos _).le (h.band hi).2 n)
    (norm_nonneg _)

variable [Request] [Design] [Scene] {p A : Hy ℝ} {X : Hy (CField I)}

lemma ball (h : Ev (Window p X)) (hp : Ev (1 ≤ p)) (hc : wnorm 1 X ≲[faint] A) (n : ℕ) :
    OBall faint (full n) X (p ^ n * A) := by
  refine RBall.iff.mpr ⟨h.mono (fun t => t.fin.fits _), ?_⟩
  have he := (h.and hp).mono fun g =>
    And.intro (wnorm_nonneg (full n) X) (g.1.cost g.2 n)
  simp only [mul_pow] at he
  ugrow [he, hc]

variable [Fintype I] [BaseAPI]

lemma focus (h : Ev (Window p X)) (hp : Ev (1 ≤ p)) (hc : wnorm 1 X ≲[faint] A)
    (x : Hy ESU) : Focus faint p (p ^ 3 * A) (toFn X) x where
  smooth := h.mono fun t => cm_toFn_fin t.fin
  bound w := by
    have hb := ball h hp hc (w.length + 3)
    simp only [Nat.cast_add, Nat.cast_ofNat, pow_add] at hb
    have he := hb.fits.mono fun g => norm_Ederivs_toFn_le w g x
    vgrow [he, hb.norm]

variable [Sparse] [RoughAPI]

lemma l2 (h : Ev (Window p X)) (h' : ∀ x : Hy ESU, ‖toFn X x‖ ≲[faint] A) :
    wnorm 1 X ≲[faint] A := by
  have hf : Full X := Full.testDom.fin (h.mono fun g => g.fin)
  have hb := pair_bound hf hf (fun x => (h' x).mul (h' x))
  vgrow [hb, hf.l2.mono fun g => g.pair_self]

lemma narrow [ZAPI] [Rays.Stripe] [BandAPI] {l : Hy ℝ} (ha : Axes l p)
    (h : Ev (Window p X)) (hp : Ev (1 ≤ p)) (hc : A ≲[coarse] 1)
    (hl : ∀ (n : ℕ) (x : Hy ESU),
      zCost p x ^ n * ‖toFn X x‖ ≲[faint] l ^ n * A) :
    FullBw l p X := by
  have hf : Full X := Full.testDom.fin (h.mono fun g => g.fin)
  have hb := l2 h (A := A) (fun x => by simpa using hl 0 x)
  have hb₁ := Band.of_sob ⟨ha.p_lo, ha.p_hi, ha.p_lo, ha.p_hi⟩ (ball h hp hb) hc
  have hw := word_width (l := l) hf hp (focus h hp hb)
    (fun n x => by ugrow [hp, hl n x])
  exact .of_width ha hf ⟨_, by ugrow [ha.p_hi, hc], hw⟩ hb₁.reg_width

end Window

/-! ## Kernel scales -/

open Glaze

section

variable [Request] [Design] [Scene]

namespace Prices
open scoped Ultra.Auction

attribute [scoped price_def] Tile.aperture distK
attribute [scoped price_def] Dwall thicken nullGain cross₂

attribute [scoped price_rule thin] thin_nonneg

/-- Characteristic hints for our two budgets. -/
lemma rates : m ≐[coarse] 1 ∧ m ≺[faint] 1 ∧ faint ≤ coarse :=
  ⟨coarse_m, gap, widen⟩

lemma N_rates : 1 ≺[faint] N ∧ N ≐[coarse] 1 := by
  unfold N alpha
  price [rates]

end Prices

open scoped RailPrices Years.TimePrice Prices

variable [Stage] [Kit] [RawKit] [TieSym] [Span]

/-- Kernel estimates work at an arbitrary event, without low or other
tests of whether we're keeping a particular interaction. -/
structure Stand (e : Hy Event) : Prop where
  dyad : Ev (e.k ∈ dyads)
  k_hi : e.k ≲[coarse] 1
  site : ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e)
  eye : Ev (Optics e .actual)

lemma stand [Pace] [Mosaic] [SiteAPI] [OpticsAPI] [CutAPI] {e : Hy Event}
    (h : Ev (e ∈ events)) : Stand e := by
  have hd := h.mono fun he => ((mem_events _).mp he).1
  exact ⟨hd, by price [coarse_m, hd.mono fun a => dyads_size a], exists_site h,
    (OpticsAPI.actual.and h).mono fun g => g.1 e g.2⟩

namespace Stand

variable {e : Hy Event} (h : Stand e)
include h

lemma rule :
    Ev (1 ≤ e.k ∧ 0 < e.tile.R ∧ e.tile.R ≤ 1 ∧ 1 ≤ e.k * e.tile.R) := by
  obtain ⟨_, _, hs⟩ := h.site
  exact hs.mono fun s => ⟨s.one, s.pos, s.hi, s.freq⟩

lemma one : Ev (1 ≤ e.k) := h.rule.left

lemma poly : e.k ≐[coarse] 1 ∧ e.tile.R ≐[coarse] 1 := by
  ugrow [h.rule, h.k_hi]

lemma slit :
    Ev (0 < e.tile.aperture e.k) ∧
      e.tile.aperture e.k ≐ (e.k * e.tile.R) ^ (-1/3 : ℝ) := by price [h.rule]

lemma hwall :
    Ev (0 < hWall e.k ∧ hWall e.k ≤ 0.01) ∧ hWall e.k ≐[coarse] 1 := by
  obtain ⟨_, _, hs⟩ := h.site
  refine ⟨hs.mono fun a => a.sign.wall, ?_⟩
  unfold hWall
  price [h.rule, h.poly, Prices.rates]

lemma fuse : Ev (1 ≤ e.fuse) := by
  obtain ⟨_, _, hs⟩ := h.site
  exact hs.mono fun a => a.fuse

lemma turn (x y : Hy ESU) : Ev (cdist (e.turn x) (e.turn y) = cdist x y) := by
  obtain ⟨_, _, hs⟩ := h.site
  exact hs.mono fun a => a.turn x y

lemma sign (y : Hy ESU) : e.signed y ≲ 1 := by
  obtain ⟨_, _, hs⟩ := h.site
  ugrow [hs.mono fun a => signed_le a y]

lemma source {y : Hy ESU} (ha : Ev (active e y)) (a : Hy S2) :
    Ev (Glaze.source e.tile (tip (e.turn y) a)) := by
  obtain ⟨_, _, hs⟩ := h.site
  exact (hs.and ha).mono fun g => active_source g.1 g.2 _

lemma active {y : Hy ESU} (ha : Ev (e.signed y ≠ 0)) :
    Ev (RayPrice.active e y) := by
  obtain ⟨_, _, hs⟩ := h.site
  exact (hs.and ha).mono fun g => active_of_weight g.1 (left_ne_zero_of_mul g.2)

end Stand

omit [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] in
def radar [Moment] (e : Event) (x : ESU) (w : Tip) : ℝ :=
  1 + e.k * e.tile.aperture e.k * distK e.k x w + e.k * thin e.tile x w

namespace Stand

variable {e : Hy Event} (h : Stand e)
include h

lemma radar_size (x : Hy ESU) (w : Hy Tip) : Ev (1 ≤ radar e x w) := by
  unfold radar
  price [h.rule, h.slit]

omit h [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma hood_one (e : Hy Event) (x : Hy ESU) (w : Hy Tip) (j : ℕ) :
    radar e x w ^ j * distK e.k x w ^ 3 * hood j e.tile e.k x w ≲ 1 := by
  unfold radar hood
  dsimp only
  ugrow []

end Stand

omit [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma poly_M_faint [Sparse] : Budget.subpow 0 M⁻¹ ≤ faint := by
  have h : Huge 0 M⁻¹ := by
    intro y hy
    obtain ⟨c, hc⟩ := std_zero_iff.mp hy
    price [hc]
  exact (Budget.subpow_le_poly ..).trans
    ((h.poly_le_iff (Budget.subpow_powers ..)).mpr M_faint)

namespace Stand

variable [GlazeAPI] [Sparse] {e : Hy Event} (h : Stand e)
include h

lemma single (j : ℕ) :
    ∃ (C : Hy ℝ) (g : Hy (ESU → Tip → Ix.State → ℂ)), Ev (0 < C) ∧
      C ≲[faint] 1 ∧ Ev (Single j C e.tile e.k RayBG.actual.solder opK g) := by
  obtain ⟨C, hC, hb, hg⟩ := GlazeAPI.uniform j
  obtain ⟨_, _, hs⟩ := h.site
  have hw : Ev (∃ g, Single j C e.tile e.k RayBG.actual.solder opK g) := by
    filter_upwards [h.dyad, hs, hg] with i hd hs hg
    obtain ⟨g, hg, _⟩ := (hg _ _ hd hs.toShape).1
    exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := ev_exists.mp hw
  exact ⟨C, g, hC, hb.mono poly_M_faint, hg⟩

lemma paired (j : ℕ) {o : Hy (Option ℝ)} (ho : Ev (testable e.k o)) :
    ∃ (C : Hy ℝ) (g : Hy (ESU → Tip → ℂ)), Ev (0 < C) ∧
      C ≲[faint] 1 ∧ Ev (PairedReply j C e.tile e.k RayBG.actual.solder o g) := by
  obtain ⟨C, hC, hb, hg⟩ := GlazeAPI.uniform j
  obtain ⟨_, _, hs⟩ := h.site
  have hw : Ev (∃ g, PairedReply j C e.tile e.k RayBG.actual.solder o g) := by
    filter_upwards [h.dyad, hs, hg, ho] with i hd hs hg ho
    exact (hg _ _ hd hs.toShape).2 _ ho
  obtain ⟨g, hg⟩ := ev_exists.mp hw
  exact ⟨C, g, hC, hb.mono poly_M_faint, hg⟩

lemma rays_bound (n : ℕ) (x : Hy ESU) {y : Hy ESU} (a : Hy S2)
    (hs : Ev (Glaze.source e.tile (tip y a))) :
    ‖toFn (RayBG.actual.j e.k y a) x‖ ≲[faint] hood n e.tile e.k x (tip y a) ∧
    ‖toFn (RayBG.actual.echo e.tile e.k y a) x‖ ≲[faint] hood n e.tile e.k x (tip y a) := by
  obtain ⟨C, g, _, hb, hg⟩ := h.single n
  have hw := (hg.and hs).mono fun h => h.1.bound x (tip_on _ _) h.2
  constructor
  · change ‖currentK e.k x (tip y a)‖ ≲[faint] _
    vgrow [hw.left, hb]
  · change ‖tieK e.tile e.k x (tip y a)‖ ≲[faint] _
    vgrow [hw.right.left, hb]

end Stand

/-! ## Angular localization -/

namespace Stand

variable [Rays.Stripe] {e : Hy Event} (h : Stand e) (hl : Ev (Low e))
  {y : Hy ESU} (ha : Ev (RayPrice.active e y))
include h hl ha

lemma z_at (x : Hy ESU) (a : Hy S2) :
    zCost e.k x ≲ N * radar e x (tip (e.turn y) a) := by
  obtain ⟨_, _, hs⟩ := h.site
  have hw : width (e.turn y) ≲ e.tile.R := by
    have he : Ev (cdist (e.turn y) e.tile.center < 0.00001 * e.tile.R ∧
        |width (e.turn y) - width e.tile.center| ≤ 2 * cdist (e.turn y) e.tile.center) := by
      filter_upwards [ha, hs] with i ha hs
      refine ⟨?_, Rays.Stripe.width_dist ..⟩
      rw [← turn_center, hs.turn]
      exact ha
    price [he, hs.mono fun h => h.width,
      show Ev (0 ≤ width e.tile.center) from .of_forall (Rays.Stripe.width_nonneg _)]
  have hd : Ev (|width x - width (e.turn y)| ≤ 2 * cdist x (tip (e.turn y) a).y) :=
    .of_forall (Rays.Stripe.width_dist ..)
  unfold Low at hl
  unfold zCost radar
  price [hd, hw, h.rule, hl]

lemma z_loc (n : ℕ) (x : Hy ESU) (a : Hy S2) :
    zCost e.k x ^ n * hood n e.tile e.k x (tip (e.turn y) a) ≲ N ^ n * e.k ^ 3 := by
  let w : Hy Tip := tip (e.turn y) a
  have hz := (h.z_at hl ha x a).pow n
  simp only [mul_pow] at hz
  have hd : 1 ≲ e.k * distK e.k x w := by price [h.rule]
  ugrow [hz, hd, hood_one e x w n]

omit hl ha [Rays.Stripe] in
lemma axes : Axes N e.k :=
  ⟨(by price [Prices.N_rates]), Prices.N_rates.2.1, by ugrow [h.one], h.k_hi⟩

variable [ZAPI] [Sparse] [BaseAPI] [RoughAPI] [BandAPI] [CutAPI]

lemma narrow {X : Hy RawField} (a : Hy S2)
    (hc : Ev (∃ v, cut e.k v = X))
    (hb : ∀ (n : ℕ) (x : Hy ESU), ‖toFn X x‖ ≲[faint] hood n e.tile e.k x (tip (e.turn y) a)) :
    FullBw N e.k X := by
  have hw : Ev (Window e.k X) := by
    filter_upwards [hc, h.one] with i hc hk
    rcases hc with ⟨v, hv⟩
    rw [← hv]
    exact cut_window hk v
  apply Window.narrow h.axes hw h.one (A := e.k ^ 3) (by ugrow [h.k_hi])
  intro n x
  ugrow [h.z_loc hl ha n x a, hb n x]

lemma rays_narrow [GlazeAPI] (a : Hy S2) :
    FullBw N e.k (RayBG.actual.j e.k (e.turn y) a) ∧
    FullBw N e.k (RayBG.actual.echo e.tile e.k (e.turn y) a) :=
  ⟨h.narrow hl ha a (h.eye.mono fun o => o.j_range _ _)
    (fun n x => (h.rays_bound n x a (h.source ha _)).1),
    h.narrow hl ha a (h.eye.mono fun o => o.echo_range _ _)
    (fun n x => (h.rays_bound n x a (h.source ha _)).2)⟩

end Stand

end

/-! ## The representing field for a low probe -/

section

variable [Request] [Design]

section

variable [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def shot (e : Event) (y : ESU) (a : S2) : RawField :=
  e.signed y • e.turnRaw (RayBG.actual.j e.k (e.turn y) (e.turnAngle y a))

lemma probe_field [MirrorOK] {e : Event} (ho : Optics e .actual) (y a x) :
    e.probe .actual y a x =
      pair (shot e y a) x + pair (e.response .actual y a) (opK x) := by
  have hj : cbar (shot e y a) = shot e y a := by
    unfold shot
    rw [bar_real_smul, turn_bar, ho.j_real]
  rw [Event.probe, cbra, ho.response_real, ho.current_test,
    ← hj, ← cbra, shot, cbra_real_smul, turn_cbra]
  · rfl
  · rw [ho.j_real]
    exact ho.j_finite ..

end

variable [Scene] [RoughAPI] [BandAPI]

section
variable {I J : Type} [Fintype I] [Fintype J]
  {l p : Hy ℝ} {X : Hy (CField I)} {Y : Hy (CField J)}

lemma send_bw {T : Hy (COp I J)} {j : ℝ} (hT : Rough .base 1 j .T .T T)
    (hY : Bw l p Y) : Bw l p (T† Y) :=
  hY.rough₁ (hT.dag.mono_budget (Budget.base_le _))

end

lemma bw_turn [MirrorOK] (e : Hy Event) {p : Hy ℝ} {x : Hy RawField}
    (h : FullBw N p x) : FullBw N p (e.turnRaw x) := by
  by_cases hf : Ev (e.flip = true)
  · exact (h.wall MirrorOK.state).congr (hf.mono fun g => (ite_eq_left g).symm)
  · exact h.congr ((ev_not.mpr hf).mono fun g => (ite_eq_right g).symm)

namespace Stand

variable [Stage] [Kit] [RawKit] [TieSym] [Span]
  [BaseAPI] [Sparse] [ZAPI] [Rays.Stripe] [CutAPI] [MirrorOK] [GlazeAPI]
  {e : Hy Event}

lemma narrow_shot (h : Stand e) (hl : Ev (Low e)) (y : Hy ESU) (a : Hy S2) :
    FullBw N e.k (shot e y a) ∧ FullBw N e.k (e.response .actual y a) := by
  simp only [shot, Event.response_eq]
  by_cases hs : Ev (e.signed y = 0)
  · constructor <;> refine (Band.zero h.axes).congr ?_ <;>
      filter_upwards [hs] with i hs <;> rw [hs, zero_smul]
  obtain ⟨hj, ht⟩ := h.rays_narrow hl (h.active (ev_not.mpr hs)) (e.turnAngle y a)
  have hb : ‖(e.signed y : ℂ)‖ ≲[coarse] 1 := by simp only [Complex.norm_real]; vgrow [h.sign y]
  simp only [← Complex.coe_smul]
  exact ⟨(bw_turn e hj).smul hb, (bw_turn e ht).smul hb⟩

lemma beacon [KitCost] [RunAPI] (h : Stand e) (hl : Ev (Low e))
    (y : Hy ESU) (a : Hy S2) :
    ∃ z : Hy RunField, Bw N e.k z ∧
      ∀ {x : Hy RunField}, Motif 8 x → Ev (e.probe .actual y a (injectPair x) = cbra x z) := by
  obtain ⟨hj, ht⟩ := h.narrow_shot hl y a
  have hv := send_bw KitCost.k ht.bw
  have hb := hj.bw.add hv
  have hz := send_bw rough_injectPair hb
  refine ⟨_, hz.cbar, ?_⟩
  intro x hx
  have hr := rough_injectPair.ready
  have hx' := hr.ap hx.conorm
  have hi := hr.dag.law hb.dom hx.conorm
  have hk := KitCost.k.ready.dag.law ht.bw.dom hx'
  simp only [MatOp.dag_dag] at hi hk
  filter_upwards [h.eye, hx.conorm.l2, hz.fits, hi, hk] with i ho hx hz hi hk
  rw [probe_field ho, ← hk, ← pair_add_left, ← hi, cbra, cbar,
    Signed.pair_bar_of_one _ hx hz, conj_pair]

end Stand

end

/-! ## Principal-event frequency range -/

open scoped RailPrices Years.TimePrice Prices

section
section

lemma width_center (e : Event) :
    width e.center = width e.tile.center := by
  unfold Event.center Event.turn
  split
  · simp [width, ESU.mirror, S3.xyz_mirror]
  · rfl

variable [Request] [Design] [Scene] [Pace] [Mosaic] [Span] [GoodSpan]

lemma base_radius [SiteAPI] {i : HPane} {e : Hy Event} (h : Playing i e)
    (hl : LargeTile e) : BaseRadius i e := by
  obtain ⟨_, _, hs⟩ := h.site
  have hr := hs.mono fun a => And.intro a.one (And.intro a.pos a.gear)
  rcases ev_or.mp (hs.mono fun a => a.annulus) with h₁ | h₂
  · left
    unfold LargeTile at hl
    unfold floorRadius at h₁
    price [hr, h.gear, h₁, hl, Prices.rates]
  · right
    filter_upwards [h₂, hs] with i h₂ hs
    rw [width_center]
    darith [h₂, hs.pos]

lemma headroom [Timing] [CutAPI] {i : HPane} {e : Hy Event} (h : Diag.Ready i e) :
    e.k ≺ overflow := by
  price [h.gap, Timing.P_upper (mark i), Prices.rates,
    show Ev (m ^ (-10 : ℝ) < overflow) from .of_forall overflow_size.1]

lemma ready_event [Timing] [CutAPI] {i : HPane} {e : Hy Event} (h : Diag.Ready i e) :
    Ev (e ∈ events) := by
  have hn : Ev (e.k ≠ overflow) := by ugrow [headroom h]
  filter_upwards [hn, h.band, h.tile] with i hn hb ht
  exact (mem_events _).mpr ⟨(Finset.mem_insert.mp hb).resolve_left hn, ht⟩

end

variable [Request] [Design]

section

variable [Moment]

lemma tray_mem {p : ℝ} (hp : p ∈ dyads) (j : Fin 81) (h : tray p j < overflow) :
    tray p j ∈ dyads := by
  have he : ∃ n : ℕ, tray p j = 2 ^ n := by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hp
    unfold tray
    rcases le_total m 40 with hm|hm
    · have hle : (2 : ℝ) ^ m / 2 ^ 40 ≤ 1 :=
        (div_le_one (by positivity)).mpr (pow_le_pow_right₀ one_le_two hm)
      rw [max_eq_left hle, one_mul]
      exact ⟨_, rfl⟩
    · rw [div_eq_mul_inv, ← pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) hm,
        max_eq_right (one_le_pow₀ one_le_two),
        ← pow_add]
      exact ⟨_, rfl⟩
  obtain ⟨n, he⟩ := he
  rw [he] at h
  refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr ?_, he.symm⟩
  by_contra! hn
  exact not_lt.mpr (pow_le_pow_right₀ one_le_two hn) h

end

variable [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

namespace Stand

variable {e : Hy Event} (h : Stand e)
include h

lemma frequency : Frequency e.k :=
  ⟨h.one.mono fun a => zero_lt_one.trans_le a, h.poly.1⟩

lemma tray_cost (j : Fin 81) : Ev (1 ≤ tray e.k j) ∧ tray e.k j ≐ e.k := by
  have ht := h.one.mono fun a => tray_size a j
  exact ⟨ht.left, by ugrow [ht, h.one]⟩

lemma trays (hg : e.k ≺ overflow) (j : Fin 81) :
    Ev (tray e.k j ∈ dyads) := by
  have ht : Ev (tray e.k j < overflow) := by
    ugrow [h.tray_cost j, hg,
      show Ev (0 < overflow) from .of_forall (pow_pos (by norm_num) _)]
  exact (h.dyad.and ht).mono fun a => tray_mem a.1 j a.2

end Stand

end

/-! ## Turning and spatial kernels -/

lemma cmul_cost {I J : Type} [Fintype I] [Fintype J]
    (A : Hy (Matrix I J ℂ)) (v : Hy (J → ℂ)) :
    ‖A *ᵥ v‖ ≲ ‖A‖ * ‖v‖ := by
  let B : Matrix I J ℂ →L[ℝ] (J → ℂ) →L[ℝ] (I → ℂ) :=
    LinearMap.toContinuousLinearMap <|
      LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)
  change ‖B A v‖ ≲ _
  vgrow []

section
variable [HPeriod] [BaseAPI] [MirrorOK] [ReflectionAPI]

lemma turn_lit (e : Hy Event) {X : Hy RawField} (hh : Ev (Lit X)) :
    Ev (Lit (e.turnRaw X)) ∧ ∀ x : Hy ESU, ‖toFn (e.turnRaw X) x‖ ≲ ‖toFn X (e.turn x)‖ := by
  by_cases h : Ev (e.flip = true)
  · have hm := MirrorOK.state.coef .wall
    have he : Ev (Lit (e.turnRaw X) ∧ toFn (e.turnRaw X) =
        fun x => viaStateMat .wall x.2 *ᵥ toFn X (e.turn x)) := by
      filter_upwards [h, hh, hm.cm 0] with i h hh hm
      have hr : CRep (e.turnRaw X)
          (fun x => viaStateMat .wall x.2 *ᵥ toFn X (e.turn x)) := by
        simp only [Event.turnRaw, Event.turn, ite_eq_left h]
        exact MirrorOK.state.rep .wall (.to_fn hh.fits)
      have hc := hm.continuous.matrix_mulVec (hh.cont.comp (turn_cont e))
      have eq := (congrArg toFn hr.coeff_eq.symm).trans (toFn_coeff hr.per hc)
      exact ⟨⟨hr.fits, eq.symm ▸ hc⟩, eq⟩
    refine ⟨he.left, fun x => ?_⟩
    have hw : ‖viaStateMat .wall x.2‖ ≲[Budget.base] 1 := hm.bound [] x
    vgrow [he.right.mono (fun e => congrFun e x), hw,
      cmul_cost (viaStateMat .wall x.2) (toFn X (e.turn x))]
  · have he : Ev (Lit (e.turnRaw X) ∧ toFn (e.turnRaw X) = fun x => toFn X (e.turn x)) := by
      filter_upwards [ev_not.mpr h, hh] with i hn hh
      simp only [Event.turnRaw, Event.turn, ite_eq_right hn]
      exact ⟨hh, trivial⟩
    exact ⟨he.left, fun x => by vgrow [he.right.mono fun e => congrFun e x]⟩

lemma turn_point (e : Hy Event)
    {X : Hy RawField} (hf : Ev (Fits 1 X)) (hc : Ev (Continuous (toFn X))) (x : Hy ESU) :
    ‖toFn (e.turnRaw X) x‖ ≲ ‖toFn X (e.turn x)‖ :=
  (turn_lit e ((hf.and hc).mono fun a => ⟨a.1, a.2⟩)).2 x

end

variable [Request] [Design]

def sep [Moment] (e : Event) (x y : ESU) := e.k⁻¹ + cdist x y

def pitch (e : Event) := e.k * e.tile.aperture e.k

variable [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

namespace Stand

variable {e : Hy Event} (h : Stand e)
include h

lemma pitch_fee :
    1 ≲ pitch e ∧ pitch e ≲ e.k ∧
      pitch e * e.tile.R ≐ (e.k * e.tile.R) ^ (2/3 : ℝ) := by
  unfold pitch
  price [h.rule]

lemma sep_fee (x y : Hy ESU) : 1 ≲ e.k * sep e x y := by
  unfold sep
  price [h.rule]

variable [BaseAPI] [MirrorOK] [ReflectionAPI] [GlazeAPI] [Sparse]

lemma response_iso (n : ℕ) (y : Hy ESU) (a : Hy S2) (x : Hy ESU) :
    (pitch e * sep e x y) ^ n * sep e x y ^ 3 *
      ‖toFn (e.response .actual y a) x‖ ≲[faint] 1 := by
  simp only [Event.response_eq, ← Complex.coe_smul, map_smul, Pi.smul_apply,
    norm_smul, Complex.norm_real]
  by_cases hs : Ev (e.signed y = 0)
  · vgrow [hs]
  let Y : Hy ESU := e.turn y
  let u : Hy S2 := e.turnAngle y a
  let X : Hy ESU := e.turn x
  let w : Hy Tip := tip Y u
  let v : Hy RawField := RayBG.actual.echo e.tile e.k Y u
  have hf : Ev (FinSupp v) := h.eye.mono fun o => o.echo_finite ..
  have ht := turn_point e (hf.mono fun f => f.fits 1)
    (hf.mono fun f => (cm_toFn_fin f).continuous) x
  have hb := (h.rays_bound n X u (h.source (h.active (ev_not.mpr hs)) _)).2
  have hd : Ev (distK e.k X w = sep e x y) :=
    (h.turn x y).mono fun he => congrArg (e.k⁻¹ + ·) he
  have hr : pitch e * distK e.k X w ≲ radar e X w := by
    unfold pitch radar
    price [h.rule]
  have hr' : pitch e * sep e x y ≲ radar e X w := by ugrow [hr, hd]
  vgrow [h.sign y, ht, hb, hood_one e X w n, hr'.pow n, hd]

lemma response_l2 [RoughAPI] [LocalGeoAPI] (y : Hy ESU) (a : Hy S2) :
    OBall faint 1 (e.response .actual y a) e.k := by
  let T : Hy RawField := e.response .actual y a
  have hf : Full T := Full.testDom.fin (h.eye.mono fun o => o.response_finite ..)
  refine RBall.iff.mpr ⟨hf.l2, ?_⟩
  have he := hf.rep.mono fun r => r.pair_eq r
  have hb :
      ‖∫ x, star (toFn T x) ⬝ᵥ toFn T x ∂cylVol‖ ≲[faint] e.k ^ 2 := by
    apply (h.frequency.cyl y grid_cost).norm_integral
    intro x v _ hv
    change v ≲[faint] sep e x y ^ 4 at hv
    vgrow [hv, h.sep_fee x y, h.response_iso 0 y a x, dot_cost (star (toFn T x)) (toFn T x),
      show Ev (‖star (toFn T x)‖ = _) from .of_forall (norm_star _)]
  vgrow [he, hb, hf.l2.mono fun g => g.pair_self]

variable [LocalGeoAPI]

lemma response_pair (y : Hy ESU) (a : Hy S2)
    {v : Hy RawField} (hf : Ev (Fits 1 v)) {A : Hy ℝ}
    (hb : ∀ x : Hy ESU, ‖toFn v x‖ ≲[faint] A) :
    pitch e * ‖cbra (e.response .actual y a) v‖ ≲[faint] A := by
  let T : Hy RawField := e.response .actual y a
  have ht : Ev (Fits 1 T) := h.eye.mono fun o => (o.response_finite ..).fits _
  have he := (ht.and hf).mono fun g => state_pair (.to_fn g.1) (.to_fn g.2)
  have hi :
      ‖∫ x, toFn T x ⬝ᵥ toFn v x ∂cylVol‖ ≲[faint] A / pitch e := by
    apply (h.frequency.cyl y grid_cost).norm_integral
    intro x z _ hv
    change z ≲[faint] sep e x y ^ 4 at hv
    ugrow [hv, h.pitch_fee.1, h.response_iso 1 y a x, hb x, dot_cost (toFn T x) (toFn v x)]
  vgrow [hi, he]

end Stand

omit [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma tray_of_window [Period] {p : ℝ} {x : RawField} (h : Window p x) (hp : 1 ≤ p) :
    traySupport p x := by
  intro i hi
  have hh := h.band hi
  exact ⟨by rarith [hp, hh.1], by rarith [hp, hh.2]⟩

lemma Stand.force_point [CutAPI] [BaseAPI] [LocalGeoAPI] [MirrorOK] [ReflectionAPI]
    [GlazeAPI] [Sparse] {e : Hy Event} (h : Stand e) (hg : e.k ≺ overflow)
    {F : Hy RawField} (hF : GoodForce F) (y : Hy ESU) (a : Hy S2) :
    ‖cbra (e.response .actual y a) F‖ ≲[faint] m / pitch e := by
  let T : Hy RawField := e.response .actual y a
  have ht : Ev (traySupport e.k T) := by
    unfold T
    filter_upwards [h.one, h.eye] with i hk ho
    obtain ⟨_, he⟩ := ho.response_range y a
    rw [← he]
    exact tray_of_window (cut_window hk _) hk
  have he := (h.one.and ht).mono fun g => tray_cbra_right g.1 g.2 F
  have hb :
      ‖∑ j, cbra T (cut (tray e.k j) F)‖ ≲[faint] m / pitch e := by
    apply Focus.sum_bound
    intro j
    have hf := (h.tray_cost j).1.mono fun g => (cut_window g F).fin.fits 1
    ugrow [h.response_pair y a hf (hF.bound _ (h.trays hg j)), h.pitch_fee.1]
  vgrow [he, hb]

end

/-! ## Exact kernel algebra -/

section

open Ultra Micro RM Years Action Null.Diag Glaze Matrix

section

variable [Period] [CutAPI] {k p : ℝ} (hk : 1 ≤ k)
include hk

/-- The plateau covers any nearby band. -/
lemma vent_covers (hp : 1 ≤ p) (h : k ≤ 1024 * p ∧ p ≤ 1024 * k)
    {x : RawField} (hx : Window p x) : vent k x = x := by
  suffices (vent k - 1) x = 0 by simpa [MatOp.sub_ap, sub_eq_zero] using this
  funext j
  by_contra hh
  obtain ⟨i, hi, hi'⟩ := exists_of_ap_ne hh
  have hv := hx.band hi'
  apply hi
  rw [MatOp.sub_get, vent_eq hk (Or.inl ⟨by rarith [h.1, hv.1, hp],
    by rarith [h.2, hv.2, hk]⟩)]
  exact sub_self _

lemma tray_vent (x : RawField) : traySupport k (vent k x) := by
  intro j hj
  obtain ⟨_, hi, _⟩ := exists_of_ap_ne hj
  have h := vent_laws hk
  exact ⟨h.lower (h.symm hi), h.upper (h.symm hi)⟩

lemma vent_turn [MirrorOK] (e : Event) (x) :
    e.turnRaw (vent k x) = vent k (e.turnRaw x) := by
  unfold Event.turnRaw
  split
  · rw [← (MirrorOK.state.rowFin _).mul_ap, ← (vent_laws hk).mirror, (vent_laws hk).rowFin.mul_ap]
  · rfl

end

variable [Request] [Design]

section

variable [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def spray (e : Event) (y : ESU) (a : S2) : RawField :=
  RayBG.actual.j e.k (e.turn y) (e.turnAngle y a) +
  vent e.k (opK (RayBG.actual.echo e.tile e.k (e.turn y) (e.turnAngle y a)))

omit [Horizon] in
lemma spray_combo (e : Event) (y : ESU) (a : S2) (x : ESU) :
    toFn (spray e y a) x =
      comboK opK e.tile e.k x (tip (e.turn y) (e.turnAngle y a)) := rfl

variable [CutAPI] {e : Event}

lemma spray_finite (hk : 1 ≤ e.k) (ho : Optics e .actual) (y a) :
    FinSupp (spray e y a) :=
  (ho.j_finite ..).add ((vent_laws hk).finite.ap _)

lemma spray_support (hk : 1 ≤ e.k) (ho : Optics e .actual) (y a) :
    traySupport e.k (spray e y a) := by
  obtain ⟨v, hv⟩ := ho.j_range (e.turn y) (e.turnAngle y a)
  unfold spray
  rw [← hv]
  intro i hi
  by_cases h : cut e.k v i = 0
  · rw [Pi.add_apply, h, zero_add] at hi
    exact tray_vent hk _ _ hi
  · exact tray_of_window (cut_window hk _) hk _ h

end

/-- Exact Hessian symmetries. -/
structure SymK [KitPt] : Prop where
  bar : cbarMat opK = opK
  dag : opK† = opK
  wall : opK ⊚ reflectState .wall = reflectState .wall ⊚ opK

lemma symK [Scene] [Kit] [KitBasic] : Ev SymK := by
  filter_upwards [KitBasic.k_bar, KitBasic.k_dag, KitBasic.k_reflect .wall] with _ h k w
  exact ⟨h, k, w⟩

section

variable [KitPt] [BaseAPI] (hK : SymK)
include hK

omit [Request] [Design] in
lemma SymK.cbra_left {x : RawField} (hx : FinSupp x) (v) :
    cbra (opK x) v = cbra x (opK v) := by
  rw [cbra, ← cbarMat_ap_cbar (.of_finSupp hx), hK.bar,
    MatOp.pair_finSupp, hK.dag, cbra]
  refine (Set.Finite.image cbarSigned.idx hx).subset fun i hi => ⟨_, ?_, cbarSigned.idx_idx _⟩
  intro he
  exact hi (by rw [cbar, Signed.bar_apply, he, map_zero, mul_zero])

omit [Request] [Design] in
lemma SymK.swap {x y : RawField} (hx : FinSupp x) (hy : FinSupp y) :
    cbra x (opK y) = cbra y (opK x) := by
  rw [←hK.cbra_left hx, cbra_fin_comm hy]

omit [Request] [Design] [BaseAPI] in
lemma SymK.turn {x : RawField} (hx : FinSupp x) (e : Event) :
    opK (e.turnRaw x) = e.turnRaw (opK x) := by
  unfold Event.turnRaw
  split
  · rw [← MatOp.mul_ap_finSupp hx, hK.wall, MatOp.mul_ap_finSupp hx]
  · rfl

variable [Moment] [Horizon] [StagePt] [RawKit] [TieSym] [CutAPI] [MirrorOK]

lemma spray_test {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual) (y a v) :
    e.current .actual y a (cut e.k v) +
      cbra (e.response .actual y a) (opK (vent e.k v)) =
      e.signed y • cbra (spray e y a) (e.turnRaw v) := by
  rw [ho.current_test, e.response_eq, cbra_real_smul, turn_cbra,
    ←hK.turn ((vent_laws hk).finite.ap v), vent_turn hk,
    ←hK.cbra_left (ho.echo_finite ..), ← (vent_laws hk).cbra,
    ← smul_add, spray]
  · simp only [cbra, map_add, pair_add_left]
  · rw [ho.echo_real]
    exact ho.echo_finite ..

lemma probe_split {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual) (y a v) :
    e.probe .actual y a v = e.signed y • cbra (spray e y a) (e.turnRaw v) +
      cbra (e.response .actual y a) (opK ((1 - vent e.k) v)) := by
  rw [Event.probe, ← spray_test hK hk ho, MatOp.sub_ap, MatOp.one_ap, map_sub]
  simp only [cbra, pair_sub_right, add_assoc, add_sub_cancel]
  rfl

end

def parity (e : Event) : ℝ := if e.flip then -1 else 1

omit [Request] [Design] in
lemma parity_abs (e : Event) : |parity e| = 1 := by unfold parity; split <;> simp

variable [Moment] [Horizon]

lemma parity_weight {C : ℝ} {e : Event} (he : Site C e) (y : ESU) :
    e.weight y * smoothSign e.k y = parity e * e.signed y := by
  unfold parity Event.signed Event.turn
  split
  · rw [he.sign.mirror, mul_neg, neg_one_mul, neg_neg]
  · rw [one_mul]

variable [StagePt] [KitPt] [RawKit] [TieSym]

omit [Horizon] in
lemma j_cross [ReflectionAPI] [CovarianceAPI] [RayCurrentAPI]
    (hf : Faced .actual) (f : Event) (y : ESU) (a : S2)
    {v} (hv : FinSupp v) :
    jVec .actual y a ⬝ᵥ toFn (projectConn v) y =
      parity f • (jVec .actual (f.turn y) (f.turnAngle y a) ⬝ᵥ
        toFn (projectConn (f.turnRaw v)) (f.turn y)) := by
  unfold jVec parity Event.turn Event.turnRaw
  split
  · rename_i hi
    rw [hf.dir hi y a, hf y, RayCurrentAPI.wall_test _ _ _ hv, neg_one_smul]
    rfl
  · rename_i hi
    rw [Event.turnAngle, ite_eq_right hi, one_smul]

variable [ReflectionAPI] [CovarianceAPI] [RayCurrentAPI] [MirrorOK] [CutAPI]

/-- Turning both rays into the tile of the response yields the plain paired kernel. -/
lemma current_paired (hf : Faced .actual)
    {C : ℝ} {e f : Event} (he : Site C e) (ho : Optics f .actual)
    (o : Option ℝ) (h : ∀ l ∈ o, 1 ≤ l) (y z : ESU) (a v : S2) :
    e.current .actual y a
        (o.elim (f.response .actual z v) (fun l => cut l (f.response .actual z v))) =
      (parity e * parity f) • e.signed y • f.signed z •
        pairedK o f.tile f.k (tip (f.turn y) (f.turnAngle y a))
          (tip (f.turn z) (f.turnAngle z v)) := by
  let V := f.response .actual z v
  have hw : FinSupp (o.elim V (fun l => cut l V)) := by
    cases o with
    | none => exact ho.response_finite ..
    | some l => exact (cut_laws (h l rfl)).finite.ap _
  let U := RayBG.actual.echo f.tile f.k (f.turn z) (f.turnAngle z v)
  have ht : f.turnRaw V = f.signed z • U := by
    unfold V
    rw [Event.response_eq]
    change f.turnRaw (_ • f.turnRaw U) = _
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    unfold Event.turnRaw
    split
    · rw [map_smul, MirrorOK.state.inv]
    · rfl
  have ht' : f.turnRaw (o.elim V (fun l => cut l V)) =
      (f.signed z : ℂ) • o.elim U (fun l => cut l U) := by
    cases o with
    | none => exact ht.trans (Complex.coe_smul ..).symm
    | some l =>
      change f.turnRaw (cut l V) = _ • cut l U
      rw [turn_cut _ (h l rfl), ht, ← Complex.coe_smul, map_smul]
  rw [Event.current, parity_weight he]
  change _ • (jVec .actual y a ⬝ᵥ toFn (projectConn (o.elim V _)) y) = _
  rw [j_cross hf f y a hw, ht', map_smul, map_smul, Pi.smul_apply, dotProduct_smul,
    Complex.coe_smul, mul_smul, smul_comm (e.signed y), ← mul_smul]
  rfl

end

/-!
# Lipschitz prices at low exchange

Cost in tile units. We may test the response against a field with
pointwise control after band restriction; it's enough on a fixed
neighborhood in time. For the current we require corresponding
Lipschitz control of the connection component (or an extension).
Applying the response estimate in duality with L² unit vectors gives
the L² cost of a response difference.
-/

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Null.Diag
open scoped RailPrices Years.TimePrice Prices

section

variable [Request] [Design] [Scene]

/-- Cost in tile units. -/
structure Fare (e : Hy Event) (f : Hy (ESU → S2 → ℂ)) (A : Hy ℝ) : Prop where
  size (y : Hy ESU) (a : Hy S2) : ‖f y a‖ ≲[faint] A
  diff (y : Hy ESU) (a : Hy S2) (z : Hy ESU) (w : Hy S2) :
    ‖f y a - f z w‖ ≲[faint] A * queryDist e y a z w

namespace Fare

variable {e : Hy Event} {f g : Hy (ESU → S2 → ℂ)} {A B : Hy ℝ}

lemma weaken (h : Fare e f A) (hb : A ≲[faint] B) : Fare e f B :=
  ⟨fun y a => (h.size y a).trans hb,
    fun y a z w => (h.diff y a z w).trans (hb.mul .rfl)⟩

lemma congr (h : Fare e f A) (he : Ev (f = g)) : Fare e g A where
  size y a := by vgrow [h.size y a, he.mono fun hf => show f y a = g y a by rw [hf]]
  diff y a z w := by
    vgrow [h.diff y a z w,
      he.mono fun hf => show f y a - f z w = g y a - g z w by rw [hf]]

lemma add (h : Fare e f A) (h' : Fare e g A) : Fare e (fun y a => f y a + g y a) A where
  size y a := by vgrow [h.size y a, h'.size y a]
  diff y a z w := by
    simp only [add_sub_add_comm]
    vgrow [h.diff y a z w, h'.diff y a z w]

lemma pay (h : Fare e f A) (hr : Ev (0 < e.tile.R))
    (hb : Ev (0 ≤ B)) (hp : A ≺₀[faint] B) :
    Ev (QueryLip e f B) := by
  have hs : Ev (∀ y a, ‖f y a‖ ≤ B) :=
    ev_forall.mpr fun y => ev_forall.mpr fun a => by ugrow [hb, hp, h.size y a]
  have hd : Ev (∀ y a z w, ‖f y a - f z w‖ ≤ B * queryDist e y a z w) := by
    refine ev_forall.mpr fun y => ev_forall.mpr fun a =>
      ev_forall.mpr fun z => ev_forall.mpr fun w => ?_
    have hq : Ev (0 ≤ queryDist e y a z w) := by unfold queryDist; price [hr]
    ugrow [hp, hb, hq, h.diff y a z w]
  exact (hs.and hd).mono fun g => ⟨g.1, g.2⟩

lemma collect (h : Fare e f A) (hr : Ev (0 < e.tile.R)) :
    ∃ B : Hy ℝ, (B ≲[coarse] A) ∧ Ev (QueryLip e f B) :=
  ⟨N * |A|, by price [Prices.N_rates], h.pay hr (by price []) (by price [Prices.N_rates])⟩

end Fare

/-! ## A small tax -/

def tax [Moment] : ℝ := N ^ (1 / (c 5.7 : ℝ))

lemma tax_rates :
    Ev (0 < tax) ∧ 1 ≺[faint] tax ∧ tax ≲[coarse] 1 ∧
    Ev (0 < softTax) ∧ tax ^ 24 ≺[faint] softTax := by
  unfold tax softTax
  price [Prices.N_rates]

section

variable [Stage] [Kit] [RawKit] [TieSym] [Span]

structure Stamp (e : Hy Event) : Prop extends Stand e where
  low : Ev (Low e)
  beam : BeamLip .actual

lemma stamp [Mosaic] [Pace] [SiteAPI] [OpticsAPI] [CutAPI]
    [StageCost] [StageDuo] [KitSym] [TieSymOK] [ReflectionAPI]
    {e : Hy Event} (h : CheapEvent e) : Stamp e :=
  ⟨stand h.event, h.low, beam_actual⟩

namespace Stamp

variable {e : Hy Event} (h : Stamp e)
include h

lemma small :
    e.k * e.tile.R ≲ tax ∧ e.fuse ≲ tax := by
  have hl := h.low
  unfold Low at hl
  unfold Event.fuse tax
  price [h.rule, hl]

lemma rad : Ev (0 < e.tile.R) := h.rule.right.left

lemma query (y : Hy ESU) (a : Hy S2) (z : Hy ESU) (w : Hy S2) :
    cdist y z ≲ e.tile.R * queryDist e y a z w ∧
    cdist y z + dist a w ≲ queryDist e y a z w := by
  unfold queryDist
  price [h.rule]

lemma signed_lip (y : Hy ESU) (a : Hy S2) (z : Hy ESU) (w : Hy S2) :
    e.signed y - e.signed z ≲ tax * queryDist e y a z w := by
  obtain ⟨C, _, hs⟩ := h.site
  have he : Ev (|e.signed y - e.signed z| ≤ C * e.fuse / e.tile.R * cdist y z) := by
    filter_upwards [hs] with i hs
    have hl := hs.signed_lip y z
    rwa [parity_weight hs, parity_weight hs, ← mul_sub, abs_mul, parity_abs, one_mul] at hl
  ugrow [he, h.small, h.rule, h.query y a z w]

lemma signed {f : Hy (ESU → S2 → ℂ)} {A : Hy ℝ} (hf : Fare e f A) :
    Fare e (fun y a => e.signed y • f y a) (tax * A) where
  size y a := by vgrow [hf.size y a, h.sign y, tax_rates]
  diff y a z w := by
    have he : Ev (e.signed y • f y a - e.signed z • f z w =
        e.signed y • (f y a - f z w) + (e.signed y - e.signed z) • f z w) :=
      .of_forall (by intro; rw [smul_sub, sub_smul, sub_add_sub_cancel])
    vgrow [he, hf.diff y a z w, h.sign y, tax_rates, h.signed_lip y a z w, hf.size z w]

end Stamp
end

end

/-! ## The fixed time neighborhood -/

lemma turn_clock (e : Event) (x : ESU) : (e.turn x).1 = x.1 := by
  unfold Event.turn
  split <;> rfl

def town [Period] (e : Event) (x : ESU) := arc x.1 e.center.1 ≤ 4

lemma town_turn [Period] (e : Event) (x : ESU) : town e (e.turn x) ↔ town e x := by
  simp only [town, turn_clock]

section

variable [Request] [Design]

section

variable [Moment] {C : ℝ} {e : Event} (hs : Site C e)
include hs

lemma signed_town [Horizon] {x : ESU} (hx : e.signed x ≠ 0) : town e x :=
  le_trans (le_max_left ..) <|
    (hs.support (left_ne_zero_of_mul hx)).trans (by darith [hs.hi])

lemma curtain_town [LocalGeoAPI] {x : ESU} (hx : e.tile.curtain x ≠ 0) :
    town e x := by
  have bd (z : ESU) (h : ‖e.tile.chart.focus z‖ ≤ 1/4) :
      arc z.1 e.tile.chart.t ≤ 2 := by
    have hz := (norm_le_pi_norm _ 0).trans h
    rw [Patch.focus, vecT_zero, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hz
    unfold arc
    rarith [hz]
  have hc := (hs.chart _ ((cdist_self _).trans_le (by norm_num))).2
  unfold town Event.center
  rw [turn_clock]
  refine (arc_triangle _ e.tile.chart.t _).trans ?_
  rw [arc_comm _ e.tile.center.1, show (4 : ℝ) = 2 + 2 by norm_num]
  apply add_le_add (bd x _) (bd _ (hc.trans (by norm_num)))
  by_contra! h
  apply hx
  simp [Tile.curtain, Patch.pushFn, meshCap_eq_zero h.le]

end

/-! ## Current estimates -/

variable [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

/-- Price of the connection field in a fixed neighborhood.
A global extension agreeing there can be used. -/
def Carries (e : Hy Event) (v : Hy RawField) (A : Hy ℝ) : Prop :=
  ∃ g : Hy (ESU → Ix.a → ℂ),
    Ev (∀ y, town e y → toFn (projectConn v) y = g y) ∧
    (∀ y : Hy ESU, ‖g y‖ ≲[faint] e.k * A) ∧
    (∀ y z : Hy ESU, ‖g y - g z‖ ≲[faint] e.k ^ 2 * A * cdist y z)

namespace Stamp

variable {e : Hy Event} (h : Stamp e) {v : Hy RawField} {A : Hy ℝ}
include h

lemma current_cost (hc : Carries e v A) :
    (∀ (y : Hy ESU) (a : Hy S2), ‖e.current .actual y a v‖ ≲[faint] e.k * A) ∧
    Fare e (fun y a => e.current .actual y a v) (tax ^ 8 * A / e.tile.R) := by
  obtain ⟨_, _, hs⟩ := h.site
  obtain ⟨g, he, hb, hd⟩ := hc
  let f : Hy (ESU → S2 → ℂ) := fun y a => parity e • (jVec .actual y a ⬝ᵥ g y)
  have he' : Ev ((fun y a => e.signed y • f y a) = fun y a => e.current .actual y a v) := by
    filter_upwards [hs, he] with _ hs he
    funext y a
    rw [Event.current, parity_weight hs, mul_comm, mul_smul]
    by_cases hw : e.signed y = 0
    · rw [hw, zero_smul, zero_smul]
    rw [he y (signed_town hs hw)]
    rfl
  have hp : Ev (|parity e| = 1) := .of_forall (parity_abs _)
  have hs (y : Hy ESU) (a : Hy S2) : ‖f y a‖ ≲[faint] e.k * A := by
    unfold f
    vgrow [hp, h.beam.j_bound y a, dot_cost (jVec .actual y a) (g y), hb y]
  constructor
  · intro y a
    vgrow [he'.mono fun he => congrFun (congrFun he y) a, h.sign y, hs y a]
  refine Fare.congr ((h.signed (A := tax * e.k * A) ?_).weaken ?_) he'
  · refine ⟨fun y a => by ugrow [hs y a, tax_rates], ?_⟩
    intro y a z w
    have he : Ev (f y a - f z w = parity e •
        ((jVec .actual y a - jVec .actual z w) ⬝ᵥ g y + jVec .actual z w ⬝ᵥ (g y - g z))) :=
      .of_forall (by intro; rw [sub_dotProduct, dotProduct_sub, sub_add_sub_cancel, smul_sub])
    vgrow [he, hp, dot_cost (jVec .actual y a - jVec .actual z w) (g y),
      dot_cost (jVec .actual z w) (g y - g z), h.beam.j_lip y z a w, h.beam.j_bound z w,
      hb y, hd y z, h.query y a z w, h.small, tax_rates]
  · ugrow [h.small, h.rule, tax_rates]

end Stamp

omit [Stage] [Kit] [Span] [TieSym] in
lemma carries {e : Hy Event} {v : Hy RawField} {A : Hy ℝ}
    (h : Short e.k A v) : Carries e v A :=
  ⟨_, .of_forall (fun _ _ => rfl), h.conn_point, h.conn_lip⟩

/-! ## Response estimates -/

def Prints (e : Hy Event) (v : Hy RawField) (A : Hy ℝ) : Prop :=
  ∀ (x : Hy ESU), Ev (town e x) → ‖toFn (cut e.k v) x‖ ≲[faint] e.k ^ 2 * A

def dyeAt [Period] (e : Event) (x y : ESU) := dye 4 e.tile.R x (e.turn y)

def reachAt [Moment] [KitPt] [StagePt] (e : Event) (x y : ESU) (a : S2) :=
  RayBG.actual.reach e.tile e.k x (e.turn y) (e.turnAngle y a)

namespace Stamp

variable {e : Hy Event} (h : Stamp e)
include h

lemma dye_pass [LocalGeoAPI] (y : Hy ESU) :
    Pass faint cylVol fun x v => v * dyeAt e x y ≲[faint] e.tile.R ^ 4 := by
  apply (h.frequency.cyl (e.turn y) grid_cost).mono
  intro x v _ hv
  unfold dyeAt dye
  price [hv, h.rule]

variable [CloseAPI]

lemma reach_bound (x y : Hy ESU) (a : Hy S2) :
    ‖reachAt e x y a‖ ≲ e.k ^ 3 * dyeAt e x y :=
  CloseAPI.bridge_price h.one h.rule.right.right.right h.rule.right.right.left
    4 (h.beam.tiny (e.turn y)) (h.beam.cov_size (e.turn y) (e.turnAngle y a)) x (e.turn y)

lemma reach_diff [ReflectionAPI] (x y : Hy ESU) (a : Hy S2) (z : Hy ESU) (w : Hy S2) :
    ‖reachAt e x y a - reachAt e x z w‖ ≲
      e.k ^ 3 * (dyeAt e x y + dyeAt e x z) * (tax * queryDist e y a z w) := by
  let Y : Hy ESU := e.turn y
  let Z : Hy ESU := e.turn z
  let u : Hy S2 := e.turnAngle y a
  let v : Hy S2 := e.turnAngle z w
  refine (CloseAPI.bridge_lip h.one h.rule.right.right.right h.rule.right.right.left
    4 (h.beam.tiny Y) (h.beam.tiny Z)
      (h.beam.cov_size Y u) (h.beam.cov_size Z v) x Y Z).trans (.mul .rfl ?_)
  vgrow [h.turn y z, h.beam.solder_lip Y Z, h.beam.cov_lip Y Z u v,
    turn_angle_lip e y z a w, h.rule, h.small, h.query y a z w]

variable [LocalGeoAPI]

omit [CloseAPI] in
lemma reach_zero {x : Hy ESU} (hx : ¬ Ev (town e x)) (y : Hy ESU) (a : Hy S2) :
    Ev (reachAt e x y a = 0) := by
  obtain ⟨_, _, hs⟩ := h.site
  filter_upwards [hs, ev_not.mpr hx] with _ hs hx
  have hc : e.tile.curtain x = 0 := by_contra fun hn => hx (curtain_town hs hn)
  unfold reachAt RayBG.reach bridge
  rw [hc, zero_mul, zero_smul]

variable [BaseAPI] [ReflectionAPI]

lemma reach_fare {g : Hy (ESU → Ix.State → ℂ)} {A : Hy ℝ}
    (hc : Ev (Continuous g))
    (bg : ∀ x : Hy ESU, Ev (town e x) → ‖g x‖ ≲[faint] e.k ^ 2 * A) :
    Fare e (fun y a => ∫ x, reachAt e x y a ⬝ᵥ g x ∂cylVol) (tax ^ 6 * A / e.tile.R) where
  size y a := by
    apply (h.dye_pass y).norm_integral
    intro x v _ hv
    by_cases hx : Ev (town e x)
    · vgrow [dot_cost (reachAt e x y a) (g x), hv, h.reach_bound x y a, bg x hx,
        h.small, h.rule, tax_rates]
    · vgrow [dot_cost (reachAt e x y a) (g x), h.reach_zero hx y a]
  diff y a z w := by
    have hi (p : Hy ESU) (u : Hy S2) :
        Ev (Integrable (fun x => reachAt e x p u ⬝ᵥ g x) cylVol) := by
      filter_upwards [hc, h.eye] with _ hc ho
      have hd : Continuous (fun x => reachAt e x p u) := ho.reach_cont.comp
        (continuous_id.prodMk (continuous_const (y := (e.turn p, e.turnAngle p u))))
      exact memLp_one_iff_integrable.mp (memLp_cylVol (hd.dotProduct hc))
    have he := ((hi y a).and (hi z w)).mono fun h =>
      congrArg norm (integral_sub h.1 h.2).symm
    simp only [← sub_dotProduct] at he
    refine (Budget.Bound.of_ev_eq he).trans ?_
    apply ((h.dye_pass y).and (h.dye_pass z)).norm_integral
    intro x v _ hv
    have hb := dot_cost (reachAt e x y a - reachAt e x z w) (g x)
    by_cases hx : Ev (town e x)
    · vgrow [hb, hv, h.reach_diff x y a z w, bg x hx, h.small, h.rule, tax_rates]
    · vgrow [hb, h.reach_zero hx y a, h.reach_zero hx z w]

variable [CutAPI] [MirrorOK]

omit [LocalGeoAPI] [CloseAPI] in
lemma prints_turn {v : Hy RawField} {A : Hy ℝ} (hp : Prints e v A) :
    Prints e (e.turnRaw v) A := by
  intro x hx
  have hg := hp (e.turn x) (hx.mono fun hz => (town_turn _ _).mpr hz)
  have hf := h.one.mono fun hh => (cut_window hh v).fin
  have ht := turn_point e (hf.mono fun f => f.fits 1)
    (hf.mono fun f => (cm_toFn_fin f).continuous) x
  vgrow [hg, ht, h.one.mono fun hh =>
    congrArg (fun y => toFn y x) (turn_cut e hh v)]

lemma response {v : Hy RawField} {A : Hy ℝ} (hp : Prints e v A) :
    Fare e (seedF e v) (tax ^ 8 * A / e.tile.R) := by
  have hc := h.one.mono fun hh => (cm_toFn_fin (cut_window hh (e.turnRaw v)).fin).continuous
  exact ((h.signed (h.reach_fare hc (h.prints_turn hp))).weaken
    (by ugrow [tax_rates])).congr (h.eye.mono fun ho =>
      funext fun y => funext fun a => (ho.response_test y a v).symm)

lemma probe {x : Hy RunField} {A : Hy ℝ}
    (hc : Carries e (cut e.k (injectPair x)) A)
    (hp : Prints e (opK (injectPair x)) A) :
    Fare e (seedA e x) (tax ^ 8 * A / e.tile.R) :=
  (h.current_cost hc).2.add (h.response hp)

lemma force {F : Hy RawField} (hF : GoodForce F) :
    Ev (QueryLip e (seedF e F) (m * softTax / e.tile.R)) := by
  have hp : Prints e F m := by
    intro x _
    ugrow [hF.bound _ h.dyad x, h.one]
  exact (h.response hp).pay h.rad
    (by price [tax_rates, h.rad]) (by price [tax_rates, h.rad])

end Stamp

/-! ## L² duality -/

namespace Stamp

variable [BandsAPI] [RoughAPI] [CloseAPI] {e : Hy Event} (h : Stamp e)
include h

lemma short_l2 {v : Hy RawField} {A : Hy ℝ} (hv : OBall faint 1 v A) :
    Short e.k A (cut e.k v) := by
  refine CloseAPI.of_l2 h.one (.of_forall ⟨_, rfl⟩) ?_
  simpa only [one_mul] using
    (((BandsAPI.cut h.one).rough.mono_budget (Budget.base_le faint)).shift.l2.ap hv).norm

lemma prints_l2 {v : Hy RawField} {A : Hy ℝ} (hv : OBall faint 1 v A) :
    Prints e v A := fun x _ => (h.short_l2 hv).point x

variable [BaseAPI] [LocalGeoAPI] [CutAPI] [ReflectionAPI] [MirrorOK]

lemma response_l2_diff (y : Hy ESU) (a : Hy S2) (z : Hy ESU) (w : Hy S2) :
    wnorm 1 (e.response .actual y a - e.response .actual z w) ≲[faint]
      tax ^ 8 / e.tile.R * queryDist e y a z w := by
  let v : Hy RawField := e.response .actual y a - e.response .actual z w
  have hf : Ev (Fits 1 v) :=
    h.eye.mono fun o => ((o.response_finite ..).sub (o.response_finite ..)).fits 1
  have hp := h.response (h.prints_l2 (RBall.iff.mpr ⟨hf, .rfl⟩))
  have he : Ev (seedF e v y a - seedF e v z w = (↑(wnorm 1 v ^ 2) : ℂ)) := by
    filter_upwards [h.eye, hf] with _ o hf
    rw [seedF, seedF, cbra, cbra, o.response_real, o.response_real, ← pair_sub_left]
    exact hf.pair_self
  vgrow [hp.diff y a z w, he]

end Stamp

/-! ## Pairwise fares -/

omit [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma pair_pay {e f : Hy Event} (he : Ev (0 < e.tile.R)) (hf : Ev (0 < f.tile.R))
    {g : Hy (ESU → S2 → ESU → S2 → ℂ)}
    (h₁ : ∀ (z : Hy ESU) (w : Hy S2),
      Fare e (fun y a => g y a z w) (tax ^ 10 / (e.tile.R * f.tile.R)))
    (h₂ : ∀ (y : Hy ESU) (a : Hy S2), Fare f (g y a) (tax ^ 10 / (e.tile.R * f.tile.R))) :
    Ev (QueryPair e f g (softTax / (e.tile.R * f.tile.R))) := by
  let A : Hy ℝ := softTax / (e.tile.R * f.tile.R)
  have ha : Ev (0 ≤ A) := by unfold A; ugrow [he, hf, tax_rates]
  have hb : tax ^ 10 / (e.tile.R * f.tile.R) ≺₀[faint] A := by unfold A; ugrow [tax_rates]
  have he' : Ev (∀ z w, QueryLip e (fun y a => g y a z w) A) :=
    ev_forall.mpr fun z => ev_forall.mpr fun w => (h₁ z w).pay he ha hb
  have hf' : Ev (∀ y a, QueryLip f (g y a) A) :=
    ev_forall.mpr fun y => ev_forall.mpr fun a => (h₂ y a).pay hf ha hb
  exact (he'.and hf').mono fun p => ⟨p.1, p.2⟩

namespace Stamp

variable [BandsAPI] [RoughAPI] [CloseAPI] [BaseAPI] [LocalGeoAPI] [CutAPI]
  [ReflectionAPI] [MirrorOK] [Sparse] [Glaze.GlazeAPI]
  {e f : Hy Event} (he : Stamp e) (hf : Stamp f)
include he hf

lemma linkB (hm : Ev (MaskB e f)) :
    Ev (QueryPair e f (seedB e f) (softTax / (e.tile.R * f.tile.R))) := by
  let T : Hy (ESU → S2 → RawField) := f.response .actual
  let A : Hy ℝ := tax ^ 10 / (e.tile.R * f.tile.R)
  have hr (z : Hy ESU) (w : Hy S2) : Ev (∃ v, cut e.k v = T z w) := by
    filter_upwards [hf.eye, hm] with _ o hm
    rw [hm.2]
    exact o.response_range ..
  have hl (z : Hy ESU) (w : Hy S2) : Fare e (fun y a => seedB e f y a z w) A :=
    (he.current_cost (carries
      (CloseAPI.of_l2 he.one (hr z w) (hf.response_l2 z w).norm))).2.weaken
        (by unfold A; ugrow [hf.small, hf.rule, tax_rates])
  apply pair_pay he.rad hf.rad hl
  intro y a
  refine ⟨fun z w => (hl z w).size y a, ?_⟩
  intro z w z' w'
  have hd : Ev (∃ v, cut e.k v = T z w - T z' w') := by
    filter_upwards [hr z w, hr z' w'] with _ h k
    obtain ⟨v, h⟩ := h
    obtain ⟨u, k⟩ := k
    exact ⟨v - u, by rw [map_sub, h, k]⟩
  have hc := CloseAPI.of_l2 he.one hd (hf.response_l2_diff z w z' w')
  have eqn : Ev (e.current .actual y a (T z w - T z' w') =
      seedB e f y a z w - seedB e f y a z' w') := by
    apply Ev.of_forall
    intro
    simp only [seedB, Event.current, map_sub, Pi.sub_apply, dotProduct_sub, smul_sub, T]
  vgrow [(he.current_cost (carries hc)).1 y a, eqn, he.small, he.rule, tax_rates]

lemma costC [KitCost] (y : Hy ESU) (a : Hy S2) :
    Fare f (seedC e f y a) (tax ^ 10 / (e.tile.R * f.tile.R)) :=
  (hf.response (hf.prints_l2
    ((KitCost.k.mono_budget (Budget.base_le faint)).shift.l2.ap (he.response_l2 y a)))).weaken
    (by ugrow [he.small, he.rule, tax_rates])

lemma linkC [KitCost] [KitBasic] :
    Ev (QueryPair e f (seedC e f) (softTax / (e.tile.R * f.tile.R))) := by
  refine pair_pay he.rad hf.rad ?_ (he.costC hf)
  intro z w
  refine ((hf.costC he z w).weaken (by ugrow [])).congr ?_
  filter_upwards [he.eye, hf.eye, symK] with _ oe of' hk
  funext y a
  exact hk.swap (oe.response_finite ..) (of'.response_finite ..)

end Stamp

/-! ## Ordinary player estimates -/

namespace Stamp

variable [BaseAPI] [LocalGeoAPI] [ReflectionAPI] [MirrorOK] [CutAPI]
  {e : Hy Event} (h : Stamp e)
include h

lemma response_H1 [Sparse] [Glaze.GlazeAPI] [RoughAPI] {v : Hy RawField} {A : Hy ℝ}
    (hv : OBall faint (full (-1)) v A) (y : Hy ESU) (a : Hy S2) :
    ‖cbra (e.response .actual y a) v‖ ≲[faint] e.k ^ 2 * A := by
  let T : Hy RawField := e.response .actual y a
  have hw : Ev (Window e.k T) := by
    filter_upwards [h.one, h.eye] with _ hk o
    obtain ⟨_, he⟩ := o.response_range y a
    unfold T
    rw [← he]
    exact cut_window hk _
  have ht := Window.ball hw h.one (h.response_l2 y a).norm 1
  simp only [Nat.cast_one] at ht
  have he :
      Ev (‖cbra T v‖ ≤ wnorm (full 1) T * wnorm (full (-1)) v) := by
    filter_upwards [h.eye, ht.fits, hv.fits] with _ o ht hv
    rw [cbra, o.response_real]
    have hn : full (-1) = (full 1 : Wt (RM.CIdx × RawIx))⁻¹ := Lane.wt_neg .F 1
    rw [hn] at hv ⊢
    exact ht.self.pair_le' hv.self
  vgrow [he, ht.norm, hv.norm]

variable [CloseAPI] [BandsAPI] [KitSym] [SlotAPI]

lemma player {x : Hy RunField} (hx : Modest x) :
    Ev (QueryLip e (seedA e x) (softTax / e.tile.R)) := by
  have hc := carries (CloseAPI.short hx h.one h.k_hi)
  have hp : Prints e (opK (injectPair x)) 1 := by
    intro z _
    simp only [mul_one]
    exact (hx.price (BandsAPI.cut h.one) h.k_hi .struck).point z
  exact (h.probe hc hp).pay h.rad
    (by ugrow [tax_rates, h.rad]) (by ugrow [tax_rates, h.rad])

lemma medium [Sparse] [Glaze.GlazeAPI] [RoughAPI]
    (hk : Ev (e.k ≤ lowRadius)) {x : Hy RunField} (hx : Modest x)
    (hi : Confined (fun j => -(lam j)) (-(N ^ (zed / 75))) x)
    (y : Hy ESU) (a : Hy S2) :
    ‖seedA e x y a‖ ≲[faint] N ^ (-zed / 500) := by
  let q : Hy ℝ := N ^ (zed / 75)
  have hq : Ev (1 ≤ q) := by unfold q; price []
  have hp : q ≲[coarse] 1 := by unfold q; price [Prices.N_rates]
  have hs : Short e.k (e.k * q ^ (-0.5 : ℝ)) (cut e.k (injectPair x)) :=
    CloseAPI.of_l2 h.one (.of_forall ⟨_, rfl⟩)
      (hx.price_fast (BandsAPI.cut h.one) hq hp hi .plain).l2
  have hv : OBall faint (full (-1)) (opK (injectPair x)) (q ^ (-0.5 : ℝ)) :=
    hx.fast hq hp hi .struck
  have hb : e.k ^ 2 * q ^ (-0.5 : ℝ) ≲ N ^ (-zed / 500) := by
    unfold q
    unfold lowRadius at hk
    price [h.rule, hk]
  change ‖e.current _ y a (cut e.k (injectPair x)) +
    cbra (e.response .actual y a) (opK (injectPair x))‖ ≲[faint] _
  vgrow [(h.current_cost (carries hs)).1 y a, h.response_H1 hv y a, hb]

end Stamp

end

/-! ## Local regularity for coarse costs

We refresh a field by windowing. It agrees exactly in the fixed time
neighborhood of an event; we check here that it is very cheap in H⁴
if the field agrees to negligible error in the corresponding galaxy.
-/

section

variable {I : Type}

lemma lesser [Period] {s t : ℝ} (h : s ≤ t) : (full s : Wt (RM.CIdx × I)) ≤ full t :=
  Lane.wt_mono .F h

lemma eight [Period] : (1 : Wt (RM.CIdx × I)) ≤ full 8 := by
  rw [← Lane.wt_zero .F]
  exact lesser (by norm_num)

def vicinity [Period] (e : Event) : Finset Pane :=
  Finset.univ.filter fun j => arc e.center.1 (mark j) ≤ 5

def refresh [Period] (e : Event) (v : CField I) := quilt (vicinity e) v

def fee [Period] (e : Event) (v : CField I) := wnorm (full 4) (refresh e v)

variable [Fintype I]

section

variable [BaseAPI] [Period]

lemma four_lip {v : CField I} (h : Fits (full 4) v) (x y : ESU) :
    ‖toFn v x - toFn v y‖ ≤ 9 * (16 * wnorm (full 4) v) * cdist x y := by
  rw [← dist_eq_norm]
  have hc : Cm ESU 1 (toFn v) := by
    simpa using cm_toFn (u := v) (n := 1) (by norm_num; exact h)
  apply cyclic_lip (toFn_per v) (ESU.dist_le_of_Ederiv hc _)
  intro i x
  have hb := norm_Ederivs_toFn_le (u := v) [i] (by norm_num; exact h) x
  norm_num at hb
  exact hb

lemma four_point {v : CField I} (h : Fits (full 4) v) (x : ESU) :
    ‖toFn v x‖ ≤ 16 * wnorm (full 4) v := by
  have hb := h.self.wmono (lesser (by norm_num : (3 : ℝ) ≤ 4))
  exact (norm_toFn_le hb.fits x).trans
    (mul_le_mul_of_nonneg_left hb.wnorm_le (by norm_num))

lemma refresh_eq [GalaxyAPI] {v : CField I} (h : Fits (full 8) v) (e : Event)
    (x : ESU) (hx : town e x) :
    toFn v x = toFn (refresh e v) x := by
  have he : quiltFn (vicinity e) x.1 = 1 := by
    apply quiltFn_one
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (arc_triangle _ x.1 _).trans ?_⟩
    rw [arc_comm e.center.1]
    unfold town at hx
    rarith [hx, hi]
  have hc := continuous_toFn (h.wmono (lesser (by norm_num)))
  have hs := quilt_shutter (vicinity e)
  have hr : CRep (refresh e v)
      (fun y => (quiltFn (vicinity e) y.1 : ℂ) • toFn v y) :=
    (CRep.to_fn (h.wmono eight)).scalar hs.per hs.memLp
  rw [hr.toFn_eq ((Complex.continuous_ofReal.comp
      (hs.smooth.continuous.comp continuous_fst)).smul hc)]
  simp only [he, Complex.ofReal_one, one_smul]

end

variable [Request] [Design] [Scene]

def Funds (v : Hy (CField I)) := OBall coarse (full 8) v 1

namespace Funds

variable [GalaxyAPI] [RoughAPI] {v : Hy (CField I)} (hv : Funds v)
include hv

omit [Fintype I] [GalaxyAPI] [RoughAPI] in
lemma fits : Ev (Fits (full 8) v) := RBall.fits hv

lemma fresh (e : Hy Event) (s : ℝ) (hs : s ≤ 8) :
    OBall coarse (full s) (refresh e v) 1 := by
  simpa only [one_mul] using!
    ((smooth_quilt coarse (vicinity e)).shift.omb (show s + 0 ≤ 8 by simpa)).ap hv

lemma cost (e : Hy Event) : fee e v ≲[coarse] 1 :=
  (hv.fresh e 4 (by norm_num)).norm

omit [RoughAPI] in
lemma fresh_moot [PaneAPI] {i : HPane} {e : Hy Event} (ha : Agree v 0 i)
    (hi : arc (mark i) e.center.1 ≲ d ^ (-0.5 : ℝ)) : Moot (refresh e v) := by
  have hs : Nat.cast (vicinity e).card ≲[coarse] 1 := by
    have he : Ev (((vicinity e).card : ℝ) ≤ 4 * 5 + 1) :=
      .of_forall (PaneAPI.mark_count _ (by norm_num))
    ugrow [he, show Ev (0 ≤ Nat.cast (vicinity e).card (R := ℝ)) from
      .of_forall (Nat.cast_nonneg _)]
  have ht (j : HPane) (hj : Ev (j ∈ vicinity e)) : Moot (RM.tile j v) := by
    have hg : Galaxy i j := by
      unfold Galaxy
      price [hi, hj.mono (fun h => (Finset.mem_filter.mp h).2),
        arc_tri_bound (mark i) e.center.1 (mark j),
        win_pow (by norm_num : (-0.5 : ℝ) < 0),
        show Ev (0 ≤ arc e.center.1 (mark j)) from .of_forall (arc_nonneg ..)]
    have hf : Ev (Fits 1 (v - 0)) := by
      simp only [sub_zero]; exact hv.fits.mono fun h => h.wmono eight
    simpa only [sub_zero] using (ha.center hg).moot_tile hf
  simp only [refresh, quilt_sum, MatOp.sum_ap]
  refine moot_of_agree_zero fun k => ?_
  simpa using Agree.hsum (i := k) (α := Pane) ⟨i⟩ (vicinity e)
    (fun j => RM.tile j v) (fun _ => 0) hs
      (fun j hj => agree_of_moot (ht j hj))

lemma tiny [PaneAPI] {i : HPane} {e : Hy Event} (ha : Agree v 0 i)
    (hi : arc (mark i) e.center.1 ≲ d ^ (-0.5 : ℝ)) : fee e v ≺[coarse] 1 := by
  let w : Hy (CField I) := refresh e v
  have hh := hv.fresh e 8 le_rfl
  have hl := hv.fresh_moot ha hi
  have he : Ev (‖wpair (full 4) w w‖ ≤ wnorm (full 8) w * wnorm 1 w) := by
    filter_upwards [hh.fits, hl.fits] with _ h l
    have he : full 4 * full 4 = (full 8 : Wt (RM.CIdx × I)) := by
      rw [show (8 : ℝ) = 4 + 4 by norm_num]
      exact (Lane.wt_add .F 4 4).symm
    rw [wpair_eq, he]
    exact h.self.weight.pair_le_one l.self
  change wnorm (full 4) w ≺[coarse] _
  vgrow [he, hh.norm, hl.norm,
    (hv.fresh e 4 (by norm_num)).fits.mono fun h => h.wpair_self]

variable [BaseAPI]

lemma point (e : Hy Event) (x : Hy ESU) :
    ‖toFn (refresh e v) x‖ ≲ fee e v := by
  unfold fee
  vgrow [(hv.fresh e 4 (by norm_num)).fits.mono fun h => four_point h x]

lemma inside (e : Hy Event) (x : Hy ESU) (hx : Ev (town e x)) :
    ‖toFn v x‖ ≲ fee e v := by
  vgrow [hv.point e x, (hv.fits.and hx).mono fun p => refresh_eq p.1 e x p.2]

lemma lip (e : Hy Event) (x y : Hy ESU) :
    ‖toFn (refresh e v) x - toFn (refresh e v) y‖ ≲ fee e v * cdist x y := by
  unfold fee
  vgrow [(hv.fresh e 4 (by norm_num)).fits.mono fun h => four_lip h x y]

end Funds
end

variable [Request] [Design] [Scene]

namespace Stamp

section

variable [Stage] [Kit] [RawKit] [TieSym] [Span] [BaseAPI] [GalaxyAPI] [RoughAPI]
  {e : Hy Event} (h : Stamp e) {v : Hy RawField} {A : Hy ℝ}
include h

lemma prints (hv : Funds (cut e.k v)) (hb : fee e (cut e.k v) ≲ A) : Prints e v A :=
  fun x hx => by ugrow [hv.inside e x hx, hb, h.one]

lemma carries_fees (hv : Funds (projectConn v))
    (hb : fee e (projectConn v) ≲ A) : Carries e v A :=
  ⟨_, hv.fits.mono (fun g => refresh_eq g e),
    fun x => by ugrow [hv.point e x, hb, h.one],
    fun x y => by ugrow [hv.lip e x y, hb, h.one]⟩

end
end Stamp

/-! ## Funding and transport of agreement -/

section

variable {I J : Type}

abbrev SeedFund (x : Hy (CField I)) := OBall coarse 1 x 1

lemma fund_of_motif {x : Hy (CField I)} (h : Motif 8 x) : SeedFund x := by
  simpa using h.bound [] (by simp)

variable [Fintype I] [Fintype J] [RoughAPI]

lemma seed_send {T : Hy (COp I J)} (ht : Rough .base 1 0 .T .T T)
    {x : Hy (CField I)} (hx : SeedFund x) : SeedFund (T x) := by
  simpa only [one_mul] using (ht.mono_budget (Budget.base_le coarse)).shift.l2.ap hx

lemma agree_send [GalaxyAPI] [BrightSky]
    {T : Hy (COp I J)} (ht : Rough .base 1 0 .T .T T) (hd : Deep T)
    {x : Hy (CField I)} (hx : SeedFund x) {i : HPane}
    (ha : Agree x 0 i) : Agree (T x) 0 i := by
  have h := ha.op hd (ht.mono_budget (Budget.base_le coarse)).shift.l2
    (by simpa only [sub_zero] using hx)
  simpa only [map_zero] using h

variable [Kit] [RunAPI] [ConAPI] {x : Hy RunField}

omit [ConAPI] in
lemma inject_shift :
    Shift coarse 1 0.5 .T .T injectPair :=
  (rough_injectPair.mono_budget (Budget.base_le coarse)).shift

lemma injected (hx : Motif 8 x) : SeedFund (injectPair x) := by
  have h := (inject_shift.order (show 0.5 ≤ ↑(8 : ℕ) by norm_num)).omb_one
  simpa only [one_mul] using h.ap hx.temp

lemma agree_injected [GalaxyAPI] [BrightSky] (hx : Motif 8 x)
    {i : HPane} (ha : Agree x 0 i) : Agree (injectPair x) 0 i := by
  have hb : OBall coarse (Lane.T.wt ↑(8 : ℕ)) (x - 0) 1 := by
    simp only [sub_zero]
    exact hx.temp
  have h := ha.op_high deep_injectPair inject_shift.omb_one hb (by norm_num) (by norm_num)
  simpa only [map_zero] using h

end

namespace Stamp

variable [Stage] [Kit] [RawKit] [TieSym] [Span] [RoughAPI] [BandsAPI]
  {e : Hy Event} (h : Stamp e)
include h

lemma cut_funds [CutAPI] {v : Hy RawField} (hv : SeedFund v) :
    Funds (cut e.k v) := by
  have hh := seed_send (BandsAPI.cut h.one).rough hv
  have hw := h.one.mono fun hk => cut_window hk v
  refine RBall.iff.mpr ⟨hw.mono (fun g => g.fin.fits _), ?_⟩
  have hb := (hw.and h.one).mono fun a =>
    And.intro (wnorm_nonneg (full 8) (cut e.k v)) (a.1.cost a.2 8)
  simp only [Nat.cast_ofNat] at hb
  ugrow [hb, hh.norm, h.k_hi]

lemma cut_agree [GalaxyAPI] [BrightSky] {v : Hy RawField} (hv : SeedFund v)
    {i : HPane} (ha : Agree v 0 i) : Agree (cut e.k v) 0 i :=
  agree_send (BandsAPI.cut h.one).rough (BandsAPI.deep_cut h.one) hv ha

variable [CutAPI] [GalaxyAPI] [BaseAPI] [CloseAPI]
  [LocalGeoAPI] [MirrorOK] [ReflectionAPI]

lemma coarse_force {v : Hy RawField} (hv : Motif 8 v) :
    ∃ A : Hy ℝ, (A ≲[coarse] 1) ∧ Ev (QueryLip e (seedF e v) A) := by
  have hh := h.cut_funds (fund_of_motif hv)
  obtain ⟨A, ha, he⟩ := (h.response (h.prints hh .rfl)).collect h.rad
  exact ⟨A, by ugrow [ha, tax_rates, hh.cost e, h.poly], he⟩

variable [PaneAPI] [BrightSky] [RunAPI] [ConAPI] [KitCost] [ExtractionCost]

lemma probe_local {x : Hy RunField} (hx : Motif 8 x) :
    ∃ A : Hy ℝ, Ev (QueryLip e (seedA e x) A) ∧
      (A ≲[coarse] 1) ∧
      ∀ i : HPane, (arc (mark i) e.center.1 ≲ d ^ (-0.5 : ℝ)) →
        Agree x 0 i → A ≺[coarse] 1 := by
  let X : Hy RawField := injectPair x
  let F : Hy RawField := cut e.k (opK X)
  let J : Hy (CField Ix.a) := projectConn (cut e.k X)
  have hX : SeedFund X := injected hx
  have hK := seed_send KitCost.k hX
  have hf : Funds F := h.cut_funds hK
  have hj : Funds J := by
    have hs := (ExtractionCost.conn_smooth.mono_budget (Budget.base_le coarse)).shift
    have ht := hs.omb (show (8 : ℝ) + (-1) ≤ 8 by norm_num)
    have ha := ht.ap (h.cut_funds hX)
    simp only [one_mul] at ha
    exact ha
  let feeSum : Hy ℝ := |fee e J| + |fee e F|
  have hp := h.probe (x := x) (A := feeSum)
    (h.carries_fees hj (show fee e J ≲ feeSum by unfold feeSum; ugrow []))
    (h.prints hf (show fee e F ≲ feeSum by unfold feeSum; ugrow []))
  obtain ⟨A, hb, ha⟩ := hp.collect h.rad
  have hb' : A ≲[coarse] |fee e J| + |fee e F| := by
    change A ≲[coarse] feeSum
    ugrow [hb, tax_rates, h.poly]
  refine ⟨A, ha, by ugrow [hb', hj.cost e, hf.cost e], fun i hi hi' => ?_⟩
  have aX := agree_injected hx hi'
  have af : Agree F 0 i :=
    h.cut_agree hK (agree_send KitCost.k KitCost.k_deep hX aX)
  have aj : Agree J 0 i :=
    agree_send (ExtractionCost.conn.order (by norm_num)) ExtractionCost.conn_deep
      (seed_send (BandsAPI.cut h.one).rough hX) (h.cut_agree hX aX)
  ugrow [hb', hj.tiny aj hi, hf.tiny af hi]

end Stamp

/-! ## Assembly -/

section

variable [Pace] [Mosaic] [Stage] [Kit] [RawKit] [KitSym] [TieSym]
  [SiteAPI] [OpticsAPI] [CutAPI] [StageCost] [StageDuo] [TieSymOK]
  [ReflectionAPI] [MirrorOK] [BaseAPI] [LocalGeoAPI] [CloseAPI]
  [RoughAPI] [BandsAPI] [Sparse] [Glaze.GlazeAPI] [KitCost] [KitBasic]
  [GalaxyAPI] [PaneAPI] [BrightSky] [RunAPI] [ConAPI] [ExtractionCost]
  [Leak.BandAPI] [Leak.ZAPI] [Leak.Rays.Stripe] [SlotAPI]

theorem kernelAPI : KernelAPI where
  probe he := by
    have h := stamp he
    exact {
      coarse_lip hx := by
        obtain ⟨A, ho, hb, -⟩ := h.probe_local hx
        exact ⟨A, hb, ho⟩
      agree hi _ hx ha := by
        obtain ⟨A, ho, -, hb⟩ := h.probe_local hx
        exact ⟨A, hb _ hi ha, ho⟩
      beacon y a := h.beacon he.low y a
      player hx := h.player hx.modest
      medium hk _ _ hx hi := h.medium hk hx.modest hi }
  coarse_force he _ hv := (stamp he).coarse_force hv
  force he _ hv := (stamp he).force hv
  linkB he hf hm := (stamp he).linkB (stamp hf) hm
  linkC he hf _ := (stamp he).linkC (stamp hf)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.RayPrice.kernelAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice
