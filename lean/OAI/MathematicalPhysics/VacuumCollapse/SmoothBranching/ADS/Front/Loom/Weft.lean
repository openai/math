module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Smoothing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI

/-!
# Commutations in the model evolution

We exploit group coordinates. Commutators with the observables reduce
to derivatives and coordinate differences on kernels.
Here we handle multiple commutations, after mollifying at the
square-root scale μ.

Quick guide:
* `Supple.stable`: smoothing in μ is reflected in small derivatives of kernels;
  this property is preserved under commutations.
* `Pic.shape`: mollify snap by `mist`; get a `Shaped` kernel retaining the
  principal part.
* `Shaped.single` and `Shaped.double`: one commutator costs `drift`,
  two or more cost 1.
* `Shaped.centered`: kernel expansion for the single commutator about
  any center. `Spun.strike` computes the Fourier transform of the resulting
  principal kernel.
* `Shaped.freeze`: first commutator estimate, using first moments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction Ultra.Grow

section
open scoped Ultra.VPrice Ultra.VPrice.Fall

open RM Micro MeasureTheory Ultra
open scoped ComplexConjugate Real ContDiff

/-! ## Scales -/

/-- Scale for mollification. -/
abbrev puff (p : ℝ) : ℝ := √(1 / p)

/-- Packet uncertainty ratio. -/
abbrev drift (p R : ℝ) : ℝ := p * rakeWidth p R

attribute [scoped price_def] rakeWidth

/-- The elementary scale bounds. -/
@[price_def] def Taut (p R : Hy ℝ) : Prop :=
  Ev (1 ≤ p) ∧ Ev (0 < R) ∧ Ev (R ≤ 1) ∧ Ev (1 ≤ p * R)

variable {p R : Hy ℝ}

theorem taut [Request] [Design] [Scene] (h : RakeScale p R) : Taut p R := by
  aprice [h.p_pos, h.R_pos, h.R_le, h.high]

theorem puff_ok (h : Ev (1 ≤ p)) : Ev (puff p ∈ Set.Ioc 0 1) := by
  change Ev (0 < puff p ∧ puff p ≤ 1)
  aprice [h]

/-- Decay in the step variable. -/
abbrev decay (z : V 3) (n : ℕ) : ℝ := ((1 + ‖z‖) ^ n)⁻¹

/-! ## Coordinate differences -/

section
open scoped FastInstances

theorem val_bound (x : Hy S3) : ‖x.1‖ ≲[.base] 1 := compact_base cont_val x

theorem exp_der (t : ℝ) (v : V 3) : HasDerivAt (fun s => (S3.exp (s • v)).1)
    (mulQL (pureQL v) (S3.exp (t • v)).1) t := by
  rw [mulQL_apply, pureQL_apply]
  exact S3.hasDerivAt_exp_smul ..

theorem exp_zero_der (v : V 3) :
    HasDerivAt (fun s => (S3.exp (s • v)).1) (pureQL v) (0 : ℝ) := by
  simpa [mulQL_apply, S3.exp_zero, S3.val_one, mulQ_one] using exp_der 0 v

theorem exp_first (v : Hy (V 3)) : ‖(S3.exp v).1 - oneQ‖ ≲[.base] ‖v‖ := by
  simpa [S3.exp_zero, S3.val_one] using (mvt_rate (b := .base) (A := ‖v‖)
    (fun s => (S3.exp (s • v)).1)
    _ (.of_forall (fun t => exp_der t v)) (fun t _ => by
      mvbound [val_bound (S3.exp (t • v))]))

theorem exp_second (v : Hy (V 3)) :
    ‖(S3.exp v).1 - oneQ - pureQL v‖ ≲[.base] ‖v‖ ^ 2 := by
  let f : Hy (ℝ → V 4) := fun t => (S3.exp (t • v)).1 - oneQ - t • pureQL v
  have h := mvt_rate (b := .base) (A := ‖v‖ ^ 2) f
    (fun t => mulQL (pureQL v) ((S3.exp (t • v)).1 - oneQ)) ?_ ?_
  · simpa [f, S3.exp_zero, S3.val_one] using h
  · refine .of_forall (fun t => ?_)
    rw [map_sub, mulQL_apply _ oneQ, mulQ_one]
    exact ((exp_der t v).sub_const oneQ).sub (by
      simpa using (hasDerivAt_id' t).smul_const (pureQL v))
  · intro t ht
    change Ev (0 ≤ t ∧ t ≤ 1) at ht
    mvbound [exp_first (t • v)]
    avprice [ht]

abbrev LFour := V 4 →L[ℝ] ℝ

def shade (L : LFour) : Tissue := fun x => L x.1

abbrev twist (i : Fin 3) : V 4 →L[ℝ] V 4 := mulQL.flip (pureQL (axis i))

theorem shade_der (L : LFour) (x : S3) (i) :
    HasDerivAt (fun t => shade L (turn x i t)) (L (twist i x.1) : ℂ) 0 := by
  unfold shade turn
  have e (z : S3) : (x * z).1 = mulQL x.1 z.1 := by rw [mulQL_apply]; exact S3.val_mul ..
  simp_rw [e]
  exact (L.hasFDerivAt.comp_hasDerivAt 0
    ((mulQL x.1).hasFDerivAt.comp_hasDerivAt 0 (exp_zero_der (axis i)))).ofReal_comp

theorem shade_dab (μ i L) :
    dab μ i (shade L) = shade (μ • L.comp (twist i)) := by
  funext x
  rw [dab, ink, (shade_der L x i).deriv, shade, smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  rfl

theorem shade_slick {μ : Hy ℝ} (hμ : μ ≲[.base] 1) (L : Hy LFour) :
    Slick μ ‖L‖ (shade L) := by
  intro x n
  induction n generalizing L with
  | zero =>
    rw [sleek_zero]
    refine ⟨.of_forall (dry_of (fun z i => (shade_der L z i).differentiableAt)), ?_⟩
    unfold shade
    mvbound [val_bound x]
  | succ n ih =>
    rw [sleek_succ]
    refine ⟨ih L, fun i => ?_⟩
    simp_rw [shade_dab]
    exact (ih _).mono (by avprice [hμ])

theorem shade_slick_dab {μ : Hy ℝ} (hμ : μ ≲[.base] 1) (L : Hy LFour) (i) :
    Slick μ (μ * ‖L‖) (dab μ i (shade L)) := by
  simp_rw [shade_dab]
  exact (shade_slick hμ _).mono (by avprice [])

def knot (k : Fin 4) (q : V 4) : LFour :=
  (ContinuousLinearMap.proj k).comp (mulQL q)

theorem knot_apply (k q v) : knot k q v = mulQL q v k := rfl

theorem knot_est (k : Fin 4) (q : Hy (V 4)) :
    ‖knot k q‖ ≲[.base] ‖q‖ := by
  unfold knot
  mvbound []

/-- Coordinate difference (normalized by w). -/
def knotGap (k : Fin 4) (p w : ℝ) (z : V 3) : LFour :=
  w⁻¹ • knot k (oneQ - (pace p z).1)

theorem knotGap_apply (k p w z x) :
    knotGap k p w z x.1 = (x.1 k - (pace p z * (x : S3)).1 k) / w := by
  have e : mulQL (pace p z).1 x.1 = (pace p z * x).1 := by
    rw [mulQL_apply]
    exact (S3.val_mul ..).symm
  rw [knotGap, smul_apply, knot_apply, map_sub, sub_apply, e, mulQL_apply,
    one_mulQ, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]

theorem knotGap_est (k : Fin 4) (p w : Hy ℝ) (z : Hy (V 3)) :
    ‖knotGap k p w z‖ ≲[.base] (p * w)⁻¹ * ‖z‖ := by
  unfold knotGap pace
  mvbound [knot_est k (oneQ - (S3.exp (-(p⁻¹ • z))).1)]
  simp_rw [norm_sub_rev oneQ]
  avprice [exp_first (-(p⁻¹ • z))]

def knotBase (k : Fin 4) (z : V 3) : LFour := knot k (pureQL z)

theorem knotBase_est (k : Fin 4) (z : Hy (V 3)) :
    ‖knotBase k z‖ ≲[.base] ‖z‖ :=
  (knot_est k _).trans (by mvbound [])

theorem knot_error (k : Fin 4) (p w : Hy ℝ) (z : Hy (V 3)) :
    ‖knotGap k p w z - (p * w)⁻¹ • knotBase k z‖ ≲[.base] w⁻¹ * (p⁻¹ * ‖z‖) ^ 2 := by
  let v : Hy (V 3) := -(p⁻¹ • z)
  let r : Hy (V 4) := (S3.exp v).1 - oneQ - pureQL v
  apply cost_congr (x := -(w⁻¹ • knot k r))
  · mvbound [knot_est k r]
    unfold r v
    avprice [exp_second (-(p⁻¹ • z))]
  · refine .of_forall ?_
    unfold r v knotGap knotBase pace
    intro _
    ext x
    simp only [smul_apply, neg_apply, sub_apply, knot_apply, map_neg, map_smul, map_sub,
      Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul, mul_inv_rev]
    ring

end

/-! ## Commutations -/

abbrev streak [Period] (p : ℝ) (X : Op) (z : V 3) : Tissue :=
  fun x => tread p z x X

def inker (p R : ℝ) : ℂ := -Complex.I * rakeWidth p R / puff p

theorem inker_ok (h : Taut p R) : ‖inker p R‖ ≲[.base] 1 := by
  simp only [inker, norm_div, norm_mul, Complex.norm_real]
  aprice [h]

theorem Taut.lo (h : Taut p R) : 1 ≲[.base] drift p R := by aprice [h]

theorem Taut.hi (h : Taut p R) : puff p * drift p R ≲[.base] 1 := by aprice [h]

theorem Taut.puff (h : Taut p R) : puff p ≲[.base] 1 := by aprice [h]

variable [HPeriod]
variable {X : Hy Op}

section

variable (y : Hy S3) (ξ : Hy (V 3))

theorem streak_pos [BaseAPI] [KernelAPI] (p R : Hy ℝ) (hx : Ev (Cab X)) (k) (z : Hy (V 3)) :
    Ev (shade (knotGap k p (rakeWidth p R) z) * streak p X z =
      streak p (ad (tooth (rakeWidth p R) y ξ (.inl k)) X) z) := by
  filter_upwards [hx] with _ hx
  funext x
  rw [Pi.mul_apply, shade, knotGap_apply, streak, streak, tread_ad_inl hx]

theorem streak_mom [BaseAPI] [KernelAPI] [TranslateAPI]
    (h : Taut p R) (hx : Ev (Cab X)) (i) (z : Hy (V 3)) :
    Ev (inker p R • dab (puff p) i (streak p X z) =
      streak p (ad (tooth (rakeWidth p R) y ξ (.inr i)) X) z) := by
  filter_upwards [hx, puff_ok h.1] with _ hx hm
  funext x
  rw [Pi.smul_apply, smul_eq_mul, dab_eq, ← mul_assoc, inker,
    div_mul_cancel₀ _ (by exact_mod_cast hm.1.ne')]
  unfold ink streak
  exact (tread_ad_inr hx ..).symm

end

/-- Operators with rapidly decaying step kernels slick in x. -/
structure Supple (p A : Hy ℝ) (X : Hy Op) : Prop where
  cab : Ev (Cab X)
  slick (z : Hy (V 3)) (n : ℕ) : Slick (puff p) (A * decay z n) (streak p X z)

variable {A B : Hy ℝ}

def Quick (p B : Hy ℝ) (X : Hy Op) : Prop :=
  ∀ i (z : Hy (V 3)) (n : ℕ), Slick (puff p) (B * decay z n) (dab (puff p) i (streak p X z))

def Quicker (p B : Hy ℝ) (X : Hy Op) : Prop :=
  ∀ j i (z : Hy (V 3)) (n : ℕ),
    Slick (puff p) (B * decay z n) (dab (puff p) j (dab (puff p) i (streak p X z)))

theorem Supple.quick (hx : Supple p A X) : Quick p A X :=
  fun i z n => (hx.slick z n).dabbed i

omit [HPeriod] in
theorem pay_step {D G : Hy ℝ} {z : Hy (V 3)} (hab : D⁻¹ * A ≲[.base] B)
    (hg : G ≲[.base] D⁻¹ * ‖z‖) (n : ℕ) :
    G * (A * decay z (n + 1)) ≲[.base] B * decay z n := by aprice [hab, hg]

section

variable [BaseAPI] [KernelAPI] [TranslateAPI]

theorem Supple.bracket (hx : Supple p A X) (h : Taut p R)
    (q : Quick p B X) (hab : (drift p R)⁻¹ * A ≲[.base] B)
    (y : Hy S3) (ξ : Hy (V 3)) (a : Peg) :
    Supple p B (ad (tooth (rakeWidth p R) y ξ a) X) := by
  refine ⟨hx.cab.mono (fun hc => hc.ad_tooth ..), fun z n => ?_⟩
  cases a with
  | inl k =>
    refine Slick.congr ?_ (streak_pos y ξ p R hx.cab k z)
    exact ((shade_slick h.puff _).mul (hx.slick z (n + 1))).mono
      (pay_step hab (knotGap_est ..) n)
  | inr i =>
    refine Slick.congr ?_ (streak_mom y ξ h hx.cab i z)
    simpa only [one_mul] using (q i z n).smul (inker_ok h)

theorem Supple.stable (hx : Supple p 1 X) (h : Taut p R)
    (y : Hy S3) (ξ : Hy (V 3)) (a : Peg) :
    Supple p 1 (ad (tooth (rakeWidth p R) y ξ a) X) :=
  hx.bracket h hx.quick (by ugrow [h.lo]) y ξ a

theorem double_bracket (h : Taut p R)
    (hx : Supple p ((drift p R) ^ 2) X)
    (q : Quick p (drift p R) X)
    (qq : Quicker p 1 X)
    (y : Hy S3) (ξ : Hy (V 3)) (b a : Peg) :
    Supple p 1 (ad (tooth (rakeWidth p R) y ξ b) (ad (tooth (rakeWidth p R) y ξ a) X)) := by
  refine (hx.bracket h q (by ugrow []) y ξ a).bracket h ?_ (by ugrow []) y ξ b
  intro j z n
  cases a with
  | inl k =>
    have L := shade_slick h.puff (knotGap k p (rakeWidth p R) z)
    have L' := shade_slick_dab h.puff (knotGap k p (rakeWidth p R) z) j
    have F := hx.slick z (n + 1)
    refine ((L'.mul F).mono ?_ |>.add ((L.mul (q j z (n + 1))).mono ?_)).congr ?_
    · have t := pay_step (D := drift p R) (B := drift p R) (A := (drift p R) ^ 2)
          (hg := knotGap_est k p (rakeWidth p R) z) (by ugrow []) n
      ugrow [h.hi, t]
    · exact pay_step (D := drift p R) (by ugrow []) (knotGap_est ..) n
    · filter_upwards [L.dry, F.dry, streak_pos y ξ p R hx.cab k z] with _ hl hf e
      rw [← e, hl.dab_mul hf]
  | inr i =>
    refine (((qq j i z n).smul (inker_ok h)).mono (by ugrow [])).congr ?_
    filter_upwards [streak_mom y ξ h hx.cab i z] with _ e
    rw [← e, dab_smul]

end

/-! ## The model profile -/

section
omit [HPeriod]

/-- Mollified kernel estimates at one displacement.
Here A represents a decay weight. -/
structure Glaze (p A : Hy ℝ) (F g : Hy Tissue) : Prop where
  slick : Slick (puff p) (p * A) F
  slick1 (i) : Slick (puff p) (puff p * p * A) (dab (puff p) i F)
  slick2 (j i) : Slick (puff p) A (dab (puff p) j (dab (puff p) i F))
  gap (x : Hy S3) : ‖F x - g x‖ ≲[.base] A
  gap1 (i) (x : Hy S3) : ‖dab (puff p) i F x - dab (puff p) i g x‖ ≲[.base] A

theorem glaze {f F g : Hy Tissue}
    (hp : Ev (1 ≤ p)) (hg : Honed (p * A) g)
    (gv : ∀ x : Hy S3, ‖g x‖ ≲[.base] p * A)
    (hf : Ev (Continuous f))
    (hfg : ∀ x : Hy S3, ‖f x - g x‖ ≲[.base] A)
    (e : Ev (moll (puff p) f = F)) :
    Glaze p A F g := by
  let G : Hy Tissue := moll (puff p) g
  let Z : Hy Tissue := moll (puff p) (f - g)
  have hm := puff_ok hp
  have hG := slick_moll hm hg.cont gv
  have hZ : Slick (puff p) A Z := slick_moll hm (by
    filter_upwards [hf, hg.cont] with _ hf hg using hf.sub hg) hfg
  have e' : Ev (G + Z = F) := by
    filter_upwards [e, hf, hg.cont] with _ e hf hg
    unfold G Z
    rwa [← moll_add _ hg (hf.sub hg), add_sub_cancel]
  have d (i) : Ev (dab (puff p) i G + dab (puff p) i Z = dab (puff p) i F) := by
    filter_upwards [e', hG.dry, hZ.dry] with _ ee hg hz
    rw [← ee]
    exact (hg.dab_add hz ..).symm
  have pay : (puff p) ^ 2 * (p * A) ≲[.base] A := by aprice [hp]
  constructor
  · exact (hG.add (hZ.mono (by ugrow [hp]))).congr e'
  · intro i
    have sg : Slick (puff p) (puff p * p * A) (dab (puff p) i G) := by
      have hc : Ev (Continuous (dab (puff p) i g)) := (hg.ink_cont i).mono
        (fun hi => by unfold dab; exact continuous_const.mul hi)
      refine (slick_moll hm hc ?_).congr ?_
      · intro x
        simp only [dab_eq, norm_mul, Complex.norm_real]
        ugrow [hg.stamp i x]
      · filter_upwards [hg.dry, hg.cont, hg.ink_cont i] with _ hd hc hi
        exact (dab_moll hd hc _ i hi).symm
    exact (sg.add ((hZ.dabbed i).mono (by aprice [hp]))).congr (d i)
  · intro j i
    refine ((((hg.dab_est hm i).2 j).mono pay).add ((hZ.dabbed i).dabbed j)).congr ?_
    filter_upwards [d i, (hG.dabbed i).dry, (hZ.dabbed i).dry] with _ ee hg hz
    rw [← ee]
    exact (hg.dab_add hz ..).symm
  · intro x
    refine cost_congr (cost_add ((hg.moll_gap hm x).trans pay) (hZ.bound x)) ?_
    filter_upwards [e'] with _ ee
    rw [← ee, Pi.add_apply, add_sub_right_comm]
  · intro i x
    refine cost_congr (cost_add (((hg.dab_est hm i).1 x).trans pay) ((hZ.dabbed i).bound x)) ?_
    filter_upwards [d i] with _ ee
    rw [← ee, Pi.add_apply, add_sub_right_comm]

end

abbrev Silk := S3 → V 3 → ℂ

variable {a : Hy Silk}

/-- Smooth enough principal profile. -/
structure Spun (A : Hy ℝ) (a : Hy Silk) : Prop where
  profile (n : ℕ) : Profile .space .base A 1 n 2 a

theorem lace_val {n k} (h : Profile .space .base A 1 n k a)
    (z : Hy (V 3)) (x : Hy S3) :
    ‖a x z‖ ≲[.base] A * decay z n := by
  simpa only [div_eq_mul_inv] using (h.fleet x z).val

theorem lace_lip {n k} (h : Profile .space .base A 1 n k a)
    (z : Hy (V 3)) (x y : Hy S3) :
    ‖a x z - a y z‖ ≲[.base] A * decay z n * dist x y := by
  simp_rw [mul_right_comm _ (decay _ _)]
  have hz := (h.lip x y z).val
  simp only [div_eq_mul_inv, mul_one] at hz
  exact hz

namespace Spun

theorem val (h : Spun A a) (z : Hy (V 3)) (n) (x : Hy S3) :
    ‖a x z‖ ≲[.base] A * decay z n := lace_val (h.profile n) z x

theorem lip (h : Spun A a) (z : Hy (V 3)) (n) (x y : Hy S3) :
    ‖a x z - a y z‖ ≲[.base] A * decay z n * dist x y := lace_lip (h.profile n) z x y

variable [SnapAPI]

theorem cm (h : Spun A a) : Ev (∀ z, Cm S3 1 fun x => a x z) :=
  (h.profile 0).cm (.of_forall le_rfl)

theorem frame (h : Spun A a) (n) (i : Fin 3) :
    Profile .space .base A 1 n 1 (fun x z => Qderiv i (fun y => a y z) x) := by
  simpa only [mul_one] using (h.profile n).frame (.of_forall le_rfl) i

theorem honed (h : Spun A a) (z : Hy (V 3)) (n) :
    Honed (A * decay z n) (fun x => a x z) where
  cm := h.cm.all z
  q_cont := by
    refine Filter.eventually_all.mpr fun i => ?_
    exact (h.frame n i).cont.mono fun hc =>
      hc.comp (continuous_id.prodMk (continuous_const (y := z)))
  first i x := lace_val (h.frame n i) z x
  lip i x y := lace_lip (h.frame n i) z x y

end Spun

def warp (a : Silk) : Silk := fun x => kernelIFT (a x)

theorem Spun.woven [SnapAPI] (h : Spun A a) : Spun A (warp a) :=
  ⟨fun n => (h.profile (n + 8)).ift (.of_forall le_rfl)⟩

section
open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev Uni := Matrix Unit Unit ℂ

def pinpoint : Uni →L[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ () ()).toContinuousLinearMap

omit [HPeriod] in
theorem pinpoint_ift (f : V 3 → Uni) (z)
    (hf : Integrable (fun ξ => plusExp ξ z • f ξ)) :
    pinpoint (kernelIFT f z) = kernelIFT (fun ξ => pinpoint (f ξ)) z := by
  rw [kernelIFT, kernelIFT, map_smul, ← pinpoint.integral_comp_comm hf]
  simp_rw [map_smul]

/-- Scalar instance of the snapshot hypothesis. -/
def Pic (p A : Hy ℝ) (X : Hy Op) (a : Hy Silk) : Prop :=
  ∀ n, Snap .space .base A p 1 n 2 X (fun x ξ => .of fun _ _ => a x ξ)

namespace Pic

theorem spun (h : Pic p A X a) : Spun A a :=
  ⟨fun n => (h n).profile.map (pinpoint.restrictScalars ℝ)⟩

variable [SnapAPI]

theorem gap (h : Pic p A X a) (hp : Ev (1 ≤ p)) (n) (z : Hy (V 3)) (x : Hy S3) :
    ‖streak p X z x - warp a x z‖ ≲[.base] A * (1 / p) * decay z n := by
  have hv := (h (n + 64)).step (.one hp) x z
  have hi := ((h 8).profile.fleet x).integrable_plus (by decide)
  simp only [div_eq_mul_inv] at hv
  simp only [div_eq_mul_inv]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hv
  filter_upwards [hi] with _ hi
  rw [streak, tread_step]
  refine le_trans ?_ (Matrix.norm_entry_le_entrywise_sup_norm (i := ()) (j := ()) _)
  rw [Matrix.sub_apply]
  have e : kernelIFT (fun ξ => Matrix.of fun _ _ => a x ξ) z () () = warp a x z :=
    pinpoint_ift _ _ (hi z)
  rw [← e]

theorem value (h : Pic p A X a) (hp : Ev (1 ≤ p)) (n) (z : Hy (V 3)) (x : Hy S3) :
    ‖streak p X z x‖ ≲[.base] A * decay z n :=
  cost_congr (cost_add ((h.gap hp n z x).trans (by ugrow [hp])) (h.spun.woven.val z n x))
    (.of_forall (sub_add_cancel ..))

theorem supple [BaseAPI] [KernelAPI] [TranslateAPI]
    (h : Pic p A X a) (hp : Ev (1 ≤ p)) (hx : Ev (Cab X))
    (he : Ev (∀ g, turnOp g X = X)) : Supple p A X := by
  refine ⟨hx, fun z n => (Slick.const (h.value hp n z 1)).congr ?_⟩
  filter_upwards [hx, he] with _ hc he
  funext x
  have eq := tread_turn hc x p z 1
  rw [he, one_mul] at eq
  exact eq

end Pic
end

/-- Properties of the mollified generator. -/
structure Shaped (p : Hy ℝ) (H : Hy Op) (a : Hy Silk) : Prop where
  cab : Ev (Cab H)
  spun : Spun p a
  estimates (n : ℕ) (z : Hy (V 3)) :
    Glaze p (decay z n) (streak p H z) (fun x => warp a x z)

abbrev mist (p : ℝ) : Op →ₗ[ℂ] Op := swab (dye (puff p))

theorem Pic.shape [SnapAPI] [BaseAPI] [KernelAPI] [TranslateAPI]
    (h : Pic p p X a) (hp : Ev (1 ≤ p)) {s : Hy (Set ℝ)}
    (hd : Ev (Deck (notes s) X)) (hs : Ev (BddAbove s)) :
    Shaped p (mist p X) a where
  cab := by
    filter_upwards [hd, hs] with _ hd hs using (hd.swab_op _).cab (finite_notes hs)
  spun := h.spun
  estimates n z := glaze (f := streak p X z) hp (h.spun.woven.honed z n)
    (h.spun.woven.val z n)
    (by filter_upwards [hd, hs] with _ hd hs using (hd.cab (finite_notes hs)).tread_cont p z)
    (fun x => (h.gap hp n z x).trans (by ugrow [])) (by
      filter_upwards [hd, hs] with _ hd hs
      funext x
      rw [moll_def]
      exact (tread_swab hd hs (continuous_dye (puff p)) p z x).symm)

variable {H : Hy Op}

theorem Shaped.gap [SnapAPI] (h : Shaped p H a) (hx : Pic p p X a) (hp : Ev (1 ≤ p)) (n)
    (z : Hy (V 3)) (x : Hy S3) :
    ‖streak p (H - X) z x‖ ≲[.base] decay z n := by
  refine cost_congr (cost_sub ((h.estimates n z).gap x)
    ((hx.gap hp n z x).trans (by ugrow []))) (.of_forall ?_)
  intro _
  unfold streak
  rw [map_sub, sub_sub_sub_cancel_right]

omit [HPeriod] in
theorem streak_smul [Period] (c : ℂ) (p X z) :
    streak p (c • X) z = c • streak p X z := by
  funext x
  rw [Pi.smul_apply, streak, streak, map_smul]

theorem Shaped.control (h : Shaped p H a) (ht : Taut p R) :
    Supple p (drift p R ^ 2) ((R : ℂ) • H) ∧
    Quick p (drift p R) ((R : ℂ) • H) ∧
    Quicker p 1 ((R : ℂ) • H) := by
  have c : ‖(R : ℂ)‖ ≲[.base] R := by simp_rw [Complex.norm_real]; ugrow []
  refine ⟨⟨h.cab.mono (fun hc => hc.smul _), ?_⟩, ?_, ?_⟩
  · intro z n
    simp_rw [streak_smul]
    exact ((h.estimates n z).slick.smul c).mono (by aprice [ht])
  · intro i z n
    simp_rw [streak_smul, dab_smul]
    exact (((h.estimates n z).slick1 i).smul c).mono (by aprice [ht])
  · intro k i z n
    refine ((((h.estimates n z).slick2 k i).smul c).mono ?_).congr ?_
    · ugrow [ht.2.1, ht.2.2.1]
    · refine .of_forall ?_
      intro _
      rw [streak_smul, dab_smul, dab_smul]

/-- Single commutator. -/
abbrev beat (p R : ℝ) (H : Op) (y : S3) (ξ : V 3) (j : Peg) :=
  ad (tooth (rakeWidth p R) y ξ j) ((R : ℂ) • H)

theorem Shaped.single [BaseAPI] [KernelAPI] [TranslateAPI] (h : Shaped p H a) (ht : Taut p R)
    (y : Hy S3) (ξ : Hy (V 3)) (j : Peg) :
    Supple p (drift p R) (beat p R H y ξ j) := by
  obtain ⟨f, g, _⟩ := h.control ht
  exact f.bracket ht g (by ugrow []) y ξ j

theorem Shaped.double [BaseAPI] [KernelAPI] [TranslateAPI] (h : Shaped p H a) (ht : Taut p R)
    (y : Hy S3) (ξ : Hy (V 3)) (b j : Peg) :
    Supple p 1 (ad (tooth (rakeWidth p R) y ξ b)
      (ad (tooth (rakeWidth p R) y ξ j) ((R : ℂ) • H))) := by
  obtain ⟨f, g, k⟩ := h.control ht
  exact double_bracket ht f g k y ξ b j

/-! ## Leading terms of single commutations -/

section
omit [HPeriod]

def buzz (η z : V 3) : ℂ := plusExp η (-z)

theorem buzz_comm (η z) : buzz η z = plusExp z (-η) := by
  rw [buzz, plusExp, plusExp, dotProduct_neg, dotProduct_neg, dotProduct_comm η z]

theorem buzz_norm (η z) : ‖buzz η z‖ = 1 := by
  simp [buzz, plusExp, Complex.norm_exp]

structure Rings (η : V 3) (f : V 3 → ℂ) (c : ℂ) : Prop where
  int : Integrable (fun z => buzz η z * f z)
  integral : (∫ z, buzz η z * f z) = c

theorem Rings.mul {η f c} (d) (h : Rings η f c) :
    Rings η (fun z => d * f z) (d * c) where
  int := by
    simp_rw [mul_left_comm _ d]
    exact h.int.const_mul d
  integral := by
    simp_rw [mul_left_comm _ d]
    rw [integral_const_mul, h.integral]

theorem Rings.sum {η} {f : Fin 3 → V 3 → ℂ} {c : Fin 3 → ℂ}
    (h : ∀ i, Rings η (f i) (c i)) :
    Rings η (fun z => ∑ i, f i z) (∑ i, c i) where
  int := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => (h i).int
  integral := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => (h i).int)]
    exact Finset.sum_congr rfl fun i _ => (h i).integral

theorem ringing [SnapAPI] {f : Hy (V 3 → ℂ)} (h : Fleet .base A 16 f) (η : Hy (V 3)) :
    Ev (Rings η (kernelIFT f) (f η)) := by
  have g : Fleet .base A 8 (kernelIFT f) := h.ift (by decide)
  filter_upwards [g.integrable_plus (by decide), h.inversion (by decide) le_rfl] with _ hi hv
  refine ⟨?_, ?_⟩
  · simp_rw [buzz_comm]
    exact hi (-η)
  · rw [← hv]
    simp_rw [buzz, smul_eq_mul]

theorem axis_sum (z : V 3) : ∑ i, z i • axis i = z := by
  simpa [axis, ← Pi.single_smul] using Finset.univ_sum_single z

theorem knot_basis (y : S3) (k) (z : V 3) :
    knotBase k z y.1 = ∑ i, (S3.basisAt y (axis i) k) * z i := by
  conv_lhs => rw [knotBase, knot_apply, ← axis_sum z, map_sum, map_sum]
  simp only [sum_apply, Finset.sum_apply, map_smul, smul_apply, Pi.smul_apply,
    smul_eq_mul, mulQL_apply, pureQL_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

def hammer (p R : ℝ) (a : Silk) (j : Peg) (y : S3) (z : V 3) : ℂ :=
  (R : ℂ) * match j with
  | .inl k => ((drift p R)⁻¹ : ℝ) * (shade (knotBase k z) y * warp a y z)
  | .inr i => (-Complex.I * rakeWidth p R) * ink i (fun x => warp a x z) y

/-- The linearization of the symbol. -/
def anvil (p R : ℝ) (a : Silk) (j : Peg) (y : S3) (η : V 3) : ℂ :=
  (R : ℂ) * match j with
  | .inl k => ((drift p R)⁻¹ : ℝ) * ∑ i, (S3.basisAt y (axis i) k) * (Complex.I * pd i (a y) η)
  | .inr i => (-Complex.I * rakeWidth p R) * ink i (fun x => a x η) y

end

namespace Spun
variable [SnapAPI]

theorem ring_coord (h : Spun A a) (y : Hy S3) (η : Hy (V 3)) (i) :
    Ev (Rings η (fun z => z i * warp a y z) (Complex.I * pd i (a y) η)) := by
  have g : Fleet .base A 17 (a y) := (h.profile 17).fleet y
  filter_upwards [g.moment (by decide) (by decide), ringing (g.pd i) η] with _ m r
  have e (z : V 3) : z i * warp a y z = Complex.I * kernelIFT (pd i (a y)) z := by
    rw [warp, ← smul_eq_mul (Complex.I), ← m, Complex.real_smul]
  simp_rw [e]
  exact r.mul _

theorem ring_frame (h : Spun A a) (y : Hy S3) (η : Hy (V 3)) (i) :
    Ev (Rings η (fun z => Qderiv i (fun x => warp a x z) y) (Qderiv i (fun x => a x η) y)) := by
  filter_upwards [(h.profile 8).frame_kernelIFT (.of_forall le_rfl) le_rfl,
    ringing ((h.frame 16 i).fleet y) η] with _ m r
  have e (z : V 3) : Qderiv i (fun x => warp a x z) y =
      kernelIFT (fun η => Qderiv i (fun x => a x η) y) z := m i y z
  simp_rw [e]
  exact r

theorem strike (h : Spun A a) (p R : Hy ℝ) (j) (y : Hy S3) (η : Hy (V 3)) :
    Ev (Rings η (hammer p R a j y) (anvil p R a j y η)) := by
  cases j with
  | inl k =>
    have hv : Ev (∀ i, Rings η (fun z => z i * warp a y z) (Complex.I * pd i (a y) η)) :=
      Filter.eventually_all.mpr (h.ring_coord y η)
    filter_upwards [hv] with _ hr
    unfold hammer anvil
    apply Rings.mul; apply Rings.mul
    simp only [shade, knot_basis, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
    exact Rings.sum (fun i => (hr i).mul _)
  | inr i =>
    have hv : Ev (∀ j, Rings η (fun z => Qderiv j (fun x => warp a x z) y)
        (Qderiv j (fun x => a x η) y)) :=
      Filter.eventually_all.mpr (h.ring_frame y η)
    filter_upwards [hv, h.cm, h.woven.cm] with _ hr hc hd
    unfold hammer anvil
    apply Rings.mul; apply Rings.mul
    rw [ink_eq (hc η)]
    simp_rw [fun z => ink_eq (hd z), Complex.real_smul]
    exact Rings.sum (fun j => (hr j).mul _)

end Spun

section
omit [HPeriod]

theorem shade_est (L : Hy LFour) (x : Hy S3) : ‖shade L x‖ ≲[.base] ‖L‖ := by
  unfold shade
  mvbound [val_bound x]

theorem shade_lip (L : Hy LFour) (x y : Hy S3) :
    ‖shade L x - shade L y‖ ≲[.base] ‖L‖ * dist x y := by
  unfold shade
  simp_rw [← Complex.ofReal_sub, ← map_sub]
  change _ ≲[.base] ‖L‖ * ‖x.1 - y.1‖
  mvgrow []

theorem shade_base_est (k : Fin 4) (z : Hy (V 3)) (x : Hy S3) :
    ‖shade (knotBase k z) x‖ ≲[.base] ‖z‖ :=
  (shade_est _ _).trans (knotBase_est k z)

theorem shade_error (k : Fin 4) (p R : Hy ℝ) (z : Hy (V 3)) (x : Hy S3) :
    ‖shade (knotGap k p (rakeWidth p R) z) x -
      ↑((drift p R)⁻¹) * shade (knotBase k z) x‖ ≲[.base]
        (rakeWidth p R)⁻¹ * (p⁻¹ * ‖z‖) ^ 2 := by
  refine cost_congr ((shade_est _ x).trans (knot_error k p (rakeWidth p R) z))
    (.of_forall ?_)
  intro _
  unfold shade drift
  rw [sub_apply, smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]

theorem ad_scal (B : Op) (c : ℂ) (X : Op) : ad B (c • X) = c • ad B X := by
  rw [ad, ad, MatOp.smul_mul, MatOp.mul_smul, smul_sub]

end

variable [SnapAPI]

theorem Spun.hammer_lip (h : Spun p a) (ht : Taut p R) (j)
    (z : Hy (V 3)) (n) (x y : Hy S3) :
    ‖hammer p R a j x z - hammer p R a j y z‖ ≲[.base] drift p R * decay z n * dist x y := by
  cases j with
  | inl k =>
    simp only [hammer, ← mul_sub]
    have hl : ‖shade (knotBase k z) x - shade (knotBase k z) y‖ ≲[.base] ‖z‖ * dist x y :=
      (shade_lip _ _ _).trans ((knotBase_est k z).mul (.refl _))
    mvbound! [hl, shade_base_est k z x,
      h.woven.lip z (n + 1) x y, h.woven.val z (n + 1) y]
    aprice [ht]
  | inr i =>
    simp only [hammer, ← mul_sub]
    mvbound [(h.woven.honed z n).stamp_lip i x y]
    aprice [ht]

namespace Shaped

variable [BaseAPI] [KernelAPI] [TranslateAPI]
variable (h : Shaped p H a) (ht : Taut p R) (y : Hy S3) (ξ : Hy (V 3))
include h ht

theorem hammer_gap (j) (z : Hy (V 3)) (n) (x : Hy S3) :
    ‖streak p (beat p R H y ξ j) z x - hammer p R a j x z‖ ≲[.base] decay z n := by
  cases j with
  | inl k =>
    apply cost_congr (x := R * (
      shade (knotGap k p (rakeWidth p R) z) x * streak p H z x -
      (↑((drift p R)⁻¹) * shade (knotBase k z) x) * warp a x z))
    · have hg : ‖shade (knotGap k p (rakeWidth p R) z) x‖ ≲[.base] (drift p R)⁻¹ * ‖z‖ :=
        (shade_est _ _).trans (knotGap_est ..)
      mvbound! [hg, shade_error k p R z x, (h.estimates (n + 1) z).gap x,
        h.spun.woven.val z (n + 2) x]
      aprice [ht]
    · filter_upwards [streak_pos y ξ p R h.cab k z] with _ e
      rw [beat, ad_scal, streak_smul, ← e, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      simp only [hammer, mul_assoc, ← mul_sub]
  | inr i =>
    apply cost_congr (x := R * (inker p R *
      (dab (puff p) i (streak p H z) x - dab (puff p) i (fun x => warp a x z) x)))
    · mvbound [inker_ok ht, (h.estimates n z).gap1 i x]
      aprice [ht]
    · filter_upwards [streak_mom y ξ ht h.cab i z, puff_ok ht.1] with _ e hm
      rw [beat, ad_scal, streak_smul, ← e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      simp only [hammer, ← mul_sub]
      rw [mul_sub, dab_eq _ _ (fun x => warp a x z), inker, ← mul_assoc _ (↑(puff p) : ℂ),
        div_mul_cancel₀ _ (by exact_mod_cast hm.1.ne')]

theorem centered (j) (z : Hy (V 3)) (n) (x : Hy S3) :
    ‖streak p (beat p R H y ξ j) z x - hammer p R a j y z‖ ≲[.base]
      decay z n * (1 + dist x y / rakeWidth p R) := by
  have hd : Ev (0 ≤ dist x y) := .of_forall dist_nonneg
  exact cost_congr (cost_add ((h.hammer_gap ht y ξ j z n x).trans (by aprice [ht, hd]))
    ((h.spun.hammer_lip ht j z n x y).trans (by aprice [ht, hd])))
    (.of_forall (sub_add_sub_cancel ..))

end Shaped

end

/-!
## The center estimate

Freezing a first commutator on a vector with control of its
first moments. This is also our bridge from kernel estimates
to operator bounds.
-/

open RM Micro MeasureTheory Ultra
open scoped ComplexConjugate Real Matrix

/-! ## Array costs -/

variable {b : Budget} {A B : Hy ℝ}

section
variable {I : Hy Type} {u v : [UIdx] → Arr I}

theorem cost_pair (hu : OBall b 1 u A) (hv : OBall b 1 v B) :
    ‖pair u v‖ ≲[b] A * B := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hu.norm.mul hv.norm)
  filter_upwards [hu.fits, hv.fits] with _ hu hv using hu.self.pair_le_one hv.self

theorem cost_dual (h : ∀ v : ([UIdx] → Arr I), Ev (FinSupp v) → OBall b 1 v 1 →
    ‖pair v u‖ ≲[b] A) : OBall b 1 u A := by
  obtain ⟨C, hc, _, k⟩ := b.uniform (fun v => FinSupp v ∧ Ball 1 v 1)
    (fun v => ‖pair v u‖) (fun _ => A)
    (fun v hv => h v (hv.mono And.left) (.of_ball (hv.mono And.right)))
  refine ⟨C * |A|, ?_, by aprice [hc]⟩
  filter_upwards [k] with _ k
  change Ball _ _ _
  refine .of_dual (fun v hv gv => ?_)
  rw [inv_one] at gv
  exact le_trans (le_abs_self _) (k v ⟨hv, gv⟩)

theorem cost_mvt (f g : [UIdx] → ℝ → Arr I)
    (hd : Ev (∀ t i, HasDerivAt (fun s => f s i) (g t i) t))
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → OBall b 1 (g t) A) :
    OBall b 1 (f 1 - f 0) A := by
  refine cost_dual fun v hv gv => ?_
  simp_rw [pair_sub_right]
  refine mvt_rate (fun s => pair v (f s)) (fun t => pair v (g t)) ?_ ?_
  · filter_upwards [hd, hv] with _ hd hv
    intro t
    simp_rw [hv.pair_eq_sum_left]
    exact HasDerivAt.fun_sum (fun i _ => (hd t i).const_mul _)
  · intro t ht
    simpa only [one_mul] using cost_pair gv (hg t ht)

theorem cost_integral {α : Type} [Nonempty α] [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ} (hφ : Integrable φ μ)
    {f : [UIdx] → α → Arr I}
    (h : ∀ x : Hy α, OBall b 1 (f x) (A * φ x)) :
    OBall b 1 (fun i => ∫ x, f x i ∂μ) A := by
  obtain ⟨C, hc, _, k⟩ := (wg_evValid 1).uniform (fun _ => True)
    f (fun x => A * φ x) (fun x _ => h x)
  refine ⟨C * (|A| * ∫ x, |φ x| ∂μ), ?_, by ugrow [hc]⟩
  filter_upwards [k] with _ k
  change Ball _ _ _
  rw [← integral_const_mul, ← integral_const_mul]
  exact ball_integral_any ((hφ.abs.const_mul _).const_mul _)
    (.of_forall (fun x => by rw [← abs_mul]; exact k x trivial))

end

theorem decay_int : Integrable (fun z => decay z 4) := by
  unfold decay
  simp_rw [← Real.rpow_natCast, ← Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _))]
  exact integrable_one_add_norm (by norm_num [V])

variable {u v : Hy Line}

section

variable {ι : Type}

theorem cost_sum_real (s : Finset ι) {f : Hy (ι → ℝ)}
    (h : ∀ i ∈ s, f i ≲[b] A) :
    (∑ i ∈ s, f i) ≲[b] A := by
  have h' : ‖∑ i ∈ s, f i‖ ≲[b] A := cost_sum s (fun i hi => by ugrow [h i hi])
  ugrow [h']

variable [BaseAPI]

theorem face_int {u : Line} (h : Fits 1 u) : Integrable (fun x => ‖face x u‖ ^ 2) area3 := by
  have e (x) : ‖face x u‖ = ‖stoFn u x‖ := by
    rw [face_def]
    exact (norm_le_pi_norm ..).antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl))
  simp_rw [e]
  exact MemLp.integrable_norm_pow (by simpa using (SRep.to_fn h).memLp) (by decide)

variable [Fintype ι]

private theorem face_sq_le {v : Line} (h : Fits 1 v)
    (f : ι → Line) (hh : ∀ i, Fits 1 (f i))
    (C : ℝ)
    (g : ∀ x, ‖face x v‖ ^ 2 ≤ C * ∑ i, ‖face x (f i)‖ ^ 2) :
    wnorm 1 v ^ 2 ≤ C * ∑ i, wnorm 1 (f i) ^ 2 := by
  have hi (i) (_ : i ∈ Finset.univ) := face_int (hh i)
  simp_rw [face_parseval h, fun i => face_parseval (hh i)]
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  exact integral_mono (face_int h) ((integrable_finsetSum _ hi).const_mul _) g

theorem cost_l2 (hv : Ev (Fits 1 v))
    (f : Hy (ι → Line)) (hf : ∀ i, OBall b 1 (f i) B)
    (g : ∀ (x : Hy S3) (r : Hy ℝ),
      (∀ i, ‖face x (f i)‖ ≲[b] r) → ‖face x v‖ ≲[b] A * r) :
    OBall b 1 v (A * B) := by
  let S : Hy (S3 → ℝ) := fun x => ∑ i, ‖face x (f i)‖ ^ 2
  have gg (x : Hy S3) : ‖face x v‖ ^ 2 ≲[b] A ^ 2 * S x := by
    have k := g x (√(S x)) (fun i => by
      refine .of_le (.of_forall (norm_nonneg _))
        (.of_forall (Real.le_sqrt_of_sq_le ?_))
      exact Finset.single_le_sum (f := fun i => ‖face x (f i)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
    aprice [k]
  obtain ⟨C, hc, _, k⟩ := b.uniform (fun _ => True) (fun x => ‖face x v‖ ^ 2)
    (fun x => A ^ 2 * S x) (fun x _ => gg x)
  have h : Ev (wnorm 1 v ^ 2 ≤ (C * A ^ 2) * ∑ i, wnorm 1 (f i) ^ 2) := by
    have hh : Ev (∀ i, Fits 1 (f i)) := Filter.eventually_all.mpr (fun i => (hf i).fits)
    filter_upwards [k, hv, hh] with _ k hv hh
    refine face_sq_le hv _ hh _ (fun x => (le_abs_self _).trans ((k x trivial).trans_eq ?_))
    have : 0 ≤ S x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg A) this), ← mul_assoc]
  have he : (∑ i, wnorm 1 (f i) ^ 2) ≲[b] B ^ 2 :=
    cost_sum_real _ (fun i _ => by ugrow [(hf i).norm])
  exact RBall.iff.mpr ⟨hv, by aprice [he, hc, h]⟩

end

/-! ## Multipliers on packets -/

structure First (b : Budget) (w : Hy ℝ) (y : Hy S3) (ξ : Hy (V 3)) (u : Hy Line) (B : Hy ℝ) :
    Prop where
  fin : Ev (FinSupp u)
  cost : OBall b 1 u B
  mom (j) : OBall b 1 (tooth w y ξ j u) B

variable {w : Hy ℝ} {y : Hy S3} {ξ : Hy (V 3)}

/-- Operator of multiplication. -/
abbrev tint : Tissue →ₗ[ℂ] Op := sscalarOp

section
variable [BaseAPI] {f : Hy Tissue}

theorem fits_tint (hu : Ev (FinSupp u)) (hf : Ev (Continuous f)) :
    Ev (Fits 1 (tint f u)) := by
  filter_upwards [hu, hf] with _ hu hf
  exact ((SRep.to_fn (hu.fits _)).scalar (memLp_area3 hf)).fits

theorem cost_tint (hu : Ev (FinSupp u)) (h : OBall b 1 u B) (hf : Ev (Continuous f))
    (ha : ∀ x : Hy S3, ‖f x‖ ≲[b] A) :
    OBall b 1 (tint f u) (A * B) := by
  refine cost_l2 (fits_tint hu hf) (fun (_ : Unit) => u) (fun _ => h) (fun x r hr => ?_)
  apply cost_congr (x := f x * face x u)
  · simp only [norm_mul]
    exact (ha x).mul (hr ())
  · filter_upwards [hu, hf] with _ hu hf using (face_scalar hu hf x).symm

omit [BaseAPI] in
theorem ev_some_std {ι : Type} [Finite ι] {P : Hy (ι → Prop)}
    (h : Ev (∃ i, P i)) : ∃ i, Ev (P i) := by
  by_contra! k
  have nh : Ev (∀ i, ¬P i) := Filter.eventually_all.mpr (fun i => ev_not.mpr (k i))
  obtain ⟨_, ⟨i, hi⟩, hh⟩ := (h.and nh).exists_point
  exact hh i hi

omit [BaseAPI] in
theorem maximal_coord {n : ℕ} [NeZero n] (z : Hy (V n)) :
    ∃ i, Ev (‖z‖ = ‖z i‖) := by
  apply ev_some_std
  refine .of_forall ?_
  intro _
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) Finset.univ_nonempty
  exact ⟨i, le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _)))
    (norm_le_pi_norm z i)⟩

theorem coord_face (hu : Ev (FinSupp u)) (w : Hy ℝ) (y : Hy S3) (ξ : Hy (V 3)) (x : Hy S3) :
    ∃ k, Ev (‖face x (tooth w y ξ (.inl k) u)‖ =
      dist x y / ‖w‖ * ‖face x u‖) := by
  obtain ⟨k, hk⟩ := maximal_coord (x.1 - y.1)
  refine ⟨k, ?_⟩
  filter_upwards [hu, hk] with _ hu hk
  rw [face_tooth hu, norm_mul, norm_div, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]
  rw [Pi.sub_apply] at hk
  rw [← hk]
  rfl

theorem First.tint_cost (h : First b w y ξ u B)
    (hf : Ev (Continuous f))
    (ha : ∀ x : Hy S3, ‖f x‖ ≲[b] A * (1 + dist x y / w)) :
    OBall b 1 (tint f u) (A * B) := by
  let g : Hy (Option (Fin 4) → Line) :=
    fun i => i.elim u (fun k => tooth w y ξ (.inl k) u)
  refine cost_l2 (fits_tint h.fin hf) g (fun i => ?_) ?_
  · cases i with
    | none => exact h.cost
    | some k => exact h.mom (.inl k)
  · intro x r hr
    obtain ⟨k, hk⟩ := coord_face h.fin w y ξ x
    have h₁ : ‖face x u‖ ≲[b] r := hr none
    have h₂ : ‖face x (tooth w y ξ (.inl k) u)‖ ≲[b] r := hr (some k)
    apply cost_congr (x := f x * face x u)
    · simp only [norm_mul]
      ugrow [hk, h₁, h₂, ha x]
    · filter_upwards [h.fin, hf] with _ hu hf using (face_scalar hu hf x).symm

end

/-! ## Right momenta -/

abbrev rightAt (y : S3) (ξ : V 3) := S3.rotate y *ᵥ ξ

def toothR (w : ℝ) (ζ : V 3) (i : Fin 3) : Op :=
  (w : ℂ) • ((-Complex.I) • sframeOp i - (ζ i : ℂ) • 1)

def whorl (i j : Fin 3) : Tissue := fun x => S3.rotate x i j

theorem whorl_cont (i j) : Continuous (whorl i j) :=
  Complex.continuous_ofReal.comp ((S3.cm_rotate (k := 1)).matrix_elem i j).continuous

def whorlGap (w : ℝ) (y : S3) (ξ : V 3) (i j : Fin 3) : Tissue :=
  ((w : ℂ) * ξ j) • (whorl i j - (fun _ => whorl i j y))

theorem toothR_eq [BaseAPI] [TranslateAPI] (w y ξ i) :
    toothR w (rightAt y ξ) i =
    ∑ j, (tint (whorl i j) ⊚ tooth w y ξ (.inr j) + tint (whorlGap w y ξ i j)) := by
  rw [toothR, sframeOp_eq_rightGen]
  have e : ↑(rightAt y ξ i) = ∑ j, whorl i j y * ξ j := by
    simp [rightAt, Matrix.mulVec, dotProduct, whorl]
  rw [e, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tooth, rod, MatOp.mul_smul, MatOp.mul_sub, MatOp.mul_smul, MatOp.mul_smul,
    MatOp.mul_one, whorlGap, map_smul, map_sub]
  have he : tint (fun _ => whorl i j y) = whorl i j y • 1 := sscalarOp_const _
  rw [he]
  unfold whorl tint
  module

theorem whorlGap_est (hw : Ev (0 < w)) (hξ : w ^ 2 * ‖ξ‖ ≲[b] 1)
    (i j) (x y : Hy S3) :
    ‖whorlGap w y ξ i j x‖ ≲[b] 1 * (1 + dist x y / w) := by
  simp only [whorlGap, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, whorl, ← Complex.ofReal_sub,
    norm_mul,
    Complex.norm_real]
  have hd : Ev (0 ≤ dist x y) := .of_forall dist_nonneg
  have hc : ‖ξ j‖ ≲[b] ‖ξ‖ := .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))
  aprice [hξ, hc, hd, hw, rot_lip i j x y]

theorem First.toothR_cost [BaseAPI] [TranslateAPI] (h : First b w y ξ u B)
    (hw : Ev (0 < w)) (hξ : w ^ 2 * ‖ξ‖ ≲[b] 1) (i) :
    OBall b 1 (toothR w (rightAt y ξ) i u) B := by
  simp only [toothR_eq, MatOp.sum_ap, MatOp.add_ap]
  refine (RBall.sum (fun j _ => RBall.add (r := 1 * B) ?_ ?_)).trans (by ugrow [])
  · have hm := h.mom (.inr j)
    have hf := h.fin.mono (fun hu => (cf_tooth w y ξ (.inr j)).ap hu)
    refine (cost_tint hf hm (.of_forall (whorl_cont i j)) ?_).congr
      (h.fin.mono fun hu => (MatOp.mul_ap_finSupp hu _ _).symm)
    intro x
    simp only [whorl, Complex.norm_real]
    aprice [rot_base i j x]
  · exact h.tint_cost (.of_forall (continuous_const.smul ((whorl_cont i j).sub continuous_const)))
      (fun x => whorlGap_est hw hξ i j x y)

/-! ## Approximating a translation -/

/-- Phase correction for an up-to-translation comparison. -/
def catchUp (c t : ℝ) : ℂ := Complex.exp (Complex.I * ↑((1 - t) * c))

theorem catch_norm (c t) : ‖catchUp c t‖ = 1 := by
  simp [catchUp, Complex.norm_exp]

theorem catch_deriv (c t) :
    HasDerivAt (catchUp c) (catchUp c t * (-(Complex.I * c))) t := by
  have g := (((hasDerivAt_id' t).const_sub 1).mul_const c).ofReal_comp.const_mul Complex.I
  unfold catchUp
  simpa only [neg_mul, one_mul, Complex.ofReal_neg, mul_neg] using g.cexp

theorem lifted_deriv {U : ℝ → Op} {N : Op}
    (h : ∀ u q t, HasDerivAt (fun s => U s u q) (U t (N u) q) t)
    (c u q t) :
    HasDerivAt (fun s => (catchUp c s • U s u) q)
      ((catchUp c t • U t ((N - (Complex.I * c) • 1) u)) q) t := by
  simp only [Pi.smul_apply, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap,
    map_sub, map_smul, Pi.sub_apply, smul_eq_mul]
  have g := (catch_deriv c t).mul (h u q t)
  convert! g using 1
  ring

def rev (M : Fin 3 → Op) (z η : V 3) : Op :=
  (∑ i, (z i : ℂ) • M i) - (Complex.I * ↑(z ⬝ᵥ η)) • 1

theorem rev_eq (M z η) {w : ℝ} (hw : w ≠ 0) :
    rev M z η = ∑ i,
      (Complex.I * (z i : ℂ) / (w : ℂ)) •
        ((w : ℂ) • ((-Complex.I) • M i - (η i : ℂ) • 1)) := by
  rw [rev, dotProduct, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul, div_mul_cancel₀ _ (by exact_mod_cast hw), smul_sub,
    smul_smul, smul_smul, Complex.ofReal_mul, mul_assoc]
  rw [mul_left_comm _ _ (-Complex.I), mul_neg, Complex.I_mul_I, neg_neg, mul_one,
    mul_assoc Complex.I]

theorem left_rev (z η : V 3) {w : ℝ} (hw : w ≠ 0) :
    (leftVel z : Op) - (Complex.I * ↑(z ⬝ᵥ η)) • 1 =
      ∑ i, (Complex.I * (z i : ℂ) / (w : ℂ)) • toothR w η i := by
  rw [leftVel]
  unfold toothR
  exact rev_eq _ _ _ hw

theorem right_rev (y : S3) (z η : V 3) {w : ℝ} (hw : w ≠ 0) :
    (rightVel z : Op) - (Complex.I * ↑(z ⬝ᵥ η)) • 1 =
      ∑ i, (Complex.I * (z i : ℂ) / (w : ℂ)) • tooth w y η (.inr i) := by
  rw [rightVel]
  simp_rw [tooth, rod]
  exact rev_eq _ _ _ hw

theorem cost_rev (w : Hy ℝ) (z : Hy (V 3)) (i) :
    ‖Complex.I * ↑(z i) / (w : ℂ)‖ ≲[b] ‖z‖ / w := by
  simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have hz : Ev (‖z i‖ ≤ ‖z‖) := .of_forall (norm_le_pi_norm ..)
  aprice [hz]

theorem cost_left [TranslateAPI] (hu : OBall b 1 u B) (x : Hy S3) :
    OBall b 1 (leftShift x u) B := by
  have h : OMB b 1 1 (leftShift (I := Unit) x) 1 := .of_mbd (.of_forall (mbd_leftShift_one _))
  simpa only [one_mul] using h.ap hu

theorem First.left [BaseAPI] [TranslateAPI] (h : First b w y ξ u B)
    (hw : Ev (0 < w)) (hξ : w ^ 2 * ‖ξ‖ ≲[b] 1) (z : Hy (V 3)) :
    OBall b 1 (leftShift (S3.exp z) u -
      Complex.exp (Complex.I * ↑(z ⬝ᵥ rightAt y ξ)) • u) (‖z‖ / w * B) := by
  have hm (i) := (h.toothR_cost hw hξ i).smul (cost_rev w z i)
  let c : Hy ℝ := z ⬝ᵥ rightAt y ξ
  have hv : OBall b 1 ((leftVel z - (Complex.I * c) • 1) u) (‖z‖ / w * B) := by
    refine (RBall.sum (t := Finset.univ) (fun i _ => hm i)).congr ?_
    filter_upwards [hw] with _ hw
    rw [left_rev z (rightAt y ξ) hw.ne', MatOp.sum_ap]
    simp only [MatOp.smul_ap]
  let U : Hy (ℝ → Op) := fun t => leftShift (S3.exp (t • z))
  refine (cost_mvt (fun t => catchUp c t • U t u)
    (fun t => catchUp c t • U t ((leftVel z - (Complex.I * c) • 1) u))
    ?_ ?_).congr ?_
  · exact .of_forall fun t q =>
      lifted_deriv (U := U) (fun v => deriv_leftShift_ap v z) c u q t
  · intro t _
    have hc : ‖catchUp c t‖ ≲[b] 1 := by simp_rw [catch_norm]; exact .refl _
    exact ((cost_left hv (S3.exp (t • z))).smul hc).trans (by ugrow [])
  · exact .of_forall (by
      intro _
      simp [c, U, catchUp, S3.exp_zero, leftShift_one, MatOp.one_ap])

/-! ## From kernel to operator estimates -/

structure Gathers (v : Line) (f : V 3 → Line) : Prop where
  int (i) : Integrable (fun z => f z i)
  val (i) : (∫ z, f z i) = v i

theorem Gathers.sub {v w f g} (h : Gathers v f) (k : Gathers w g) :
    Gathers (v - w) (fun z => f z - g z) where
  int i := (h.int i).sub (k.int i)
  val i := by
    simp only [Pi.sub_apply, integral_sub (h.int i) (k.int i), h.val, k.val]

theorem Rings.gathers {η f c} (h : Rings η f c) (u : Line) :
    Gathers (c • u) (fun z => (buzz η z * f z) • u) where
  int i := h.int.mul_const (u i)
  val i := by
    simp only [Pi.smul_apply, smul_eq_mul, integral_mul_const, h.integral]

def pluck [Period] (p : ℝ) (X : Op) (u : Line) (z : V 3) : Line :=
  tint (streak p X z) (leftShift (pace p z) u)

theorem Cab.gathers [Period] [BaseAPI] [KernelAPI] {X : Op}
    (h : Cab X) {u} (hu : FinSupp u) {p} (hp : 0 < p) : Gathers (X u) (pluck p X u) := by
  have e (z) : tint (streak p X z) = smatrixOp (fun x => stepKernel .space p X x z) := by
    rw [tint, sscalarOp_eq]
    congr 1
    funext x
    ext i j
    cases i; cases j
    rw [streak, tread_step]
    simp [scalarMat]
  constructor
  · intro i
    simp_rw [pluck, e]
    exact h.reg.integrable_step_apply (hu.fits _) hp _
  · intro i
    simp_rw [pluck, e]
    exact (h.reg.step_apply (hu.fits _) hp i).symm

theorem cost_gather (f : Hy (V 3 → Line)) (h : Ev (Gathers v f))
    (g : ∀ z : Hy (V 3), OBall b 1 (f z) (A * decay z 4)) :
    OBall b 1 v A :=
  (cost_integral decay_int g).congr (h.mono fun h => funext h.val)

theorem fin_left [TranslateAPI] (hu : Ev (FinSupp u)) (x : Hy S3) :
    Ev (FinSupp (leftShift x u)) :=
  hu.mono (fun hu => (colFin_leftShift _).ap hu)

variable [HPeriod] [BaseAPI] [KernelAPI] [TranslateAPI]
variable {p R : Hy ℝ} {X : Hy Op}

theorem streak_omb (hp : Ev (0 < p)) (hx : Ev (Cab X))
    (h : ∀ (z : Hy (V 3)) (x : Hy S3), ‖streak p X z x‖ ≲[b] A * decay z 4) :
    OMB b 1 1 X A := by
  refine RMB.of_test fun u hu gu => cost_gather (pluck p X u) ?_ (fun z => ?_)
  · filter_upwards [hp, hx, hu] with _ hp hx hu using hx.gathers hu hp
  · unfold pluck
    refine (cost_tint (fin_left hu _) (cost_left (.of_ball gu) _)
      (hx.mono (fun hx => hx.tread_cont p z)) (h z)).trans (by ugrow [])

theorem Supple.omb (hx : Supple p A X) (hp : Ev (0 < p)) : OMB .base 1 1 X A :=
  streak_omb hp hx.cab (fun z x => (hx.slick z 4).bound x)

variable {H : Hy Op} {a : Hy Silk}

theorem Shaped.tweak [SnapAPI]
    (h : Shaped p H a) (hx : Pic p p X a) (hc : Ev (Cab X)) (hp : Ev (1 ≤ p)) :
    OMB .base 1 1 (H - X) 1 :=
  streak_omb (p := p) (by aprice [hp]) (by
      filter_upwards [h.cab, hc] with _ hh hx using hh.sub hx)
    (fun z x => (h.gap hx hp 4 z x).trans (by ugrow []))

/-! ## Center estimate -/

abbrev chord (p : ℝ) (y : S3) (ξ : V 3) : V 3 := p⁻¹ • rightAt y ξ

omit [HPeriod] [KernelAPI] in
theorem First.paced (h : First b (rakeWidth p R) y ξ u B)
    (ht : Taut p R) (hξ : ‖ξ‖ ≲[b] p) (z : Hy (V 3)) :
    OBall b 1
      (leftShift (pace p z) u - buzz (chord p y ξ) z • u)
      (‖z‖ / drift p R * B) := by
  have eq (p y ξ z) : buzz (chord p y ξ) z =
      Complex.exp (Complex.I * ↑((-(p⁻¹ • z)) ⬝ᵥ rightAt y ξ)) := by
    rw [buzz_comm, plusExp, chord, dotProduct_neg, dotProduct_smul, neg_dotProduct, smul_dotProduct]
  simp only [pace, eq]
  refine (h.left (by aprice [ht]) (by aprice [ht, hξ]) _).trans ?_
  simp only [norm_neg, norm_smul]
  aprice []

/-- Kernel freezing on one vector; here X denotes a first commutator,
and f its frozen leading kernel, so the scales are drift and 1. -/
theorem single_freeze (hu : First b (rakeWidth p R) y ξ u B)
    (ht : Taut p R) (hξ : ‖ξ‖ ≲[b] p)
    {f : Hy (V 3 → ℂ)} {c : Hy ℂ}
    (hf : Ev (Rings (chord p y ξ) f c))
    (hc : Ev (Cab X))
    (hv : ∀ (z : Hy (V 3)) (x : Hy S3), ‖streak p X z x‖ ≲[b] drift p R * decay z 5)
    (hg : ∀ (z : Hy (V 3)) (x : Hy S3),
      ‖streak p X z x - f z‖ ≲[b] decay z 4 * (1 + dist x y / rakeWidth p R)) :
    OBall b 1 (X u - c • u) B := by
  refine cost_gather (fun z => pluck p X u z - (buzz (chord p y ξ) z * f z) • u)
    ?_ (fun z => ?_)
  · filter_upwards [ht.1, hf, hc, hu.fin] with _ hp hf hc hu
    exact (hc.gathers hu (zero_lt_one.trans_le hp)).sub (hf.gathers u)
  · let d : Hy ℂ := buzz (chord p y ξ) z
    let v : Hy Line := leftShift (pace p z) u - d • u
    have fv : Ev (FinSupp v) := hu.fin.mono
      fun hu => ((colFin_leftShift _).ap hu).sub (hu.smul _)
    have ht' : Ev (Continuous (streak p X z)) := hc.mono (fun hc => hc.tread_cont p z)
    have h₁ := cost_tint fv (hu.paced ht hξ z) ht' (hv z)
    have hd : ‖d‖ ≲[b] 1 := by unfold d; simp_rw [buzz_norm]; exact .refl _
    have h₂ := (hu.tint_cost (f := streak p X z - (fun _ => f z))
      (ht'.mono (fun h => h.sub continuous_const)) (hg z)).smul hd
    refine ((h₁.trans ?_).add (h₂.trans ?_)).congr (.of_forall ?_)
    · aprice []
    · ugrow []
    · intro _
      unfold v d pluck
      rw [map_sub, map_smul, map_sub tint, MatOp.sub_ap,
          show tint (fun _ => f z) = _ from sscalarOp_const _,
          MatOp.smul_ap, MatOp.one_ap, smul_sub, smul_smul]
      abel

theorem Shaped.freeze [SnapAPI] (h : Shaped p H a)
    (hu : First b (rakeWidth p R) y ξ u B)
    (ht : Taut p R) (hξ : ‖ξ‖ ≲[b] p) (j) :
    OBall b 1
      (beat p R H y ξ j u - anvil p R a j y (chord p y ξ) • u) B :=
  single_freeze hu ht hξ (h.spun.strike p R j y _)
    (h.single ht y ξ j).cab
    (fun z x => (((h.single ht y ξ j).slick z 5).bound x).mono (Budget.base_le b))
    (fun z x => (h.centered ht y ξ j z 4 x).mono (Budget.base_le b))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
