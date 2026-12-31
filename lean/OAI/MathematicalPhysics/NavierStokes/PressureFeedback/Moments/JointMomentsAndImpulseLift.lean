module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Calibrate
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColLinear
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.LocalNewtonPotentials
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery
import OAI.Analysis.AsymptoticField.Length


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField PressureFeedback Slot Ports Set Filter
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise Topology

/-!
## Joint cavity moments

Raw columns in physical space. Use the stock chart marker and a
window in normalized position concentrating at a standard cylinder
point. Each column well-samples all of a pair of regular / singular jet
spaces, and a full rank sample list lets us realize **exact**
measurements against these fields simultaneously.

This implements the cloak and sensor; the switched impulse correction
uses the very same calibration.
-/

section
variable [Scale]

variable {B δ : ℝ} {I : Set 𝓡} {w : 𝓡 → ℝ} {d : Prop} {Γ : Profile}
variable {χ ζ : AsymptoticVector3 → 𝓡}
variable {t : 𝓡} {x : AsymptoticVector3} {m n : ℕ}

/-! ### Normalized column and integrand -/

def kernel (χ : AsymptoticVector3 → 𝓡) (a : Cyl) (z : AsymptoticVector3) := χ (z - a.point)

def kernelTest (χ : AsymptoticVector3 → 𝓡) (j : PairJet m n) (a : Cell) (z : AsymptoticVector3) :=
  kernel χ a.1 z * jointField j z a.2

/-- Templates at normalized positions. -/
structure Template (δ : ℝ) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  jet (z) : JetBound (steps δ) f z 1

theorem Window.weight (h : Window B δ χ) (a) : Template δ (kernel χ a) := by
  refine ⟨h.reg.after (.sub .id (.const _)), fun z => ?_⟩
  unfold kernel; simp only [sub_eq_neg_add]
  exact JetBound.comp_affine _ (ContinuousLinearMap.id _ _) (h.jetNorm _) (fun _ => id)

section Field

variable [HarmCol] {j : PairJet m n}

theorem joint_reg (j : PairJet m n) : RegularOn (jointField j) {0}ᶜ :=
  (NearlyInternal.RegOn.ceval (RegularOn.const j.1) .id).add (reg_exterior j.2)

theorem joint_jet (hj : ‖j‖ ≤ 1) (hx : ‖x‖ = 1) :
    JetBound (steps 1) (jointField j) x 1 :=
  ((VJet.cjet_ceval_unit j.1 hx.le).add (VJet.cjet_couter_unit j.2 hx)).mono hj

theorem joint_lip {y} (hj : ‖j‖ ≤ 1) (hy : ‖y‖ = 1) (hx : ‖x - y‖ < 1) :
    ‖jointField j x - jointField j y‖ ≤ ‖x - y‖ := by
  have hu z (hz : z ∈ Metric.ball y 1) : ‖z‖ = 1 :=
    um_eq hy (by rw [← dist_eq_norm]; exact hz)
  have hc : Metric.ball y 1 ⊆ {0}ᶜ :=
    fun z hz => norm_pos_iff.mp ((hu z hz).symm ▸ one_pos)
  refine (((joint_reg j).mono hc).lip_unit Metric.isOpen_ball
    (fun _ ht => step_ball hx (col_unit_le ht)) (fun z hz => joint_jet hj (hu z hz))).trans_eq
    (mul_one _)

theorem Window.kernel_test (h : Window B δ χ) (hj : ‖j‖ ≤ 1) (a : Cell) :
    Template δ (kernelTest χ j a) := by
  have hw := h.weight a.1
  refine ⟨?_, fun z => ?_⟩
  · obtain ⟨f, hf, he⟩ := fill_hole (joint_reg j) one_pos
    refine (hw.reg.mul (hf.apply a.2)).congr fun z _ => ?_
    dsimp only [kernelTest]
    rcases eq_or_ne (kernel χ a.1 z) 0 with hz | hz
    · rw [hz, zero_mul, zero_mul]
    rw [(he z (by rw [sub_zero, h.at_unit hz])).self_of_nhds]
  by_cases hz : ‖z‖ = 1
  · exact ((hw.jet z).mul (((joint_jet hj hz).apply a.2).mono_set
      (fun _ hv => le_trans hv h.lt.le))).mono (by simp)
  refine ((JetBound.const 0).mono (by simp)).congr ?_
  filter_upwards [continuous_norm.continuousAt (compl_singleton_mem_nhds hz)] with y hy
  exact mul_eq_zero_of_left (by_contra fun hn => hy (h.at_unit hn)) _

end Field

variable [Params]

def jointTest [HarmCol] : Test (PairJet m n) AsymptoticVector3 :=
  fun p =>
    let z := position p.1 p.2
    (dotProductBilin 𝓡 𝓡).comp ((VJet.cevalL z).toLinearMap.coprod (VJet.couterL z).toLinearMap)

/-! ### Raw columns and sampling -/

def embed (Γ : Profile) (ζ f : AsymptoticVector3 → 𝓡) (p : TX) :=
  stock Γ ζ p * f (position p.1 p.2)

def weight (Γ : Profile) (ζ χ : AsymptoticVector3 → 𝓡) (a : Cyl) :=
  embed Γ ζ (kernel χ a)

def raw (Γ : Profile) (ζ χ : AsymptoticVector3 → 𝓡) (a : Cell) (p : TX) : AsymptoticVector3 :=
  weight Γ ζ χ a.1 p • asymptoticUnitVec a.2

structure Ready (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (Γ : Profile)
    (ζ : AsymptoticVector3 → 𝓡) (δ : ℝ) (χ : AsymptoticVector3 → 𝓡) :
      Prop extends Supply B I w d Γ ζ where
  cond : Conditions B I w
  win : Window B δ χ
  hits : ∀ t ∈ I, ∀ a : Cyl, ∃ b ∈ box, ‖position t (Γ (t, b)) - a.point‖ < δ

theorem ready (h : Stage B I w d Γ) : ∃ ζ δ χ, Ready B I w d Γ ζ δ χ := by
  obtain ⟨ζ, hs⟩ := exists_supply h.toPrices h.atlas
  obtain ⟨ε, he, hh⟩ := h.hits
  obtain ⟨δ, χ, hd, hw⟩ := window h.gt he
  refine ⟨ζ, δ, χ, hs, h.toConditions, hw, fun t ht a => ?_⟩
  obtain ⟨b, hb, hx⟩ := hh t ht a.1 a.2
  exact ⟨b, hb, hx.trans_lt hd⟩

namespace Ready

variable (h : Ready B I w d Γ ζ δ χ) {f : AsymptoticVector3 → 𝓡}
include h

theorem reach_embed (hx : embed Γ ζ f (t, x) ≠ 0) : x ∈ tube B⁻¹ Γ t :=
  tube_mono (by trop [h.gt]) (h.reach (left_ne_zero_of_mul hx))

theorem reach_raw {a} (hx : raw Γ ζ χ a (t, x) ≠ 0) : x ∈ tube B⁻¹ Γ t :=
  h.reach_embed (left_ne_zero_of_smul hx)

theorem support (ht : t ∈ I) (hx : B < ‖x‖) : embed Γ ζ f (t, x) = 0 :=
  by_contra fun hn => hx.not_ge (h.atlas.tube_bound h.gt ht (h.reach_embed hn))

variable [FarApart]

theorem film (hf : Template δ f) :
    Film I w d (resolution B) (embed Γ ζ f) (B ^ 10000) := by
  refine ⟨h.reg_stock.mul (hf.reg.after (regular_position.mono (subset_univ _))), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hb := h.gt
  rcases lt_or_ge B ‖x‖ with hx | hx
  · refine Charge.zero ?_ (by trop [hb])
    filter_upwards [continuous_fst.continuousAt (h.open_time.mem_nhds ht),
      continuous_snd.norm.continuousAt (lt_mem_nhds hx)] with y ht hx
    exact h.support ht hx

  have hu := h.unit (d := d) (X := AsymptoticVector3) ht
  have hs : Pay (sweep B w d t) (fun p => p.2) (t, x) B :=
    (hu.centered (x := (t, x))).snd.unshift hb.le hx
  have hi := position_pay h.cond ht hs
  refine ((h.pay_stock ht x).mul
    (hi.after (h.tiny ht) (hf.jet _) h.win.pos ?_ ?_)).mono ?_
  all_goals trop [hb, h.win.lower, h.win.lt]

theorem lump (hf : Template δ f) : Lump B I w d (embed Γ ζ f) where
  reg := (h.film hf).reg
  support _ ht _ := h.support ht
  pay _ ht x := (h.film hf).clock ht x (zero_resolution h.gt)

theorem mass (a) : Mass B I w d (weight Γ ζ χ a) := by
  refine (h.lump (h.win.weight a)).mass h.gt
    (fun _ ht x => mul_nonneg (h.nonneg ht x) (h.win.nonneg _)) ?_
  intro t ht
  obtain ⟨b, hb, hx⟩ := h.hits _ ht a
  refine ⟨Γ (t, b), fun y hy => ?_⟩
  have hd : ‖position t y - position t (Γ (t, b))‖ < δ :=
    (h.cond.position_diff ..).trans_lt (by trop [h.gt, h.win.lower, hy])
  have hw : ‖position t y - a.point‖ < δ := by
    rw [← sub_add_sub_cancel (position t y) (position t (Γ (t, b))) a.point]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hd hx)
  rw [embed, kernel, h.win.one hw, mul_one]
  exact h.lower ht ⟨b, hb, hy.le⟩

variable [HarmCol]

omit h [FarApart] in
theorem hit_joint (j : PairJet m n) (a : Cell) (p) :
    hit jointTest j (raw Γ ζ χ a) p =
      weight Γ ζ χ a.1 p * jointField j (position p.1 p.2) a.2 := by
  change jointField _ _ ⬝ᵥ raw _ _ _ _ _ = _
  simp [raw, asymptoticUnitVec]

omit [FarApart] in
theorem close {j : PairJet m n} (hj : ‖j‖ ≤ 1) (a : Cell) (p : TX) :
    ‖hit jointTest j (raw Γ ζ χ a) p -
      jointField j a.1.point a.2 • weight Γ ζ χ a.1 p‖ ≤
      δ * ‖weight Γ ζ χ a.1 p‖ := by
  rw [hit_joint, mul_comm, smul_eq_mul, ← sub_mul, norm_mul]
  rcases eq_or_ne (weight Γ ζ χ a.1 p) 0 with hx | hx
  · simp [hx]
  have hd := h.win.size (right_ne_zero_of_mul hx)
  exact mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm _ a.2).trans
      ((joint_lip hj a.1.norm_point (hd.trans_lt h.win.lt)).trans hd)) (norm_nonneg _)

theorem column (a) :
    Column B I w d (resolution B) jointTest (pairUnit (m := m) (n := n))
      (fun i => jointField (pairUnit i) a.1.point a.2) δ
      (raw Γ ζ χ a) (weight Γ ζ χ a.1) where
  mass := h.mass _
  profile := ((h.film (h.win.weight a.1)).smul (.const _)).mono (by simp [norm_asymptoticUnitVec])
  test i := by
    have he : hit jointTest (pairUnit i) (raw Γ ζ χ a)
        = embed Γ ζ (kernelTest χ (pairUnit i) a) := by
      ext
      rw [hit_joint, weight, embed, embed, kernelTest, mul_assoc]
    rw [he]
    exact h.lump (h.win.kernel_test (norm_pairUnit i) a)
  error i t _ x := h.close (norm_pairUnit i) _ (t, x)

end Ready

/-! ### Calibrated family -/

/-- A field's measurement against momentum. -/
def Pairing (f g : AsymptoticVector3 → AsymptoticVector3) (c : 𝓡) : Prop :=
  Spaceable (fun x => f x ⬝ᵥ g x) ∧ spaceIntegral (fun x => f x ⬝ᵥ g x) = c

abbrev Requests (m n : ℕ) := Requisition (PairJet m n)

structure Tuned (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (Γ : Profile)
    (F : Requests m n →ₗ[𝓡] Profile) : Prop where
  film q {A} : 0 ≤ A → (∀ k, ‖k‖ ≤ 1 → Pulse I w d (fun t => q t k) A) →
    Film I w d (resolution B) (F q) (B ^ 200000 * A)
  support q : ∀ t ∈ I, Function.support (fun x => F q (t, x)) ⊆ tube B⁻¹ Γ t
  regular q : ∀ t ∈ I, ∀ h : CJ m, Pairing (Slot.regField h) (fun x => F q (t, x))
    (q t (Nscl • Slot.down t h, 0))
  singular q : ∀ t ∈ I, ∀ j : CJ n, Pairing (Slot.singFieldR t j) (fun x => F q (t, x))
    (q t (0, Nscl • j))

theorem mean_of_test [HarmCol] {f : AsymptoticVector3 → AsymptoticVector3}
    {x v : AsymptoticVector3} (hf : Spaceable f)
    (ht : ∀ h : Jet, spaceIntegral (fun y => Slot.regField h y ⬝ᵥ f y) = Slot.regField h x ⬝ᵥ v) :
    spaceIntegral f = v := by
  ext i
  have h := ht (VJet.cconstant _ (asymptoticUnitVec i))
  simp [Slot.regField, asymptoticUnitVec] at h
  exact (spaceIntegral_clm hf (.proj i)).symm.trans h

variable [FarApart] [HarmTheory] [HarmFrame] [HarmShift] [HarmCol] [HarmColShift]

theorem tune (h : Stage B I w d Γ) (m n : ℕ) :
    ∃ F : Requests m n →ₗ[𝓡] Profile, Tuned B I w d Γ F := by
  obtain ⟨ζ, δ, χ, r⟩ := ready h
  obtain ⟨s, hm⟩ := frame_joint m n
  obtain ⟨F, hf⟩ := calibrate h.toPrices
    pair_span hm
    r.win.pos.le r.win.lt (fun i => r.column (s i))
  have hr q t (ht : t ∈ I) k :
      Pairing (fun x => jointField k (position t x)) (fun x => F q (t, x)) (q t k) :=
    hf.reads q t ht k
  refine ⟨F, fun q _ ha hq => hf.film q ha (fun i => hq _ (norm_pairUnit i)), ?_, ?_, ?_⟩
  · intro q t _ x hx
    contrapose! hx with hn
    obtain ⟨c, hc⟩ := hf.shape q (t, x)
    have hz i : raw Γ ζ χ (s i) (t, x) = 0 := by_contra fun hh => hn (r.reach_raw hh)
    simp [Function.mem_support, hc, hz]
  · intro q t ht j
    rw [funext (reg_eq j t)]
    simpa only [jointField, VJet.couter_zero, add_zero] using hr q t ht (Nscl • Slot.down t j, 0)
  · intro q t ht j
    rw [funext (sing_eq j t)]
    simpa only [jointField, VJet.ceval_zero, zero_add] using hr q t ht (0, Nscl • j)

/-! ### Cloak and sensor -/

/-- Ask for only a singular reading (second jet), via cavity address. -/
def cloakRequest : Jet →ₗ[𝓡] Requests Slot.highPort Slot.highPort :=
  LinearMap.pi fun _ => (address.flip.comp (LinearMap.snd ..)).flip

theorem cloak (h : Stage B I w d Γ) :
    ∃ C, IsCloak B I w d Γ C := by
  obtain ⟨F, hf⟩ := tune h Slot.highPort Slot.highPort
  let C := F.comp cloakRequest
  have hp b : Priced B I w d (C b) (bill B * ‖b‖) :=
    ((hf.film (cloakRequest b) (norm_nonneg b) (fun k hk =>
      (Budget.const _).mono (address_bound b ((norm_snd_le k).trans hk)))).mono
        (by trop [h.gt])).priced
  have hr b t (ht : t ∈ I) j :
      spaceIntegral (fun x => Slot.regField (d := Slot.highPort) j x ⬝ᵥ C b (t, x)) = 0 :=
    (hf.regular (cloakRequest b) t ht j).2.trans (map_zero (address b))
  refine ⟨C, hp, fun b => hf.support (cloakRequest b), ?_, hr,
    fun b t ht j => (hf.singular (cloakRequest b) t ht j).2.trans (address_nscl b j)⟩
  intro b t ht
  refine mean_of_test (x := 0) ⟨((hp b).slice ht).ni, B, ?_⟩ fun j =>
    (hr b t ht j).trans (dotProduct_zero _).symm
  exact fun x hx => by_contra fun hn => hx.not_ge
    (h.atlas.tube_bound h.gt ht (hf.support (cloakRequest b) t ht hn))

theorem sensor (h : Stage B I w False Γ) (L : Jet →L[𝓡] 𝓡) (hL : ‖L‖ ≤ 1) :
    ∃ f, IsSensor B I w Γ L f := by
  obtain ⟨F, hf⟩ := tune h Slot.highPort Slot.highPort
  let q : Requests Slot.highPort Slot.highPort :=
    fun _ => (Nscl⁻¹ • L.toLinearMap).comp (LinearMap.fst ..)
  refine ⟨F q, ?_, hf.support q, ?_, ?_⟩
  · refine ((hf.film q zero_le_one ?_).mono (by trop [h.gt])).priced
    intro k hk
    apply (Budget.const (Nscl⁻¹ • L k.1)).mono
    rw [norm_smul]
    refine ProductBound.le_one (by trop []) (norm_nonneg _) ((L.le_opNorm _).trans ?_)
    exact ProductBound.le_one hL (norm_nonneg _) ((norm_fst_le k).trans hk)
  · intro t ht j
    refine (hf.regular q t ht j).2.trans ?_
    change Nscl⁻¹ • L (Nscl • _) = _
    rw [map_smul, inv_smul_smul₀ Slot.Nscl_pos.ne']
  · intro t ht j
    exact (hf.singular q t ht j).2.trans (map_zero (Nscl⁻¹ • L.toLinearMap))

end

/-!
## Sampling identities through one derivative

Two different arguments:

* regular test: differentiate translation under the integral;
* singular test: impose silence one degree higher. This says Leray
  has one more vanishing derivative by the inward reading; hence
  Leray on *differentiated* momentum has the usual vanishing. Move
  derivative back onto singular test by parts.

Also: vacuum properties of tests.
-/

section
variable [Scale]

variable {m : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

theorem Source.pair {f : AsymptoticVector3 → AsymptoticVector3} (h : Source m) (hf : Regular f) :
    Source (fun x => f x ⬝ᵥ m x) where
  reg := hf.dot h.reg
  bounded := h.bounded.imp fun _ hb x hx => by simp only [hb x hx, dotProduct_zero]

theorem Source.ibp {f} (h : Source m) (hf : Regular f) (v) :
    spaceIntegral (fun x => dirDerivWithin univ v f x ⬝ᵥ m x) =
      -spaceIntegral (fun x => f x ⬝ᵥ dirDerivWithin univ v m x) := by
  rw [← add_eq_zero_iff_eq_neg,
    ← spaceIntegral_add (h.pair (hf.cd uniqueDiffOn_univ v)).space
      ((h.deriv v).pair hf).space]
  simp_rw [← (hf.regAt univ_mem).cdr.dirDerivWithin_dot (h.reg.regAt univ_mem).cdr]
  exact spaceIntegral_dirDerivWithin (h.pair hf).reg (h.pair hf).bounded v

section Vacuum

variable {U V : Set AsymptoticVector3} {f : AsymptoticVector3 → AsymptoticVector3}

private theorem shift (h : VJet.Vacuum f U) (a) (ha : MapsTo (a + ·) V U) :
    VJet.Vacuum (fun y => f (a + y)) V where
  regOn := h.regOn.comp ((RegularOn.const a).add .id) ha
  cdiv x hx := by simpa only [cdiv, dirDerivWithin_comp_add_left] using h.cdiv _ (ha hx)
  ccurl x hx := by simpa only [ccurl, dirDerivWithin_comp_add_left] using h.ccurl _ (ha hx)

theorem harmonic_dot (h : VJet.Vacuum f U) (hx : U ∈ 𝓝 x) (c : AsymptoticVector3) :
    clap univ (fun y => f y ⬝ᵥ c) x = 0 := by
  have hr := h.regOn.regAt hx
  have hl := hr.clap_vacuum <| eventually_of_mem hx fun y hy => ⟨h.cdiv y hy, h.ccurl y hy⟩
  exact (hr.clap_clm (dotBiLinear.flip c)).trans (by rw [hl, map_zero])

end Vacuum

variable [Params] {n : ℕ} {t : 𝓡}
section
variable [HarmCol] [HarmColShift]

theorem regular_vacuum (j : CJ n) : VJet.Vacuum (Slot.regField j) univ := by
  rw [show Slot.regField j = VJet.ceval (VJet.cscale Rc⁻¹ j) from
    funext fun x => (VJet.ceval_cscale ..).symm]
  exact ⟨VJet.regular_ceval_at_jetNorm _, fun _ _ => VJet.cdiv_ceval ..,
    fun _ _ => VJet.ccurl_ceval ..⟩

theorem singular_vacuum (t) (j : CJ n) : VJet.Vacuum (Slot.singFieldR t j) {Slot.center t}ᶜ := by
  let k := VJet.cscaleOut Slot.rStar⁻¹ (Nscl • j)
  have hk : VJet.Vacuum (VJet.couter k) {0}ᶜ :=
    ⟨reg_exterior _, fun _ => VJet.cdiv_couter k, fun _ => VJet.ccurl_couter k⟩
  have he y : Slot.singFieldR t j y = VJet.couter k (-Slot.center t + y) := by
    rw [sing_eq, position, sub_eq_neg_add,
      ← VJet.couter_cscaleOut _ (inv_pos.mpr Slot.rStar_pos)]
  rw [funext he]
  exact shift hk _ fun y hy => by simp only [← sub_eq_neg_add]; exact sub_ne_zero.mpr hy

/-! ### Regular derivative tests -/

theorem samples_regular {q c : AsymptoticVector3} (h : Source m)
    (ht : ∀ j : Jet, spaceIntegral (fun x => Slot.regField j x ⬝ᵥ m x) = Slot.regField j q ⬝ᵥ c) :
    SamplesRegular q c m := by
  refine ⟨mean_of_test h.space ht, ht, fun j v => ?_⟩
  let f := Slot.regField j
  have hf : Regular f := (regular_vacuum _).regOn
  let g a x := f (x + a) ⬝ᵥ m x
  have hg : RegularOn (fun p => g p.1 p.2) (univ ×ˢ univ) :=
    RegularOn.dot (hf.after (RegularOn.id.snd.add RegularOn.id.fst)) (h.reg.after RegularOn.id.snd)
  have he : (fun a => spaceIntegral (g a)) = fun a => f (q + a) ⬝ᵥ c := by
    funext a
    have eq x : f (x + a) = Slot.regField (VJet.ctranslate (Rc⁻¹ • a) j) x := by
      rw [Slot.regField, VJet.ceval_ctranslate, add_comm, ← smul_add]
      rfl
    simpa only [g, eq] using ht (VJet.ctranslate (Rc⁻¹ • a) j)
  have hs : UniformSupportOn (fun p => g p.1 p.2) univ :=
    h.bounded.imp fun _ hb a _ x hx => by simp [g, hb x hx]

  have hd x y : dirDerivWithin univ v (fun a => f (x + a) ⬝ᵥ y) 0 =
    dirDerivWithin univ v f x ⬝ᵥ y := by
    have hr : Regular (fun a => f (x + a)) := hf.after ((RegularOn.const _).add .id)
    rw [(hr.regAt univ_mem).cdr.dirDerivWithin_dot (RegularAt.const y).cdr,
      dirDerivWithin_comp_add_left, dirDerivWithin_const]
    simp
  have hz := RegOn.cds_spaceIntegral_open (f := g) hg hs isOpen_univ (mem_univ 0) [v]
  rw [he, cds_singleton, hd] at hz
  simp_rw [cds_singleton, g, hd] at hz
  exact hz.symm

end

/-! ### Singular derivative tests -/

def Quiet (n : ℕ) (t : 𝓡) (m : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ j : CJ n, spaceIntegral (fun x => Slot.singFieldR t j x ⬝ᵥ m x) = 0

/-- Momentum safely clear of the cavity. -/
structure Hollow (t : 𝓡) (m : AsymptoticVector3 → AsymptoticVector3) : Prop extends Source m where
  clear : ∀ x, m x ≠ 0 → ‖Slot.rStar‖ ≤ ‖x - Slot.center t‖

namespace Hollow

theorem void (h : Hollow t m) (hx : ‖x - Slot.center t‖ < ‖Slot.rStar‖) :
    m =ᶠ[𝓝 x] fun _ => 0 := by
  have hn := (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hx)
  exact hn.mono fun y hy => by_contra fun hh => (h.clear y hh).not_gt hy

theorem dirDerivWithin_hollow (h : Hollow t m) (v) : Hollow t (dirDerivWithin univ v m) := by
  exact ⟨h.deriv v, fun _ hn => le_of_not_gt fun hx => hn (cds_zero_near (h.void hx) [v])⟩

theorem vacuum [NearlyInternal.ColKernelTheory] (h : Hollow t m) :
    VJet.Vacuum (fun x => NearlyInternal.cLeray m (Slot.center t + x))
      (VJet.eball (Repinning.radius / Nscl)) := by
  have hv : VJet.Vacuum (NearlyInternal.cLeray m) {x | ‖x - Slot.center t‖ < ‖Slot.rStar‖} := by
    refine ⟨(NearlyInternal.cLeray_op.reg h.reg h.bounded).mono (subset_univ _),
      fun _ _ => congrFun (NearlyInternal.cdiv_cLeray h.reg h.bounded) _, fun x hx => ?_⟩
    rw [NearlyInternal.ccurl_cLeray h.reg h.bounded, ccurl_congr (h.void hx), ccurl_const]
  refine shift hv _ fun x hx => ?_
  have hx' : ‖x‖ ≤ ‖Repinning.radius / Nscl‖ :=
    (norm_clen x).symm.trans_le (norm_mono (clen_nonneg x) (le_of_lt hx))
  simpa only [mem_ofPred, add_sub_cancel_left] using hx'.trans_lt Repinning.inner_radius_lt

private theorem cin_iff [HarmMomentTheory] [HarmCol] (h : Hollow t m) :
    Quiet n t m ↔ VJet.cin n (Repinning.radius / Nscl) Slot.rStar
      (fun x => NearlyInternal.cLeray m (Slot.center t + x)) = 0 := by
  let q := VJet.cin n (Repinning.radius / Nscl) Slot.rStar
    (fun x => NearlyInternal.cLeray m (Slot.center t + x))
  have e (j : CJ n) : VJet.cform j q = 0 ↔
      spaceIntegral (fun x => Slot.singFieldR t j x ⬝ᵥ m x) = 0 := by
    rw [Repinning.inner_cform h.reg h.bounded h.clear,
      mul_eq_zero_iff_left (pow_ne_zero _ Slot.rStar_pos.ne'),
      mul_eq_zero_iff_left Slot.Nscl_pos.ne']
  change _ ↔ q = 0
  constructor
  · intro hh
    exact norm_le_zero_iff.mp (VJet.norm_le_of_cform fun p =>
      norm_le_zero_iff.mpr ((e _).mpr (hh _)))
  · exact fun hz j => (e j).mp (by rw [hz, map_zero])

def view (t : 𝓡) (m : AsymptoticVector3 → AsymptoticVector3)
    (x) := NearlyInternal.cLeray m (Slot.center t + Slot.rStar • x)

theorem view_dirDerivWithin [NearlyInternal.ColKernelTheory] (h : Hollow t m) (v) :
    view t (dirDerivWithin univ v m) = dirDerivWithin univ (Slot.rStar⁻¹ • v) (view t m) := by
  funext x
  unfold view
  rw [← NearlyInternal.cLeray_op.cd h.reg h.bounded]
  symm
  refine ((NearlyInternal.cLeray_op.reg h.reg h.bounded).regAt univ_mem |>.cdat v |>.comp ?_).eqn
  refine ((HasRegularDerivAlongAt.const _).add (.const_smul .id _)).of_eq ?_
  rw [zero_add, smul_inv_smul₀ Slot.rStar_pos.ne']

variable [HarmMomentTheory] [HarmCol] [NearlyInternal.ColKernelTheory] [HarmColRecovery]

/-- A precise equivalence; no truncation loss because silence is a
finite condition in either description. -/
theorem quiet_iff (h : Hollow t m) :
    Quiet n t m ↔ ∀ vs : List AsymptoticVector3, vs.length ≤ n → cds univ vs (view t m) 0 = 0 := by
  have hz (vs) : cds univ vs (VJet.ceval (d := n) 0) 0 = 0 := by
    rw [funext (VJet.ceval_zero n), cds_zero]
  rw [h.cin_iff]
  constructor
  · intro hh vs hv
    exact (VJet.cds_cin n Repinning.inner_radius_pos h.vacuum Slot.rStar hv).symm.trans
      (by rw [hh, hz])
  · intro hh
    exact VJet.ext_cds fun vs
      hv => (VJet.cds_cin n Repinning.inner_radius_pos h.vacuum Slot.rStar hv).trans
      ((hh vs hv).trans (hz vs).symm)

theorem silent (h : Hollow t m) (hq : Quiet (Slot.highPort + 1) t m) : Silent t m := by
  have hz := h.quiet_iff.mp hq
  refine ⟨h.quiet_iff.mpr (fun vs hv => hz vs (Nat.le_succ_of_le hv)), fun j v => ?_⟩
  have hd := h.dirDerivWithin_hollow v
  have hq' : Quiet Slot.highPort t (dirDerivWithin univ v m) := by
    refine hd.quiet_iff.mpr fun vs hv => ?_
    rw [h.view_dirDerivWithin, ← cds_singleton, ← cds_append]
    exact hz _ (by simpa)
  obtain ⟨f, hf, he⟩ := fill_singular t j
  have a x : dirDerivWithin univ v (Slot.singFieldR t j) x ⬝ᵥ m x =
    dirDerivWithin univ v f x ⬝ᵥ m x := by
    rcases eq_or_ne (m x) 0 with hx | hx
    · simp [hx]
    · exact congrArg (· ⬝ᵥ m x) (cds_congr_nhds (he x (h.clear x hx)).symm [v])
  have b x : f x ⬝ᵥ dirDerivWithin univ v m x =
    Slot.singFieldR t j x ⬝ᵥ dirDerivWithin univ v m x := by
    rcases eq_or_ne (dirDerivWithin univ v m x) 0 with hx | hx
    · simp [hx]
    · rw [(he x (hd.clear x hx)).self_of_nhds]
  simp_rw [a]
  rw [h.ibp hf]
  simp_rw [b]
  rw [hq', neg_zero]

end Hollow

end

/-!
## Impulse lift with switched cavity correction

* The basic mover is a mean-value bump, compact about the given
  reference. It exactly samples harmonic tests.
* From cavity onset (even through the collar) we have a negative
  singular corrector. This is just another call to `tune`.
* Turn on the corrector by the given trigger, on the overlap.
  Thus exact regular measurement and, where required, complete
  cancellation on singular tests (one degree higher).
-/

section
variable [Scale]

variable {B : ℝ} {I V : Set 𝓡} {w : 𝓡 → ℝ} {d : Prop} {Γ : Profile}
variable {p : 𝓡 → AsymptoticVector3} {g : 𝓡 → 𝓡}
variable {β : AsymptoticVector3 → 𝓡}
variable {t : 𝓡} {x : AsymptoticVector3}

section Pairing

variable {f m n : AsymptoticVector3 → AsymptoticVector3} {a b : 𝓡}

theorem Pairing.add (hm : Pairing f m a) (hn : Pairing f n b) :
    Pairing f (fun x => m x + n x) (a + b) := by
  simp only [Pairing, dotProduct_add]
  exact ⟨hm.1.add hn.1, by rw [spaceIntegral_add hm.1 hn.1, hm.2, hn.2]⟩

theorem Pairing.smul (hm : Pairing f m a) (s : 𝓡) :
    Pairing f (fun x => s • m x) (s • a) := by
  simp only [Pairing, dotProduct_smul]
  exact ⟨hm.1.smul_left (.const _), by rw [spaceIntegral_smul hm.1, hm.2]⟩

end Pairing

/-! ### Mean-value mover -/

open Metric

structure Spot (B : ℝ) (β : AsymptoticVector3 → 𝓡) : Prop where
  gt : 1 < B
  reg : Regular β
  support : Function.support β ⊆ steps B⁻¹
  jet (x : AsymptoticVector3) : JetBound (steps B⁻¹) β x (B ^ 3)
  evaluate {y s} : B⁻¹ < s → ∀ {f : AsymptoticVector3 → 𝓡}, RegularOn f (closedBall y s) →
    (∀ x ∈ ball y s, clap univ f x = 0) →
    Spaceable (fun x => β (x - y) • f x) ∧ spaceIntegral (fun x => β (x - y) • f x) = f y

theorem spot [NearlyInternal.ColKernelTheory] (hb : 1 < B) : ∃ β, Spot B β := by
  obtain ⟨k, hk⟩ := tail_exists (show 0 < B⁻¹ by trop [hb])
  refine ⟨(fun x => (Tail.pair k).bump (-x)), hb, hk.regular_bump.after RegularOn.id.neg, ?_, ?_, ?_⟩
  · exact fun x hx => le_of_not_gt fun hn => hx (hk.far_bump _ (by rwa [norm_neg]))
  · intro x
    have hj := hk.jet_bump (-x)
    rw [inv_inv] at hj
    let L := -ContinuousLinearMap.id 𝓡 AsymptoticVector3
    have hv y : 0 + L y = -y := zero_add _
    rw [← hv] at hj
    simpa only [hv] using hj.comp_affine (P := steps B⁻¹) 0 L (fun y hy =>
      show ‖-y‖ ≤ B⁻¹ by rwa [norm_neg])
  · intro y s hs f hf hz
    simp only [neg_sub, smul_eq_mul, mul_comm _ (f _)]
    exact hk.evaluate hs hf hz

namespace Spot

theorem bump (h : Spot B β) : IsBump B β := by
  have hb := h.gt
  refine ⟨h.reg, h.support, fun x =>
      ((h.jet x).mono_set (steps_sub (by trop [hb]))).mono (by trop [hb]), ?_, ?_⟩
  · intro x
    rcases le_or_gt ‖x‖ B⁻¹ with hx | hx
    · exact ((h.jet x).mono_set (steps_sub hx)).mono (by trop [hb])
    refine ((JetBound.const 0).mono (by trop [hb])).congr ?_
    exact (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy =>
      by_contra fun hn => (not_le_of_gt hy) (h.support hn)
  · obtain ⟨s, hs⟩ := exists_gt B⁻¹
    simpa using (h.evaluate (y := 0) hs (RegularOn.const 1) (fun _ _ => clap_const ..)).2

theorem pair (h : Spot B β) (c y : AsymptoticVector3) {f U s} (hf : VJet.Vacuum f U)
    (hs : B⁻¹ < s) (hu : closedBall y s ⊆ U) :
    Pairing f (fun x => β (x - y) • c) (f y ⬝ᵥ c) := by
  simp only [Pairing, dotProduct_smul]
  exact h.evaluate hs ((hf.regOn.mono hu).dot (.const c)) fun x hx =>
    harmonic_dot hf (mem_of_superset (isOpen_ball.mem_nhds hx) (ball_subset_closedBall.trans hu)) c

theorem film (h : Spot B β) (hB : Prices B I w) (hp : Pulse I w d p B) :
    Film I w d (resolution B) (fun q => β (q.2 - p q.1)) (B ^ 7) := by
  refine ⟨h.reg.after (RegularOn.id.snd.sub
    (hp.reg.comp RegularOn.id.fst (fun _ hx => hx.1))), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hi : Pay (sweep B w d t) (fun q => q.2 - p q.1 - x) (t, x) B := by
    simp_rw [sub_right_comm _ _ x]
    exact (((hB.unit (d := d) ht).centered (x := (t, x))).snd.sub
      (hp.pay t ht).extend).mono (max_le h.gt.le le_rfl)
  refine (hi.after_shift (hB.tiny ht) (h.jet _) ?_ ?_ ?_).mono ?_
  all_goals trop [h.gt]

end Spot

variable [Params]

/-! ### The singular correction -/

structure Correction (B : ℝ) (V : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop)
    (Γ : Profile) (p : 𝓡 → AsymptoticVector3) (C : AsymptoticVector3 →ₗ[𝓡] Profile) : Prop where
  film (c) : Film V w d (resolution B) (C c) (B ^ 300000 * ‖c‖)
  support (c) : ∀ t ∈ V, Function.support (fun x => C c (t, x)) ⊆ tube B⁻¹ Γ t
  regular (c) : ∀ t ∈ V, ∀ j : Jet, Pairing (Slot.regField j) (fun x => C c (t, x)) 0
  singular (c) : ∀ t ∈ V, ∀ j : CJ (Slot.highPort + 1),
    Pairing (Slot.singFieldR t j) (fun x => C c (t, x)) (-(Slot.singFieldR t j (p t) ⬝ᵥ c))

section Request
variable [HarmCol]

/-- Ask for only a singular reading, negating point sample at reference. -/
def mute (p : 𝓡 → AsymptoticVector3) :
    AsymptoticVector3 →ₗ[𝓡] Requests Slot.highPort (Slot.highPort + 1) :=
  LinearMap.pi fun t =>
    let read := (dotProductBilin 𝓡 𝓡).comp
      (VJet.couterL (position t (p t)) (d := Slot.highPort + 1)).toLinearMap;
    -(read.comp (LinearMap.snd ..)).flip

theorem correction [FarApart] [HarmTheory] [HarmFrame] [HarmShift] [HarmColShift]
    (h : Ramp B I V w d Γ p g) : ∃ C, Correction B V w d Γ p C := by
  obtain ⟨F, hf⟩ := tune h.stage Slot.highPort (Slot.highPort + 1)
  refine ⟨F.comp (mute p), ?_, fun c => hf.support (mute p c), ?_, ?_⟩
  · intro c
    have hb := h.prices.gt
    refine (hf.film (A := B ^ 4 * ‖c‖) _ (by positivity) ?_).mono (by trop [hb])
    intro j hj
    have hz := regular_position.after (.prod .id (h.reg_p.mono h.subset))
    have hr := (reg_exterior j.2).comp hz fun t ht =>
      norm_pos_iff.mp (one_pos.trans_le (h.clear t ht))
    refine ⟨(hr.dot (.const c)).neg, fun t ht => ?_⟩
    have hi := position_clock h.stage.toConditions ht (h.paid_p t (h.subset ht)).pay
    have ho := hi.after (h.stage.tick_tiny ht)
      (jet_exterior ((norm_snd_le j).trans hj) (h.clear t ht))
      one_pos (by trop [hb]) (by trop [hb])
    exact (ho.dotProduct (.const c)).neg.mono (by trop [hb])
  · intro c t ht j
    have hp := hf.regular (mute p c) t ht j
    have hz : mute p c t (Nscl • Slot.down t j, 0) = 0 := by simp [mute]
    rw [hz] at hp
    exact hp
  · intro c t ht j
    rw [sing_eq]
    exact hf.singular (mute p c) t ht j

end Request

/-! ### Turning on the correction -/

def liftProfile (β : AsymptoticVector3 → 𝓡) (p : 𝓡 → AsymptoticVector3)
    (g : 𝓡 → 𝓡) (C : AsymptoticVector3 →ₗ[𝓡] Profile) :
    AsymptoticVector3 →ₗ[𝓡] Profile where
  toFun c q := β (q.2 - p q.1) • c + gate (g q.1) • C c q
  map_add' _ _ := by funext q; simp; abel
  map_smul' a _ := by funext q; simp [smul_add, smul_comm _ a]

/-- The schedule together with mover and correction. -/
structure Hoist (B : ℝ) (I V : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop)
    (Γ : Profile) (p : 𝓡 → AsymptoticVector3) (g : 𝓡 → 𝓡)
    (β : AsymptoticVector3 → 𝓡) (C : AsymptoticVector3 →ₗ[𝓡] Profile) :
      Prop extends Ramp B I V w d Γ p g where
  seed : Spot B β
  corr : Correction B V w d Γ p C

namespace Hoist
variable {C : AsymptoticVector3 →ₗ[𝓡] Profile} (h : Hoist B I V w d Γ p g β C)
include h

theorem off (ht : t ∈ I) (hv : t ∉ V) : gate (g t) = 0 :=
  gate_zero (le_of_not_gt fun hn => hv (h.guard t ht ((by norm_num : (0 : 𝓡) < 3 / 4).trans hn)))

theorem support (c) (ht : t ∈ I) (hx : liftProfile β p g C c (t, x) ≠ 0) :
    ‖x - p t‖ ≤ B⁻¹ ∨ t ∈ V ∧ x ∈ tube B⁻¹ Γ t := by
  rcases ne_or_eq (β (x - p t)) 0 with hn | hn
  · exact Or.inl (h.seed.support hn)
  have he : gate (g t) • C c (t, x) ≠ 0 := by simpa [liftProfile, hn] using hx
  have hv : t ∈ V := by_contra fun hv => left_ne_zero_of_smul he (h.off ht hv)
  exact Or.inr ⟨hv, h.corr.support c t hv (right_ne_zero_of_smul he)⟩

theorem priced (c) : Priced B I w d (liftProfile β p g C c) (bill B * ‖c‖) := by
  have hb := h.prices.gt
  have hg : Guard (I ×ˢ univ) (V ×ˢ univ) (fun q : TX => g q.1) :=
    ⟨h.prices.open_time.prod isOpen_univ, h.reg_g.comp RegularOn.id.fst (fun _ hx => hx.1),
      fun q hx hn => ⟨h.guard _ hx.1 hn, trivial⟩⟩
  have hc := (h.pulse.shrink h.subset).extend.smul (h.corr.film c)
  have he := hg.budget (by trop [hb]) hc (fun q _ hn => by rw [gate_zero hn, zero_smul])
  have hp : Pulse I w d p B := ⟨h.reg_p, fun t ht => (h.paid_p t ht).pay⟩
  have hr := (h.seed.film h.prices hp).smul (.const c)
  exact ((hr.add he).mono (by trop [hb])).priced

theorem source (c) (ht : t ∈ I) : Source (fun x => liftProfile β p g C c (t, x)) :=
  ⟨(h.priced c).slice ht, h.bounded ht (fun _ => h.support c ht)⟩

variable [HarmCol] [HarmColShift]

theorem regular (c) (ht : t ∈ I) :
    SamplesRegular (p t) c (fun x => liftProfile β p g C c (t, x)) := by
  refine samples_regular (h.source c ht) fun j => ?_
  obtain ⟨_, hr⟩ := exists_gt B⁻¹
  have hs := h.seed.pair c (p t) (regular_vacuum j) hr (subset_univ _)
  by_cases hv : t ∈ V
  · have hm := (hs.add ((h.corr.regular c t hv j).smul (gate (g t)))).2
    rw [smul_zero, add_zero] at hm
    exact hm
  · have e x : liftProfile β p g C c (t, x) = β (x - p t) • c := by simp [liftProfile, h.off ht hv]
    simpa only [e] using hs.2

variable [FarApart] [HarmMomentTheory] [HarmColRecovery] [NearlyInternal.ColKernelTheory]

theorem silent (c) (ht : t ∈ I) (hg : 1 ≤ g t) :
    Silent t (fun x => liftProfile β p g C c (t, x)) := by
  have hv := h.guard t ht (one_pos.trans_le hg)
  have hh : Hollow t (fun x => liftProfile β p g C c (t, x)) :=
    ⟨h.source c ht, fun _ hx => h.clear_support hv (h.support c ht hx)⟩
  refine hh.silent (fun j => ?_)
  obtain ⟨s, hs, hs'⟩ := exists_between h.stage.small
  have hu : closedBall (p t) s ⊆ {Slot.center t}ᶜ := by
    rintro x hx (rfl : x = Slot.center t)
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hx
    exact (clear_iff.mp (h.clear t hv)).not_gt (hx.trans_lt hs')
  have hr := h.seed.pair c (p t) (singular_vacuum t j) hs hu
  have hm := (hr.add ((h.corr.singular c t hv j).smul (gate (g t)))).2
  exact hm.trans (by rw [gate_one (le_trans (by norm_num) hg), one_smul, add_neg_cancel])

theorem finish : IsLift B I V w d Γ p g β (liftProfile β p g C) where
  bump := h.seed.bump
  priced := h.priced
  support c _ ht _ := h.support c ht
  early _ _ _ hg _ := by simp [liftProfile, gate_zero (hg.trans (by norm_num))]
  regular c _ := h.regular c
  singular c _ := h.silent c

end Hoist

end

theorem momentAPI [NearlyInternal.ColKernelTheory] [HarmTheory] [HarmFrame] [HarmShift] [HarmCol]
    [HarmColShift] [HarmColRecovery] [HarmMomentTheory] : MomentAPI where
  cloak := cloak
  sensor := sensor
  impulse h := by
    obtain ⟨_, hs⟩ := spot h.prices.gt
    obtain ⟨_, hc⟩ := correction h
    exact ⟨_, _, Hoist.finish ⟨h, hs, hc⟩⟩

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
