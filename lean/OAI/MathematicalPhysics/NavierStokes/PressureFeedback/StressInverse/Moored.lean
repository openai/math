module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.MorningEstimate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.VerticalSmoothingByAverage


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Horizontal launch adjustment as a negative impulse

If the filtered vertical coefficient differs by the vertical derivative
of q, one can instead subtract the horizontal gradient of q. In this way
we preserve support in the marker (rather than disk). The resulting
homogeneously transported impulse decomposes into spills and a remainder.

The elementary trick: write a horizontal derivative as horizontal divergence
of a pair of other horizontal derivatives times a coordinate, so as not to
press q itself into service as a reservoir. Then the reservoirs still live
on the marker. A label derivative landing on a horizontal dual column is an
affordable through-dot remainder.
-/

section

variable [Scale] [p : Params]

namespace ProbeBudget
variable {d : ProbeBudget} {t : 𝓡} {z : ST}

namespace Climate
variable [HarmonicTransfer.FarApart]
variable (k : d.Climate)
include k

lemma theta_horizontal (w : d.Workday t) (j : Horiz) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.theta j) (d.tier.G * d.stretch t) := by
  simpa only [flare_h j.property, inv_inv] using k.theta_day w j

lemma theta_post_h (w : d.Workday t) (j : Horiz) :
    Post (d.L.day t) (1, 0) 1 (d.theta j) (d.tier.G ^ 2 * d.stretch t) := by
  simpa only [flare_h j.property, div_eq_mul_inv, inv_inv] using k.theta_post w j

variable (he : d.tier = .E)
include he

lemma anchored_theta_day (ht : t ∈ d.U) (i j : Horiz) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.anchored i (d.theta j)) (d.tier.G ^ 3) := by
  obtain ⟨a, b⟩ := k.wheel_bill ⟨ht, .inl he⟩
  have info := k.ok.day ht
  have R := LineExtensionBound.const (d.L.day t).sheet (d.coral t j)
  rw [k.norm_coral ht, flare_h j.property, inv_inv] at R
  rw [show d.theta j = fun z => _ from funext fun z => (wheel_coral t z j).symm]
  refine (((((b.matMul (k.wheel_anchored he ht i)).matMul b).neg.transpose).mulVec R).mono
    (by ratify d.tier [k.stretch_pos ht])).congr fun z hz => ?_
  have ha := (a.reg info.sheet).regAt (info.open_dom.mem_nhds hz)
  have hb := (b.reg info.sheet).regAt (info.open_dom.mem_nhds hz)
  have det : (d.wheel t z).det ≠ 0 := by
    rw [wheel, Geo.det_bar]
    exact k.frameLate_det hz.1
  rw [anchored, hb.transpose.cdr.dirDerivWithin_mulVec (RegularAt.const _).cdr, dirDerivWithin_const,
    Matrix.mulVec_zero, add_zero, hb.cdr.dirDerivWithin_transpose, ha.cdr.dirDerivWithin_matInv det]
  rfl

/-- A horizontal derivative of the horizontal dual column costs low,
even including dot on all days. -/
lemma anchored_theta_post (i j : Horiz) :
    Post d.L (1, 0) 1 (d.anchored i (d.theta j)) (d.tier.G ^ 4) := by
  have ar := k.theta_reg j
  have rt : RegularOn (d.anchored i (d.theta j)) d.D := by
    rw [k.anchored_simple (by simp [he])]
    exact ar.cds_univ k.ok.open_dom [_]
  refine (k.sent_days (δ := True) rt ?_).post trivial
  intro t ht
  have h := k.anchored_theta_day he ht i j
  refine Sent.make (k.ok.day ht).sheet (h.mono (by ratify d.tier [])) fun _ => ?_
  have a := k.effect_reg .advect
  have b := ((k.effect_anchored .advect ht (.inl he) i).loan.mulVec
    (k.theta_horizontal ⟨ht, .inl he⟩ j)).add (((k.effect_post .advect).loan.day t).mulVec h)
  refine (b.neg.mono (by ratify d.tier [k.stretch_pos ht])).congr fun z hz => ?_
  have ha := k.germ a hz.1
  have ht' := k.germ ar hz.1
  have e : Filter.EventuallyEq (nhds z) (MovingDomain.dot (d.theta j))
      (fun y => -(d.effect .advect y *ᵥ d.theta j y)) :=
    (k.ok.open_dom.eventually_mem hz.1).mono fun _ hy => k.dot_theta hy j
  rw [k.dot_anchored hz.1 ht' i, anchored, MovingDomain.dirDerivWithin_congr e,
    (ha.mulVec ht').cdr.dirDerivWithin_neg,
    ha.cdr.dirDerivWithin_mulVec ht'.cdr]
  rfl

/-- Template: an affordable negative impulse built from a horizontal
derivative of a very cheap scalar and a horizontal dual column. -/
lemma coupon (i j : Horiz) {v : ST → 𝓡}
    (hv : Post d.L (1, 0) 1 v (d.tier.G ^ 5)⁻¹) (hi : MovingDomain.Inside d.D d.K v) :
    d.Negative True univ 1 (fun z => Geo.dh i v z • d.theta j z) := by
  have hk : d.tier ≠ .K := by simp [he]
  have sup (w : Vec) : MovingDomain.Inside d.D d.K (fun z => v z • w z) :=
    hi.of_imp fun _ _ e => by rw [e, zero_smul]
  have b : d.Basin True univ (fun z => v z • d.theta j z) 1 := by
    refine k.basin ((hv.loan.reg k.sheet).smul (k.theta_reg j)) (sup _)
      (fun _ _ _ => trivial) (fun _ _ hn => (hn (.inl he)).elim) zero_le_one (fun t ht => ?_)
    exact (((hv.restrict (d.L.day_sub t)).smul (k.theta_post_h ⟨ht, .inl he⟩ j)).mono
      (by ratify he [k.stretch_pos ht])).sent
  have a : d.Negative True univ 1 (fun z => -(v z • d.anchored i (d.theta j) z)) := by
    have w := ((hv.smul (k.anchored_theta_post he i j)).neg.mono (B := 1) (by ratify he []))
    exact .soil ⟨w.loan.filed, k.starry hk, (sup _).neg⟩ (fun _ _ _ => trivial) w.sent
  refine ((Negative.wet b i).add a).congr fun z hz => ?_
  have e : MovingDomain.frame (d.axis i) z = 0 := by
    rw [k.axis_simple hk]
    ext l n
    rw [MovingDomain.frame_apply (RegularAt.const _), dirDerivWithin_const]
    rfl
  rw [Pi.add_apply, spill_smul (hv.germ hz) (k.germ (k.theta_reg j) hz), spill,
    e, Matrix.trace_zero, zero_smul, add_zero, add_neg_cancel_right, k.anchored_simple hk]

end Climate

/-- Through-disk setting and data for blade. The small loan for q and
support bound on its horizontal derivatives are used to price in
negative currency; the bounds below these (disk support and larger
allowance on vertical derivative) are needed only for the feedback
argument in the next section. -/
structure Thin (d : ProbeBudget) (I : Set 𝓡)
    (Δ : Set AsymptoticVector3) (r : Vec) (g : AsymptoticVector3 → 𝓡)
    (q : AsymptoticVector3 → 𝓡) : Prop extends d.East I Δ r g where
  label : ∀ z ∈ d.D, ‖z.2‖ ≤ d.tier.G
  loan : MovingDomain.LineExtensionBound (space d.tier.H (d.z d.launch)) q (summit / pRate)
  curl : Function.support (ccurl univ (vertical q)) ⊆ MovingDomain.fibre d.K d.launch
  disk : Function.support q ⊆ d.disk
  vert : ∀ x, ‖dirDerivWithin univ (asymptoticUnitVec 2) q x‖ ≤ summit

/-- Horizontal label derivative of q, as static scalar. -/
def stepQ (q : AsymptoticVector3 → 𝓡) (j : Fin 3)
    (z : ST) := dirDerivWithin univ (asymptoticUnitVec j) q z.2

abbrev fine := Real.exp (p.B 411)

/-- Homogeneous impulse with horizontal label covector. -/
def blade (d : ProbeBudget) (q : AsymptoticVector3 → 𝓡) (z : ST) :=
  ∑ j : Horiz, (-stepQ q j z) • d.theta j z

variable {I : Set 𝓡} {Δ : Set AsymptoticVector3} {r : Vec} {g q : AsymptoticVector3 → 𝓡}

namespace Thin
variable (h : d.Thin I Δ r g q)
include h

variable [HarmonicTransfer.FarApart]

lemma labels : MovingDomain.LineExtensionBound d.L.sheet Prod.snd d.tier.G := by
  refine LineExtensionBound.mk' (by ratify h.e []) NearlyInternalOn.id.snd fun {z v} r =>
    ((LineExtensionBound.const _ z.2).add (LineExtensionBound.fare_id.smul
      (LineExtensionBound.const _ v.2))).mono
      (max_le (h.label _ r.mem) ?_)
  rcases r.dir with (hv | hv) | rfl
  · rw [hv.1]; ratify h.e []
  · exact (one_mul _).trans_le (((cap_le d.tier.H_pos (h.k.z_lb (h.k.time r.mem))).mp
      (show ‖d.L.cap z.1 v.2‖ < 1 from hv.2).le).1.trans (by ratify h.e []))
  · change 1 * ‖(0 : AsymptoticVector3)‖ ≤ _
    ratify h.e []

omit [HarmonicTransfer.FarApart] in
lemma snd_maps : d.L.sheet.Maps (space d.tier.H (d.z d.launch)) Prod.snd := by
  refine ⟨NearlyInternalOn.id.snd, fun _ _ => trivial, fun {z v} r => ⟨v.2, ?_, fun _ _ => rfl⟩⟩
  rcases r.dir with (hv | hv) | rfl
  · exact .inr hv.1
  · exact .inl ((h.k.pet_eq h.nonK (h.k.time r.mem)).le hv.2)
  · exact .inr rfl

lemma step_lineExtensionBound (j : Horiz) :
    MovingDomain.LineExtensionBound d.L (stepQ q j) (summit / pRate * d.tier.H) :=
  ((space_dirDerivWithin h.loan (asymptoticUnitVec j)).comp h.snd_maps).mono
    (mul_le_mul_of_nonneg_left
      (h.k.horizontal_cap h.k.timing.start (by simp [asymptoticUnitVec, Pi.norm_single])
        (by simp [asymptoticUnitVec, Ne.symm j.property]))
      h.loan.nonneg)

omit [HarmonicTransfer.FarApart] in
lemma regular : Regular q := space_regular h.loan

omit [HarmonicTransfer.FarApart] in
lemma step_inside (j : Horiz) : MovingDomain.Inside d.D d.K (stepQ q j) := by
  intro z hz hn
  exact (h.k.fiber_K h.nonK (h.k.time hz)).ge
    ((support_ccurl_vertical h.regular).mp h.curl _ j.property hn)

def cell (q : AsymptoticVector3 → 𝓡) (i j : Horiz) (z : ST) := z.2 i * stepQ q j z

lemma cell_post (i j : Horiz) :
    Post d.L (1, 0) 1 (cell q i j) (d.tier.G ^ 5)⁻¹ := by
  have l : MovingDomain.LineExtensionBound d.L (cell q i j) (d.tier.G ^ 5)⁻¹ :=
    ((h.labels.apply _).mul (h.step_lineExtensionBound j)).mono (by ratify h.e [])
  refine Post.make h.k.sheet l
    (((LineExtensionBound.zero _).mono (by ratify h.e [])).congr fun _ hz => ?_)
  exact static_dot (h.k.germ (l.reg h.k.sheet) hz) fun _ => rfl

omit [HarmonicTransfer.FarApart] in
lemma cell_inside (i j : Horiz) : MovingDomain.Inside d.D d.K (cell q i j) :=
  (h.step_inside j).of_imp fun _ _ e => by rw [cell, e, mul_zero]

lemma cell_dh (hz : z ∈ d.D) (i j k : Horiz) :
    Geo.dh k (cell q i j) z =
      asymptoticUnitVec k.val i * stepQ q j z + z.2 i * dirDerivWithin univ (asymptoticUnitVec k)
        (dirDerivWithin univ (asymptoticUnitVec j) q) z.2 := by
  have r := (h.regular.regAt (x := z.2) Filter.univ_mem).cd (asymptoticUnitVec j)
  rw [Geo.dh, ← MovingDomain.dirDerivWithin_freeze ((h.cell_post i j).germ hz)]
  change dirDerivWithin univ _
    (fun x => x i.val * dirDerivWithin univ (asymptoticUnitVec j.val) q x) z.2 = _
  rw [(RegularAt.id.apply _).cdr.dirDerivWithin_mul r.cdr,
    RegularAt.id.cdr.dirDerivWithin_apply, dirDerivWithin_id uniqueDiffWithinAt_univ]
  rfl

lemma part_negative (j : Horiz) :
    d.Negative True univ 1 (fun z => (-stepQ q j z) • d.theta j z) := by
  obtain ⟨i, hij⟩ : ∃ i : Horiz, i.val ≠ j.val := by
    by_cases he : j.val = 0
    · exact ⟨⟨1, by decide⟩, by rw [he]; decide⟩
    · exact ⟨⟨0, by decide⟩, Ne.symm he⟩
  -- D_j(x_i D_i q) + D_i(-x_i D_j q)
  have a := h.k.coupon h.e j j (h.cell_post i i) (h.cell_inside i i)
  have b := h.k.coupon h.e i j (h.cell_post i j).neg (h.cell_inside i j).neg
  refine (a.add b).congr fun z hz => ?_
  have e : Geo.dh i (fun z => -cell q i j z) z = -Geo.dh i (cell q i j) z :=
    ((h.cell_post i j).germ hz).cdr.dirDerivWithin_neg _
  rw [Pi.add_apply]
  rw [← add_smul, e, h.cell_dh hz, h.cell_dh hz,
    show asymptoticUnitVec j.val i = 0 by simp [asymptoticUnitVec, hij],
    show asymptoticUnitVec i.val i = 1 by simp [asymptoticUnitVec], one_mul, zero_mul, zero_add,
    (h.regular.regAt Filter.univ_mem).dirDerivWithin_comm]
  congr 1
  abel

lemma negative : d.Negative True univ 1 (d.blade q) :=
  (Negative.sum zero_le_one Finset.univ h.part_negative).congr fun _ _ => by
    rw [Finset.sum_apply]
    rfl

lemma blade_day (ht : t ∈ d.U) :
    MovingDomain.LineExtensionBound (d.L.day t) (d.blade q) (d.stretch t / fine) := by
  have st := h.k.stretch_pos ht
  refine LineExtensionBound.sum (F := fun (j : Horiz) z => -stepQ q j z • d.theta j z)
    (by ratify h.e [st]) fun j _ => ?_
  exact (((h.step_lineExtensionBound j).neg.day t).smul
    (h.k.theta_horizontal ⟨ht, .inl h.e⟩ j)).mono (by ratify h.e [st])

end Thin

/-- Static blade covector. -/
def tang (q : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  vertical (dirDerivWithin univ (asymptoticUnitVec 2) q) x - cgrad univ q x

namespace Thin
variable (h : d.Thin I Δ r g q)

omit p in
lemma tang_sum (z : ST) :
    tang q z.2 = ∑ j : Horiz, (-stepQ q j z) • asymptoticUnitVec j.val := by
  ext i
  rw [tang, Pi.sub_apply, vertical, Finset.sum_apply]
  by_cases hi : i = 2
  · subst i
    rw [Finset.sum_eq_zero (fun j _ => by simp [asymptoticUnitVec, Ne.symm j.property])]
    simp [asymptoticUnitVec, cgrad]
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Horiz)]
    · simp [asymptoticUnitVec, hi, cgrad, stepQ]
    · intro j _ hj
      have hne : i ≠ j.val := fun e => hj (Subtype.ext e.symm)
      simp [asymptoticUnitVec, hne]
    · simp

include h

lemma blade_form (z : ST) : d.blade q z = (MovingDomain.frame d.Y z)⁻¹ᵀ *ᵥ tang q z.2 := by
  rw [tang_sum z, Matrix.mulVec_sum, blade]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Matrix.mulVec_smul, theta, h.k.frameLate_simple h.nonK]

lemma blade_oneForm (hz : z ∈ d.D) : MovingDomain.oneForm d.Y (d.blade q) z = tang q z.2 := by
  rw [MovingDomain.oneForm, h.blade_form, mulVec_invT _ (h.k.move.det _ hz).isUnit]

lemma tang_vanish {x} (hx : x ∉ MovingDomain.fibre d.K d.launch) : tang q x = 0 := by
  rw [tang_sum (d.launch, x)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : stepQ q j (d.launch, x) = 0 :=
    by_contra fun hn => hx ((support_ccurl_vertical h.regular).mp h.curl _ j.property hn)
  rw [e, neg_zero, zero_smul]

end Thin
end ProbeBudget

end

/-!
## Feedback from the adjusted horizontal launch

Through the pier, project on disk instead: up to a compact gradient we
can equally use the vertical representative, so projected velocity costs
a terminal price divided by depth squared. Against skew we gain another
inverse-depth factor. Directly from the horizontal representative we have
a very small bill on the unweighted scale. Interpolation (even just taking
the better of the two) puts the whole feedback on or below the inverse-square
scale. This is why the drive's unrestricted forward estimate applies here;
it wouldn't respond quite this simply to arbitrary launch adjustments.
-/

section

variable [Scale]

lemma leray_le_via_grad [NearlyInternal.ColKernelTheory]
    {f : AsymptoticVector3 → AsymptoticVector3} {u : AsymptoticVector3 → 𝓡} {B : ℝ}
    (fr : Regular f) (fc : BoundedSupport f) (ur : Regular u) (uc : BoundedSupport u)
    (hb : ∀ y, ‖f y + cgrad univ u y‖ ≤ B) (x) : ‖NearlyInternal.cLeray f x‖ ≤ B := by
  have g := ur.cgrad uniqueDiffOn_univ
  have b : BoundedSupport (f + cgrad univ u) := fc.add (uc.cgrad univ)
  have bound := NearlyInternal.cLeray_op.contraction (f := f + cgrad univ u) (fr.add g) b hb x
  rwa [NearlyInternal.cLeray_op.add fr g fc (uc.cgrad _),
    NearlyInternal.cLeray_cgrad ur uc, add_zero] at bound

namespace ProbeBudget

variable [p : Params]

variable {d : ProbeBudget} {I : Set 𝓡} {Δ : Set AsymptoticVector3}
  {r : Vec} {g : AsymptoticVector3 → 𝓡}
  {q : AsymptoticVector3 → 𝓡} {t : 𝓡}

namespace Thin
variable (h : d.Thin I Δ r g q)
include h

lemma modified (x : AsymptoticVector3) :
    d.blade q (t, x) + MovingDomain.gradAt (MovingDomain.freeze d.Y t) q x =
      dirDerivWithin univ (asymptoticUnitVec 2) q x • d.theta 2 (t, x) := by
  rw [h.blade_form, theta, h.k.frameLate_simple h.nonK]
  change _ + (MovingDomain.frame d.Y (t, x))⁻¹ᵀ *ᵥ cgrad univ q x = _
  rw [← Matrix.mulVec_add]
  change _ *ᵥ (tang q x + cgrad univ q x) = _
  rw [tang, sub_add_cancel, vertical, Matrix.mulVec_smul]

lemma modified_le [HarmonicTransfer.FarApart] (ht : t ∈ d.U ∩ I) {x} (hx : x ∈ Δ) :
    ‖d.blade q (t, x) + MovingDomain.gradAt (MovingDomain.freeze d.Y t) q x‖ ≤
      summit * d.tier.G / (d.depth t) ^ 2 := by
  have bound : ‖(d.wheel t (t, x))⁻¹‖ ≤ petty := by
    rw [h.k.wheel_E h.e]
    exact (h.cir.cheap _ ht.2 ht.1 _ hx).2.1
  rw [h.modified, norm_smul, ← wheel_coral t]
  have n := norm_mulVec_le (d.wheel t (t, x))⁻¹ᵀ (d.coral t 2)
  rw [Matrix.norm_transpose, h.k.norm_coral ht.1, flare_two, stretch_E h.e] at n
  ratify h.e [bound, h.pos ht.1, h.vert x, n]

variable [HarmonicTransfer.FarApart]

lemma ship : d.Ship (d.blade q) := h.negative.ship h.k

lemma projection [NearlyInternal.ColKernelTheory] (ht : t ∈ d.U ∩ I) (x) :
    ‖d.light (d.blade q) (t, x)‖ ≤ summit * d.tier.G / (d.depth t) ^ 2 := by
  have j := h.place ht.2
  have k := h.cir.inset
  have qi : MovingDomain.Inside Δ d.disk q := fun _ _ hn => h.disk hn
  have qr := h.regular.mono (subset_univ Δ)
  have bi : MovingDomain.Inside Δ (MovingDomain.fibre d.D t) (MovingDomain.freeze (d.blade q) t) := by
    intro y _ hn
    refine h.k.era_sub ht.1 (h.k.sub (?_ : y ∈ MovingDomain.fibre d.K d.launch))
    by_contra no
    apply hn
    change d.blade q (t, y) = _
    rw [h.blade_form, h.tang_vanish no, Matrix.mulVec_zero]
  rw [light_at]
  have boat := h.ship.boat h.k t
  refine leray_le_via_grad (boat.show_regular h.k) (boat.show_compact h.k)
    (j.regular_put k qr qi) (j.supp_put k qi) (fun y => ?_) _
  rw [h.showOnDisk ht bi, j.cgrad_put k qr qi]
  rw [← congrFun MovingDomain.put_add y]
  exact MovingDomain.put_norm_le (by ratify h.e [h.pos ht.1]) (fun _ => h.modified_le ht) y

variable [NearlyInternal.ColKernelTheory]

lemma feedback_bill :
    MovingDomain.LineExtensionBound d.L (d.actOn .feedback (d.blade q)) (d.tier.G / fine) := by
  refine h.k.lineExtensionBound_days (h.k.act_reg .feedback h.ship) fun _ ht =>
    ((h.k.skew_day ht).mulVec (h.ship.light_day h.k ht (h.blade_day ht))).mono ?_
  ratify h.e [h.k.stretch_pos ht]

lemma feedback_size {z} (hz : z ∈ d.D) :
    ‖d.actOn .feedback (d.blade q) z‖ ≤ 1 / (d.depth z.1) ^ 2 := by
  have ht := h.k.time hz
  have coarse := h.feedback_bill.bound hz
  have hp := h.pos ht
  by_cases he : z.1 ≤ d.pier
  · have sharp : ‖d.actOn .feedback (d.blade q) z‖ ≤
        (d.tier.G / d.depth z.1) * (summit * d.tier.G / (d.depth z.1) ^ 2) := by
      have pb := (h.k.skew_day ht).bound (h.k.ok.day_mem hz)
      rw [stretch_E h.e] at pb
      exact (norm_mulVec_le ..).trans
        (mul_le_mul pb (h.projection ⟨ht, h.cir.times ⟨ht, he⟩⟩ z.2)
          (norm_nonneg _) (le_trans (norm_nonneg _) pb))
    ratify h.e [hp, coarse, sharp]
  · ratify h.e [hp, coarse, h.depth.receipt _ ht (le_of_not_ge he)]

omit [NearlyInternal.ColKernelTheory] in
lemma blade_haul {z} (hz : z ∈ d.D) : MovingDomain.haul d.Y (d.blade q) z = 0 := by
  have a := h.k.germ h.k.move.reg_frame hz
  have b := h.k.germ (h.ship.reg h.k) hz
  have e : Filter.EventuallyEq (nhds z)
    (MovingDomain.oneForm d.Y (d.blade q)) (fun y => tang q y.2) :=
    (h.k.ok.open_dom.eventually_mem hz).mono fun _ hy => h.blade_oneForm hy
  apply h.k.move.eq_of_oneForm (n := fun _ => 0) hz
  rw [← h.k.move.dot_oneForm_haul b hz,
    show MovingDomain.oneForm d.Y (fun _ => 0) z = 0 from Matrix.mulVec_zero _]
  exact (MovingDomain.dirDerivWithin_congr e _).trans
    (static_dot ((a.transpose.mulVec b).congr e.symm) fun _ => rfl)

/-- Correct the blade by an affordable forward response to its feedback;
this solves the homogeneous impulse equation without changing launch. -/
lemma slip {χ} (tone : d.Tone χ) (drv : d.Driving χ) :
    ∃ i, d.Negative True univ (d.tier.rate 1) i ∧
      EqOn (d.winch χ i) 0 d.D ∧
      ∀ x ∈ d.era, MovingDomain.oneForm d.Y i (d.launch, x) = tang q x := by
  let a z := tint χ z • d.actOn .feedback (d.blade q) z
  have al : MovingDomain.LineExtensionBound d.L a 1 :=
    ((tone.tint_lineExtensionBound h.k).smul h.feedback_bill).mono (by ratify h.e [])
  have ai : d.Ship a :=
    ⟨al.filed, h.k.starry h.nonK, (h.k.act_inside .feedback h.ship.inside).smul _⟩
  have size (z) (hz : z ∈ d.D) : ‖a z‖ ≤ 1 / (d.depth z.1) ^ 2 := by
    rw [show a z = _ from rfl, norm_smul]
    exact (mul_le_mul_of_nonneg_right
      ((tone.tint_lineExtensionBound h.k).bound hz) (norm_nonneg _)).trans
      ((one_mul _).trans_le (h.feedback_size hz))
  obtain ⟨v, rider, zero, pay⟩ := drv.straight h.e ai al size
  rw [mul_one] at pay
  refine ⟨d.blade q + v, (h.negative.mono h.k (by ratify h.e [])).add
    (.soil rider.toShip (fun _ _ _ => trivial) pay.sent), fun z hz => ?_, fun x hx => ?_⟩
  · rw [h.k.winch_add h.ship rider.toShip hz, rider.winch_eq hz, winch, h.blade_haul hz]
    exact sub_add_cancel _ _
  · have vz : v (d.launch, x) = 0 := zero hx
    rw [MovingDomain.oneForm, Pi.add_apply, vz, add_zero]
    exact h.blade_oneForm hx

end Thin
end ProbeBudget

end

/-!
## The main impulse/datum sale

Given a stream plus feedback forcing from an incident, solve by the
drive, pay a negative price through one derivative, and launch with
affordable filtered vertical datum after including the circle velocity.
(Intended for incidents with zero curl; not added to velocity here.)
-/

section

variable [p : Params]

namespace Tier

/-- Working issuance prices interpolated between the rates 1–95 and diagnostic,
say indices 1 through 95. -/
abbrev mist (s : Tier) (i : ℚ) :=
  s.fee (308.1 + i / 125) (339.1 + i / 125) (542.1 + i / 125)

/-- Similarly between repin and closing price. -/
abbrev storm (s : Tier) (i : ℚ) :=
  s.fee (310.5 + i / 500) (341 + i / 500) (545 + i / 500)

end Tier

variable [Scale]

namespace ProbeBudget

variable (d : ProbeBudget)

/-- Measured velocity including circle velocity. -/
def beamV (X : 𝓡) (m : Vec) := d.light m + X • d.circleV

/-- The measured velocity matches an eligible vertical launch
(in particular they match in curl after covector pullback). -/
def Floats (X : 𝓡) (m : Vec) : Prop :=
  ∃ g, d.Height g 1 ∧ MovingDomain.Starts d.D d.Y (d.beamV X m) d.launch (vertical g)

variable {d} {X : 𝓡} {m : Vec}

variable [NearlyInternal.ColKernelTheory]

lemma Ship.strapped (h : d.Ship m) (k : d.Climate) (t) :
    MovingDomain.Starts d.D d.Y (d.light m) t
      (MovingDomain.freeze (MovingDomain.oneForm d.Y m) t) := by
  have a : MovingDomain.Starts d.D d.Y m t (MovingDomain.freeze (MovingDomain.oneForm d.Y m) t) :=
    Launch.self (k.move.place t) ((h.reg k).freeze t)
  obtain ⟨v, _, e⟩ := h.beam k
  exact Launch.of_curl a.place (v.reg.freeze t) a.reg_m
    fun _ hx => (e hx).trans (a.curl_eq hx)

lemma Ship.empty_float (h : d.Ship m) (k : d.Climate) (zero : d.Height 0 1)
    (hz : d.Unloaded m) : d.Floats 0 m := by
  refine ⟨_, zero, ?_⟩
  rw [beamV, zero_smul, add_zero]
  refine (h.strapped k d.launch).congr (fun _ _ => rfl) (fun _ _ => rfl) fun x hx => ?_
  change (0 : 𝓡) • asymptoticUnitVec _ = _ *ᵥ MovingDomain.freeze m d.launch x
  rw [hz hx, Pi.zero_apply, Matrix.mulVec_zero, zero_smul]

variable [HarmonicTransfer.FarApart]
  {I : Set 𝓡} {Δ : Set AsymptoticVector3} {r : Vec} {g : AsymptoticVector3 → 𝓡}
  {χ : 𝓡 → 𝓡}

namespace Morning
variable (h : d.Morning I Δ r g X m)
include h

/-- Smooth the total vertical launch; encode the discrepancy by a
correction potential q, whose horizontal derivatives are supported in
the marker. -/
lemma thin (drv : d.Driving χ)
    (label : ∀ z ∈ d.D, ‖z.2‖ ≤ d.tier.G) :
    ∃ P q, d.Height P 1 ∧ d.Thin I Δ r g q ∧
      ∀ x, vertical (d.peak g X m) x + tang q x + cgrad univ q x = vertical P x := by
  have b := h.peak_bill drv
  obtain ⟨P, q, f⟩ := filter_launch d.tier.H_pos
    (h.k.z_lb h.k.timing.start)
    (show d.tier.H ≤ pRate by ratify h.e []) b h.peak_curl
    (fun _ hx => h.cir.filter_disk _ (h.peak_support hx)) h.cir.filter_marker
  have bill : d.Height P 1 :=
    ⟨f.lineExtensionBound_p.mono (by ratify h.e []), f.support_p, f.curl_p, fun hn => (hn h.e).elim⟩
  refine ⟨P, q, bill, ⟨h.toEast, label, f.lineExtensionBound_q, f.curl_q, f.support_q, ?_⟩, ?_⟩
  · intro x
    rw [f.diff]
    beta_reduce
    ratify h.e [f.lineExtensionBound_p.bound (x := x) trivial, b.bound (x := x) trivial]
  intro x
  rw [add_assoc, tang, sub_add_cancel, vertical, vertical, vertical, ← add_smul, f.diff]
  simp

lemma supplement (drv : d.Driving χ) (tone : d.Tone χ)
    (label : ∀ z ∈ d.D, ‖z.2‖ ≤ d.tier.G) :
    ∃ i, d.Negative True univ (d.tier.rate 1) i ∧
      EqOn (d.winch χ i) 0 d.D ∧ d.Floats X (m + i) := by
  obtain ⟨P, q, hP, w, e⟩ := h.thin drv label
  obtain ⟨i, k, u, j⟩ := w.slip tone drv
  refine ⟨i, k, u, P, hP, ?_⟩
  have s : d.Ship (m + i) := h.ship.add (k.ship h.k)
  have v := (s.strapped h.k d.launch).add (h.cir.starts.smul X)
  have rq := w.regular
  have z := (Launch.zero v.place).datum
    ((rq.cgrad uniqueDiffOn_univ).mono (subset_univ _)) fun _ _ =>
      (rq.regAt Filter.univ_mem).ccurl_cgrad.trans (ccurl_const ..).symm
  refine (v.add z).congr (fun _ _ => rfl) (fun _ _ => (add_zero _).symm) fun x hx => ?_
  change _ = MovingDomain.oneForm d.Y (m + i) (_, x) + _ + _
  change (_, _) ∈ d.D at hx
  rw [← e, h.vertical_peak, MovingDomain.oneForm, indicator_of_mem hx, ← MovingDomain.oneForm,
    ← j x hx, add_right_comm (MovingDomain.oneForm d.Y m _)]
  rw [MovingDomain.oneForm, MovingDomain.oneForm,
    MovingDomain.oneForm, Pi.add_apply, Matrix.mulVec_add]

end Morning

variable [Driver] [HarmonicTransfer.Return.Baseline]

/-- Solve the momentum equation, paying negative price through one
time derivative, with affordable vertical launch. -/
lemma World.moor (w : d.World) (tone : d.Tone χ) {f v}
    (zero : d.Height 0 1) (hv : d.Blank v (d.tier.mist 25))
    (alpha : d.Alpha X 1) (stream : d.Stream X f (d.tier.mist 25)) :
    ∃ m, d.Negative True univ (d.tier.mist 35) m ∧
      d.Rider χ m (d.hitch χ v f) ∧ d.Floats X m := by
  have k := w.toClimate
  obtain ⟨n, cost, ride, fg⟩ := k.beat_stream tone hv stream
  have cn : d.Negative True univ (d.tier.mist 35) n := cost.mono k (by ratify d.tier [])
  have s := ride.toShip
  by_cases he : d.tier = .E
  case neg =>
    exact ⟨n, cn, ride, (alpha.zero he).symm ▸ s.empty_float k zero (fg.zero he)⟩
  obtain ⟨I, Δ, r, g, cir⟩ := w.circle he
  have morn : d.Morning I Δ r g X n := by
    refine ⟨⟨k, he, cir⟩, alpha, cn.mono k (by ratify he []), fg, fun z hz hp => ?_⟩
    rw [ride.eqn z hz, hitch, hv.through z hz hp, Matrix.mulVec_zero, smul_zero,
      tone.prefix_one k (k.time hz) hp, one_smul, add_zero, add_sub_cancel_right]
    refine (stream.weighted he z hz hp).trans ?_
    ratify he [(k.depth he).lo _ (k.time hz)]
  obtain ⟨i, ci, u, fl⟩ := morn.supplement (k.driving tone) tone
    (fun z hz => (w.look.label z hz).trans (by ratify he []))
  have j := cn.add (ci.mono k (by ratify he []))
  refine ⟨_, j, (j.ship k).to_rider ?_, fl⟩
  intro z hz
  rw [k.winch_add s (ci.ship k) hz, ride.winch_eq hz, u hz, Pi.zero_apply, add_zero]

end ProbeBudget

end

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
