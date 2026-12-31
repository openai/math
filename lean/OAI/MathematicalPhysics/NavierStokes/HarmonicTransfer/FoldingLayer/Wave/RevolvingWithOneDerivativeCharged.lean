module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Revolve
public import OAI.Analysis.AsymptoticField.StandardScale.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Layer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.PrimStatement
public import OAI.Analysis.AsymptoticField.Step
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Product
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic
import OAI.Analysis.AsymptoticField.StandardScale.Param

/-!
# Revolving with one derivative charged

A planar Lipschitz bound controls the Jacobian in 3D, up to
constant factors. Only one derivative of the original map occurs,
and all remaining factors are bounded (Limited) in the region of
interest away from the axis.

The mirrored fold path starts at identity and ends with two disjoint
copies (positive and negative) of the revolved endpoint. It is a
synthesis-ready request (`Mirror.draft`). Thus its inverse Jacobian
price at endpoint is bounded by the Lipschitz budget up to a constant;
we charge a log factor in `Mirror.cheap`.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer.Wave

open Analysis.AsymptoticField Set Filter Topology
open scoped Matrix.Norms.Elementwise
open scoped FastCol

variable [Scale]

namespace Price

open Revolve Meridian

lemma limited_project {x : AsymptoticVector3} : Limited (project x) ↔ Limited x := by
  unfold project area
  rw [limited_prod, limited_pi]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  rw [← and_assoc, and_congr_left_iff]
  intro _
  constructor
  · intro h; constructor <;> actrop [h]
  · rintro ⟨h, k⟩; actrop [h, k]

lemma near_limited (x : AsymptoticVector3) : ∀ᶠ y in 𝓝 x, Limited y ↔ Limited x := by
  filter_upwards [(limited_sub_eventually x).filter_mono (nhds_le_aNhd _)] with y u
  exact ⟨fun h => (sub_sub_cancel y x) ▸ h.sub u, fun h => (sub_add_cancel y x) ▸ u.add h⟩

variable {f b : Plane → Plane} {L : 𝓡}

def Lip (f : Plane → Plane) (L : 𝓡) :=
  ∀ x y, cmag (f x - f y) ≤ L * cmag (x - y)

private lemma lip_dirDerivWithin (hr : Regular f)
    (h : Lip f L) (p : Plane) {v : Plane} (hv : Limited v) :
    (dirDerivWithin univ v f p).1 ≼ₐ L ∧ (dirDerivWithin univ v f p).2 ≼ₐ L := by
  have d := hasDerivAt_dirDerivWithin_line (hr.regAt (x := p) univ_mem).diff v
  have hc : Continuous (cmag (X := Plane)) := by
    simp_rw [show (cmag (X := Plane)) = _ from funext cmag_prod, cmag_real]
    fun_prop
  have bound : cmag (dirDerivWithin univ v f p) ≤ L * cmag v := by
    refine le_of_tendsto (hc.continuousAt.tendsto.comp
      (hasDerivAt_iff_tendsto_slope_zero.mp d)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [Function.comp_apply, cmag_smul, zero_add, zero_smul, add_zero]
    refine (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)).trans ?_
    rw [add_sub_cancel_left, cmag_smul, mul_left_comm, ← mul_assoc _ |t|,
      ← abs_mul, inv_mul_cancel₀ ht', abs_one, one_mul]
  rw [cmag_prod, cmag_real, cmag_real, max_le_iff] at bound
  exact ⟨by actrop [bound.1, hv], by actrop [bound.2, hv]⟩

/-- Regular pair supported on the Limited part, away from the axis. -/
structure Roller (f b : Plane → Plane) : Prop extends IsPair f b where
  small {p} : f p ≠ p → Limited p ∧ 1 / 2 < p.1

namespace Roller

variable (h : Roller f b)
include h

lemma symm : Roller b f :=
  ⟨h.toIsPair.symm, fun {p} hp => h.small fun e => hp (by simpa only [e] using h.left p)⟩

lemma idle {x : AsymptoticVector3} (hx : ¬ Limited x) : lift f x = x :=
  h.toIsPair.idle (by_contra fun e => hx (limited_project.mp (h.small e).1))

lemma limited {p : Plane} (hp : Limited p) : Limited (f p) := by
  by_cases he : b (f p) = f p
  · rwa [← he, h.left]
  exact (h.symm.small he).1

lemma lift_limited {x : AsymptoticVector3} (hx : Limited x) : Limited (lift f x) := by
  rw [← limited_project, h.toIsPair.project_lift]
  exact h.limited (limited_project.mpr hx)

private lemma away {p : Plane} (hp : 1 / 2 ≤ p.1) : 1 / 2 ≤ (f p).1 := by
  by_cases he : b (f p) = f p
  · rwa [← he, h.left]
  exact (h.symm.small he).2.le

private lemma d_root (hl : Lip f L) (hL : 1 ≼ₐ L)
    {p v : Plane} (hp : Limited p) (ha : 1 / 2 ≤ p.1) (hv : Limited v) :
    root f p ≼ₐ 1 ∧ dirDerivWithin univ v (root f) p ≼ₐ L := by
  have e := h.toIsPair.area_eq p
  rw [← h.toIsPair.sq_root] at e
  constructor
  · actrop [e, ha, (h.limited hp).fst]
  · actrop [hL, hp.fst, ha, (h.limited hp).fst, h.away ha,
      e, hv.fst, h.toIsPair.dirDerivWithin_fst p v,
      (lip_dirDerivWithin h.reg hl p hv).1]

lemma price_dirDerivWithin (hl : Lip f L) (hL : 1 ≼ₐ L)
    {v : AsymptoticVector3} (hv : Limited v) (x : AsymptoticVector3) (i) :
    dirDerivWithin univ v (lift f) x i ≼ₐ L := by
  by_cases hx : Limited x ∧ 1 / 2 ≤ (project x).1
  · have hp := limited_project.mpr hx.1
    have hw : Limited ((dArea x v, v 2) : Plane) :=
      limited_prod.mpr ⟨((hx.1.apply 0).mul (hv.apply 0)).add
        ((hx.1.apply 1).mul (hv.apply 1)), hv.apply 2⟩
    have rt := h.d_root hl hL hp hx.2 hw
    have bd (j) := Arch.add (Arch.mul_unit_right rt.2 (limited_real.mp (hx.1.apply j)))
      (Arch.trans (Arch.mul_unit_right rt.1 (limited_real.mp (hv.apply j))) hL)
    rw [h.toIsPair.dirDerivWithin_lift]
    fin_cases i
    · exact bd 0
    · exact bd 1
    · exact (lip_dirDerivWithin h.reg hl _ hw).2
  · have e : lift f =ᶠ[𝓝 x] id := by
      by_cases hb : Limited x
      · have ha : (project x).1 < 1 / 2 := not_le.mp fun hh => hx ⟨hb, hh⟩
        filter_upwards [(regular_project.fst.regAt univ_mem).diff.continuousAt.eventually
          (gt_mem_nhds ha)] with y hy
        exact h.toIsPair.idle (by_contra fun hn => (h.small hn).2.not_gt hy)
      filter_upwards [near_limited x] with y hy
      exact h.idle (mt hy.mp hb)
    rw [dirDerivWithin_univ, e.fderiv.self_of_nhds, fderiv_id]
    exact Arch.trans (limited_real.mp (hv.apply i)) hL

lemma price (hl : Lip f L) (hL : 1 ≼ₐ L) (x : AsymptoticVector3) :
    cmag (jacobianWithin univ (lift f) x) ≼ₐ L := by
  let M : Fin 3 → AsymptoticVector3 := jacobianWithin univ (lift f) x
  change cmag M ≼ₐ L
  obtain ⟨i, e⟩ := cmag_pi_max M
  obtain ⟨j, d⟩ := cmag_pi_max (M i)
  rw [e, d, cmag_real]
  unfold M
  rw [jacobianWithin_apply]
  refine Arch.abs (h.price_dirDerivWithin hl hL ?_ x i)
  simp [asymptoticUnitVec, Pi.single_apply]
  intro k
  split <;> simp

end Roller
end Price

namespace Mirror

open Revolve Meridian Price

private abbrev box {X : Type} [Norm X] := {v : X | ‖v‖ ≤ 1}

private lemma little_length {x : AsymptoticVector3} (hx : Limited x) : clen x < clogN := by
  actrop [limited_cmag.mpr hx, clen_le_two_mul_cmag x]

def pole : AsymptoticVector3 := clogN • asymptoticUnitVec 2

/-- Shift used for mirroring. -/
def z (t : 𝓡) : AsymptoticVector3 := cramp (1 / 10) (1 / 2) t • pole

private lemma length_pole : clen pole = clogN := by
  rw [pole, clen_smul, abs_of_pos clogN_pos]
  simp [clen, asymptoticUnitVec]

private lemma regular_z : Regular z := (cramp.reg _ _).smul (.const _)

private lemma z_before {t} (ht : t ≤ 1 / 10) : z t = 0 := by
  rw [z, cramp.left one_half_pos ht, zero_smul]

private lemma z_after {t} (ht : 9 / 10 ≤ t) : z t = pole := by
  rw [z, cramp.right one_half_pos (le_trans (by norm_num) ht), one_smul]

private lemma z_far_sub {x : AsymptoticVector3} (hx : Limited x) : ¬ Limited (x - z 1) := by
  intro h
  have length := little_length (hx.sub h)
  rw [sub_sub_cancel, z_after (by norm_num), length_pole] at length
  exact lt_irrefl _ length

private lemma length_z (t) : clen (z t) ≤ clogN := by
  rw [z, clen_smul, length_pole, cramp, abs_of_nonneg (cstep_nonneg _)]
  exact mul_le_of_le_one_left clogN_pos.le (cstep_le_one _)

private lemma jet_z (t) : JetBound box z t 1 :=
  ((cramp.jetNorm (by rw [one_div, norm_inv, norm_ofNat_col, inv_one])).smul (JetBound.const _)).mono
    (by rw [one_mul, ← norm_clen, length_pole, norm_clogN])

private lemma jacobianWithin_shift (f : AsymptoticVector3 → AsymptoticVector3) (x a) :
    jacobianWithin univ (fun y => a + f (y - a)) x = jacobianWithin univ f (x - a) := by
  simp only [sub_eq_add_neg, jacobianWithin_const_add, jacobianWithin_comp_add_right]

/-! ### The mirrored path -/

def cap : 𝓡 := 2 * clogN

lemma one_cap : 1 ≤ cap := one_le_mul_of_one_le_of_one_le one_le_two one_lt_clogN.le

/-- Commute the revolved map and shift. -/
def road (r : Route) (i t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  z t + lift (r.back i) (lift (r.walk i) x - z t)

def rear (r : Route) (i t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  lift (r.back i) (z t + lift (r.walk i) (x - z t))

variable {r : Route} {i : 𝓡}

section
variable (h : r.Leg i)
include h

lemma roller : Roller (r.walk i) (r.back i) := by
  have l : Function.LeftInverse (r.back i) (r.walk i) :=
    Function.leftInverse_invFun h.walk_bij.injective
  have ax {p : Plane} (hp : p.1 = 0) : r.walk i p = p :=
    by_contra fun e => (one_half_pos.trans (h.walk_small e).2).ne' hp
  refine ⟨⟨h.walk_regular, h.back_regular, l, Function.rightInverse_invFun h.walk_bij.surjective,
    fun hp => by rwa [ax hp], ?_, ?_, h.walk_jac⟩, h.walk_small⟩
  · intro p hp
    rwa [show r.back i p = p from by simpa only [ax hp] using l p]
  · exact fun hp => by_contra fun e => hp.not_ge (h.walk_small e).1.norm

private lemma support (t) {x} (hx : cap < clen x) : road r i t x = x := by
  rw [cap, two_mul] at hx
  have hw : ¬ Limited x :=
    fun h => hx.not_ge ((little_length h).le.trans (le_add_of_nonneg_right clogN_pos.le))
  have hb : ¬ Limited (x - z t) := by
    intro h
    have le := (clen_add_le (x - z t) (z t)).trans
      (add_le_add (little_length h).le (length_z t))
    rw [sub_add_cancel] at le
    exact hx.not_ge le
  rw [road, (roller h).idle hw, (roller h).symm.idle hb, add_sub_cancel]

private lemma jets {p} (hp : ‖p‖ ≤ 1) :
    PositiveOrderJetBound box (Function.uncurry (road r i)) p box ∧
    PositiveOrderJetBound box (Function.uncurry (rear r i)) p box := by
  have pair := (roller h).toIsPair
  have idj := (JetBound.id (P := box) hp (fun _ h => h)).toOffset
  have a := ((jet_z _).comp idj.fst.toMap).toOffset
  have f x := (pair.jet_lift h.walk_jet h.back_jet x).toOffset zero_le_one
  have b x := (pair.symm.jet_lift h.back_jet h.walk_jet x).toOffset zero_le_one
  have one : max (1 : ℝ) 1 ≤ 1 := by simp
  constructor
  · have m := ((((f _).comp idj.snd.toMap).sub a).mono one).toMap
    exact ((a.add ((b _).comp m)).mono one).toMap
  · have m := ((idj.snd.sub a).mono one).toMap
    exact ((b _).comp ((a.add ((f _).comp m)).mono one).toMap).toMap

lemma draft : AsymptoticSynthesis.Draft cap (road r i) (rear r i) := by
  have pair := (roller h).toIsPair
  have a : Regular (fun p : 𝓡 × AsymptoticVector3 => z p.1) := regular_z.after RegularOn.id.fst
  have f := pair.regular_lift
  have b := pair.symm.regular_lift
  have cap_ok : ‖cap‖ ≤ 1 := by rw [cap, norm_mul, norm_ofNat_col, norm_clogN, mul_one]
  refine ⟨cap_ok, a.add (b.after ((f.after RegularOn.id.snd).sub a)),
    b.after (a.add (f.after (RegularOn.id.snd.sub a))), ?_, ?_, ?_, fun t => support h t, ?_, ?_,
    fun hp => (jets h hp).1, fun hp => (jets h hp).2⟩
  · intro t x
    rw [rear, road, add_sub_cancel_left, pair.symm.left_lift, add_sub_cancel, pair.left_lift]
  · intro t x
    rw [road, rear, pair.symm.left_lift, add_sub_cancel_left, pair.left_lift, add_sub_cancel]
  · intro t x
    refine det_jacobianWithin_comp_one (f := fun y => z t + lift (r.back i) (y - z t)) ?_
      (pair.det_lift x)
    rw [jacobianWithin_shift, pair.symm.det_lift]
  · intro t ht
    funext x
    rw [road, z_before ht, sub_zero, pair.left_lift, zero_add, id_eq]
  · intro t ht
    funext x
    rw [road, road, z_after ht, z_after (by norm_num)]

lemma on_limited {x} (hx : Limited x) : road r i 1 x = lift (r.walk i) x := by
  rw [road, (roller h).symm.idle (z_far_sub ((roller h).lift_limited hx)), add_sub_cancel]

private lemma far {x} (hx : ¬ Limited x) :
    rear r i 1 x = z 1 + lift (r.walk i) (x - z 1) := by
  apply (roller h).symm.idle
  intro hy
  have e := (roller h).symm.idle (z_far_sub hy)
  rw [add_sub_cancel_left, (roller h).toIsPair.left_lift] at e
  rw [← e, add_sub_cancel] at hy
  exact hx hy

lemma cheap {L} (hL : 1 ≤ L) (wf : Lip (r.walk i) L) (wb : Lip (r.back i) L) (x : AsymptoticVector3) :
    cmag (jacobianWithin univ (rear r i 1) x) ≤ clogN * L / 100 := by
  suffices bd : cmag (jacobianWithin univ (rear r i 1) x) ≼ₐ L by
    actrop [bd, hL]
  have high := Arch.of_le zero_le_one hL
  by_cases hx : Limited x
  · have e : rear r i 1 =ᶠ[𝓝 x] lift (r.back i) := by
      filter_upwards [near_limited x] with y hy
      rw [rear, (roller h).idle (z_far_sub (hy.mpr hx)), add_sub_cancel]
    rw [jacobianWithin_congr e]
    exact (roller h).symm.price wb high x
  · have e : rear r i 1 =ᶠ[𝓝 x] fun y => z 1 + lift (r.walk i) (y - z 1) := by
      filter_upwards [near_limited x] with y hy
      exact far h (mt hy.mp hx)
    rw [jacobianWithin_congr e, jacobianWithin_shift]
    exact (roller h).price wf high _

end

private lemma positive (hi : r.At i) (y) : 0 ≤ (r.Y i y).1 :=
  one_half_pos.le.trans (hi.Y_right y).le

lemma site_project (hi : r.At i) (x) : project (r.place i x) = r.Y i (foot x) :=
  Prod.ext (area_polar _ _ (positive hi _)) rfl

lemma site_limited (hi : r.At i) (x) : Limited (r.place i x) := by
  rw [← limited_project, site_project hi]
  exact hi.Y_small _

lemma finish (hi : r.At i) (h : r.Leg i) {x} (hx : 1 ≤ r.level i x) :
    road r i 1 (r.place i x) = r.place (i + 1) (r.fwd i x) := by
  rw [on_limited h (site_limited hi x)]
  have hp (p q : Plane) (e : r.walk i p = q) (hpos : 0 ≤ p.1) (θ) :
      lift (r.walk i) (revolve p θ) = revolve q θ := by
    rw [← e]
    exact (roller h).toIsPair.polar_lift p.2 _ hpos
  rw [Route.place, Route.place, Route.fwd, foot_cyl, cyl_1]
  exact hp _ _ (h.walk_Y ((hi.score_iff (by constructor <;> norm_num)).mp hx)) (positive hi _) _

lemma ni (h : r.Good) :
    NearlyInternalOn (fun p : 𝓡 × 𝓡 × AsymptoticVector3 => road r p.1 p.2.1 p.2.2) (r.steps ×ˢ univ) ∧
    NearlyInternalOn (fun p : 𝓡 × 𝓡 × AsymptoticVector3 => rear r p.1 p.2.1 p.2.2)
      (r.steps ×ˢ univ) := by
  let s := r.steps ×ˢ (univ : Set (𝓡 × AsymptoticVector3))
  have a : NearlyInternalOn (fun p => z p.2.1) s := regular_z.ni.after NearlyInternalOn.id.snd.fst
  have x : NearlyInternalOn (fun p => p.2.2) s := NearlyInternalOn.id.snd.snd
  have nf := ni_lift (F := r.walk) (A := 1) zero_lt_one h.walk_ni
    (fun _ hi => (h.step hi).walk_regular) (fun _ hi => (h.step hi).walk_jet)
  have nb := ni_lift (F := r.back) (A := 1) zero_lt_one h.back_ni
    (fun _ hi => (h.step hi).back_regular) (fun _ hi => (h.step hi).back_jet)
  have f {g : _ → AsymptoticVector3} (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun p => lift (r.walk p.1) (g p)) s :=
    without_expected_type nf.comp (NearlyInternalOn.id.fst.prod hg) (fun _ hp => ⟨hp.1, trivial⟩)
  have b {g : _ → AsymptoticVector3} (hg : NearlyInternalOn g s) :
    NearlyInternalOn (fun p => lift (r.back p.1) (g p)) s :=
    without_expected_type nb.comp (NearlyInternalOn.id.fst.prod hg) (fun _ hp => ⟨hp.1, trivial⟩)
  unfold road rear
  exact ⟨a.add (b ((f x).sub a)), b (a.add (f (x.sub a)))⟩

end Mirror
end HarmonicTransfer.FoldingLayer.Wave

end

end OAI.MathematicalPhysics.NavierStokes
