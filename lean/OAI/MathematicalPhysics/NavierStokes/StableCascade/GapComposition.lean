module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.GeometricInputsToInteriorEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ManeuversOfGapAndReserveReturns
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.JetScale
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Length

/-!
# Gap composition and the exterior minus window

The early slot user commands on the cavity workspace.
Dock, Minus and Sail dictate this pulse before the actuator loop;
after commissioning we can read each command exactly.

Then, for the §A18 argument, build the exterior tether during
Minus with cheap *two*-jet bounds.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade

open Analysis.AsymptoticField StableCascade TwoRegionControl Set Metric
open scoped FastCol
open Guard

namespace NominalLaunch

/-- Exterior glide through the expensive command; cheap on either side. -/
public class Receipt [Scale] [Params] [Early] : Prop where
  glide : Guard.Glide (fun t => VJet.ceval (Early.base.gap t)) Guard.sSpan ‖Guard.sRad‖
  cheap : ∀ t ∉ Set.Ioo Guard.sStart Guard.sEnd, ‖Early.base.gap t‖ ≤ TwoRegionControl.e 170

end NominalLaunch

namespace PacketTravel

open NominalLaunch

/-! ## Gap playback -/

public section

open Transfer

section

variable [Scale] [Params]

class Chapters [Gap] [Passage] [Minus] : Prop where
  dock : EqOn Gap.pulse Passage.dock.wave (Icc tGap Guard.sStart)
  minus : EqOn Gap.pulse Minus.wave Guard.sSpan
  sail : EqOn Gap.pulse Passage.sail.wave (Icc Guard.sEnd tLoad)
  cheap : ∀ t ∉ Ioo Guard.sStart Guard.sEnd, ‖Gap.pulse t‖ ≤ e 170

end

theorem gap_step :
    WStep (FarApart GoodPassage GoodMinus) (Gap GapReady : Chapters) := by
  filter_upwards
  intros
  have dock_time := Guard.gap_lt_sStart.le
  have minus_time := Guard.sStart_lt_sEnd.le
  have sail_time := Guard.sEnd_lt_load.le
  let G : Gap := ⟨(Passage.dock.wave + Passage.sail.wave) + Minus.wave⟩
  have D := GoodPassage.dock.active
  have M := GoodMinus.active
  have S := GoodPassage.sail.active
  have DS := (D.widen le_rfl (minus_time.trans sail_time)).add
    (S.widen (dock_time.trans minus_time) le_rfl)
  refine ⟨G, ⟨(DS.weaken (by tfast)).add (M.mono dock_time sail_time (by tfast))⟩, ?_⟩
  have eq (t) : Gap.pulse t = (Passage.dock.wave t + Passage.sail.wave t) + Minus.wave t :=
    rfl
  constructor
  · intro t ht
    rw [eq, M.before ht.2, S.before (ht.2.trans minus_time), add_zero, add_zero]
  · intro t ht
    rw [eq, D.after ht.1, S.before ht.2, add_zero, zero_add]
  · intro t ht
    rw [eq, M.after ht.1, D.after (minus_time.trans ht.1), zero_add, add_zero]
  · intro t h
    rw [eq, M.eq_zero h, add_zero]
    exact (DS.norm_le t).trans (by tfast)

theorem works_step :
    WStep (Playback Fits Chapters) (PassageWorks : MinusWorks) := by
  filter_upwards
  intros
  have dock_time := Guard.gap_lt_sStart.le
  have minus_time := Guard.sStart_lt_sEnd.le
  have sail_time := Guard.sEnd_lt_load.le
  have match_gap {b a} (hb : Breeze b) (ha : a ∈ anchorBox)
      {t} (ht : t ∈ Icc tGap tLoad) :
      command (Commission.rule.respond b a) t = VJet.ceval (Gap.pulse t) := by
    rw [Playback.gap hb ha ht, Fits.gap]
  refine ⟨⟨fun hb ha t ht => ?_, fun hb ha t ht => ?_⟩, ⟨fun hb ha t ht => ?_⟩⟩
  · rw [match_gap hb ha ⟨ht.1, ht.2.trans (minus_time.trans sail_time)⟩, Chapters.dock ht]
  · rw [match_gap hb ha ⟨(dock_time.trans minus_time).trans ht.1, ht.2⟩, Chapters.sail ht]
  · rw [match_gap hb ha ⟨dock_time.trans ht.1, ht.2.trans sail_time⟩, Chapters.minus ht]

end


open AsymptoticSynthesis Function Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Derivative bill of a jet through two orders. -/
private structure Two (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (B : ℝ) : Prop where
  reg : RegularAt f x
  first v : ‖dirDerivWithin univ v f x‖ ≤ B * ‖v‖
  second v w : ‖dirDerivWithin univ v (dirDerivWithin univ w f) x‖ ≤ B * ‖v‖ * ‖w‖

private theorem price {f : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3} {r a B}
    (h : JetBound (closedBall 0 r) f x a)
    (hr : 0 < r) (b : a / r ≤ B) (b' : a / r / r ≤ B) :
    Two f x B where
  reg := h.reg
  first v := (h.dirDerivWithin_ball hr v).norm.trans <|
    (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  second v w := by
    calc
      _ ≤ _ := ((h.dirDerivWithin_ball hr w).dirDerivWithin_ball hr v).norm
      _ = a / r / r * ‖v‖ * ‖w‖ := by ring
      _ ≤ _ := by gcongr

private theorem Two.add {f g : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3} {a b}
    (hf : Two f x a) (hg : Two g x b) (hab : a ≤ b) : Two (f + g) x b where
  reg := hf.reg.add hg.reg
  first v := by
    rw [show f + g = (fun z => f z + g z) from rfl, hf.reg.cdr.dirDerivWithin_add hg.reg.cdr]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((hf.first v).trans (by gcongr)) (hg.first v))
  second v w := by
    change ‖cds univ [v, w] (fun z => f z + g z) x‖ ≤ _
    rw [hf.reg.cdr.cds_add hg.reg.cdr]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((hf.second v w).trans (by gcongr)) (hg.second v w))

private theorem twist_axial {k : 𝓡} {x : AsymptoticVector3}
    (h : RegularAt (twist k) x) (v) :
    dirDerivWithin univ v (twist k) x 2 = v 2 := by
  rw [← h.cdr.dirDerivWithin_apply]
  change dirDerivWithin univ v (fun y => (fun z => z) y 2) x = _
  rw [(RegularAt.id (p := x)).cdr.dirDerivWithin_apply, dirDerivWithin_id_univ]

section
variable [Params] [FarApart] {wave : Program.Wave 2} {m : Travel}

private theorem forward (cert : Main.Frilled Guard.sStart Guard.sEnd wave m)
    (t : 𝓡) {x} (hx : x ∈ Main.fringe) :
    Two (m.f t) x (e 190) ∧
    ∀ v, ‖dirDerivWithin univ v (m.f t) x 2 - v 2‖ ≤ (e 160)⁻¹ * ‖v‖ := by
  obtain ⟨k, h⟩ := cert.twist t
  have diff := price (B := (e 160)⁻¹) (h x hx).2 (by tfast) (by tfast) (by tfast)
  have ref := price (B := e 190) (h x hx).1 (by tfast) (by tfast) (by tfast)
  rw [← sub_add_cancel (m.f t) (twist k)]
  refine ⟨diff.add ref (by tfast), fun v => ?_⟩
  have law := diff.reg.cdr.dirDerivWithin_add ref.reg.cdr v
  change dirDerivWithin univ v (_ - _ + twist k) x = _ at law
  rw [law, Pi.add_apply, twist_axial ref.reg, add_sub_cancel_right]
  exact (norm_le_pi_norm _ _).trans (diff.first v)

end

section inverse
variable {f b : AsymptoticVector3 → AsymptoticVector3}

/-- A determinant-one forward Jacobian controls directions also from below. -/
private theorem Two.co {x P} (h : Two f x P)
    (det : (jacobianWithin univ f x).det = 1) (v) :
    ‖v‖ ≤ P ^ 2 * ‖dirDerivWithin univ v f x‖ := by
  rw [← jacobianWithin_mulVec]
  refine norm_le_mulVec (by rw [det, norm_one])
    (norm_matrix_le_iff_asymptoticUnitVec.mpr fun j => ?_) v
  rw [jacobianWithin_mulVec]
  simpa only [norm_asymptoticUnitVec, mul_one] using h.first (asymptoticUnitVec j)

variable (F : ∀ x, RegularAt f x) (B : ∀ x, RegularAt b x) (r : RightInverse b f)

include F B r

private theorem inv_dirDerivWithin (x v) :
    dirDerivWithin univ (dirDerivWithin univ v b x) f (b x) = v := by
  rw [← (F _).cdr.dirDerivWithin_after (B x).cdr, show
    (fun y => f (b y)) = (fun y => y) from funext r,
    dirDerivWithin_id_univ]

private theorem inv_second (x v w) :
    dirDerivWithin univ (dirDerivWithin univ v (dirDerivWithin univ w b) x) f (b x) =
      -dirDerivWithin univ (dirDerivWithin univ v b x)
        (dirDerivWithin univ (dirDerivWithin univ w b x) f) (b x) := by
  -- Differentiate the identity Df(b(·)) · Db(·) · w = w.
  have eq : (fun y => cdir f (b y, dirDerivWithin univ w b y)) = (fun _ => w) :=
    funext fun y => inv_dirDerivWithin F B r y w
  rw [(F _).dirDerivWithin_comm]
  apply eq_neg_of_add_eq_zero_right
  have h : dirDerivWithin univ v (fun y => cdir f (b y, dirDerivWithin univ w b y)) x =
    0 := by rw [eq, dirDerivWithin_const]
  rw [((F _).cdir _).cdr.dirDerivWithin_after (f := fun y => (b y, dirDerivWithin univ w b y))
      ((B x).prod ((B x).cd w)).cdr,
    (B x).cdr.dirDerivWithin_prod ((B x).cd w).cdr, dirDerivWithin_cdir (F _)] at h
  exact h

private theorem inverse_bill {x P Q} (hp : 0 ≤ P) (hp2 : P ^ 2 ≤ Q) (hp7 : P ^ 7 ≤ Q)
    (h : Two f (b x) P) (det : (jacobianWithin univ f (b x)).det = 1) :
    Two b x Q := by
  have cheap (v) : ‖dirDerivWithin univ v b x‖ ≤ P ^ 2 * ‖v‖ := by
    have k := h.co det (dirDerivWithin univ v b x)
    rwa [inv_dirDerivWithin F B r] at k
  refine ⟨B _, fun v => (cheap v).trans (by gcongr), fun v w => ?_⟩
  apply (h.co det _).trans
  rw [inv_second F B r, norm_neg]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.second _ _) (sq_nonneg _)
    _ ≤ P ^ 2 * (P * (P ^ 2 * ‖v‖) * (P ^ 2 * ‖w‖)) := by
      gcongr <;> exact cheap _
    _ = P ^ 7 * ‖v‖ * ‖w‖ := by ring
    _ ≤ _ := by gcongr

end inverse

private theorem slice_regular {f : Guard.Wind} (h : Regular (uncurry f)) (t x) : RegularAt (f t) x :=
  (h.atPoint (x := (t, x))).holdLeft

section tether
variable [Params] {m : Travel} {wave : Program.Wave 2}
variable (cert : Main.Frilled Guard.sStart Guard.sEnd wave m)

include cert

private theorem radial (t x) :
    ‖clen (m.b t x) - clen x‖ ≤ (e 145.75)⁻¹ := by
  have h := cert.radial t (m.b t x)
  rwa [cert.right_inv t x, norm_sub_rev] at h

private theorem advect (t x) :
    dirDerivWithin univ (1, m.v t x) (uncurry m.b) (t, x) = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, m.f t y = x := ⟨_, cert.right_inv t x⟩
  have k := hasDerivAt_dirDerivWithin_comp cert.regular_b.atPoint.diff
    ((hasDerivAt_id' t).prodMk (cert.ode t y))
  have e : (fun s => uncurry m.b (s, m.f s y)) = fun _ => y := funext fun s => cert.left_inv s y
  rw [e] at k
  exact k.unique (hasDerivAt_const ..)

variable [FarApart]

private abbrev domain := Guard.glideDomain Guard.sSpan ‖Guard.sRad‖

private theorem radius {t x} (hx : (t, x) ∈ domain) : ‖m.b t x‖ = ‖x‖ := by
  have gap := (radial cert t x).trans_lt (show (e 145.75)⁻¹ < ‖Guard.sRad‖ by tfast)
  rw [← norm_clen, ← norm_clen x, ← norm_neg (clen x)]
  apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
  rw [← sub_eq_add_neg, norm_neg, norm_clen x]
  exact gap.trans_le (hx.2.1.trans (le_max_right ..))

omit cert in
private theorem margin {t x} (hx : (t, x) ∈ domain) :
    ‖rSide‖ < ‖x‖ ∧ ‖x‖ < e 219.1 :=
  ⟨lt_of_lt_of_le (by tfast) hx.2.1, hx.2.2.trans_lt (by tfast)⟩

private theorem preimage {t x} (hx : (t, x) ∈ domain) :
    m.b t x ∈ Main.fringe := by
  change ‖rSide‖ < _ ∧ _ ≤ _
  rw [radius cert hx]
  exact ⟨(margin hx).1, (margin hx).2.le⟩

omit [FarApart] in
private theorem right_dirDerivWithin (t x v) :
    dirDerivWithin univ (dirDerivWithin univ v (m.b t) x) (m.f t) (m.b t x) = v :=
  inv_dirDerivWithin (slice_regular cert.regular_f t)
    (slice_regular cert.regular_b t) (cert.right_inv t) x v

private theorem bill {t x} (hx : (t, x) ∈ domain) :
    Two (m.b t) x (Guard.logCost 168) :=
  inverse_bill (slice_regular cert.regular_f t) (slice_regular cert.regular_b t)
    (cert.right_inv t) (by tfast) (by tfast) (by tfast)
    (forward cert t (preimage cert hx)).1 (cert.det t _)

private theorem axial {t x} (hx : (t, x) ∈ domain) (v) :
    ‖dirDerivWithin univ v (m.b t) x 2 - v 2‖ ≤ (Guard.logCost 170)⁻¹ * ‖v‖ := by
  have ax := (forward cert t (preimage cert hx)).2 (dirDerivWithin univ v (m.b t) x)
  rw [right_dirDerivWithin cert, norm_sub_rev] at ax
  calc
    _ ≤ _ := ax
    _ ≤ _ := mul_le_mul_of_nonneg_left ((bill cert hx).first v) (by tfast)
    _ ≤ _ := by rw [← mul_assoc]; gcongr; tfast

variable {u : Guard.Wind}
variable (eqn : ∀ t ∈ Guard.sSpan, u t = VJet.ceval (wave t))

include eqn

private theorem agree {t x} (hx : (t, x) ∈ domain) :
    u t =ᶠ[𝓝 x] m.v t := by
  rw [eqn t hx.1]
  filter_upwards [continuous_norm.continuousAt (isOpen_Ioo.mem_nhds (margin hx))]
    with y hy using cert.wave t y ⟨hy.1, hy.2.le⟩

private theorem tether {S} (h : S ⊆ domain) : Tether m.b u S (Guard.logCost 168) where
  one_le := by tfast
  reg := ⟨univ, isOpen_univ, subset_univ _, cert.regular_b⟩
  advect {_ _} hx := by
    filter_upwards [agree cert eqn (h hx)] with y hy
    rw [hy]
    exact advect cert _ _
  space {_ _} hx := (slice_regular cert.regular_v _ _).congr (agree cert eqn (h hx))
  forward {_ _} hx := (bill cert (h hx)).first
  backward {t x} hx v := by
    have k := (forward cert t (preimage cert (h hx))).1.first (dirDerivWithin univ v (m.b t) x)
    rw [right_dirDerivWithin cert] at k
    exact k.trans (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
  second {_ _} hx := (bill cert (h hx)).second

private theorem glide : Guard.Glide u Guard.sSpan ‖Guard.sRad‖ := by
  refine ⟨m.b, u, tether cert eqn Subset.rfl, fun t x hx => ⟨⟨?_, ?_⟩, ?_, axial cert hx⟩⟩
  · rw [sub_self, norm_zero]
    tfast
  · intro v
    rw [sub_self, norm_zero]
    exact mul_nonneg (by tfast) (norm_nonneg _)
  · rw [radius cert hx]
    exact hx.2.2.trans (by tfast)

omit cert eqn in
private theorem ring : Guard.ringZone Guard.sSpan ‖Guard.sRad‖ ⊆ domain := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  change ‖x‖ = ‖Guard.sRad‖ at hx
  exact ⟨ht, hx.ge, hx.trans_le (by tfast)⟩

end tether

omit [Scale]

public theorem exterior_step :
    WStep (FarApart Fits Chapters GoodMinus) (Receipt : SShield) := by
  filter_upwards
  intros
  obtain ⟨m, cert⟩ := GoodMinus.frilled
  have eqn : ∀ t ∈ Guard.sSpan, (fun s => VJet.ceval (Early.base.gap s)) t =
      VJet.ceval (Minus.wave t) :=
    fun _ ht => congrArg VJet.ceval ((congrFun Fits.gap _).trans (Chapters.minus ht))
  refine ⟨⟨glide cert eqn, ?_⟩, ⟨m.b, tether cert eqn ring, fun t _ x _ => ?_⟩⟩
  · rw [Fits.gap]
    exact Chapters.cheap
  · exact (radial cert t x).trans_lt (by tfast)

end PacketTravel
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
