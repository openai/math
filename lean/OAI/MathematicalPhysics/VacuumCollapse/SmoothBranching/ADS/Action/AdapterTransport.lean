module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAdapterRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.FormPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Transport: split fields, kinematics, and physical-half identities

Cartan transport for the retarded gauge, including off-shell and
with sources. All cylinder fields use the canonical frame.

* `Splitting`: split/raw identities, residual transformations,
  exterior and wall traces, polynomial gradings.
* `Changing`: raw transport to charts, yielding the splitter's
  residual identity from the coordinate one.
* `Model.Laws`: differential geometry of frame/point change.
  No inverse for the displacement or for any field's solder
  is assumed. The connection law for empty fields determines
  even the displacement Jacobian.
* `Northern`: construct the retarded operators appropriate
  on physical histories, doubling inputs, using transmission,
  extending outputs smoothly, and recovering the purpose of
  the gauge (regularizing formulas for those histories).

The first part is also applied to the pump and to the book fields
outside any comparison or iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

noncomputable section

section
open scoped PolyFamily
open CEFE Set Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

namespace Adapter
open scoped VacuumCollapse.Extensions.Matrix VRing
open ESU
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! # Splitting -/

namespace Splitting

/-! ## Polynomial coefficients -/

lemma smooth_splitConn : ContDiff ℝ ∞ (fun x : Frm LorAlg × Raw => splitConn x.1 x.2) := by poly_fam

lemma smooth_splitHigh : ContDiff ℝ ∞ (fun x : Frm LorAlg × Raw => splitHigh x.1 x.2) := by poly_fam

lemma smooth_rShift : ContDiff ℝ ∞
    (fun x : Tcr × Frm TAlg × Frm LorAlg => rShift x.1 x.2.1 x.2.2) := by poly_fam

lemma smooth_resplitAt : ContDiff ℝ ∞
    (fun x : Frm LorAlg × Two LorAlg × Raw => resplitAt x.1 x.2.1 x.2.2) := by poly_fam

lemma smooth_recConn : ContDiff ℝ ∞ (fun x : Split × Res => recConn x.1 x.2) := by poly_fam

lemma smooth_recHigh : ContDiff ℝ ∞ (fun x : Split × Res => recHigh x.1 x.2) := by poly_fam

lemma smooth_toPhaseError :
    ContDiff ℝ ∞ (fun x : Frm LorAlg × Res => toPhaseError x.1 x.2) := by poly_fam

lemma smooth_toRawError :
    ContDiff ℝ ∞ (fun x : Frm LorAlg × Res => toRawError x.1 x.2) := by poly_fam

lemma linear_toPhaseError (c) : IsLinearMap ℝ (toPhaseError c) := by poly_fam

lemma linear_toRawError (c) : IsLinearMap ℝ (toRawError c) := by poly_fam

lemma smooth_diff : ContDiff ℝ ∞ diff := by poly_fam

/-! ## Residual algebra -/

def undo (c : Frm LorAlg) (r : Res) : Res := (r.E, r.F, r.G, corrH c r)

lemma toDiv_undo (c r) : toDiv c (undo c r) = r :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right ..)))

lemma undo_toDiv (c r) : undo c (toDiv c r) = r :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (sub_add_cancel ..)))

lemma toRawError_def (c r) : toRawError c r = toUnsplit c (undo c r) := rfl

lemma toPhaseError_toRawError (c r) : toPhaseError c (toRawError c r) = r := by
  rw [toRawError_def, toPhaseError, toUnsplit_neg, toDiv_undo]

lemma toRawError_toPhaseError (c r) : toRawError c (toPhaseError c r) = r := by
  rw [toRawError_def, toPhaseError, undo_toDiv]
  simpa only [neg_neg] using toUnsplit_neg (-c) r

lemma toRawError_eq_zero_iff (c r) : toRawError c r = 0 ↔ r = 0 := by
  conv_lhs => rw [← (linear_toRawError c).map_zero]
  exact (Function.LeftInverse.injective (toPhaseError_toRawError c)).eq_iff

lemma toPhaseError_zero_potential (r) : toPhaseError 0 r = r := by
  have h : toUnsplit 0 r = r := by vring
  rw [toPhaseError, neg_zero, h]
  exact show toDiv 0 r = r from by vring

lemma toRawError_zero_potential (r) : toRawError 0 r = r := by
  rw [← toPhaseError_zero_potential (toRawError 0 r), toPhaseError_toRawError]

/-! ## Pointwise recovery -/

lemma fixes_insert (p b) : Fixes p (insertJ (I₀ p) b) := by
  change (insertJ (I₀ p) b).act (I₀ p) = 0
  exact (show ∀ i, (insertJ i b).act i = 0 from fun i => by vring) _

lemma cofr_insert (a : Frm TAlg) (i : Tcr) (b : Frm LorAlg) :
    cofr (a + insertJ₁ i b) = cofr a := by
  refine Matrix.ext_col fun j => ?_
  rw [Model.Laws.col_cofr, Model.Laws.col_cofr, Pi.add_apply, Model.Laws.add_e]
  rw [show (insertJ₁ i b j).e = 0 by rfl, add_zero]

public lemma solder_eq (u : Phase) : u.solder = cofr u.a := by
  refine Matrix.ext_col fun i => ?_
  rw [Model.Laws.col_cofr, add_comm]
  rfl

lemma solder_resplitAt (c dc u) : (resplitAt c dc u).solder = u.cof := by
  rw [solder_eq]
  change cofr (diff u - insertJ₁ u.I c) = _
  rw [← cofr_insert _ u.I c, sub_add_cancel, Model.Laws.cofr_diff]

section
variable (f : ESU → Phase) (p : ESU)

public lemma I_toRaw : (toRaw f p).I = I₀ p := rfl

public lemma diff_toRaw : diff (toRaw f p) = (f p).a + insertJ₁ (I₀ p) (f p).c := by
  rw [diff]
  exact (show ∀ a b c : Frm TAlg, a + b + c - a = b + c from
    fun a b c => by rw [add_assoc, add_sub_cancel_left]) _ _ _

lemma splitConn_toRaw : splitConn (f p).c (toRaw f p) = (f p).a := by
  rw [splitConn, diff_toRaw, I_toRaw, add_sub_cancel_right]

lemma toRaw_cof : (toRaw f p).cof = (f p).solder := by
  rw [solder_eq, ← Model.Laws.cofr_diff, diff_toRaw, cofr_insert]

lemma rShift_add (i a b c) :
    rShift i (a+b) c = w11 TAlg.op a c + rShift i b c := by
  have h : IsLinearMap ℝ (fun a => w11 TAlg.op a c) := by poly_fam
  rw [rShift, h.map_add, add_assoc]
  rfl

public lemma r_toRaw : (toRaw f p).r = highDiff (fun x => (f x).c) p + (f p).F +
    rShift (I₀ p) (f p).a (f p).c := by
  change Ed₁ (fun x => (f x).c) p + (rShift (I₀ p) (A₀ + (f p).a) (f p).c + (f p).F) = _
  rw [rShift_add, highDiff]
  abel

lemma splitHigh_toRaw :
    splitHigh (f p).c (toRaw f p) = highDiff (fun x => (f x).c) p + (f p).F := by
  rw [splitHigh, r_toRaw, I_toRaw, splitConn_toRaw, add_sub_cancel_right]

variable {f p}

lemma good_toRaw (hf : (f p).Good p) : RawGood p (toRaw f p) := by
  refine ⟨rfl, fun i => ?_⟩
  rw [diff_toRaw]
  exact Model.Laws.fixes_add (hf.fixes i) (fixes_insert _ _)

lemma resplit_toRaw (hf : (f p).Good p) :
    resplit (fun x => (f x).c) (toRaw f) p = f p := by
  simp only [resplit, resplitAt, splitConn_toRaw, splitHigh_toRaw, add_sub_cancel_left]
  exact Prod.ext rfl (Prod.ext hf.dual.symm rfl)

end

lemma good_resplitAt {p u} (h : RawGood p u) (c dc) :
    (resplitAt c dc u).Good p := by
  constructor
  · intro i
    change Fixes p (splitConn c u i)
    rw [splitConn, h.infEq]
    exact Model.Laws.fixes_sub (h.fixes i) (fixes_insert _ _)
  · simp only [Phase.split, ← h.infEq]
    rfl

lemma toRaw_resplit {u : ESU → Raw} {p} (h : (u p).I = I₀ p) (c) :
    toRaw (resplit c u) p = u p := by
  let f := resplit c u
  have d : diff (toRaw f p) = diff (u p) := by
    rw [diff_toRaw, ← h]
    exact sub_add_cancel ..
  have r : (toRaw f p).r = (u p).r := by
    rw [r_toRaw, ← h]
    change highDiff c p + (splitHigh (c p) (u p) - highDiff c p) + _ = _
    rw [add_sub_cancel, splitHigh]
    exact sub_add_cancel ..
  rw [diff, diff, sub_left_inj] at d
  exact Prod.ext h.symm (Prod.ext d r)

/-! ## Regularity -/

lemma cm_phase_c {f : ESU → Phase} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (fun x => (f x).c) :=
  hf.snd.snd.fst

section
variable [GeoExterior] {k : ℕ∞ω} {p : ESU}

lemma cmAt_toSplit (hk : k ≤ ∞) {f} (hf : CmAt ESU k f p) :
    CmAt ESU k (toSplit f) p :=
  ((cm_I₀ p).of_le hk).prodMk ((cmAt_const.add hf.fst).prodMk
    (hf.snd.snd.snd.prodMk hf.snd.snd.fst))

lemma cmAt_toRaw (hk : k ≤ ∞) {f} (hf : CmAt ESU (k+1) f p) :
    CmAt ESU k (toRaw f) p := by
  have h : ContDiff ℝ k (fun x : Split × Two LorAlg => x.1.raw x.2) := by poly_fam
  have j := ((cmAt_toSplit hk (hf.of_le le_self_add)).prodMk
    (cmAt_Ed₁ hk hf.snd.snd.fst)).postcomp h.contDiffAt
  exact j

lemma cmAt_highDiff (hk : k ≤ ∞) {c} (hc : CmAt ESU (k+1) c p) :
    CmAt ESU k (highDiff c) p := by
  have h : ContDiff ℝ k (w11 TAlg.op A₀) := by poly_fam
  exact (cmAt_Ed₁ hk hc).add ((hc.of_le le_self_add).postcomp h.contDiffAt)

lemma cmAt_connDiff (hk : k ≤ ∞) {a} (ha : CmAt ESU (k+1) a p) :
    CmAt ESU k (connDiff a) p := by
  have h : ContDiff ℝ k (w11 TAlg.br A₀) := by poly_fam
  exact (cmAt_Ed₁ hk ha).add ((ha.of_le le_self_add).postcomp h.contDiffAt)

lemma cmAt_connDiff₀ (hk : k ≤ ∞) {σ} (hσ : CmAt ESU (k+1) σ p) :
    CmAt ESU k (connDiff₀ σ) p := by
  have h : ContDiff ℝ k (fun b i => (A₀ i).br b) := by poly_fam
  exact (cmAt_Ed hk hσ).add ((hσ.of_le le_self_add).postcomp h.contDiffAt)

lemma cmAt_resplit {c u} (hk : k ≤ ∞) (hc : CmAt ESU (k+1) c p)
    (hu : CmAt ESU k u p) : CmAt ESU k (resplit c u) p := by
  have j := ((hc.of_le le_self_add).prodMk ((cmAt_highDiff hk hc).prodMk hu)).postcomp
    (smooth_resplitAt.of_le hk).contDiffAt
  exact j

end

/-! ## Equality at a thick boundary -/

variable [GeoExterior]

section
variable {p : ESU} {u w : ESU → Raw}

lemma continuousAt_rawError (hu : CmAt ESU 1 u p) (Y) :
    ContinuousAt (fun x => rawError u x Y) p := by
  have h : ContDiff ℝ 0 (fun x : Raw × Frm Tcr × Two TAlg × Tri LorAlg =>
      unsplit x.1 x.2.1 x.2.2.1 x.2.2.2 Y) := by poly_fam
  have h0 : (0 : ℕ∞ω) ≤ ∞ := by decide
  have j := ((hu.of_le (show (0:ℕ∞ω) ≤ 1 by decide)).prodMk
    ((cmAt_Ed h0 hu.fst).prodMk ((cmAt_Ed₁ h0 hu.snd.fst).prodMk
      (cmAt_Ed₂ h0 hu.snd.snd)))).postcomp h.contDiffAt
  exact j.continuousAt

lemma rawError_congr (he : u =ᶠ[𝓝 p] w) (Y) :
    rawError u p Y = rawError w p Y := by
  have hi : (fun x => (u x).I) =ᶠ[𝓝 p] fun x => (w x).I := he.fun_comp Raw.I
  have ha : (fun x => (u x).A) =ᶠ[𝓝 p] fun x => (w x).A := he.fun_comp Raw.A
  have hr : (fun x => (u x).r) =ᶠ[𝓝 p] fun x => (w x).r := he.fun_comp Raw.r
  rw [rawError, rawError, Ed_congr hi, Ed₁_congr ha, Ed₂_congr hr, he.eq_of_nhds]

public lemma rawError_eq (hu : CmAt ESU 1 u p) (hw : CmAt ESU 1 w p)
    {s : Set ESU} (hp : p ∈ closure (interior s)) (he : EqOn u w s) (Y) :
    rawError u p Y = rawError w p Y :=
  tendsto_nhds_unique_of_frequently_eq (continuousAt_rawError hu Y)
    (continuousAt_rawError hw Y) ((mem_closure_iff_frequently.mp hp).mono fun _ hx =>
      rawError_congr (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)) Y)

lemma phaseError_resplit [RawAPI] {c}
    (hc : CmAt ESU 3 c p) (hu : CmAt ESU 2 u p)
    (hp : p ∈ closure (interior {x | (u x).I = I₀ x})) (Y) :
    phaseError (resplit c u) p Y = toPhaseError (c p) (rawError u p Y) := by
  have hf := cmAt_resplit (k := 2) (by decide) hc hu
  have j := rawError_eq (cmAt_toRaw (k := 1) (by decide) hf) (hu.of_le (by decide))
    hp (fun _ hx => toRaw_resplit hx c) Y
  rw [← j, rawError_toRaw hf]
  exact (toPhaseError_toRawError _ _).symm

end

/-! ## Exterior differentiation -/

omit [GeoExterior] in
lemma square_add (a b) :
    tSquare (a+b) = tSquare a + w11 TAlg.br a b + tSquare b := by
  have h : ∀ u v x y : TAlg,
      (u+x).br (v+y) = u.br v + (u.br y - v.br x) + x.br y :=
    fun _ _ _ _ => by vring
  unfold tSquare w11
  simp only [Pi.add_apply, h]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

omit [GeoExterior] in
lemma residual_F (f p) : (residual f p).F =
    Ed₁ (fun y => (toSplit f y).U) p + (toSplit f p).fLow := rfl

omit [GeoExterior] in
lemma toSplit_U (f p) : (toSplit f p).U = A₀ + (f p).a := rfl

lemma connDiff_eq {f} {p} (hf : CmAt ESU 1 f p) :
    connDiff (fun x => (f x).a) p = recConn (toSplit f p) (residual f p) := by
  have ha : CmAt ESU 1 (fun x => (f x).a) p := hf.fst
  have e : (fun y => (toSplit f y).U) = (fun _ => A₀) + (fun x => (f x).a) := rfl
  rewrite [connDiff, recConn, residual_F, Split.fLow, e, toSplit_U]
  rewrite [Ed₁_add cmAt_const ha, eq_neg_of_add_eq_zero_left (flat_A₀ p),
    add_sub_cancel_left, square_add]
  exact (show ∀ x y z w u : Two TAlg, y + z = -x + y + (x+z+w+u) - w - u from
    fun _ _ _ _ _ => by abel) _ _ _ _ _

omit [GeoExterior] in
lemma bil_op : IsBilinearMap ℝ TAlg.op := by poly_fam

omit [GeoExterior] in
lemma linear_highConn : IsLinearMap ℝ (w12 TAlg.op A₀) := by poly_fam

lemma highDiff₂_highDiff {c} {p} (hc : CmAt ESU 2 c p) :
    highDiff₂ (highDiff c) p = highSquare (c p) := by
  have h₁ := hc.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  have h : ContDiff ℝ 1 (w11 TAlg.op A₀) := by poly_fam
  have j := Ed₂_add (cmAt_Ed₁ (k := 1) (by decide) hc) (h₁.postcomp h.contDiffAt)
  have t : Ed₂ (highDiff c) p = Ed₂ (Ed₁ c) p +
      Ed₂ (fun x => w11 TAlg.op A₀ (c x)) p := j
  rewrite [highDiff₂, t, Ed₂_Ed₁ hc, zero_add,
    Ed₂_w11 bil_op cmAt_const h₁, eq_neg_of_add_eq_zero_left (flat_A₀ p),
    highDiff, linear_highConn.map_add, highSquare]
  rw [← add_assoc, sub_add_cancel]

lemma highDiff₂_add {a b} {p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff₂ (a+b) p = highDiff₂ a p + highDiff₂ b p := by
  rw [highDiff₂, highDiff₂, highDiff₂, Ed₂_add ha hb, Pi.add_apply,
    linear_highConn.map_add, add_add_add_comm]

omit [GeoExterior] in
lemma residual_G (f p) :
    (residual f p).G = Ed₂ (fun x => (f x).F) p + (toSplit f p).gLow 0 := rfl

lemma highDiff₂_eq {f} {p} (hf : CmAt ESU 2 f p) :
    highDiff₂ (fun x => highDiff (fun y => (f y).c) x + (f x).F) p =
      recHigh (toSplit f p) (residual f p) := by
  have hc : CmAt ESU 2 (fun y => (f y).c) p := hf.snd.snd.fst
  have hb : CmAt ESU 1 (fun x => (f x).F) p := hf.snd.snd.snd.of_le (by decide)
  refine (highDiff₂_add (cmAt_highDiff (by decide) hc) hb).trans ?_
  rw [highDiff₂_highDiff hc, recHigh, residual_G, add_sub_cancel_right]
  rfl

/-! ## Auxiliary calculus -/

omit [GeoExterior] in
lemma diff_sub {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    {a b : ESU → X} {p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p)
    (c : ESU → X) (hc : c = a-b)
    {D : (ESU → X) → ESU → Y}
    (hD : ∀ ⦃f g : ESU → X⦄, CmAt ESU 1 f p → CmAt ESU 1 g p →
      D (f+g) p = D f p + D g p)
    {T : X → Y} (hT : IsLinearMap ℝ T) :
    D c p + T (c p) = D a p + T (a p) - (D b p + T (b p)) := by
  subst c
  have h : CmAt ESU 1 (a-b) p := ha.sub hb
  have e := hD h hb
  rw [sub_add_cancel] at e
  rw [Pi.sub_apply, hT.map_sub, e]
  abel

lemma connDiff₀_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff₀ (a-b) p = connDiff₀ a p - connDiff₀ b p :=
  diff_sub ha hb (a-b) rfl (D := Ed) (fun _ _ => Ed_add) (T := fun x i => (A₀ i).br x) (by poly_fam)

lemma connDiff_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff (a-b) p = connDiff a p - connDiff b p :=
  diff_sub ha hb (a-b) rfl (D := Ed₁) (fun _ _ => Ed₁_add) (T := w11 TAlg.br A₀) (by poly_fam)

lemma connDiff₂_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    connDiff₂ (a-b) p = connDiff₂ a p - connDiff₂ b p :=
  diff_sub ha hb (a-b) rfl (D := Ed₂) (fun _ _ => Ed₂_add) (T := w12 TAlg.br A₀) (by poly_fam)

lemma highDiff₀_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff₀ (a-b) p = highDiff₀ a p - highDiff₀ b p :=
  diff_sub ha hb (a-b) rfl (D := Ed) (fun _ _ => Ed_add) (T := fun x i => (A₀ i).op x) (by poly_fam)

lemma highDiff_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff (a-b) p = highDiff a p - highDiff b p :=
  diff_sub ha hb (a-b) rfl (D := Ed₁) (fun _ _ => Ed₁_add) (T := w11 TAlg.op A₀) (by poly_fam)

lemma highDiff₂_sub {a b p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    highDiff₂ (a-b) p = highDiff₂ a p - highDiff₂ b p :=
  diff_sub ha hb (a-b) rfl (D := Ed₂) (fun _ _ => Ed₂_add) (T := w12 TAlg.op A₀) (by poly_fam)

lemma connDiff₀_zero (p) : connDiff₀ 0 p = 0 := by
  have h : CmAt ESU 1 (0 : ESU → TAlg) p := cmAt_const
  simpa only [sub_self] using connDiff₀_sub h h

public lemma highDiff_zero (p) : highDiff 0 p = 0 := by
  have h : CmAt ESU 1 (0 : ESU → Frm LorAlg) p := cmAt_const
  simpa only [sub_self] using highDiff_sub h h

section
variable {s : Set ESU} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma ed_eq {a b : ESU → E} {p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p)
    (hp : p ∈ closure (interior s)) (he : EqOn a b s) :
    Ed a p = Ed b p :=
  have h : (0:ℕ∞ω) ≤ ∞ := by decide
  tendsto_nhds_unique_of_frequently_eq (cmAt_Ed h ha).continuousAt
    (cmAt_Ed h hb).continuousAt ((mem_closure_iff_frequently.mp hp).mono fun _ hx =>
      Ed_congr (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)))

lemma ed₁_eq {a b : ESU → Frm E} {p} (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p)
    (hp : p ∈ closure (interior s)) (he : EqOn a b s) :
    Ed₁ a p = Ed₁ b p :=
  have h : (0:ℕ∞ω) ≤ ∞ := by decide
  tendsto_nhds_unique_of_frequently_eq (cmAt_Ed₁ h ha).continuousAt
    (cmAt_Ed₁ h hb).continuousAt ((mem_closure_iff_frequently.mp hp).mono fun _ hx =>
      Ed₁_congr (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)))

lemma connDiff₀_zero_on {σ} (h : Cm ESU ∞ σ)
    (hs : s ⊆ closure (interior s)) (he : EqOn σ 0 s) :
    EqOn (connDiff₀ σ) 0 s := by
  intro p hp
  have h0 : CmAt ESU 1 (0 : ESU → TAlg) p := cmAt_const
  rw [Pi.zero_apply, ← connDiff₀_zero p, connDiff₀, connDiff₀,
    ed_eq ((h p).of_le (by decide)) h0 (hs hp) he, he hp]

lemma highDiff_eqOn {a b} (ha : Cm ESU ∞ a) (hb : Cm ESU ∞ b)
    (hs : s ⊆ closure (interior s)) (he : EqOn a b s) :
    EqOn (highDiff a) (highDiff b) s := by
  intro p hp
  have h : (1:ℕ∞ω) ≤ ∞ := by decide
  rw [highDiff, highDiff, ed₁_eq ((ha p).of_le h) ((hb p).of_le h) (hs hp) he, he hp]

end

/-! ## Traces -/

section
omit [GeoExterior]
open Reflection

lemma tangent_time {E : Type} [AddCommGroup E] [Module ℝ E] (p) (a : Frm E) :
    pull₁ (tangent p) a 0 = a 0 := by
  have h (i) : tangent p i 0 = if i=0 then 1 else 0 := by
    simp only [tangent, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, rot4]
    fin_cases i <;> norm_num [spatialBlock] <;> rfl
  simp [pull₁, push, h, sum4]

lemma lin_tangentA (p) : IsLinearMap ℝ (pull₁ (tangent p) (E := TAlg)) := by poly_fam
lemma lin_tangentC (p) : IsLinearMap ℝ (pull₁ (tangent p) (E := LorAlg)) := by poly_fam
lemma lin_tangentF (p) : IsLinearMap ℝ (pull₂ (tangent p) (E := LorAlg)) := by poly_fam

lemma insert_zero (I) : insertJ₁ I 0 = 0 := by
  have h : IsLinearMap ℝ (insertJ₁ I) := by poly_fam
  exact h.map_zero

public lemma rShift_zero (I a) : rShift I a 0 = 0 := by vring

variable [EdgeAPI]
open EdgeAPI

lemma traceOne_insert_time {p c} (hz : z p = 0) (hc : traceOne p c) :
    insertJ (I₀ p) (c 0) = 0 := by
  have h := congrFun ((traceOne_iff hz c).mp hc) 0
  rw [tangent_time] at h
  exact h

lemma trace_rShift {p c} {a : Frm TAlg} (hz : z p = 0) (ht : traceOne p c)
    (ha : ∀ i, Fixes p (a i)) : traceTwo p (rShift (I₀ p) a c) := by
  rw [rShift, show (I₀ p).Ω = 0 from hz, zero_smul, add_zero]
  exact traceTwo_op (fixes_one hz ha) ht

lemma rawEdge_zero (p) : RawEdge p 0 :=
  ⟨(lin_tangentA p).map_zero, traceTwo_zero p⟩

lemma rawEdge_sub {p a b} (ha : RawEdge p a) (hb : RawEdge p b) : RawEdge p (a-b) := by
  refine ⟨?_, traceTwo_sub ha.trace hb.trace⟩
  change pull₁ _ (a.A - b.A) = 0
  rw [(lin_tangentA p).map_sub, ha.vanishes, hb.vanishes, sub_zero]

lemma rawEdge_add {p a b} (ha : RawEdge p a) (hb : RawEdge p b) : RawEdge p (a+b) := by
  refine ⟨?_, traceTwo_add ha.trace hb.trace⟩
  change pull₁ _ (a.A + b.A) = 0
  rw [(lin_tangentA p).map_add, ha.vanishes, hb.vanishes, add_zero]

end

section
variable [EdgeAPI]
open EdgeAPI

lemma edge_iff {f g : ESU → Phase} {p}
    (hz : z p = 0) (hf : (f p).Good p) (hg : ∀ x, (g x).c = 0)
    (hc : traceOne p (f p).c) (hdc : traceTwo p (highDiff (fun x => (f x).c) p)) :
    Edge p (f p - g p) ↔ RawEdge p (toRaw f p - toRaw g p) := by
  have hd : pull₁ (tangent p) (toRaw f p - toRaw g p).A =
      pull₁ (tangent p) (f p - g p).a := by
    change pull₁ _ ((toRaw f p).A - (toRaw g p).A) = _
    rw [← sub_sub_sub_cancel_right _ _ A₀]
    change pull₁ _ (diff _ - diff _) = _
    rw [diff_toRaw, diff_toRaw, hg, insert_zero, add_zero, add_sub_right_comm,
      (lin_tangentA p).map_add, (traceOne_iff hz _).mp hc, add_zero]
    rfl
  have hr : (toRaw f p - toRaw g p).r =
      highDiff (fun x => (f x).c) p + (f p - g p).F +
        rShift (I₀ p) (f p).a (f p).c := by
    have e : (fun x => (g x).c) = 0 := funext hg
    change (toRaw f p).r - (toRaw g p).r = _
    rw [r_toRaw, r_toRaw, e, highDiff_zero, hg, rShift_zero, zero_add, add_zero,
      add_sub_right_comm, add_sub_assoc]
    rfl
  have ht := trace_rShift hz hc hf.fixes
  constructor
  · intro h
    refine ⟨hd.trans h.vanishes, ?_⟩
    rw [hr]
    exact traceTwo_add (traceTwo_add hdc h.f) ht
  · intro h
    refine ⟨hd.symm.trans h.vanishes, ?_, ?_⟩
    · change traceOne p ((f p).c - (g p).c)
      rwa [hg, sub_zero]
    · have j := traceTwo_sub (traceTwo_sub h.trace ht) hdc
      rwa [hr, add_sub_cancel_right, add_sub_cancel_left] at j

end

section
variable {t : ℝ} {p : ESU}

omit [GeoExterior] in
lemma earlier (hp : p.1 ≤ t) : ∃ᶠ x : ESU in 𝓝 p, x.1 < t ∧ x.2 = p.2 := by
  have h : p ∈ closure (Iio t ×ˢ {p.2}) := by
    rw [closure_prod_eq, closure_Iio, closure_singleton]
    exact ⟨hp, rfl⟩
  exact mem_closure_iff_frequently.mp h

-- Exterior derivative has vanishing trace if the input does (through a given time).

lemma tangent_ed₁_through {c} (hc : CmAt ESU 1 c p)
    (hw : ∀ x : ESU, x.1 ≤ t → z x = 0 → pull₁ (tangent x) (c x) = 0)
    (hp : p.1 ≤ t) (hz : z p = 0) :
    pull₂ (tangent p) (Ed₁ (E := LorAlg) c p) = 0 := by
  have h : Continuous (pull₂ (tangent p) (E := LorAlg)) :=
    (lin_tangentF p).mk'.continuous_of_finiteDimensional
  refine tendsto_nhds_unique_of_frequently_eq
    (h.continuousAt.comp (cmAt_Ed₁ (k := 0) (by decide) hc).continuousAt)
    tendsto_const_nhds ?_
  refine ((earlier hp).and_eventually (hc.eventually reg (by decide))).mono ?_
  rintro ⟨s,q⟩ ⟨⟨hs, rfl⟩, hcs⟩
  simp only [Function.comp_apply]
  rewrite [show tangent p = tanProj (s,p.2) from rfl]
  apply tangent_Ed₁ hcs hz
  exact ((continuous_fst.continuousAt.eventually (gt_mem_nhds hs)).mono fun x hx => hw x hx.le)

lemma tangent_ed_through {σ} (hσ : CmAt ESU 1 σ p)
    (hw : ∀ x : ESU, x.1 ≤ t → z x = 0 → σ x = 0)
    (hp : p.1 ≤ t) (hz : z p = 0) :
    pull₁ (tangent p) (Ed (E := TAlg) σ p) = 0 := by
  have h : Continuous (pull₁ (tangent p) (E := TAlg)) :=
    (lin_tangentA p).mk'.continuous_of_finiteDimensional
  refine tendsto_nhds_unique_of_frequently_eq
    (h.continuousAt.comp (cmAt_Ed (k := 0) (by decide) hσ).continuousAt)
    tendsto_const_nhds ?_
  refine ((earlier hp).and_eventually (hσ.eventually reg (by decide))).mono ?_
  rintro ⟨s,q⟩ ⟨⟨hs, rfl⟩, hcs⟩
  simp only [Function.comp_apply]
  rewrite [show tangent p = tanProj (s,p.2) from rfl]
  apply tangent_Ed hcs hz
  exact ((continuous_fst.continuousAt.eventually (gt_mem_nhds hs)).mono fun x hx => hw x hx.le)

lemma trace_connDiff₀ {σ} (hσ : CmAt ESU 1 σ p)
    (hw : ∀ x : ESU, x.1 ≤ t → z x = 0 → σ x = 0)
    (hp : p.1 ≤ t) (hz : z p = 0) :
    pull₁ (tangent p) (connDiff₀ σ p) = 0 := by
  have h : IsLinearMap ℝ (fun a i => (A₀ i).br a) := by poly_fam
  rw [connDiff₀, hw p hp hz, h.map_zero, add_zero]
  exact tangent_ed_through hσ hw hp hz

lemma tangent_highDiff {c} (hc : CmAt ESU 1 c p)
    (hw : ∀ x : ESU, x.1 ≤ t → z x = 0 → pull₁ (tangent x) (c x) = 0)
    (hp : p.1 ≤ t) (hz : z p = 0) :
    pull₂ (tangent p) (highDiff c p) = 0 := by
  rw [highDiff, (lin_tangentF p).map_add, tangent_ed₁_through hc hw hp hz, zero_add]
  have eq : w11 TAlg.op (pull₁ (tangent p) A₀) (pull₁ (tangent p) (c p)) =
      pull₂ (tangent p) (w11 TAlg.op A₀ (c p)) := by
    exact w11_pull _ bil_op _ _
  have h : IsLinearMap ℝ (w11 TAlg.op (pull₁ (tangent p) A₀)) := by poly_fam
  rw [← eq, hw p hp hz, h.map_zero]

variable [ReflectionAPI]
open ReflectionAPI Reflection

lemma trace_highDiff {c} (hc : CmAt ESU 1 c p)
    (htrace : ∀ x : ESU, x.1 ≤ t → z x = 0 → traceOne x (c x))
    (hp : p.1 ≤ t) (hz : z p = 0) :
    traceTwo p (highDiff c p) := by
  have hc' : CmAt ESU 1 c (wall.map p) := by rwa [fixed hz]
  have hm := pull_smooth (by decide)
    (turnOne_turns turnLor_unit.toTurns) wall hc'
  have hd : CmAt ESU 1 (c - wall.pull (turnOne turnLor) c) p := hc.sub hm
  have hw : ∀ x : ESU, x.1 ≤ t → z x = 0 →
      pull₁ (tangent x) ((c - wall.pull (turnOne turnLor) c) x) = 0 := by
    intro x hx hz
    rw [Pi.sub_apply, Reflection.pull, fixed hz, (lin_tangentC x).map_sub, sub_eq_zero]
    exact htrace x hx hz
  have j := tangent_highDiff hd hw hp hz
  rw [highDiff_sub hc hm, highDiff_reflect _ hc', Reflection.pull, fixed hz,
    (lin_tangentF p).map_sub, sub_eq_zero] at j
  exact j

end

/-! ## Grading -/

section
omit [GeoExterior]

def mode (y : HighPair) :=
  pair₂ y.2 (kinetic (legs A₀) y.1)

def sideband (a : Frm TAlg) (y : HighPair) : Two CEFE.Slot :=
  map₂ (fun x => (0,x)) (kinetic (legs a) y.1)

lemma mode_split (I) (x : Reduced) :
    (packSplit I x).m = mode x.2 + sideband x.1 x.2 := by
  have h : IsLinearMap ℝ (fun a => kinetic (legs a) x.2.1) := by poly_fam
  have k : IsLinearMap ℝ (fun z : Two LorAlg × Two HP => pair₂ z.1 z.2) := by poly_fam
  change pair₂ x.2.2 (kinetic (legs (A₀+x.1)) x.2.1) = _
  rw [h.map_add]
  change _ = mode x.2 + pair₂ 0 (kinetic (legs x.1) x.2.1)
  simpa only [Prod.mk_add_mk, add_zero, mode] using k.map_add
    (x.2.2, kinetic (legs A₀) x.2.1) (0, kinetic (legs x.1) x.2.1)

def tailHP (m : Two CEFE.Slot) := map₂ Prod.snd m

def scatter (I : Tcr) (x : Reduced) (m : Two CEFE.Slot) : Tri LorAlg :=
  let J := (2:ℝ)⁻¹ • w12 pairCurrent x.2.1 (tailHP m)
  fun i => -((CEFE.wLow I x.1 m J) i).1

lemma bil_scatter (I) : IsBilinearMap ℝ (scatter I) := by poly_fam

def BaseBand : Reduced := (A₀,0)

lemma high_scatter (I) (x : Reduced) :
    -(packSplit I x).gLow 0 =
    scatter I (BaseBand + x) (mode x.2 + sideband x.1 x.2) := by
  have h : BaseBand + x = (A₀ + x.1,x.2) := Prod.ext rfl (zero_add _)
  rw [← mode_split I x, h]
  funext i
  simp only [Pi.neg_apply, Split.gLow, Split.wLow, zero_add]
  rfl

def l₁ (I : Tcr) (y : HighPair) :=
  highSquare y.1 + scatter I BaseBand (mode y) + w12 TAlg.op A₀ y.2

def b₁ (I : Tcr) (x : Reduced) (y : HighPair) :=
  scatter I x (mode y) + scatter I BaseBand (sideband x.1 y)

def t₁ (I : Tcr) (a : Frm TAlg) (x : Reduced) (y : HighPair) :=
  scatter I x (sideband a y)

def b₀ (I : Tcr) (x : Reduced) (y : HighPair) :=
  w11 TAlg.op x.1 y.1 + I.Ω • two (fun i j => (x.2.1 i).br (y.1 j))

lemma high_split (I x r) :
    recHigh (packSplit I x) r =
    r.G + (l₁ I x.2 + b₁ I x x.2 + t₁ I x.1 x x.2) := by
  rw [recHigh, sub_eq_add_neg, high_scatter, (bil_scatter I).add_left,
    (bil_scatter I).add_right, (bil_scatter I).add_right]
  change highSquare x.2.1 + (r.G + _ + w12 TAlg.op A₀ x.2.2) = _
  unfold l₁ b₁ t₁
  abel

def pairCouple (I : Tcr) (m : Two CEFE.Slot) :=
  (-map₂ (couple I) m, map₂ (fun s => couple I (starSlot s)) m)

def l₂ (I : Tcr) (y : HighPair) := pairCouple I (mode y)

def b₂ (I : Tcr) (a : Frm TAlg) (x : Reduced) :=
  (-two (fun i j => (a i).br (x.1 j)), (0 : Two TAlg)) +
    pairCouple I (sideband a x.2)

lemma conn_split (I x r) :
    (recConn (packSplit I x) r, conjugateB (packSplit I x)) =
    (r.F,0) + (l₂ I x.2 + b₂ I x.1 x) := by
  have h : IsLinearMap ℝ (pairCouple I) := by poly_fam
  unfold l₂ b₂
  rw [add_left_comm (pairCouple I _), ← h.map_add, ← mode_split I x]
  simp only [pairCouple, Prod.mk_add_mk, zero_add, ← add_assoc]
  rw [recConn, show (packSplit I x).U - A₀ = x.1 from add_sub_cancel_left ..]
  rfl

section
variable {A X Y Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def curveNL {f : X → Z} (h : IsLinearMap ℝ f) : NL X Z :=
  h.mk'.toContinuousLinearMap

def curveNL₂ {f : X → Y → Z} (h : IsBilinearMap ℝ f) : NL X (NL Y Z) :=
  curveNL (f := fun x => (h.toLinearMap x).toContinuousLinearMap)
    ⟨fun x y => by rw [map_add, map_add], fun r x => by rw [map_smul, map_smul]⟩

def curveNL₃ {f : A → X → Y → Z} (h : ∀ a, IsBilinearMap ℝ (f a))
    (k : ∀ x y, IsLinearMap ℝ (fun a => f a x y)) : NL A (NL X (NL Y Z)) :=
  curveNL (f := fun a => curveNL₂ (h a)) (by
    constructor
    · intro a b
      ext x y
      exact (k x y).map_add a b
    · intro r a
      ext x y
      exact (k x y).map_smul r a)

lemma cd_curveNL (f : Tcr → X → Z) (h : ∀ i, IsLinearMap ℝ (f i))
    (hc : ∀ x, ContDiff ℝ ∞ (fun i => f i x)) :
    ContDiff ℝ ∞ (fun i => curveNL (h i)) :=
  contDiff_clm_apply_iff.mpr hc

lemma cd_curveNL₂ (f : Tcr → X → Y → Z) (h : ∀ i, IsBilinearMap ℝ (f i))
    (hc : ∀ x y, ContDiff ℝ ∞ (fun i => f i x y)) :
    ContDiff ℝ ∞ (fun i => curveNL₂ (h i)) :=
  contDiff_clm_apply_iff.mpr fun x => contDiff_clm_apply_iff.mpr (hc x)

lemma cd_curveNL₃ (f : Tcr → A → X → Y → Z) (h : ∀ i a, IsBilinearMap ℝ (f i a))
    (k : ∀ i x y, IsLinearMap ℝ (fun a => f i a x y))
    (hc : ∀ a x y, ContDiff ℝ ∞ (fun i => f i a x y)) :
    ContDiff ℝ ∞ (fun i => curveNL₃ (h i) (k i)) :=
  contDiff_clm_apply_iff.mpr fun a =>
    contDiff_clm_apply_iff.mpr fun x => contDiff_clm_apply_iff.mpr (hc a x)

end

lemma lin_b₀ (i) : IsBilinearMap ℝ (b₀ i) := by poly_fam

lemma cd_b₀ : ContDiff ℝ ∞ (fun i => curveNL₂ (lin_b₀ i)) :=
  cd_curveNL₂ b₀ lin_b₀ (fun _ _ => by poly_fam)

lemma lin_l₁ (i) : IsLinearMap ℝ (l₁ i) := by poly_fam

lemma cd_l₁ : ContDiff ℝ ∞ (fun i => curveNL (lin_l₁ i)) :=
  cd_curveNL l₁ lin_l₁ (fun _ => by poly_fam)

lemma lin_b₁ (i) : IsBilinearMap ℝ (b₁ i) := by poly_fam

lemma cd_b₁ : ContDiff ℝ ∞ (fun i => curveNL₂ (lin_b₁ i)) :=
  cd_curveNL₂ b₁ lin_b₁ (fun _ _ => by poly_fam)

lemma lin_t₁ (i a) : IsBilinearMap ℝ (t₁ i a) := by poly_fam
lemma linT (i x y) : IsLinearMap ℝ (fun a => t₁ i a x y) := by poly_fam

lemma cd_t₁ : ContDiff ℝ ∞ (fun i => curveNL₃ (lin_t₁ i) (linT i)) :=
  cd_curveNL₃ t₁ lin_t₁ linT (fun _ _ _ => by poly_fam)

lemma lin_l₂ (i) : IsLinearMap ℝ (l₂ i) := by poly_fam

lemma cd_l₂ : ContDiff ℝ ∞ (fun i => curveNL (lin_l₂ i)) :=
  cd_curveNL l₂ lin_l₂ (fun _ => by poly_fam)

lemma lin_b₂ (i) : IsBilinearMap ℝ (b₂ i) := by poly_fam

lemma cd_b₂ : ContDiff ℝ ∞ (fun i => curveNL₂ (lin_b₂ i)) :=
  cd_curveNL₂ b₂ lin_b₂ (fun _ _ => by poly_fam)

def coeffs : Grading where
  B₀ := (fun i => curveNL₂ (lin_b₀ i))
  L₁ := (fun i => curveNL (lin_l₁ i))
  B₁ := (fun i => curveNL₂ (lin_b₁ i))
  T₁ := (fun i => curveNL₃ (lin_t₁ i) (linT i))
  L₂ := (fun i => curveNL (lin_l₂ i))
  B₂ := (fun i => curveNL₂ (lin_b₂ i))
  smooth_B₀ := cd_b₀
  smooth_L₁ := cd_l₁
  smooth_B₁ := cd_b₁
  smooth_T₁ := cd_t₁
  smooth_L₂ := cd_l₂
  smooth_B₂ := cd_b₂
  shift _ _ := rfl
  high := high_split
  conn := conn_split

end

omit [GeoExterior] in
lemma slab_thick (t) : iSlab (Iic t) ⊆ closure (interior (iSlab (Iic t))) := by
  apply SlabLaw.thick_iSlab
  rw [interior_Iic, closure_Iio]

public theorem make [EdgeAPI] [ReflectionAPI] [RawAPI] : SplitAPI where
  smooth_splitConn := smooth_splitConn
  smooth_splitHigh := smooth_splitHigh
  smooth_rShift := smooth_rShift
  smooth_resplitAt := smooth_resplitAt
  smooth_recConn := smooth_recConn
  smooth_recHigh := smooth_recHigh
  smooth_toPhaseError := smooth_toPhaseError
  smooth_toRawError := smooth_toRawError
  linear_toPhaseError := linear_toPhaseError
  linear_toRawError := linear_toRawError
  toPhaseError_toRawError := toPhaseError_toRawError
  toRawError_toPhaseError := toRawError_toPhaseError
  toPhaseError_zero_potential := toPhaseError_zero_potential
  toRawError_zero_potential := toRawError_zero_potential
  good_toRaw := good_toRaw
  good_resplitAt := good_resplitAt
  solder_resplitAt := solder_resplitAt
  splitConn_toRaw := splitConn_toRaw
  splitHigh_toRaw := splitHigh_toRaw
  resplit_toRaw := resplit_toRaw
  toRaw_resplit := toRaw_resplit
  cmAt_resplit := cmAt_resplit
  phaseError_resplit := phaseError_resplit
  connDiff_eq := connDiff_eq
  highDiff₂_highDiff := highDiff₂_highDiff
  highDiff₂_eq := highDiff₂_eq
  traceOne_insert_time := traceOne_insert_time
  trace_highDiff := trace_highDiff
  trace_rShift := trace_rShift
  edge_iff := edge_iff
  rawEdge_zero := rawEdge_zero
  rawEdge_sub := rawEdge_sub
  rawEdge_add := rawEdge_add
  slab_thick := slab_thick
  connDiff₀_zero_on h := connDiff₀_zero_on h
  highDiff_eqOn ha hb := highDiff_eqOn ha hb
  tangent_time := tangent_time
  fixes_add := Model.Laws.fixes_add
  fixes_sub := Model.Laws.fixes_sub
  fixes_insert := fixes_insert
  connDiff₀_sub := connDiff₀_sub
  connDiff_sub := connDiff_sub
  connDiff₂_sub := connDiff₂_sub
  highDiff₀_sub := highDiff₀_sub
  highDiff_sub := highDiff_sub
  highDiff₂_sub := highDiff₂_sub
  smooth_diff := smooth_diff
  cm_phase_c := cm_phase_c
  grading := ⟨coeffs⟩

end Splitting

/-! # Change to charts -/

namespace Changing

/-- Coordinates based at any p with prescribed (even singular) linear part. -/
public lemma coordinates (p : ESU) (Q : Mat 4 4) :
    ∃ f : V 4 → ESU, f 0 = p ∧ frameJac f 0 = Q ∧ CdAt (flat 4) ESU ∞ f 0 := by
  let L := matCL 4 4 (frame p * Q)
  let g (x : V 4) := L x + ESU.chart p p
  have h0 : g 0 = ESU.chart p p := by simp [g]
  have hg : CdAt (flat 4) (flat 4) ∞ g 0 :=
    cdAt_flat_iff.mpr ((L.contDiff.add contDiff_const).contDiffAt)
  have hj : jac (flat 4) (flat 4) g 0 = frame p * Q :=
    (hasJacAt_flat_iff.mpr (L.hasFDerivAt.add_const _)).jac
  have h : CdAt (flat 4) ESU ∞ (ESU.chart p).symm (g 0) := by
    rw [h0]
    exact cdAt_chart_symm (reg p) (ESU.mem p)
  have h1 : ((ESU.chart p).symm ∘ g) 0 = p :=
    (congrArg _ h0).trans ((ESU.chart p).left_inv (ESU.mem p))
  refine ⟨_, h1, ?_, h.comp _ hg⟩
  rw [frameJac, h1, jac_comp _ (h.of_le (by decide)) (hg.of_le (by decide)),
    hj, h0, jac_chart_symm, one_mul, ← mul_assoc, coframe_mul_frame, one_mul]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : V 4}

lemma parts_split {f : V 4 → Split} (hf : DifferentiableAt ℝ f x)
    (p : Split → E) (hp : IsLinearMap ℝ p) :
    (fun i => p (parts f x i)) = parts (fun y => p (f y)) x := by
  let L := hp.mk'.toContinuousLinearMap
  funext i
  exact (DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv.symm _)

end

def pullSplitAt (P : Mat 4 4) (u : Split) : Split :=
  (u.I, pull₁ P u.U, pull₂ P u.b, pull₁ P u.a)

def pullSplitD (P : Mat 4 4) (d : SplitD) : SplitD :=
  (pull₁ P d.1, pull₂ P d.2.1, pull₃ P d.2.2.1, pull₂ P d.2.2.2)

def splitPull (z : V 4 → ESU) (f : ESU → Split) (x : V 4) : Split :=
  pullSplitAt (frameJac z x) (f (z x))

lemma lSquare_pull (P : Mat 4 4) (a : Frm LorAlg) :
    lSquare (pull₁ P a) = pull₂ P (lSquare a) := by
  have e (x) : lSquare x = (1/2 : ℝ) • w11 LorAlg.br x x := by vring
  rw [e, w11_pull P (by poly_fam), e a, (Cov.lin_pull₂ _).map_smul]

lemma raw_pull (P u da) :
    (pullSplitAt P u).raw (pull₂ P da) = pullRawAt P (u.raw da) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change pull₁ P u.U + insertJ₁ u.I (pull₁ P u.a) = pull₁ P (u.U + insertJ₁ u.I u.a)
    rw [(Cov.lin_pull₁ _).map_add]
    exact congrArg _ (Cov.pull₁_map P (plin% (insertJ u.I)) u.a)
  · change pull₂ P da + (rShift u.I (pull₁ P u.U) (pull₁ P u.a) + pull₂ P u.b) =
      pull₂ P (da + (rShift u.I u.U u.a + u.b))
    simp only [rShift, w11_pull P Splitting.bil_op, lSquare_pull, (Cov.lin_pull₂ _).map_add,
      (Cov.lin_pull₂ _).map_smul]

lemma one_split (u) : pullSplitAt 1 u = u := by
  rw [pullSplitAt, pull₁_one, pull₂_one, pull₁_one]
  rfl

lemma one_splitD (d) : pullSplitD 1 d = d := by
  rw [pullSplitD, pull₁_one, pull₂_one, pull₃_one, pull₂_one]
  rfl

section
variable [GeoExterior] {z : V 4 → ESU} {x : V 4} {k : ℕ∞ω}

lemma cd_splitPull (hk : k ≤ ∞) (hz : CdAt (flat 4) ESU (k+1) z x)
    {f} (hf : CmAt ESU k f (z x)) :
    ContDiffAt ℝ k (splitPull z f) x := by
  have h : ContDiff ℝ k (fun y : Mat 4 4 × Split => pullSplitAt y.1 y.2) := by poly_fam
  exact h.contDiffAt.comp _ ((contDiffAt_frameJac hk hz).prodMk
    (cmAt_flat_iff.mp (hf.comp _ (hz.of_le le_self_add))))

lemma cd_rawPull (hk : k ≤ ∞) (hz : CdAt (flat 4) ESU (k+1) z x)
    {f} (hf : CmAt ESU k f (z x)) :
    ContDiffAt ℝ k (rawPull z f) x := by
  have h : ContDiff ℝ k (fun y : Mat 4 4 × Raw => pullRawAt y.1 y.2) := by poly_fam
  exact h.contDiffAt.comp _ ((contDiffAt_frameJac hk hz).prodMk
    (cmAt_flat_iff.mp (hf.comp _ (hz.of_le le_self_add))))

lemma splitD_pull (hz : CdAt (flat 4) ESU 2 z x)
    {f} (hf : CmAt ESU 1 f (z x)) :
    splitD (splitPull z f) x = pullSplitD (frameJac z x) (splitDeriv f (z x)) := by
  have h := (cd_splitPull (by decide) hz hf).differentiableAt (by decide)
  have hi : CmAt ESU 1 (fun p => (f p).I) (z x) := hf.fst
  have hu : CmAt ESU 1 (fun p => (f p).U) (z x) := hf.snd.fst
  have hb : CmAt ESU 1 (fun p => (f p).b) (z x) := hf.snd.snd.fst
  have ha : CmAt ESU 1 (fun p => (f p).a) (z x) := hf.snd.snd.snd
  rewrite [splitD, ofPartials, parts_split h Split.I (by poly_fam),
    parts_split h Split.U (by poly_fam), parts_split h Split.b (by poly_fam),
    parts_split h Split.a (by poly_fam)]
  simp only [pullSplitD, splitDeriv]
  have ei : (fun y => (splitPull z f y).I) = (fun y => (f (z y)).I) := rfl
  have eu : (fun y => (splitPull z f y).U) =
      (fun y => pull₁ (frameJac z y) (f (z y)).U) := rfl
  have eb : (fun y => (splitPull z f y).b) =
      (fun y => pull₂ (frameJac z y) (f (z y)).b) := rfl
  have ea : (fun y => (splitPull z f y).a) =
      (fun y => pull₁ (frameJac z y) (f (z y)).a) := rfl
  rw [ei, eu, eb, ea, parts_comp_frameJac hi (hz.of_le (by decide)),
    parts_pull₁_frameJac hu hz, parts_pull₂_frameJac hb hz, parts_pull₁_frameJac ha hz]

lemma unsplit_rawPull (hz : CdAt (flat 4) ESU 2 z x)
    {g} (hg : CmAt ESU 1 g (z x)) (Y) :
    unsplitAt (rawPull z g) x (pull₃ (frameJac z x) Y) =
      pullRes (frameJac z x) (rawError g (z x) Y) := by
  have hi : CmAt ESU 1 (fun p => (g p).I) (z x) := hg.fst
  have ha : CmAt ESU 1 (fun p => (g p).A) (z x) := hg.snd.fst
  have hr : CmAt ESU 1 (fun p => (g p).r) (z x) := hg.snd.snd
  have ei : (fun y => (rawPull z g y).I) = (fun y => (g (z y)).I) := rfl
  have ea : (fun y => (rawPull z g y).A) =
      (fun y => pull₁ (frameJac z y) (g (z y)).A) := rfl
  have er : (fun y => (rawPull z g y).r) =
      (fun y => pull₂ (frameJac z y) (g (z y)).r) := rfl
  rw [unsplitAt, ei, ea, er, parts_comp_frameJac hi (hz.of_le (by decide)),
    parts_pull₁_frameJac ha hz, parts_pull₂_frameJac hr hz, rawPull, unsplit_pullRawAt, rawError]

lemma unsplit_center (hz : CdAt (flat 4) ESU 2 z x) (hj : frameJac z x = 1)
    {g} (hg : CmAt ESU 1 g (z x)) (Y) :
    unsplitAt (rawPull z g) x Y = rawError g (z x) Y := by
  simpa only [hj, pull₃_one, Model.Laws.pullRes_one] using unsplit_rawPull hz hg Y

lemma raw_splitPull (hz : CdAt (flat 4) ESU 2 z x)
    {f} (hf : CmAt ESU 1 f (z x)) :
    raw (splitPull z (toSplit f)) x = rawPull z (toRaw f) x := by
  rewrite [raw, splitD_pull hz (Splitting.cmAt_toSplit (by decide) hf), splitPull]
  simp only [pullSplitD, SplitD.da]
  rewrite [raw_pull, rawPull]
  rfl

variable [DivAPI]
open CEFE.DivAPI

omit [GeoExterior] in
lemma unsplit_raw' {u : V 4 → Split} (hu : ContDiffAt ℝ 2 u x) (Y) :
    unsplitAt (raw u) x Y = toRawError (u x).a (resDivAt u x Y) := by
  have ha : ContDiffAt ℝ 2 (fun y => (u y).a) x := hu.snd.snd.snd
  rw [unsplit_raw (hu.of_le (by decide)) ha, resAt, resDivAt,
    ← toDiv_res, Splitting.toRawError_def, Splitting.undo_toDiv]

lemma rawError_toRaw {f p} (hf : CmAt ESU 2 f p) (Y) :
    rawError (toRaw f) p Y = toRawError (f p).c (phaseError f p Y) := by
  obtain ⟨z, rfl, hj, hz⟩ := coordinates p 1
  have h2 := hz.of_le (show (2:ℕ∞ω) ≤ ∞ by decide)
  have hs := Splitting.cmAt_toSplit (by decide) hf
  have hr : raw (splitPull z (toSplit f)) =ᶠ[𝓝 0] rawPull z (toRaw f) := by
    filter_upwards [h2.eventually reg_flat reg (by decide),
      hz.continuousAt.eventually (hf.eventually reg (by decide))] with y hy hf'
    exact raw_splitPull hy (hf'.of_le (by decide))
  rewrite [← unsplit_center h2 hj (Splitting.cmAt_toRaw (k := 1) (by decide) hf) Y,
    ← unsplitAt_congr hr, unsplit_raw' (cd_splitPull (by decide) (hz.of_le (by decide)) hs),
    resDivAt, splitD_pull h2 (hs.of_le (by decide)), splitPull, hj, one_split, one_splitD]
  rfl

public theorem makeRaw : RawAPI where
  unsplit_rawPull hz hg := unsplit_rawPull hz hg
  contDiffAt_rawPull hk hz hg := cd_rawPull hk hz hg
  toRaw_cof := Splitting.toRaw_cof
  cmAt_toRaw hk hf := Splitting.cmAt_toRaw hk hf
  rawError_toRaw := rawError_toRaw
  toRawError_eq_zero_iff := Splitting.toRawError_eq_zero_iff

end
end Changing

/-! # Differential of the change -/

namespace Model.Laws
open Changing

variable [Kinematics]
variable (L : Laws)
include L

lemma cdAt_moved {σ p k} (hk : k ≤ ∞) (hσ : CmAt ESU k σ p) :
    CdAt ESU ESU k (moved σ) p := by
  have hs := hσ.postcomp (L.smooth_step_space.of_le hk).contDiffAt
  have ht := hσ.postcomp (L.smooth_step_time.of_le hk).contDiffAt
  have e : CdAt ESU ESU k id p := reg p
  have mul : ContDiff ℝ k (fun x : V 4 × V 4 => mulQ x.1 x.2) := by poly_fam
  have eq := sph.cdAt_iff_incl.mp e.snd
  refine CdAt.prodMk ((cdAt_iff_cmAt line).mpr (ht.add ((cdAt_iff_cmAt line).mp e.fst))) ?_
  exact sph.cdAt_iff_incl.mpr ((cdAt_iff_cmAt (flat 4)).mpr
    ((hs.prodMk ((cdAt_iff_cmAt (flat 4)).mp eq)).postcomp mul.contDiffAt))

lemma cmAt_changeRaw [GeoExterior] {σ u p k} (hk : k ≤ ∞)
    (hσ : CmAt ESU (k+1) σ p) (hu : CmAt ESU k u (moved σ p)) :
    CmAt ESU k (changeRaw σ u) p := by
  have h := hσ.of_le le_self_add
  have he := h.prodMk ((Splitting.cmAt_connDiff₀ hk hσ).prodMk
    (hu.comp _ (L.cdAt_moved hk h)))
  have j := he.postcomp (L.smooth_warp.of_le hk).contDiffAt
  exact j

section
omit [Kinematics] L
variable [GeoExterior] {p : ESU} {σ : ESU → TAlg}

lemma fixes_differentiated (h : CmAt ESU 1 σ p)
    (hp : p ∈ closure (interior {x | Fixes x (σ x)})) :
    Fixes p (σ p) ∧ ∀ i, Fixes p (connDiff₀ σ p i) := by
  have hI : CmAt ESU 1 I₀ p := (cm_I₀ p).of_le (by decide)
  have hc : ContDiff ℝ 1 (fun x : TAlg × Tcr => x.1.act x.2) := by poly_fam
  have hm : CmAt ESU 1 (fun x => (σ x).act (I₀ x)) p :=
    (h.prodMk hI).postcomp hc.contDiffAt
  have hx : (σ p).act (I₀ p) = 0 := tendsto_nhds_unique_of_frequently_eq
    hm.continuousAt tendsto_const_nhds
    ((mem_closure_iff_frequently.mp hp).mono fun _ he => let h' := interior_subset he; h')
  have hz : CmAt ESU 1 (0 : ESU → Tcr) p := cmAt_const
  have hd := Splitting.ed_eq hm hz hp (fun _ he => he)
  have ez := Ed_add hz hz
  rw [add_zero, left_eq_add] at ez
  rw [Ed_bilinear (by poly_fam) h hI, ez] at hd
  refine ⟨hx, fun i => ?_⟩
  have hb (a b c : TAlg) (I : Tcr) :
      (a+b.br c).act I = (a.act I + c.act (-b.act I)) + b.act (c.act I) := by vring
  have hi : Ed I₀ p i = -(A₀ i).act (I₀ p) :=
    eq_neg_of_add_eq_zero_left (congrFun (par_I₀ p) i)
  have zero (b : TAlg) : b.act 0 = 0 := by vring
  change (Ed σ p i + (A₀ i).br (σ p)).act _ = 0
  rw [hb, ← hi, hx, zero, add_zero]
  exact congrFun hd i

end

lemma good_changeRaw [TransformAPI] [GeoExterior] {σ p} {u : ESU → Raw}
    (hσ : CmAt ESU 1 σ p)
    (hp : p ∈ closure (interior {x | Fixes x (σ x)}))
    (hu : RawGood (moved σ p) (u (moved σ p))) :
    RawGood p (changeRaw σ u p) :=
  L.good_warp (fixes_differentiated hσ hp).1 (fixes_differentiated hσ hp).2 hu

omit L [Kinematics] in
lemma traceTwo_of_zero [EdgeAPI] {p : ESU} (hz : z p = 0) {F : Two LorAlg}
    (h : pull₂ (tangent p) F = 0) : traceTwo p F := by
  have hi : IsLinearMap ℝ (insertJ (I₀ p)) := by poly_fam
  have hm : IsLinearMap ℝ (CEFE.map₂ (insertJ (I₀ p))) := by poly_fam
  rw [EdgeAPI.traceTwo_iff hz]
  refine (pull₂_map₂_linear hi.mk' _ _).trans ?_
  rw [h]
  exact hm.map_zero

lemma edge_changeRaw [GeoExterior] [EdgeAPI] {σ p} {t : ℝ} (hσ : CmAt ESU 1 σ p)
    (hw : ∀ x : ESU, x.1 ≤ t → z x = 0 → σ x = 0)
    (hp : p.1 ≤ t) (hz : z p = 0) (u) :
    RawEdge p (changeRaw σ u p - u p) := by
  rw [changeRaw, moved, hw p hp hz, L.via_zero]
  have ht := L.warp_trace (Splitting.trace_connDiff₀ hσ hw hp hz) (u p)
  exact ⟨((Splitting.lin_tangentA p).map_sub _ _).trans (sub_eq_zero.mpr ht.1),
    traceTwo_of_zero hz
      (((Splitting.lin_tangentF p).map_sub _ _).trans (sub_eq_zero.mpr ht.2))⟩

lemma cmAt_rot {σ p k} (hk : k ≤ ∞) (h : CmAt ESU k σ p) :
    CmAt ESU k (rotor ∘ σ) p :=
  h.postcomp (L.smooth_rotor.of_le hk).contDiffAt

omit L [Kinematics] in
lemma frame_comp {f : V 4 → ESU} {x} {g : ESU → ESU}
    (hf : CdAt (flat 4) ESU 1 f x) (hg : CdAt ESU ESU 1 g (f x)) :
    frameJac (g ∘ f) x =
      coframe (g (f x)) * jac ESU ESU g (f x) * frame (f x) * frameJac f x := by
  have h : frame (f x) * coframe (f x) = 1 := frame_mul_coframe _
  rw [frameJac, frameJac, jac_comp _ hg hf, mul_assoc (_ * _), ← mul_assoc (frame _), h,
    one_mul, mul_assoc]
  rfl

variable [GeoExterior]

omit [Kinematics] L in
lemma pd_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : V 4 → ESU} {x}
    (hf : CdAt (flat 4) ESU 1 f x) (hj : frameJac f x = 1)
    {g : ESU → E} (hg : CmAt ESU 1 g (f x)) (i) :
    pd i (g ∘ f) x = Ed g (f x) i := by
  have e := parts_comp_frameJac hg hf
  rw [hj, pull₁_one] at e
  exact congrFun e i

def pushFrame (σ : ESU → TAlg) (p : ESU) :=
  coframe (moved σ p) * jac ESU ESU (moved σ) p * frame p

lemma free_change {σ p} (h : CmAt ESU 1 σ p) (hs : ‖σ p‖ < radius) (i) :
    gaugeA (rotor (σ p)) (Ed (rotor ∘ σ) p i) (pull₁ (pushFrame σ p) A₀ i) =
      A₀ i + tilt (σ p) (connDiff₀ σ p i) := by
  obtain ⟨f, rfl, hj, hsmooth⟩ := coordinates p 1
  have hf := hsmooth.of_le (show (1:ℕ∞ω) ≤ ∞ by decide)
  have hm := L.cdAt_moved (by decide) h
  have hd := (cmAt_flat_iff.mp (h.comp _ hf)).differentiableAt (by decide)
  have e := L.background hf (hm.comp _ hf) hd hs (Eventually.of_forall fun _ => rfl) i
  rw [frame_comp hf hm, hj, mul_one, pull₁_one,
    ← Function.comp_assoc, pd_center hf hj h,
    pd_center hf hj (L.cmAt_rot (by decide) h)] at e
  exact e

omit [Kinematics] [GeoExterior] L in
lemma pull_back_e (Q : Mat 4 4) (i) : (pull₁ Q A₀ i).e = Q.col i := by
  have e : legsMat (legs A₀) = 1 := Matrix.ext_col fun j => (col_one j).symm
  exact (col_mix (Q.col i) A₀).trans (by rw [e, Matrix.one_mulVec])

variable [TransformAPI]

lemma gaugeA_e {σ p} (h : CmAt ESU 1 σ p) (i) (b : TAlg) :
    (gaugeA (rotor (σ p)) (Ed (rotor ∘ σ) p i) b).e = multiplier (σ p) *ᵥ b.e := by
  obtain ⟨f, rfl, hj, hsmooth⟩ := coordinates p 1
  have hf := hsmooth.of_le (show (1:ℕ∞ω) ≤ ∞ by decide)
  have hm := L.cmAt_rot (by decide) h
  have hd := (cmAt_flat_iff.mp (hm.comp _ hf)).differentiableAt (by decide)
  rw [← pd_center hf hj hm]
  exact (gaugeA_slots hd (Eventually.of_forall fun _ => L.rotor_gauge _) b i).2.1

lemma jac_moved {σ p} (h : CmAt ESU 1 σ p) (hs : ‖σ p‖ < radius) :
    pushFrame σ p = jacWarp (σ p) (connDiff₀ σ p) := by
  refine Matrix.ext_col fun i => ?_
  have e := congrArg TAlg.e (L.free_change h hs i)
  rw [L.gaugeA_e h, pull_back_e, add_e, show (A₀ i).e = leg i from rfl, add_comm] at e
  rw [jac_col, ← e, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (L.multiplier_det _)), Matrix.one_mulVec]

omit [Kinematics] [TransformAPI] [GeoExterior] L in
lemma gaugeA_affine (h dh a b) :
    gaugeA h dh (a+b) = gaugeA h dh a + gaugeA h 0 b := by
  rw [gaugeA, TAlg.mat_add, mul_add, add_sub_right_comm, add_mul,
    gaugeA, gaugeA, sub_zero]
  have h : IsLinearMap ℝ TAlg.ofMat := by poly_fam
  exact h.map_add _ _

lemma changeRaw_eq {σ p} (h : CmAt ESU 1 σ p) (hs : ‖σ p‖ < radius) (u) :
    changeRaw σ u p =
      gaugeRawAt (rotor (σ p)) (Ed (rotor ∘ σ) p)
        (pullRawAt (jacWarp (σ p) (connDiff₀ σ p)) (u (moved σ p))) := by
  let J := jacWarp (σ p) (connDiff₀ σ p)
  let v := u (moved σ p)
  have lin : IsLinearMap ℝ (pull₁ J (E := TAlg)) := by poly_fam
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  change A₀ i + diffWarp _ _ (diff v) i =
    gaugeA (rotor (σ p)) (Ed (rotor ∘ σ) p i) (pull₁ J v.A i)
  have e := L.free_change h hs i
  rw [L.jac_moved h hs] at e
  have ha : v.A = A₀ + diff v := (add_sub_cancel ..).symm
  rw [ha, lin.map_add, Pi.add_apply, gaugeA_affine, e, add_assoc]
  rfl

omit [Kinematics] [TransformAPI] [GeoExterior] L in
lemma pull_mul (J P v) : pullRawAt (J * P) v = pullRawAt P (pullRawAt J v) := by
  rw [pullRawAt, pull₁_mul, pull₂_mul]
  rfl

lemma frame_moved {σ f x} (hf : CdAt (flat 4) ESU 1 f x)
    (h : CmAt ESU 1 σ (f x)) (hs : ‖σ (f x)‖ < radius) :
    frameJac (moved σ ∘ f) x =
      jacWarp (σ (f x)) (connDiff₀ σ (f x)) * frameJac f x := by
  rw [← L.jac_moved h hs]
  exact frame_comp hf (L.cdAt_moved (by decide) h)

lemma coordinate_change {σ f x} (hf : CdAt (flat 4) ESU 1 f x)
    (h : CmAt ESU 1 σ (f x)) (hs : ‖σ (f x)‖ < radius) (u) :
    rawPull f (changeRaw σ u) x =
      gaugeRaw (rawPull (moved σ ∘ f) u) ((rotor ∘ σ) ∘ f) x := by
  have he : parts ((rotor ∘ σ) ∘ f) x =
      pull₁ (frameJac f x) (Ed (rotor ∘ σ) (f x)) :=
    parts_comp_frameJac (L.cmAt_rot (by decide) h) hf
  rw [rawPull, L.changeRaw_eq h hs, pullRawAt_gaugeRawAt, gaugeRaw, he, rawPull,
    L.frame_moved hf h hs, pull_mul]
  rfl

lemma rawError_changeRaw {σ u p} (h : CmAt ESU 2 σ p) (hs : ‖σ p‖ < radius)
    (hu : CmAt ESU 1 u (moved σ p)) (Y) :
    rawError (changeRaw σ u) p (currentWarp (σ p) (connDiff₀ σ p) Y) =
      errorWarp (σ p) (connDiff₀ σ p) (rawError u (moved σ p) Y) := by
  obtain ⟨f, rfl, hj, hsmooth⟩ := coordinates p 1
  have hf := hsmooth.of_le (show (2:ℕ∞ω) ≤ ∞ by decide)
  have hf₁ := hf.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  have h₁ := h.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  have hg := (L.cdAt_moved (by decide) h).comp _ hf
  have hu : CmAt ESU 1 u ((moved σ ∘ f) 0) := hu
  have hd := (cd_rawPull (by decide) hg hu).differentiableAt (by decide)
  have hr := cmAt_flat_iff.mp ((L.cmAt_rot (by decide) h).comp _ hf)
  have he : rawPull f (changeRaw σ u) =ᶠ[𝓝 0]
      gaugeRaw (rawPull (moved σ ∘ f) u) ((rotor ∘ σ) ∘ f) := by
    filter_upwards [hf₁.eventually reg_flat reg (by decide),
      hf.continuousAt.eventually (h₁.eventually reg (by decide)),
      hf.continuousAt.eventually (h.continuousAt.norm.eventually (gt_mem_nhds hs))]
      with x hfx hx hxs using L.coordinate_change hfx hx hxs u
  have hj' := L.frame_moved hf₁ h₁ hs
  rw [hj, mul_one] at hj'
  rewrite [← unsplit_center hf hj (L.cmAt_changeRaw (by decide) h hu),
    unsplitAt_congr he, currentWarp, errorWarp, ← hj']
  refine (unsplit_gaugeRaw hd hr (Eventually.of_forall fun _ => L.rotor_gauge _) _).trans ?_
  rw [Changing.unsplit_rawPull hg hu]
  rfl

theorem makes [EdgeAPI] : ChangeAPI where
  radius_pos := L.radius_pos
  rotor_gauge := L.rotor_gauge
  factor_pos := L.factor_pos
  step_zero := L.step_zero
  via_zero := L.via_zero
  rotor_zero := L.rotor_zero
  tilt_zero := L.tilt_zero
  jacWarp_zero := L.jacWarp_zero
  diffWarp_zero := L.diffWarp_zero
  warp_zero := L.warp_zero
  errorWarp_zero := L.errorWarp_zero
  smooth_step_time := L.smooth_step_time
  smooth_step_space := L.smooth_step_space
  smooth_rotor := L.smooth_rotor
  smooth_tilt := L.smooth_tilt
  smooth_tilt_symm := L.smooth_tilt_symm
  smooth_factor := L.smooth_factor
  smooth_multiplier := L.smooth_multiplier
  smooth_jacWarp := L.smooth_jacWarp
  smooth_diffWarp := L.smooth_diffWarp
  smooth_warp := L.smooth_warp
  smooth_errorWarp := L.smooth_errorWarp
  smooth_currentWarp := L.smooth_currentWarp
  linear_errorWarp := linear_errorWarp
  currentWarp_of_zero := currentWarp_of_zero
  smooth_driveRow := L.smooth_driveRow
  smooth_drive := L.smooth_drive
  I_via := L.I_via
  z_via := L.z_via
  diff_warp := diff_warp
  cofr_diff := cofr_diff
  cof_warp := L.cof_warp
  metric_warp := L.metric_warp
  fixes_diffWarp := L.fixes_diffWarp
  good_warp := L.good_warp
  driveRow_iff := L.driveRow_iff
  drive_zero := L.drive_zero
  fixes_drive := L.fixes_drive
  warp_trace := L.warp_trace
  cdAt_moved := L.cdAt_moved
  cmAt_changeRaw := L.cmAt_changeRaw
  drive_iff := L.drive_iff
  fixes_connDiff₀ := fun h hp => (fixes_differentiated h hp).2
  good_changeRaw := L.good_changeRaw
  trace_connDiff₀ := Splitting.trace_connDiff₀
  edge_changeRaw := L.edge_changeRaw
  jac_moved := L.jac_moved
  changeRaw_eq := L.changeRaw_eq
  rawError_changeRaw := L.rawError_changeRaw

end Model.Laws

namespace Model

public theorem make [GeoExterior] [GeoCart] [CEFE.TransformAPI] [EdgeAPI] :
    @ChangeAPI model :=
  letI := model
  Laws.makes laws

end Model

end Adapter

/-! # Physical-half retarded gauge identities -/

namespace Northern

open MeasureTheory Reflection RM Adapter
open ReflectionAPI

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : S3 → E → E} {S : S3 → F → F} {d : ℕ} {p : ESU} {f : ESU → E}

lemma half_linear : IsLinearMap ℝ (halfExt (F := E)) where
  map_add f g := by
    funext p
    simp only [Pi.add_apply, halfExt, Seeley.line]
    split
    · rfl
    · simp only [smul_add, Finset.sum_add_distrib]
  map_smul c f := by
    funext p
    simp only [Pi.smul_apply, halfExt, Seeley.line]
    split
    · rfl
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

omit [NormedSpace ℝ E] in
lemma boundary {g : ESU → E}
    (hp : p ∈ ESU.half)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ x : ESU, x.1 = p.1 → 0 < ESU.z x → f x = g x) : f p = g p := by
  have hm : p ∈ closure ({p.1} ×ˢ {q | 0 < S3.z q}) := by
    rw [closure_prod_eq, SlabLaw.closure_pos]
    exact ⟨subset_closure rfl, hp⟩
  apply tendsto_nhds_unique_of_frequently_eq hf hg
  exact (mem_closure_iff_frequently.mp hm).mono (fun _ hx => h _ hx.1 hx.2)

lemma cont_z : Continuous ESU.z :=
  (S3.cm_z (k := 0)).continuous.comp continuous_snd

lemma ev_north (hp : 0 < ESU.z p) : ∀ᶠ x in 𝓝 p, 0 < ESU.z x :=
  cont_z.continuousAt.eventually (lt_mem_nhds hp)

lemma ev_south (hp : ESU.z p < 0) : ∀ᶠ x in 𝓝 p, ESU.z x < 0 :=
  cont_z.continuousAt.eventually (gt_mem_nhds hp)

lemma neg_turn (h : Turns T d) : Turns (fun q x => -T q x) d where
  lin q := {
    map_add := by intros; rw [(h.lin q).map_add, neg_add]
    map_smul := by intros; rw [(h.lin q).map_smul, smul_neg] }
  inv := by intros r q x; rw [(h.lin q).map_neg, neg_neg, h.inv]
  smooth x := (h.smooth x).neg
  degree x l := by
    simp only [map_neg]
    exact h.degree x (-l)

lemma doubled_linear (h : Turns T d) : IsLinearMap ℝ (doubled T) where
  map_add := by
    intro f g; funext p
    simp only [Pi.add_apply, doubled, Reflection.pull]
    split
    · rfl
    exact (h.lin _).map_add ..
  map_smul := by
    intro c f; funext p
    simp only [Pi.smul_apply, doubled, Reflection.pull]
    split
    · rfl
    exact (h.lin _).map_smul ..

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma north (hp : 0 ≤ ESU.z p) : doubled T f p = f p := ite_eq_left hp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma south (hp : ESU.z p < 0) : doubled T f p = wall.pull T f p := ite_eq_right hp.not_ge

lemma twin [ReflectionAPI] [FiniteDimensional ℝ E]
    (h : Turns T d) (hf : Cm ESU ∞ f) : Twin univ (doubled T f) f (wall.pull T f) where
  plus _ hp := north hp.2.le
  minus _ hp := south hp.2
  plus_smooth _ _ := Eventually.of_forall hf
  minus_smooth _ _ := Eventually.of_forall (fun _ => pull_smooth le_rfl h _ (hf _))

section
variable [ReflectionAPI] {H : PhysicalOp E F}

lemma wall_z (p) : ESU.z (wall.map p) = -ESU.z p := by
  rw [map_z, connSign, neg_one_mul]

lemma wall_north (hp : ESU.z p < 0) : 0 < ESU.z (wall.map p) := by
  rwa [wall_z, neg_pos]

lemma doubled_mirror (h : Turns T d) (f : ESU → E) (hp : ESU.z p ≠ 0) :
    wall.pull T (doubled T f) p = doubled T f p := by
  rcases hp.lt_or_gt with hz|hz
  · rw [Reflection.pull, north (wall_north hz).le, south hz]
    rfl
  · have hz' : ESU.z (wall.map p) < 0 := by rwa [wall_z, neg_neg_iff_pos]
    rw [Reflection.pull, south hz', Reflection.pull, map_inv, north hz.le]
    exact h.inv wall _ _

omit [ReflectionAPI] in
lemma neg_reflect (h : Reflects H T S) :
    Reflects H (fun q x => -T q x) (fun q y => -S q y) := by
  intro u hu r
  change H (-r.pull T u) = -(r.pull S (H u))
  rw [map_neg, h hu]

/-- The output on the doubled input has mirror parity *everywhere*. -/
lemma response [FiniteDimensional ℝ E] (ht : Turns T d)
    (h : Retarded H) (hr : Reflects H T S) (hf : Cm ESU ∞ f) (p) :
    S p.2 (H (doubled T f) (wall.map p)) = H (doubled T f) p := by
  change wall.pull S _ p = _
  rw [← hr (twin ht hf).pw]
  exact h.memory fun _ xp => doubled_mirror ht f xp.2

lemma memory (h : Retarded H) {g : ESU → E}
    (he : EqOn f g (iSlab (lagPast p))) :
    oneSide H T f p = oneSide H T g p := by
  unfold oneSide halfExt
  apply Seeley.line_congr
  intro z _
  refine h.memory fun x hx => ?_
  unfold doubled
  split
  next hp => exact he ⟨hx.1,hp⟩
  next hp =>
    have hx' : wall.map x ∈ iSlab (lagPast p) := ⟨hx.1,(wall_north (not_le.mp hp)).le⟩
    rw [Reflection.pull, Reflection.pull, he hx']

end

lemma transmission [HalfTheory] (hf : PW univ f) (hc : Continuous f) :
    Cm ESU ∞ (halfExt f) := by
  obtain ⟨a, b, h⟩ := hf
  have ha x (hx : x ∈ ESU.half) : CmAt ESU ∞ a x := h.plus_cm _ ⟨trivial,hx⟩
  have he : EqOn f a ESU.half := by
    intro x hx
    exact boundary hx hc.continuousAt (ha x hx).continuousAt
      (fun _ _ hz => h.plus ⟨trivial,hz⟩)
  have window (p : ESU) : ∃ l r, l < r ∧ p ∈ Slab (Icc l r) :=
    ⟨p.1,p.1+1,lt_add_one _,le_rfl,(lt_add_one _).le⟩
  have he' : halfExt f = halfExt a := by
    funext p
    obtain ⟨l,r,lt,hp⟩ := window p
    exact (halfExtension lt).congr (fun _ hx => he hx.2) hp
  rw [he']
  intro p
  obtain ⟨l,r,lt,hp⟩ := window p
  exact (halfExtension lt).cmAt le_rfl (fun x hx => ha x hx.2) p hp

/-! ## Regularization estimates -/

section
open SlabLaw

lemma finite (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma pw_good (hf : PW univ f) {I : Set ℝ} (hI : IsCompact I) (k : ℕ) :
    DGood k (slabVol I) f := by
  obtain ⟨P,N,h⟩ := hf
  have hp : DGood k (iSlabVol I) P :=
    .of_iSlab hI fun _ hx => (h.plus_cm _ ⟨trivial,hx.2⟩).of_le (finite k)
  have hc : IsCompact (iSlabD I) := (compact_slab hI).inter_right
    (isClosed_le continuous_z continuous_const)
  have hn : DGood k (volESU.restrict (iSlabD I)) N :=
    .of_compact hc fun _ hx => (h.minus_cm _ ⟨trivial,hx.2⟩).of_le (finite k)
  rw [SlabLaw.split hI.measurableSet]
  exact (hp.congr ((ae_pos hI.measurableSet).mono fun _ hx =>
    (ev_north hx).mono fun _ hy => h.plus ⟨trivial,hy⟩)).add_measure
    (hn.congr ((ae_neg hI.measurableSet).mono fun _ hx =>
      (ev_south hx).mono fun _ hy => h.minus ⟨trivial,hy⟩))

variable {I J K : Set ℝ} {k : ℕ} {a b c : ℝ}

lemma half_cost (hf : PW univ f) (hI : IsCompact I) :
    dNorm k (iSlabVol I) (halfExt f) ≤ dNorm k (slabVol I) f :=
  (dNorm_congr ((ae_pos hI.measurableSet).mono fun _ hx =>
    (ev_north hx).mono fun _ hy => halfExt_half hy.le)).le.trans
    ((pw_good hf hI k).dNorm_mono_measure (Measure.restrict_mono inter_subset_left le_rfl))

lemma good (hf : Cm ESU ∞ f) :
    DGood k (iSlabVol (Icc a b)) f :=
  .of_iSlab isCompact_Icc fun p _ => (hf p).of_le (finite k)

lemma restrict (hf : Cm ESU ∞ f) (h : I ⊆ Icc a b) :
    dNorm k (iSlabVol I) f ≤ dNorm k (iSlabVol (Icc a b)) f :=
  (good hf).dNorm_mono_measure
    (Measure.restrict_mono
      (show iSlab I ⊆ iSlab (Icc a b) from fun _ hx => ⟨h hx.1,hx.2⟩) le_rfl)

public lemma band (hf : DGood k (iSlabVol J) f) (hg : DGood k (iSlabVol K) f)
    (h : I ⊆ J ∪ K) : dNorm k (iSlabVol I) f ≤
      dNorm k (iSlabVol J) f + dNorm k (iSlabVol K) f := by
  have h' : iSlab I ⊆ iSlab J ∪ iSlab K :=
    fun _ hx => (h hx.1).imp (fun ht => ⟨ht,hx.2⟩) (fun ht => ⟨ht,hx.2⟩)
  exact ((hf.add_measure hg).dNorm_mono_measure
    ((Measure.restrict_mono h' le_rfl).trans (Measure.restrict_union_le _ _))).trans
    (hf.dNorm_add_measure hg)

lemma jettison (hf : Cm ESU ∞ f) (he : EqOn f 0 (iSlab (Iic a))) :
    dNorm k (iSlabVol (Icc c b)) f ≤ dNorm k (iSlabVol (Icc a b)) f := by
  let I := Iio a
  have hz : ∀ᵐ x ∂iSlabVol I, f =ᶠ[𝓝 x] 0 := by
    have hm : MeasurableSet I := measurableSet_Iio
    filter_upwards [ae_pos hm, ae_restrict_mem (ms_half hm)] with x hx ht
    filter_upwards [ev_north hx, continuous_fst.continuousAt.eventually
      (gt_mem_nhds (show x.1 < a from ht.1))] with y hy yt using he ⟨yt.le,hy.le⟩
  have hd : DGood k (iSlabVol I) f := DGood.zero.congr hz
  apply (band hd (good hf) (show Icc c b ⊆ I ∪ Icc a b from fun x hx =>
    (lt_or_ge x a).imp id fun h => ⟨h,hx.2⟩)).trans
  have ez : dNorm k (iSlabVol I) (0 : ESU → E) = 0 := by
    rw [← zero_smul ℝ (0 : ESU → E)]
    refine (dNorm_const_smul (f := (0 : ESU → E)) 0).trans ?_
    simp
  rw [dNorm_congr hz, ez, zero_add]

variable [ReflectionAPI] [FiniteDimensional ℝ E] {H : PhysicalOp E F}
  (h : Retarded H) (ht : Turns T d)

include h ht

lemma cm_output [HalfTheory] (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (oneSide H T f) :=
  transmission (h.pw (twin ht hf).pw) (h.continuous (twin ht hf).pw)

omit h ht in
def Cost (H : PhysicalOp E F) (T : S3 → E → E) (k : ℕ) (L : ℝ) :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {a b : ℝ}, a ≤ b → b ≤ a + L → ∀ {f}, Cm ESU ∞ f →
      dNorm (k+1) (iSlabVol (Icc a b)) (oneSide H T f) ≤
        C * dNorm k (iSlabVol (Icc (a-1) b)) f

lemma short_cost : Cost H T k 1 := by
  obtain ⟨C,hC,hg⟩ := h.gain k
  obtain ⟨D,hD,hd⟩ := dNorm_doubled k
    (fun x => (ht.smooth x).of_le (finite k)) ht.lin
  refine ⟨C*D, mul_pos hC hD, fun {a b} hab hba f hf => ?_⟩
  have hp := (twin ht hf).pw
  rw [mul_assoc]
  exact (half_cost (h.pw hp) isCompact_Icc).trans
    ((hg hab hba hp).trans (mul_le_mul_of_nonneg_left
      (hd measurableSet_Icc (good hf) (fun _ => rfl)).2 hC.le))

variable [HalfTheory]

lemma cost_add {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h₁ : Cost H T k L) (h₂ : Cost H T k M) :
    Cost H T k (L + M) := by
  obtain ⟨C,hC,h₁⟩ := h₁
  obtain ⟨D,hD,h₂⟩ := h₂
  refine ⟨C+D, add_pos hC hD, fun {a b} hab hba f hf => ?_⟩
  let c := min (a+L) b
  have ac : a ≤ c := le_min (le_add_of_nonneg_right hL) hab
  have cb : c ≤ b := min_le_right _ _
  have bc : b ≤ c+M := by
    apply sub_le_iff_le_add.mp
    rw [← add_assoc] at hba
    exact le_min (sub_le_iff_le_add.mpr hba) (sub_le_self _ hM)
  have cover : Icc a b ⊆ Icc a c ∪ Icc c b :=
    fun x hx => (le_total x c).imp (fun h => ⟨hx.1,h⟩) fun h => ⟨h,hx.2⟩
  have ho := cm_output h ht hf
  rw [add_mul]
  apply (band (good ho) (good ho) cover).trans
  exact add_le_add
    ((h₁ ac (min_le_left _ _) hf).trans (mul_le_mul_of_nonneg_left
      (restrict hf (Icc_subset_Icc le_rfl cb)) hC.le))
    ((h₂ cb bc hf).trans (mul_le_mul_of_nonneg_left
      (restrict hf (Icc_subset_Icc (sub_le_sub ac le_rfl) le_rfl)) hD.le))

lemma span (k : ℕ) (L : ℝ) : Cost H T k L := by
  have nat (n : ℕ) : Cost H T k (1+n) := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]; exact short_cost h ht
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact cost_add h ht (by positivity) zero_le_one ih (short_cost h ht)
  obtain ⟨n,hn⟩ := exists_nat_gt L
  obtain ⟨C,hC,h₁⟩ := nat n
  have hn' : L ≤ 1+n := hn.le.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨C,hC, fun hab hba => h₁ hab (hba.trans (by gcongr))⟩

end

lemma one_gain [ReflectionAPI] [HalfTheory] [FiniteDimensional ℝ E]
    {H : PhysicalOp E F} (h : Retarded H) (ht : Turns T d) :
    HalfGain (oneSide H T) where
  linear := {
    map_add := by
      intros
      unfold oneSide
      rw [(doubled_linear ht).map_add, map_add, half_linear.map_add]
    map_smul := by
      intros
      unfold oneSide
      rw [(doubled_linear ht).map_smul, map_smul, half_linear.map_smul]
  }
  memory he := memory h he
  cm := cm_output h ht
  span := span h ht
  span_zero k L := by
    obtain ⟨C,hC,h₁⟩ := span h ht k L
    exact ⟨C,hC, fun hab hba _ hf he =>
      (h₁ hab hba hf).trans (mul_le_mul_of_nonneg_left (jettison hf he) hC.le)⟩

section

abbrev wallConn := viaConn .wall
abbrev wallA₂ := fun q x => -turnTwo turnAlg q x
abbrev wallC₂ := turnTwo turnLor

lemma turns_a [ReflectionAPI] : Turns wallConn 4 := (viaConn_unit wall).toTurns

lemma turns_c [ReflectionAPI] : Turns wallC₂ 6 := turnTwo_turns turnLor_unit.toTurns

variable [Primitive] [PrimitivePhysical] [ReflectionAPI] [HalfTheory]

lemma gain_halfA₁ : HalfGain halfA₁ := one_gain retarded_ha₁ turns_a

lemma gain_halfA₂ : HalfGain halfA₂ :=
  one_gain retarded_ha₂ (neg_turn (turnTwo_turns turnAlg_unit.toTurns))

lemma gain_halfC₂ : HalfGain halfC₂ := one_gain retarded_hc₂ turns_c

lemma gain_halfC₃ : HalfGain halfC₃ := one_gain retarded_hc₃ (turnTri_turns turnLor_unit.toTurns)

lemma gain_halfR₂ : HalfGain halfR₂ := one_gain retarded_rc₂ turns_c

end

/-! ## Gauge equivalence -/

lemma both_iff [ReflectionAPI] [FiniteDimensional ℝ E] {H : PhysicalOp E F} {t : ℝ}
    (ht : Turns T d) (h : Retarded H) (hr : Reflects H T S) (hf : Cm ESU ∞ f)
    {g : ESU → F} (hg : Continuous g) :
    (∀ p : ESU, p.1 ≤ t → ESU.z p ≠ 0 → H (doubled T f) p = doubled S g p) ↔
    EqOn (oneSide H T f) g (iSlab (Iic t)) := by
  constructor
  · intro he p hp
    rw [oneSide, halfExt_half hp.2]
    refine boundary hp.2 (h.continuous (twin ht hf).pw).continuousAt hg.continuousAt ?_
    intro x hx hz
    exact (he x (hx.le.trans hp.1) hz.ne').trans (north hz.le)
  · intro he
    have agree : EqOn (H (doubled T f)) g (iSlab (Iic t)) := by
      intro p hp
      rw [← he hp, oneSide, halfExt_half hp.2]
    intro p hp hz
    rcases hz.lt_or_gt with hz|hz
    · rw [← response ht h hr hf p, south hz, agree (show wall.map p ∈ iSlab (Iic t)
        from ⟨hp,(wall_north hz).le⟩)]
      rfl
    · rw [north hz.le]
      exact agree ⟨hp,hz.le⟩

abbrev wallAlg := fun q x => -turnAlg q x

lemma wallConn_eq : wallConn = fun q x => -turnOne turnAlg q x := by
  funext q x
  unfold wallConn viaConn; rw [connSign, neg_one_smul]

lemma reflect_a [Primitive] [PrimitivePhysical] : Reflects ha₁ wallConn wallAlg := by
  rw [wallConn_eq]
  exact neg_reflect reflects_ha₁

lemma doubled_a (u : ESU → Phase) :
    (fun p => (doublePhase u p).a) = doubled wallConn (fun p => (u p).a) := by
  funext p
  unfold doublePhase doubled
  split <;> rfl

lemma doubled_c (u : ESU → Phase) (p) :
    (doublePhase u p).c = doubled (turnOne turnLor) (fun p => (u p).c) p := by
  unfold doublePhase doubled
  split <;> rfl

lemma cm_a {u : ESU → Phase} (hu : Cm ESU ∞ u) : Cm ESU ∞ (fun x => (u x).a) :=
  hu.fst

lemma cm_c {u : ESU → Phase} (hu : Cm ESU ∞ u) : Cm ESU ∞ (fun x => (u x).c) :=
  hu.snd.snd.fst

lemma cm_high [GeoExterior] {u : ESU → Phase} (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (high u) := by
  have h : Cm ESU ∞ (highDiff (fun x => (u x).c)) :=
    fun p => Splitting.cmAt_highDiff le_rfl (cm_c hu p)
  have h' := h.add hu.snd.snd.snd
  exact h'

variable {t : ℝ}

lemma gauged_iff [ReflectionAPI] [GeoExterior] [Primitive] [PrimitivePhysical]
    [StagePt] {u} (hu : Cm ESU ∞ (u - pump)) :
    Gauged t u ↔ HalfGauged t (u - pump) := by
  have A := both_iff (t := t) turns_a retarded_ha₁ reflect_a (cm_a hu)
    (g := 0) continuous_const
  rw [← doubled_a, (doubled_linear (T := wallAlg)
    (neg_turn turnAlg_unit.toTurns)).map_zero] at A
  have C := both_iff (t := t) turns_c retarded_hc₂ reflects_hc₂ (cm_high hu)
    (cm_c hu).continuous
  simp_rw [← doubled_c] at C
  exact ⟨fun h => ⟨A.mp h.conn, (C.mp h.potential).symm⟩,
    fun h => ⟨A.mpr h.conn, C.mpr h.potential.symm⟩⟩

lemma halfGauged_sub [ReflectionAPI] [HalfTheory] [Primitive] [PrimitivePhysical]
    [SplitAPI] {u v : ESU → Phase} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v)
    (gu : HalfGauged t u) (gv : HalfGauged t v) : HalfGauged t (u - v) where
  conn := by
    change EqOn (halfA₁ ((fun x => (u x).a) - fun x => (v x).a)) _ _
    rw [gain_halfA₁.sub]
    intro p hp
    rw [Pi.sub_apply, gu.conn hp, gv.conn hp, sub_self, Pi.zero_apply]
  potential := by
    rw [high_sub hu hv, gain_halfC₂.sub]
    intro p hp
    exact congrArg₂ (· - ·) (gu.potential hp) (gv.potential hp)

/-! ## Commuting with doubling -/

lemma order_one {f : ESU → E} (hf : Cm ESU ∞ f) (p) :
    CmAt ESU 1 f p := (hf p).of_le (by decide)

omit [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] in

lemma doubled_comm (D : (ESU → E) → ESU → F)
    (hc : ∀ {f g}, f =ᶠ[𝓝 p] g → D f p = D g p)
    (h : D (wall.pull T f) p = wall.pull S (D f) p) (hp : ESU.z p ≠ 0) :
    D (doubled T f) p = doubled S (D f) p := by
  rcases hp.lt_or_gt with hz|hz
  · rw [south hz, ← h]
    exact hc ((ev_south hz).mono (fun _ hx => south hx))
  · rw [north hz.le]
    exact hc ((ev_north hz).mono (fun _ hx => north hx.le))

lemma ev_half {H : PhysicalOp E F} (hp : 0 < ESU.z p) :
    oneSide H T f =ᶠ[𝓝 p] H (doubled T f) :=
  (ev_north hp).mono fun _ hx => halfExt_half hx.le

section
variable [GeoExterior]

lemma highDiff_congr {a b : ESU → Frm LorAlg} (he : a =ᶠ[𝓝 p] b) :
    highDiff a p = highDiff b p := by
  rw [highDiff, highDiff, Ed₁_congr he, he.eq_of_nhds]

lemma highDiff₂_congr {a b : ESU → Two LorAlg} (he : a =ᶠ[𝓝 p] b) :
    highDiff₂ a p = highDiff₂ b p := by
  rw [highDiff₂, highDiff₂, Ed₂_congr he, he.eq_of_nhds]

lemma connDiff₀_congr {a b : ESU → TAlg} (he : a =ᶠ[𝓝 p] b) :
    connDiff₀ a p = connDiff₀ b p := by
  rw [connDiff₀, connDiff₀, Ed_congr he, he.eq_of_nhds]

lemma connDiff_congr {a b : ESU → Frm TAlg} (he : a =ᶠ[𝓝 p] b) :
    connDiff a p = connDiff b p := by
  rw [connDiff, connDiff, Ed₁_congr he, he.eq_of_nhds]

lemma doubled_high {a} (ha : Cm ESU ∞ a) (hp : ESU.z p ≠ 0) :
    highDiff₂ (doubled wallC₂ a) p =
      doubled (turnTri turnLor) (highDiff₂ a) p :=
  doubled_comm _ highDiff₂_congr (highDiff₂_reflect wall (order_one ha _)) hp

lemma conn_neg {a} (ha : CmAt ESU 1 a p) :
    connDiff (-a) p = -connDiff a p := by
  have h₀ := Splitting.connDiff_sub ha ha
  rw [sub_self, sub_self] at h₀
  rw [← zero_sub a, Splitting.connDiff_sub _ ha, h₀, zero_sub]
  exact cmAt_const

lemma doubled_conn [ReflectionAPI] {a} (ha : Cm ESU ∞ a) (hp : ESU.z p ≠ 0) :
    connDiff (doubled wallConn a) p = doubled wallA₂ (connDiff a) p := by
  refine doubled_comm _ connDiff_congr ?_ hp
  rw [wallConn_eq]
  change connDiff (-wall.pull (turnOne turnAlg) a) p = _
  rw [conn_neg, connDiff_reflect _ (order_one ha _)]
  · rfl
  exact pull_smooth (by decide) (turnOne_turns turnAlg_unit.toTurns) wall (order_one ha _)

lemma cm_highDiff₂ {a} (ha : Cm ESU ∞ a) : Cm ESU ∞ (highDiff₂ a) := by
  intro p
  have h := (ha p).postcomp
    Splitting.linear_highConn.mk'.toContinuousLinearMap.contDiff.contDiffAt
  have h' := (cmAt_Ed₂ le_rfl (ha p)).add h
  exact h'

lemma cm_highDiff {a} (ha : Cm ESU ∞ a) : Cm ESU ∞ (highDiff a) :=
  fun p => Splitting.cmAt_highDiff le_rfl (ha p)

lemma cm_connDiff₀ {a} (ha : Cm ESU ∞ a) : Cm ESU ∞ (connDiff₀ a) :=
  fun p => Splitting.cmAt_connDiff₀ le_rfl (ha p)

lemma cm_connDiff {a} (ha : Cm ESU ∞ a) : Cm ESU ∞ (connDiff a) :=
  fun p => Splitting.cmAt_connDiff le_rfl (ha p)

end

/-! ## High field identities -/

section
variable [Primitive] [PrimitivePhysical] [ReflectionAPI]

lemma traceOne_halfC₂ {U} (hu : Cm ESU ∞ U) (p) (hz : ESU.z p = 0) :
    traceOne p (halfC₂ U p) := by
  have h := response turns_c retarded_hc₂ reflects_hc₂ hu p
  rw [fixed hz] at h
  rw [traceOne, halfC₂_eq U hz.ge]
  rw [h]

lemma high_exact [GeoExterior] [HalfTheory] {U} (hu : Cm ESU ∞ U)
    (hw : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → traceTwo p (U p)) :
    EqOn (highDiff (halfC₂ U) + halfC₃ (highDiff₂ U)) (U + halfR₂ U)
      (iSlab (Iic t)) := by
  intro q hq
  have hl := (cm_highDiff (gain_halfC₂.cm hu)).continuous.add
    (gain_halfC₃.cm (cm_highDiff₂ hu)).continuous
  have hr := hu.continuous.add (gain_halfR₂.cm hu).continuous
  refine boundary hq.2 hl.continuousAt hr.continuousAt ?_
  intro p ht hp
  have hm : Mends₂ (lagPast p) (doubled wallC₂ U) := by
    refine ⟨_,_,twin turns_c hu, ?_⟩
    intro x hx hz
    rw [Reflection.pull, fixed hz]
    exact hw x (hx.2.trans (ht.le.trans hq.1)) hz
  have h := hc_exact₂ hp.ne' hm
  have hd : highDiff (halfC₂ U) p = highDiff (hc₂ (doubled wallC₂ U)) p :=
    highDiff_congr (ev_half hp)
  have hh : hc₃ (highDiff₂ (doubled wallC₂ U)) p =
      hc₃ (doubled (turnTri turnLor) (highDiff₂ U)) p :=
    retarded_hc₃.memory fun _ hx => doubled_high hu hx.2
  rw [← hd, hh, north hp.le] at h
  rw [Pi.add_apply, Pi.add_apply, halfC₃_eq _ hp.le, halfR₂_eq _ hp.le]
  exact h

end

/-! ## Connection identities -/

section
variable [ReflectionAPI] {a : ESU → Frm TAlg}

lemma odd_a (hp : ESU.z p ≠ 0) :
    wall.pull (turnOne turnAlg) (doubled wallConn a) p = -doubled wallConn a p := by
  have h := doubled_mirror turns_a a hp
  rw [wallConn_eq] at h ⊢
  exact neg_eq_iff_eq_neg.mp h

omit [ReflectionAPI] in
lemma fixes_neg {a} (ha : Fixes p a) : Fixes p (-a) := by
  simpa using Model.Laws.fixes_sub (Model.Laws.fixes_sub ha ha) ha

lemma doubled_fixes [CovarianceAPI] (h : ConnVariation t a) (hp : p.1 ≤ t) :
    fixes₁ p (doubled wallConn a p) := by
  rcases le_or_gt 0 (ESU.z p) with hz|hz
  · rw [north hz]
    exact h.fixes p ⟨hp,hz⟩
  · rw [south hz, Reflection.pull, wallConn_eq]
    have ha := h.fixes (wall.map p) ⟨hp,(wall_north hz).le⟩
    have hj := (CovarianceAPI.fixes_turn wall p (a (wall.map p))).mpr ha
    exact fun i => fixes_neg (hj i)

lemma mends_a [EdgeAPI] (h : ConnVariation t a) (hp : p.1 ≤ t) :
    Mends₁ (lagPast p) (doubled wallConn a) := by
  refine ⟨_,_,twin turns_a h.smooth, ?_⟩
  intro x hx hz
  have ht := hx.2.trans hp
  have he : wallConn x.2 (a x) = a x :=
    (EdgeAPI.vanishes_iff hz (h.fixes x ⟨ht,hz.ge⟩)).mp (h.wall x ht hz)
  rw [Reflection.pull, fixed hz, he]

variable [CovarianceAPI] [Primitive] [PrimitivePhysical]

lemma halfA₁_fixes (h : ConnVariation t a) (p) (hp : p ∈ iSlab (Iic t)) :
    Fixes p (halfA₁ a p) := by
  rw [halfA₁_eq a hp.2]
  exact ha₁_fixes (twin turns_a h.smooth).pw p
    (fun _ hx => doubled_fixes h (hx.1.2.trans hp.1))

lemma halfA₁_wall [EdgeAPI] (h : ConnVariation t a)
    (p : ESU) (hp : p.1 ≤ t) (hz : ESU.z p = 0) :
    halfA₁ a p = 0 := by
  have hf := halfA₁_fixes h p ⟨hp,hz.ge⟩
  have he := response turns_a retarded_ha₁ reflect_a h.smooth p
  rw [fixed hz, ← halfA₁_eq a hz.ge] at he
  unfold wallAlg at he
  rw [(EdgeAPI.turnAlg_iff hz _).mpr hf] at he
  have j : (2:ℝ) • halfA₁ a p = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  exact (smul_eq_zero.mp j).resolve_left (by norm_num)

variable [EdgeAPI] [HalfTheory] [GeoExterior]

lemma conn_exact (h : ConnVariation t a) :
    EqOn (connDiff₀ (halfA₁ a) + halfA₂ (connDiff a)) a (iSlab (Iic t)) := by
  intro q hq
  have hc := (cm_connDiff₀ (gain_halfA₁.cm h.smooth)).continuous.add
    (gain_halfA₂.cm (cm_connDiff h.smooth)).continuous
  refine boundary hq.2 hc.continuousAt h.smooth.continuous.continuousAt ?_
  intro p ht hp
  have pt := ht.le.trans hq.1
  have h₀ := ha_exact₁ hp.ne' (mends_a h pt)
    (fun _ hx => doubled_fixes h (hx.1.2.trans pt)) (fun _ hx => odd_a hx.2)
  have hd : connDiff₀ (halfA₁ a) p = connDiff₀ (ha₁ (doubled wallConn a)) p :=
    connDiff₀_congr (ev_half hp)
  have hh : ha₂ (connDiff (doubled wallConn a)) p =
      ha₂ (doubled wallA₂ (connDiff a)) p :=
    retarded_ha₂.memory fun _ hx => doubled_conn h.smooth hx.2
  rw [← hd, hh, north hp.le] at h₀
  rw [Pi.add_apply, halfA₂_eq _ hp.le]
  exact h₀

variable [SplitAPI]

lemma halfA₂_connDiff [Kinematics] [ChangeAPI] (h : ConnVariation t a) :
    ConnVariation t (halfA₂ (connDiff a)) := by
  have he (p) (hp : p ∈ iSlab (Iic t)) :
      halfA₂ (connDiff a) p = a p - connDiff₀ (halfA₁ a) p := by
    rw [← conn_exact h hp, Pi.add_apply, add_sub_cancel_left]
  have hc := gain_halfA₁.cm h.smooth
  refine ⟨gain_halfA₂.cm (cm_connDiff h.smooth), ?_, ?_⟩
  · intro p hp i
    have hs : iSlab (Iic t) ⊆ {x | Fixes x (halfA₁ a x)} :=
      fun p hp => halfA₁_fixes h p hp
    have j := fixes_connDiff₀ (order_one hc p)
      (closure_mono (interior_mono hs) (slab_thick t hp)) i
    rw [he p hp]
    exact fixes_sub (h.fixes p hp i) j
  · intro p hp hz
    have j := trace_connDiff₀ (order_one hc p) (halfA₁_wall h) hp hz
    rw [he p ⟨hp,hz.ge⟩, (Splitting.lin_tangentA p).map_sub, h.wall p hp hz, j, sub_self]

lemma conn_recover (h : ConnVariation t a)
    (hg : EqOn (halfA₁ a) 0 (iSlab (Iic t))) :
    EqOn a (halfA₂ (connDiff a)) (iSlab (Iic t)) := by
  intro p hp
  have j := connDiff₀_zero_on (gain_halfA₁.cm h.smooth) (slab_thick t) hg hp
  rw [← conn_exact h hp, Pi.add_apply, j, Pi.zero_apply, zero_add]

end

lemma vertical_deriv {f : ESU → E} (hf : Cm ESU ∞ f) (x u) :
    HasDerivAt (fun r => f (r,x)) (Ederiv 0 f (u,x)) u := by
  exact hasDerivAt_Ederiv ((hf _).of_le (by decide))

lemma vertical_zero {f : ESU → TAlg} (h : Cm ESU ∞ f)
    (hz : EqOn f 0 (iSlab (Iic 0)))
    (hv : ∀ p ∈ iSlab (Iic t), connDiff₀ f p 0 = 0) :
    EqOn f 0 (iSlab (Iic t)) := by
  have hlin : IsLinearMap ℝ ((ESU.A₀ 0).br) := by poly_fam
  let L := hlin.mk'.toContinuousLinearMap
  intro ⟨u,x⟩ hp
  rcases le_total u 0 with hu|hu
  · exact hz ⟨hu,hp.2⟩
  have bound (r) (hr : r ≤ u) : ‖Ederiv 0 f (r,x)‖ ≤ ‖L‖ * ‖f (r,x)‖ := by
    have j : Ederiv 0 f (r,x) = -L (f (r,x)) :=
      eq_neg_iff_add_eq_zero.mpr (hv (r,x) ⟨hr.trans hp.1,hp.2⟩)
    rw [j,norm_neg]
    exact L.le_opNorm _
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun r => f (r,x)) (a := 0) (b := u)
    (fun r _ => (vertical_deriv h x r).continuousAt.continuousWithinAt)
    (f' := fun r => Ederiv 0 f (r,x))
    (fun r _ => (vertical_deriv h x r).hasDerivWithinAt)
    (hz (show (0,x) ∈ iSlab (Iic 0) from ⟨le_refl (0:ℝ),hp.2⟩))
    (fun r hr => bound r hr.2.le) u ⟨hu,le_rfl⟩

lemma conn_vertical [ReflectionAPI] [Primitive] [PrimitivePhysical] [HalfTheory]
    [GeoExterior] [CovarianceAPI] [EdgeAPI] [SplitAPI]
    {a} (h : ConnVariation t a) (hz : EqOn a 0 (iSlab (Iic 0))) :
    EqOn (halfA₁ a) 0 (iSlab (Iic t)) ↔
    ∀ p ∈ iSlab (Iic t), a p 0 = halfA₂ (connDiff a) p 0 := by
  refine ⟨fun he _ hp => congrFun (conn_recover h he hp) _, ?_⟩
  intro he
  refine vertical_zero (gain_halfA₁.cm h.smooth) (gain_halfA₁.through_zero hz) ?_
  intro p hp
  have hi := congrFun (conn_exact h hp) 0
  rw [Pi.add_apply, Pi.add_apply, he p hp] at hi
  exact add_eq_right.mp hi

/-! ## Full variations and recovery -/

variable {u v : ESU → Phase}

lemma conn_variation (hu : PhaseVariation t u) :
    ConnVariation t (fun p => (u p).a) where
  smooth := cm_a hu.smooth
  fixes := hu.fixes
  wall p hp hz := (hu.wall p hp hz).vanishes

lemma conn_wall_time [SplitAPI] {a} (ha : ConnVariation t a)
    (p : ESU) (hp : p.1 ≤ t) (hz : ESU.z p = 0) : a p 0 = 0 := by
  rw [← tangent_time p (a p), ha.wall p hp hz]
  rfl

lemma phase_variation_sub [SplitAPI] [EdgeAPI]
    (hu : PhaseVariation t u) (hv : PhaseVariation t v) :
    PhaseVariation t (u - v) where
  smooth := hu.smooth.sub hv.smooth
  fixes p hp i := fixes_sub (hu.fixes p hp i) (hv.fixes p hp i)
  wall p hp hz := EdgeAPI.edge_sub (hu.wall p hp hz) (hv.wall p hp hz)

lemma phase_variation_of_book [StagePt] [Period] [SplitAPI] {s}
    (hb : Background pump) (hu : Book s t u) : PhaseVariation t (u - pump) where
  smooth := hu.smooth.sub hb.smooth
  fixes p hp i := fixes_sub ((hu.good p hp).fixes i) ((hb.good p).fixes i)
  wall := hu.wall

lemma trace_high [SplitAPI] [EdgeAPI] (hu : PhaseVariation t u)
    (p : ESU) (hp : p.1 ≤ t) (hz : ESU.z p = 0) :
    traceTwo p (high u p) :=
  EdgeAPI.traceTwo_add
    (trace_highDiff (order_one (cm_c hu.smooth) p)
      (fun x h hz => (hu.wall x h hz).c) hp hz)
    (hu.wall p hp hz).f

variable [Primitive] [PrimitivePhysical] [HalfTheory] [ReflectionAPI]
  [SplitAPI] [GeoExterior] [EdgeAPI]

lemma recover_F (hu : PhaseVariation t u) (hg : HalfGauged t u) :
    EqOn (fun p => (u p).F)
      (halfC₃ (highDiff₂ (high u)) - halfR₂ (high u)) (iSlab (Iic t)) := by
  intro p hp
  have hc := cm_high hu.smooth
  have he := high_exact hc (trace_high hu) hp
  have hd := highDiff_eqOn (cm_c hu.smooth) (gain_halfC₂.cm hc)
    (slab_thick t) hg.potential hp
  rw [Pi.add_apply, Pi.add_apply, ← hd] at he
  rw [Pi.sub_apply, eq_sub_iff_add_eq]
  exact add_left_cancel ((add_assoc _ _ _).symm.trans he.symm)

public theorem make [CovarianceAPI] [Kinematics] [ChangeAPI] : Recovery where
  gain_halfA₁ := gain_halfA₁
  gain_halfA₂ := gain_halfA₂
  gain_halfC₂ := gain_halfC₂
  gain_halfC₃ := gain_halfC₃
  gain_halfR₂ := gain_halfR₂
  conn_exact := conn_exact
  halfA₁_fixes := halfA₁_fixes
  halfA₁_wall := halfA₁_wall
  halfA₂_connDiff := halfA₂_connDiff
  conn_wall_time := conn_wall_time
  high_exact := high_exact
  traceOne_halfC₂ := traceOne_halfC₂
  conn_vertical := conn_vertical
  gauged_iff := gauged_iff
  conn_variation := conn_variation
  trace_high := trace_high
  phase_variation_sub := phase_variation_sub
  phase_variation_of_book := phase_variation_of_book
  halfGauged_sub := halfGauged_sub
  recover_conn hu hg := conn_recover (conn_variation hu) hg.conn
  recover_F := recover_F
  cm_high := cm_high

end Northern
end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Adapter.Splitting.make
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Adapter.Changing.makeRaw
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Adapter.Model.make
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Northern.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
