module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.GearingUpForEntryConstruction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RibbonSeparationPrinciple
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Proper

/-!
# Sheet overgraphs in the folding plane

Translate/reflect the keel by deck symmetries. Each lift is the graph
of a function (`sheet`) above the entire abscissa line. Distinct graphs
don't cross; there are no finite-height accumulation issues in the
following concrete sense: at each gap point we can find nearest sheets
above and below (then adjacent globally by noncrossing).

In particular there isn't any need to choose a nearly-internal order
type on the set of lifts.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

namespace Dye

variable [Scale]

section

variable [Canal]

def hori (x : 𝓡) := (keel x).1
def label := Function.invFun hori

/-- Circuit coordinate of point on lift `d`. -/
def index (d : Shift) (u : 𝓡) := label (d⁻¹.fst u)

/-- Height of keel lift over an abscissa. -/
public def sheet (d : Shift) (u : 𝓡) : 𝓡 := (d.act (keel (index d u))).2

def rail (d : Shift) (u : 𝓡) : Plane := (u, sheet d u)

variable [Setting] [MovingLoop] [MovingLoop.Wind] [Dug]

theorem keel_jet (x) :
    PositiveOrderJetBound (cap1 x) keel x (costs 1 ×ˢ costs 1) := by
  rw [← cost_plane]
  exact (Dug.jet (banks_zero x)).comp (f := fun x => (x, (0 : 𝓡)))
    ((PositiveOrderJetBound.refl _ (zero_cap1 x)).prod (.const _ unit_zero)) cost_add

theorem hori_regular : Regular hori := keel_regular.fst

theorem hori_deriv (x) : deriv hori x = (deriv keel x).1 := by
  unfold hori
  rw [deriv_as_dirDerivWithin, deriv_as_dirDerivWithin]
  exact (keel_regular.atPoint.cdat 1).fst.eqn

theorem invertible :
    Function.Bijective hori ∧ ∀ x, Function.Bijective (fderiv 𝓡 hori x) := by
  refine hori_regular.invertible_of_deriv zero_lt_one fun x => ?_
  rw [hori_deriv, Dug.speed]
  exact g_low x

theorem bij : Function.Bijective hori := invertible.1

theorem hori_label (u) : hori (label u) = u := Function.rightInverse_invFun bij.2 u

theorem hori_norm (x v) : ‖dirDerivWithin univ v hori x‖ = ‖gg x‖ * ‖v‖ := by
  rw [dirDerivWithin_as_smul_deriv, hori_deriv, norm_smul, Dug.speed, mul_comm]

theorem label_regular : Regular label := by
  have r : RegularOn label (hori '' univ) :=
    hori_regular.leftInv .univ (fun x _ => invertible.2 x)
      (fun _ _ => Function.leftInverse_invFun bij.1 _)
  rwa [image_univ, bij.2.range_eq] at r

theorem label_jet (u) : PositiveOrderJetBound (costs 1) label u (cap1 (label u)) := by
  have h : PositiveOrderJetBound (costs 1) (hori ∘ label) u (costs 1) := by
    rw [show hori ∘ label = fun u => u from funext hori_label]
    exact unit_id
  refine .of_comp label_regular.atPoint hori_regular.atPoint h unit_zero cost_sub
    (fun vs m l => (keel_jet _).fst.maps vs m (by rintro rfl; simp at l)) ?_
  intro v hv
  change ‖dirDerivWithin _ v hori (label u)‖ ≤ 1 at hv
  rw [hori_norm] at hv
  change ‖v‖ ≤ reach (label u)
  trop [hv, g_low (label u)]

section
variable (d : Shift)

theorem index_regular : Regular (index d) := label_regular.after d⁻¹.fst_regular

theorem index_jet (u) : PositiveOrderJetBound (costs 1) (index d) u (cap1 (index d u)) :=
  (label_jet _).comp (d⁻¹.fst_jet u) cost_add

public theorem sheet_regular : Regular (sheet d) :=
  (d.reg.after (keel_regular.after (index_regular d))).snd

public theorem sheet_jet (u) : PositiveOrderJetBound (costs 1) (sheet d) u (costs 1) := by
  have h := (keel_jet _).comp (index_jet d u)
  rw [← cost_plane] at h
  have j := (d.jet _).comp (h cost_add) cost_add
  rw [cost_plane] at j
  exact j.snd

theorem sheet_lip (u v) : ‖sheet d u - sheet d v‖ ≤ ‖u - v‖ := by
  simpa using ((sheet_regular d).ni.onSet (S := uIcc v u)).norm_sub_le'
    (fun _ _ => (sheet_regular d).atPoint.diff.hasDerivAt.hasDerivWithinAt)
    (fun x _ => (cost_deriv (sheet_jet d x)).norm)

public theorem keel_injective : Function.Injective keel :=
  fun _ _ h => bij.1 (congrArg Prod.fst h)

theorem rail_regular : Regular (rail d) := RegularOn.id.prod (sheet_regular d)

theorem get (u) : d.act (keel (index d u)) = rail d u :=
  Prod.ext (by change d.fst (hori (label _)) = u; rw [hori_label, Shift.fst_inv]) rfl

theorem back (x) : index d (d.act (keel x)).1 = x := by
  rw [index, d.fst_act, d.inv_fst]
  exact Function.leftInverse_invFun bij.1 x

theorem on_rail (x) : sheet d (d.act (keel x)).1 = (d.act (keel x)).2 := by
  rw [sheet, back]

public theorem acts (e : Shift) (u) :
    sheet (d * e) (d.fst u) = d.s * sheet e u + d.k.2 := by
  have h := on_rail (d * e) (index e u)
  rw [Shift.mul_act, get] at h
  exact h

end

public theorem keel_sheet (x) : sheet 1 (keel x).1 = (keel x).2 := by simpa using on_rail 1 x

omit [Setting] [MovingLoop] [MovingLoop.Wind] [Dug] in
theorem rail_gap (d e : Shift) (u) :
    ‖rail d u - rail e u‖ = ‖sheet d u - sheet e u‖ := by
  simp [rail, Prod.norm_def]

/-! ### Separation and order -/

theorem apart {d e : Shift} (h : sheet d ≠ sheet e) (u) :
    reach (index d u) ≤ ‖sheet d u - sheet e u‖ := by
  by_contra! n
  rw [← rail_gap, ← get, ← get, ← d⁻¹.norm_act_sub, Shift.inv_act, ← Shift.mul_act] at n
  apply h
  funext v
  obtain ⟨x, hx⟩ := Dug.align n (index e v)
  rw [Shift.mul_act, get] at hx
  have hz := on_rail d x
  rw [← hx, Shift.act_inv] at hz
  exact hz

public theorem touch {d e : Shift} {u} (h : sheet d u = sheet e u) : sheet d = sheet e := by
  by_contra n
  have l := (reach_pos _).trans_le (apart n u)
  simp [h] at l

theorem order {d e : Shift} {u} (h : sheet d u < sheet e u) (v) :
    sheet d v < sheet e v := by
  by_contra! n
  obtain ⟨x, _, hx⟩ := (((sheet_regular d).sub (sheet_regular e)).ni.onSet
    (S := uIcc u v)).ivt
    (Icc_subset_uIcc ⟨sub_nonpos.mpr h.le, sub_nonneg.mpr n⟩)
  rw [touch (sub_eq_zero.mp hx)] at h
  exact lt_irrefl _ h

theorem above (u v) : ∃ d : Shift, v < sheet d u := by
  obtain ⟨x, xp, n⟩ := exists_col_pos_gt 1
  let p := (u, v + x)
  obtain ⟨k, hk, h⟩ := lattice_approx (p - keel 0)
  let d := Shift.shift hk
  let q := d.act (keel 0)
  have w : ‖p - q‖ ≤ 1 := by
    simpa only [q, d, Shift.shift_act, ← sub_sub] using h
  have f : ‖u - q.1‖ ≤ 1 := (le_max_left ..).trans w
  have s : ‖q.2 - (v + x)‖ ≤ 1 := by rw [norm_sub_rev]; exact (le_max_right ..).trans w
  have l : ‖sheet d u - q.2‖ ≤ 1 :=
    (on_rail d 0) ▸ (sheet_lip d u q.1).trans f
  refine ⟨d, sub_pos.mp (col_pos xp.le ?_)⟩
  rw [sub_sub, ← sub_add_sub_cancel (sheet d u) q.2 (v + x)]
  trop [l, s, n]

/-! ### Compact truncation

Restrict shifts to large compact sets; by periodicity this does
not lose sheets of interest. All we need is consistency at a
single height.
-/

theorem small_shift (R : ℝ) :
    ∃ A, ∀ d : Shift, ∀ u, ‖rail d u‖ ≤ R →
      ∃ e : Shift, ‖e.k‖ ≤ A ∧ sheet e u = sheet d u := by
  obtain ⟨B, hB⟩ := (keel_regular.ni.onSet (S := uIcc 0 1)).interval_bounded
  refine ⟨max R B, ?_⟩
  intro d u h
  let x := index d u
  let y := x - cfloor x
  obtain ⟨l, hl, per⟩ := Dug.period (cfloor_mem x)
  have keel_eq : keel x = keel y + l := by
    simpa [keel, y] using per _ (banks_zero y)
  let e := d * Shift.shift hl
  have at_y : e.act (keel y) = rail d u := by
    rw [Shift.mul_act, Shift.shift_act, ← keel_eq]
    exact get d u
  refine ⟨e, ?_, ?_⟩
  · rw [← at_y, Shift.act] at h
    trop [h, e.norm_s, hB y (Icc_subset_uIcc (Ico_subset_Icc_self (sub_cfloor_mem x)))]
  · have g := on_rail e y
    rw [at_y] at g
    exact g

theorem truncate (u) (R) :
    ∃ S : Set 𝓡, KSet S ∧
      (∀ d, ‖rail d u‖ ≤ R → sheet d u ∈ S) ∧
      (∀ v ∈ S, ∃ d, sheet d u = v) := by
  obtain ⟨A, hA⟩ := small_shift R
  obtain ⟨T, compact, incl, sub⟩ :=
    deck_cset.truncate (Metric.isBounded_closedBall (x := 0) (r := A))
  let Both : Set 𝓡 := {1} ∪ {-1}
  have hb : KSet Both := kSet_singleton.union kSet_singleton
  let F (p : 𝓡 × Plane) :=
    p.1 * (keel (label (p.1 * u + (-(p.1 • p.2)).1))).2 + p.2.2
  have eq (d : Shift) : sheet d u = F (d.s, d.k) := rfl
  have reg : Regular F :=
    (RegularOn.id.fst.mul (keel_regular.after (label_regular.after
      ((RegularOn.id.fst.mul (RegularOn.const _)).add
        ((RegularOn.id.fst.smul RegularOn.id.snd).neg.fst)))).snd).add RegularOn.id.snd.snd
  have kc : KSet (Both ×ˢ (uv '' T)) := hb.prod (compact.image (RegularOn.id.clm uv).ni)
  refine ⟨_, kc.image reg.ni.onSet, ?_, ?_⟩
  · intro d h
    obtain ⟨e, size, val⟩ := hA d u h
    exact ⟨(e.s, e.k), ⟨e.sign,
      ⟨_, incl ⟨e.lattice, by simpa using size⟩, uv_xy _⟩⟩, (eq e).symm.trans val⟩
  · rintro _ ⟨⟨s, k⟩, ⟨hs, hk⟩, rfl⟩
    change k ∈ uv '' T at hk
    obtain ⟨k, hk, rfl⟩ := hk
    exact ⟨⟨s, hs, uv k, lattice_uv (sub hk)⟩, eq _⟩

theorem upper {u v} (h : ∀ d, sheet d u ≠ v) :
    ∃ d, v < sheet d u ∧ ∀ e, v < sheet e u → sheet d u ≤ sheet e u := by
  obtain ⟨a, ha⟩ := above u v
  obtain ⟨S, kS, incl, sub⟩ := truncate u (max ‖u‖ (max ‖v‖ ‖sheet a u‖))
  obtain ⟨K, kK, enter, exit⟩ := kS.superlevel NearlyInternalOn.id v
  have key (d) (ld : v < sheet d u) (rd : sheet d u ≤ sheet a u) : sheet d u ∈ K := by
    refine enter ⟨incl d ?_, ld⟩
    rw [rail, Prod.norm_def]
    have i : sheet d u ∈ uIcc v (sheet a u) := Icc_subset_uIcc ⟨ld.le, rd⟩
    dsimp
    trop [col_step i]
  have mem := key a ha le_rfl
  obtain ⟨x, hx, hmin⟩ := kK.exists_isMinOn ⟨_, mem⟩ NearlyInternalOn.id
  obtain ⟨d, rfl⟩ := sub x (exit hx).1
  refine ⟨d, (exit hx).2.lt_of_ne (h d).symm, fun e le => ?_⟩
  by_contra! r
  exact r.not_ge (hmin (key e le (r.le.trans (hmin mem))))

theorem reflected (e : Shift) (u) :
    sheet (Shift.refl * e) (-u) = -sheet e u := by
  simpa [Shift.fst, Shift.refl] using acts Shift.refl e u

theorem lower {u v} (h : ∀ d, sheet d u ≠ v) :
    ∃ d, sheet d u < v ∧ ∀ e, sheet e u < v → sheet e u ≤ sheet d u := by
  have l (d) : sheet (Shift.refl * d) u = -sheet d (-u) := by simpa using reflected d (-u)
  have n (d) : sheet d (-u) ≠ -v := by
    intro hd
    exact h (Shift.refl * d) (by rw [l, hd, neg_neg])
  obtain ⟨d, hd, a⟩ := upper n
  refine ⟨Shift.refl * d, by rwa [l, neg_lt], fun e he => ?_⟩
  rw [l, le_neg, ← reflected]
  exact a _ (by rwa [reflected, neg_lt_neg_iff])

/-- An adjacent pair of sheets, in increasing order. -/
public structure Adj (d e : Shift) : Prop where
  lt (u) : sheet d u < sheet e u
  next {u} (c : Shift) (h : sheet d u < sheet c u) : sheet e u ≤ sheet c u

public theorem adjacent {u v} (h : ∀ d, sheet d u ≠ v) :
    ∃ d e, Adj d e ∧ sheet d u < v ∧ v < sheet e u := by
  obtain ⟨d, hd, a⟩ := lower h
  obtain ⟨e, he, b⟩ := upper h
  refine ⟨d, e, ⟨order (hd.trans he), ?_⟩, hd, he⟩
  intro w c l
  by_contra! r
  rcases lt_or_gt_of_ne (h c) with hl | hr
  · exact (order l u).not_ge (a _ hl)
  · exact (order r u).not_ge (b _ hr)

namespace Adj
variable {d e : Shift}

section

omit [Setting] [MovingLoop] [MovingLoop.Wind] [Dug]

public theorem prev (a : Adj d e) {u} (c) (h : sheet c u < sheet e u) : sheet c u ≤ sheet d u :=
  le_of_not_gt (fun l => h.not_ge (a.next _ l))

public theorem ne (a : Adj d e) : sheet d ≠ sheet e :=
  fun h => (a.lt 0).ne (congrFun h 0)

public theorem unique_up (a : Adj d e) {c} (b : Adj d c) : sheet e = sheet c :=
  funext fun u => le_antisymm (a.next _ (b.lt u)) (b.next _ (a.lt u))

end

public theorem plus (a : Adj d e) {s : Shift} (h : s.s = 1) : Adj (s * d) (s * e) := by
  constructor
  · intro u
    rw [← s.fst_inv u, acts, acts]
    simpa [h] using a.lt (s⁻¹.fst u)
  intro u c
  rw [← s.fst_inv u, ← mul_inv_cancel_left s c, acts, acts, acts s]
  simpa [h] using a.next (u := s⁻¹.fst u) (s⁻¹ * c)

public theorem minus (a : Adj d e) {s : Shift} (h : s.s = -1) : Adj (s * e) (s * d) := by
  constructor
  · intro u
    rw [← s.fst_inv u, acts, acts, add_lt_add_iff_right]
    simpa [h] using a.lt (s⁻¹.fst u)
  intro u c
  rw [← s.fst_inv u, ← mul_inv_cancel_left s c, acts, acts, acts s,
    add_lt_add_iff_right, add_le_add_iff_right]
  simpa [h] using a.prev (u := s⁻¹.fst u) (s⁻¹ * c)

end Adj
end

/-!
## Gap jets for adjacent or distant sheets

Single sheet slopes have ordinary unit jets. Here we prove something
stronger for *differences* across thin gaps: all derivatives of the
difference cost just the gap itself, even though we did not assume
high-order cross-strand compatibility of the band's displacement.

Argument:

* Read the width of a small gap also *before* displacement. More
  precisely, its sharp size equals that of the signed transverse
  height then (proof via area comparison; movement Lipschitz).
* The derivative of that signed height costs the gap too, by
  Lipschitz compatibility of the pre-motion tangents up to sign.
* Thus gap size doesn't change along a short interval; interpolate.
-/

section

open Gap.Ribbon (wedge_sub_left wedge_sub_right)

attribute [local trop_rule] norm_wedge_le

theorem wedge_stable {x y X Y : Plane} {g} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ g)
    (hx' : ‖X - x‖ < 1) (hy' : ‖Y - y‖ < g) (h : ‖wedge x y‖ = g) :
    ‖wedge X Y‖ = g := by
  refine (um_eq_of_near ?_).trans h
  rw [← sub_add_sub_cancel _ (wedge X y), ← wedge_sub_right, ← wedge_sub_left]
  trop [hx, hy, hx', hy', h]

variable [Canal] [MovingLoop]

def old (d : Shift) (u : 𝓡) := pre (index d u)

/-- Cross measurement before displacement. -/
def width (d e : Shift) (u : 𝓡) := wedge (deriv (old d) u) (old e u - old d u)

/-- Gap measured on the folding plane. -/
@[expose] public def slit (d e : Shift) (u : 𝓡) := sheet e u - sheet d u

variable [Setting]

def last (d : Shift) (u : 𝓡) := world (rail d u)

variable [MovingLoop.Wind] [Dug]

public theorem slit_regular (d e) : Regular (slit d e) := (sheet_regular _).sub (sheet_regular _)

theorem old_regular (d) : Regular (old d) := regular_pre.after (index_regular d)

theorem width_regular (d e) : Regular (width d e) :=
  Asymptotic.RegOn.wedge (regular_deriv (old_regular d)) ((old_regular e).sub (old_regular d))

theorem old_dir (d u) :
    ∃ a : 𝓡, ‖a‖ ≤ 1 ∧ deriv (old d) u = a • MovingLoop.tangent (now (index d u)) := by
  refine ⟨deriv (index d) u * gg (index d u), ?_, ?_⟩
  · trop [(cost_deriv (index_jet d u)).norm, g_low (index d u)]
  refine (regular_pre.atPoint.diff.hasDerivAt.scomp u
    (index_regular d).atPoint.diff.hasDerivAt).deriv.trans ?_
  rw [deriv_pre, smul_smul]

section
variable [Params] [MovingLoop.Room]

theorem old_jet (d u) : JetBound (costs 1) (old d) u 1 :=
  (jet_pre _).comp (index_jet d u)

theorem almost (d e u) :
    ‖wedge (deriv (old d) u) (deriv (old e) u)‖ ≤ ‖old e u - old d u‖ := by
  obtain ⟨a, ha, hx⟩ := old_dir d u
  obtain ⟨b, hb, hy⟩ := old_dir e u
  let s := MovingLoop.tangent (now (index d u))
  let t := MovingLoop.tangent (now (index e u))
  have h : ‖wedge s t‖ ≤ ‖old e u - old d u‖ := by
    rw [norm_sub_rev, ← one_mul ‖_ - _‖]
    refine Gap.Ribbon.turn (y := index d u) (now_entry 0) le_rfl (MovingLoop.norm_tangent _).le ?_
    change ‖wedge s s‖ ≤ _
    rw [wedge_self]
    trop []
  rw [hx, hy, wedge_smul_left, wedge_smul_right]
  trop [ha, hb, h]

theorem deriv_width (d e u) :
    ‖deriv (width d e) u‖ ≤ ‖old e u - old d u‖ := by
  unfold width
  have j i := (old_jet i u).reg.diff.hasDerivAt
  have l := ((regular_deriv (old_regular d)).atPoint (x := u)).diff.hasDerivAt
  rw [(hasDerivAt_wedge l ((j e).fun_sub (j d))).deriv,
    wedge_sub_right _ _ (deriv (old d) u), wedge_self, sub_zero]
  trop [almost d e u, (cost_deriv (cost_deriv (old_jet d u).map).map).norm]

end

variable [Tour]

theorem last_regular (d) : Regular (last d) := world_regular.after (rail_regular d)

theorem last_eq (d u) : last d u = post (index d u) := by
  rw [last, ← get, world_fixed d]; exact Dug.place (banks_zero _)

theorem rail_high (d u) : 1 ≤ mark (rail d u) := by
  rw [← get, mark_fixed d]
  exact le_trans (by norm_num) (Dug.high (banks_zero _))

open Metric

theorem last_gap {d e u} (h : ‖slit d e u‖ < 1) :
    ‖last e u - last d u‖ = ‖slit d e u‖ := by
  rw [last, last, world_chord (rail_high _ _) (by rw [rail_gap]; exact h), rail_gap]
  rfl

variable [Params] [Rich] [MovingLoop.Room]

theorem motion (d u) : ‖deriv (old d) u - deriv (last d) u‖ < 1 := by
  rw [norm_sub_rev]
  have bound : ‖deriv (last d) u - deriv (old d) u‖ ≤ film.budget * ‖deriv (old d) u‖ := by
    have r := hasDerivAt_iff_tendsto_slope.mp ((last_regular d).atPoint (x := u)).diff.hasDerivAt
    have s := hasDerivAt_iff_tendsto_slope.mp (old_jet d u).reg.diff.hasDerivAt
    refine le_of_tendsto_of_tendsto' (r.sub s).norm (s.norm.const_mul _) fun t => ?_
    rw [slope_def_module, slope_def_module, ← smul_sub, norm_smul, norm_smul,
      mul_left_comm film.budget, last_eq, last_eq]
    exact mul_le_mul_of_nonneg_left (move_lip ..) (norm_nonneg _)
  trop [bound, Rich.good.budget.2, (cost_deriv (old_jet d u).map).norm]

theorem width_gap {d e u} (h : ‖slit d e u‖ < 1) :
    ‖width d e u‖ = ‖slit d e u‖ ∧ ‖deriv (width d e) u‖ ≤ ‖slit d e u‖ := by
  have q : ‖old e u - old d u‖ = ‖slit d e u‖ := by
    rw [← last_gap h, last_eq, last_eq, chord_post]; rfl
  refine ⟨?_, (deriv_width d e u).trans_eq q⟩
  rcases (norm_nonneg (slit d e u)).eq_or_lt with z | g
  · unfold width
    trop [q, z]
  let p := rail d u
  let r := rail e u
  have gap : ‖r - p‖ = ‖slit d e u‖ := rail_gap ..
  let w := dirDerivWithin univ (r - p) world p
  have err : ‖(last e u - last d u) - w‖ < ‖slit d e u‖ := by
    have a := unit_approx world_regular.onSet (fun z _ => world_jet z) h
      (mem_closedBall_self (x := p) g.le)
      (show r ∈ closedBall _ _ by rw [mem_closedBall, dist_eq_norm, gap])
    exact a.trans_lt (by trop [gap, g, h])
  have n : ‖(last e u - last d u) - (old e u - old d u)‖ < ‖slit d e u‖ := by
    rw [last_eq, last_eq]
    refine (move_lip ..).trans_lt ?_
    change film.budget * ‖old e u - old d u‖ < _
    trop [q, g, Rich.good.budget.2]
  refine wedge_stable (cost_deriv (old_jet d u).map).norm q.le (motion d u)
    (um_trans_lt (um_symm_lt n) err) ?_
  have t : HasRegularDerivAlongAt u 1 (rail d) (1, dirDerivWithin univ 1 (sheet d) u) :=
    HasRegularDerivAlongAt.id.prod ((sheet_regular d).atPoint.cdat _)
  unfold last w
  rw [deriv_as_dirDerivWithin, ((world_regular.atPoint.cdat _).comp t).eqn,
    dirDerivWithin_univ, dirDerivWithin_univ (f := world), wedge_fderiv, norm_mul,
    world_jac_unit (rail_high d u), one_mul]
  simp [wedge, r, p, rail, slit]

theorem slit_stable (d e) {u v : 𝓡} (h : ‖v - u‖ < 1) :
    ‖slit d e v‖ ≤ ‖slit d e u‖ := by
  have near {t} (ht : t ∈ uIcc u v) : ‖t - u‖ < 1 :=
    (col_step ht).trans_lt h
  have close {t} (ht : t ∈ uIcc u v) : ‖slit d e t - slit d e u‖ < 1 := by
    unfold slit
    rw [sub_sub_sub_comm]
    trop [near ht, sheet_lip e t u, sheet_lip d t u]
  rcases le_or_gt 1 ‖slit d e u‖ with big | small
  · trop [big, close right_mem_uIcc]
  have little {t} (ht : t ∈ uIcc u v) : ‖slit d e t‖ < 1 := by trop [close ht, small]
  rw [← (width_gap small).1, ← (width_gap (little right_mem_uIcc)).1]
  refine ((width_regular d e).ni.onSet.small_gronwall
    (fun _ _ => (width_regular d e).atPoint.diff.hasDerivAt.hasDerivWithinAt)
    ?_ zero_le_one (by simpa)).1
  intro t ht
  rw [one_mul, (width_gap (little ht)).1]
  exact (width_gap (little ht)).2

public theorem slit_jet (d e u) : JetBound (costs 1) (slit d e) u ‖slit d e u‖ := by
  let A := max 1 ‖slit d e u‖
  have size (x) (hx : x ∈ ball u 1) := slit_stable d e (u := u) (v := x)
    (by rwa [← dist_eq_norm])
  refine (slit_regular d e).interp isOpen_univ (subset_univ _)
    (JetThick.ball u 1).step (B := A) ?_ size u (mem_ball_self zero_lt_one)
  intro x hx
  have j : PositiveOrderJetBound (costs 1) (slit d e) x (costs A) :=
    (sheet_jet e x).sub (sheet_jet d x) (fun y hy z hz =>
      show ‖y - z‖ ≤ A from le_trans (cost_sub _ hy _ hz) (le_max_left ..))
  exact j.cjet ((size x hx).trans (le_max_right ..))

end

/-! ## Edge neighborhoods -/

variable [Setting] [MovingLoop] [MovingLoop.Wind] [Canal] [Dug]

@[expose] public def rise (d : Shift) (p : Plane) := p.2 - sheet d p.1

public theorem rise_regular (d) : Regular (rise d) :=
  RegularOn.id.snd.sub ((sheet_regular d).after RegularOn.id.fst)

public theorem rise_act (d e : Shift) (p) : rise (d * e) (d.act p) = d.s * rise e p := by
  rw [rise, Shift.fst_act, acts, rise]
  change d.s * p.2 + d.k.2 - _ = _
  rw [add_sub_add_right_eq_sub, mul_sub]

/-- Closer to d than any other sheet. -/
@[expose] public def Edge (d : Shift) (p : Plane) :=
  ∀ e, sheet d ≠ sheet e → ‖rise d p‖ < ‖slit d e p.1‖

theorem Z_rise {p} (hp : p ∈ banks) : ‖rise 1 (Z p)‖ ≤ ‖p.2‖ := by
  have h := Z_height hp
  rw [rise, ← sub_add_sub_cancel _ (sheet 1 (keel p.1).1)]
  have s : ‖(Z p).2 - sheet 1 (keel p.1).1‖ ≤ ‖p.2‖ := by
    rw [keel_sheet]
    exact (le_max_right ..).trans h
  have t : ‖(keel p.1).1 - (Z p).1‖ ≤ ‖p.2‖ := by rw [norm_sub_rev]; exact (le_max_left ..).trans h
  trop [s, (sheet_lip 1 _ _).trans t]

variable [Params] [MovingLoop.Room]

public theorem slit_min {d e} (h : sheet d ≠ sheet e) (u) :
    scalePowerNorm (-1.2) ≤ ‖slit d e u‖ := by
  rw [slit, norm_sub_rev]
  trop [apart h u, g_low (index d u), g_high (index d u)]

public theorem edge {d p} (h : ‖rise d p‖ < scalePowerNorm (-1.2)) : Edge d p :=
  fun _ he => h.trans_le (slit_min he _)

public theorem Z_edge [Tour] [Rich] {p} (hp : p ∈ thin) : Edge 1 (Z p) := by
  intro e he
  have b := thin_banks hp
  have r := (Z_rise b).trans_lt hp
  have hu : ‖(keel p.1).1 - (Z p).1‖ < 1 := by
    rw [norm_sub_rev]
    exact (le_max_left ..).trans_lt ((Z_height b).trans_lt b)
  refine r.trans_le (le_trans ?_ (slit_stable 1 e hu))
  have h := apart he ((1 : Shift).act (keel p.1)).1
  rw [back, Shift.one_act, norm_sub_rev] at h
  exact h

end Dye
end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
