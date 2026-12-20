module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagMod
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.J
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.StrongTilt
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut

/-!
# Single-location annealing estimate

Compare a flag modification with the corresponding tilt. Error
is nonnegative and bounded by loss quantities. Along fresh places
it tends to zero, even varying the score scale.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

variable {W : Coh} [W.Strict] {A : W.C.Ob}

namespace Place
variable (v : W.Place) {U Y : W.G.Cut}

lemma panel_formula (u : W.Reg A U) (y : W.Reg A Y) {l t : ℝ} (lt : l ≤ t) :
    W.deg (v.panel l t A Y) U =
      W.deg A U + v.weight * l * len U +
        v.weight * (t-l) * len (U ⊓ Y) + v.cutDefect (t-l) A.id U Y := by
  have p := sub_nonneg.mpr lt
  have u' := ((y.dom v).bound_panel (neg_nonpos.mpr p)).comm.reg_iff.mp u
  have sh := v.shift_panel (-(t-l)) 0 t A Y
  rw [zero_add, show -(t-l)+t = l by ring] at sh
  rw [← sh, v.deg_shift t u', v.panel_neg_zero,
      u.deg_modif p ((y.dom v).spec_le p),
      v.cutDefect_id p (u.dom v)]
  unfold gap; ring

lemma increment_lower (u : W.Reg A U) (y : W.Reg A Y)
    {B} {l s t : ℝ} (b : v.Bound l s A B) (st : s ≤ t) :
    v.weight * (t-s) * len (U ⊓ Y) ≤
      W.deg (W.join (v.panel l t A Y) B) U - W.deg B U := by
  have p := (y.dom v).bound_panel (b.le.trans st)
  have c := p.comm.symm.trans b.comm
  have val := c.deg_supermod (p.comm.reg_iff.mp u)
  have m := c.meet_left.meet (c.meet_right.trans b.hi)
  rw [(y.dom v).panel_meet b.le st] at m
  have w := m.deg_le (c.meet_left.reg_iff.mpr (p.comm.reg_iff.mp u))
  have d := v.cutDefect_mono (sub_nonneg.mpr b.le) (sub_le_sub_right st l)
    (f := A.id) (by wt) (u.dom v) (y.dom v)
  rw [v.panel_formula u y b.le] at w
  rw [v.panel_formula u y (b.le.trans st)] at val
  linear_combination w + val + d

lemma increment_upper (u : W.Reg A U) (y : W.Reg A Y)
    {B C} {s t : ℝ} (c : W.Comm A C) (st : s ≤ t)
    (m : W.meet C (v.shift s A) = B)
    (j : W.join C (v.shift s A) = v.panel s t A Y) :
    W.deg C U - W.deg B U - v.weight * (t-s) * len (U ⊓ Y)
      ≤ v.totalCutDefect A.id U Y := by
  have val := (c.symm.trans (v.comm_shift_right u.bundle s)).deg_supermod (c.reg_iff.mp u)
  rw [v.deg_shift s u, m, j, v.panel_formula u y st] at val
  refine le_trans ?_ (v.cutDefect_le_total (by wt) u y (sub_nonneg.mpr st))
  linear_combination val

variable [W.Metric] {X : W.G.Ob} {x : X.Flag}

/-- Degree excess from a single modification, compared with a tilt. -/
@[expose] public def excess (v : W.Place) (A : W.C.Ob) (x : X.Flag) (U : W.G.Cut) : ℝ :=
  W.deg (v.flagMod A x) U - W.deg A U - v.weight * pair x (indic (X.full.bound U))

lemma excess_bound (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) :
    0 ≤ v.excess A x U ∧
    v.excess A x U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  have le : U ≤ X.full := by rw [← h.eta]; exact u.le
  obtain ⟨B,b⟩ := v.builds_exists h hg
  have e : v.excess A x U =
      ∑ i : Fin g.n, (W.deg (B i.succ) U - W.deg (B i.castSucc) U -
        v.weight * g.jump i * len (U ⊓ x.atCut (g i.succ))) := by
    have eq := hg.pair_atCut (X.full.bound U)
    rw [show (X.full.bound U).val = U from inf_eq_left.mpr le] at eq
    rw [Finset.sum_sub_distrib, sum_rises (fun i => W.deg (B i) U), b.last, b.start,
        v.deg_shift _ u, excess, eq]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [e]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    rw [b.step]
    exact sub_nonneg.mpr
      (v.increment_lower u (h.reg _) (b.bound i.castSucc) (g.lt_succ i).le)
  · exact Finset.sum_le_sum fun i _ =>
      v.increment_upper u (h.reg _) (b.bound i.succ).comm (g.lt_succ i).le
        (b.grades i).1 (b.grades i).2

public lemma excess_nonneg (h : W.RFlag A x) (u : W.Reg A U) :
    0 ≤ v.excess A x U := by
  obtain ⟨_,hg⟩ := h.simple.levels
  exact (v.excess_bound h u hg).1

lemma excess_scale (h : W.RFlag A x) (u : W.Reg A U)
    {g : Levels} (hg : g.Supports x) {c : ℝ} (hc : 0 < c) :
    v.excess A (dil c x) U ≤
      ∑ i : Fin g.n, v.totalCutDefect A.id U (x.atCut (g i.succ)) := by
  refine (v.excess_bound (h.dil hc.le) u (hg.scale hc)).2.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atCut_dil hc, Levels.scale_val, mul_div_cancel_left₀ _ hc.ne']

public lemma excess_fresh (h : W.RFlag A x) (u : W.Reg A U)
    {v : ℕ → W.Place} (fresh : Pairwise fun i j => (v i).Coprime (v j))
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) :
    Tendsto (fun i => (v i).excess A (dil (c i) x) U) atTop (𝓝 0) := by
  obtain ⟨g,hg⟩ := h.simple.levels
  refine squeeze_zero (fun i => (v i).excess_nonneg (h.dil (hc i).le) u)
    (fun i => (v i).excess_scale h u hg (hc i)) ?_
  have hs (t : ℝ) := (summable_totalCutDefect v fresh (f := A.id)
    (by wt) u (h.reg t)).tendsto_atTop_zero
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i (_ : (i : Fin g.n) ∈ _) => hs (g i.succ))

variable {l r : ℝ}

lemma excess_increment (h : W.RFlag A x) (le : l ≤ r) (cap : InCap l r x)
    (u : W.Reg A U) (y : W.Reg A Y) (uy : U ≤ Y) :
    |v.excess A x Y - v.excess A x U| ≤ v.weight * (r-l) * (len Y - len U) := by
  let z (Z : W.G.Cut) := indic (X.full.bound Z)
  have lenz {Z : W.G.Cut} (hZ : W.Reg A Z) : len (z Z) = len Z := by
    have e : (X.full.bound Z).val = Z := inf_eq_left.mpr (h.eta ▸ hZ.le)
    exact (len_ind (X := X.Flag) _).trans (congrArg len e)
  have zuy : z U ≤ z Y :=
    ind_mono (show U ⊓ X.full ≤ Y ⊓ X.full from inf_le_inf_right _ uy)
  have p := pair_mono_diff cap.1 zuy
  have q := pair_mono_diff cap.2 zuy
  rw [pair_anchor_left, pair_anchor_left, lenz u, lenz y] at p q
  have b := h.bound v le cap
  have jb := (u.dom v).J_inc (y.dom v) b uy
  unfold excess
  rw [y.deg_lat b.lat, u.deg_lat b.lat]
  rw [abs_le]
  have pos := v.pos
  constructor
  · linear_combination v.weight * q + v.weight * jb.1
  · linear_combination v.weight * p + v.weight * jb.2

public lemma excess_lip (h : W.RFlag A x) (le : l ≤ r) (cap : InCap l r x)
    (u : W.Reg A U) (y : W.Reg A Y) :
    |v.excess A x U - v.excess A x Y| ≤ v.weight * (r-l) * dist U Y := by
  have z := u.inf y
  refine (abs_sub_le _ (v.excess A x (U ⊓ Y)) _).trans ?_
  rw [abs_sub_comm _ (v.excess A x Y)]
  refine (add_le_add (v.excess_increment h le cap z u inf_le_left)
    (v.excess_increment h le cap z y inf_le_right)).trans_eq ?_
  rw [Cut.dist_eq]
  simp only [d1, gap, inf_comm Y U]
  ring

end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
