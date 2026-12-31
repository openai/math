module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Kite
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Local
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Prices
public import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Integral

/-!
# The finished pillow

`Kite.design`: small local grafts into `kite`, so each inner corner
has a regular bud chart. This first draft already enjoys the topological
mapping properties. Its Jacobian descends to a regular density (`dye`).
We can therefore finish by a density adjustment on the disk. Use
`Density.map` so as to keep concentric circles concentric.

Unusually it's unnecessary to **compute** total area or the final area
factor. We simply normalize the adjustment for boundary radius 1. Since
the density was constant on a collar, the angle doesn't change there and
the squared depth coordinate changes linearly, with exactly the right factor
for a brim chart.

At the equator we need something more precise: a specific horizontal loop
of the torus must go to a round circle at **uniform speed**. In that strip
the squared radial coordinate depends only on the second torus coordinate,
and we know its slope is positive. So this follows from constant Jacobian;
see `Pillow.spin`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology
variable [Scale]

section
variable {f g : Plane → Plane} {x : Plane}

lemma Panel.then_panel (h : Panel f x) (k : Panel g (f x)) :
    Panel (fun y => g (f y)) x := by
  refine ⟨h.av.thenAv k.av, ?_⟩
  rw [jac_comp k.av.reg.diff h.av.reg.diff]
  exact k.above.mul h.above

lemma Panel.congr (h : Panel f x) (e : g =ᶠ[aNhd x] f) : Panel g x := by
  refine ⟨h.av.congr e, ?_⟩
  rw [jac_congr (e.filter_mono (nhds_le_aNhd x))]
  exact h.above

lemma panel_shift {c} (l : Limited (x - c)) : Panel (fun y => y - c) x := by
  constructor
  · exact (AvMapAt.id.sub (.const c)).av l
  · rw [jac, fderiv_sub_const, fderiv_fun_id]
    have w : Above 1 := ⟨zero_lt_one, by ctrop⟩
    simpa [wedge]

end

namespace Kite

/-- Local graft, to be added to kite. -/
def graft : Corner → Plane → Plane
  | none => fun _ => 0
  | some i => fun x => flower i (stock x) - flower i (cmul x x)

def design : Plane → Plane :=
  put (fun i c x => kite (c + x) + graft i x)

variable {i : Corner} {c x : Plane}

private lemma graft_neg (i x) : graft i (-x) = graft i x := by
  cases i <;> simp [graft, stock_neg]

private lemma graft_out (i) (r : 1 / 10 ≤ rad x) : graft i x = 0 := by
  cases i <;> simp [graft, stock_top r]

private lemma drawing (h : Site i c) (r : rad x < 3 / 8) :
    design (c + x) = kite (c + x) + graft i x :=
  put_eq (g := kite) (fun i _ _ _ b _ => by
    rw [graft_out i ((by norm_num : (1 / 10 : 𝓡) ≤ 1 / 8).trans b.le), add_zero]) h r

lemma design_neg (x) : design (-x) = design x := by
  obtain ⟨i, c, v, h, r, rfl⟩ := presentation x
  rw [neg_add, drawing h r, drawing h.neg (by simpa), ← neg_add, kite_neg, graft_neg]

lemma design_periodic : LatticePeriodic design := by
  intro k e x
  obtain ⟨i, c, v, h, r, rfl⟩ := presentation x
  rw [drawing h r, add_right_comm, drawing (h.add e) r, add_right_comm, kite_periodic _ e]

private lemma graft_pin {j} (s : Site (some j) c) (r : rad (x - c) ≤ 1 / 8) :
    design x = flower j (stock (x - c)) := by
  have e := drawing s (r.trans_lt (by norm_num))
  rw [add_sub_cancel] at e
  rw [e]
  simp only [graft]
  rw [← (corners r).2, ← kite_periodic _ s.deck (pin j + _),
    show pin j + (x - c) + (c - post (some j)) = x by simp [post]; abel, add_sub_cancel]

lemma design_panel (a : Clear x) : Panel design x := by
  obtain ⟨i, c, s, r⟩ := at_site x
  have out : ∀ᶠ y in aNhd x, design y = kite y + graft i (y - c) := by
    filter_upwards [r] with _ b
    simpa using drawing s b
  cases i with
  | none => exact (panel_kite a).1.congr (by simpa [graft, EventuallyEq] using out)
  | some j =>
    have tiny : Above (1 / 100) := ⟨by norm_num, by ctrop⟩
    have near := (rad_basis x).mem_of_mem tiny
    rcases le_total (9 / 80) (rad (x - c)) with b | b
    · apply (panel_kite a).1.congr
      filter_upwards [near, out] with y yx e
      rw [e, graft_out, add_zero]
      have yx' := (rad_sub_rev x y).trans_lt yx
      linear_combination rad_triangle x y c + b + yx'
    · obtain ⟨P, F⟩ := panel_stock (b.trans (by norm_num)) (by
        constructor <;> ptrop [a c s.center])
      have fix := ((panel_shift (by ptrop [b])).then_panel P).then_panel (flower_panel j F)
      apply fix.congr
      filter_upwards [near] with y yx
      exact graft_pin s (by linear_combination rad_triangle y x c + yx + b)

def draft : Pillow where
  proj := design
  J := 4 / 3
  budChart i x := flower i ((1 / 16 : 𝓡) • x)
  size := 1 / 16

private lemma bud_panel (i) (r : rad x < 1 / 16) : Panel (draft.budChart i) x := by
  unfold draft
  refine (panel_smul (by ptrop) (by ptrop) (by ptrop [r])).then_panel (flower_panel i ?_)
  rw [rad_smul, abs_of_nonneg (by norm_num)]
  linear_combination r / 16

lemma draft_positive : draft.Positive where
  J_pos := by unfold draft; norm_num
  J_bdd := by change 4 / 3 ≼ₐ 1; ctrop
  J_fat := by change 1 ≼ₐ 4 / 3; ctrop
  deck x _ e := design_periodic _ e x
  even := design_neg
  avr c := (design_panel c).av
  above c := (design_panel c).above
  size_bounds := by norm_num [draft]
  size_fat := by change 1 ≼ₐ 1 / 16; ctrop
  bud_chart i x r := by
    unfold draft at *
    have s : Site (some i) (pin i) := post_site _
    simp only at *
    rw [graft_pin s, add_sub_cancel_left, stock_bottom r.le, bud]
    simpa using r.le.trans (by norm_num : (1 / 16 : 𝓡) ≤ 1 / 8)
  bud_avr i _ r := (bud_panel i r).av
  bud_above i _ r := (bud_panel i r).above
  brim_range := by norm_num [Pillow.ratio, draft]
  brim_chart {x} r _ := by
    change rad x < 1 / 16 at r
    have e := drawing (site_none.mpr deck_zero) (r.trans (by norm_num))
    simp only [graft, zero_add, add_zero] at e
    rw [show draft.ratio = 2 / 3 by norm_num [Pillow.ratio, draft]]
    exact e.trans (corners (r.le.trans (by norm_num))).1

lemma draft_strip (l : -(7 / 24) ≤ x.2) (r : x.2 ≤ -(5 / 24)) :
    rsq (draft.proj x) = ((2 + 2 * x.2) / 3) ^ 2 := by
  obtain ⟨i, c, h, b⟩ := slot x
  have e := drawing h b
  rw [add_sub_cancel, graft_out, add_zero] at e
  · exact (congrArg rsq e).trans (kite_equator (clear_of_strip l r) l r)
  · exact le_trans (by norm_num) (equator_far l r _ h.center)

end Kite

namespace Pillow

variable {p : Pillow} {x y : Plane}

/-! ## Push the density downstairs -/

def stain (p : Pillow) : Corner → 𝓡
  | none => p.J
  | some i => jac (p.budChart i) 0 * 2

open Classical in
/-- The area factor pushed down, with the limiting value at each mark and
extended constantly over (and outside) the boundary. -/
def dye (p : Pillow) :=
  p.render fun x _ => if Center x then p.stain (reach x) else jac p.proj x

namespace Positive
variable (h : p.Positive)
include h

lemma dyed (n : ¬ Center x) : p.dye (p.proj x) = jac p.proj x := by
  have d : ¬ Deck x := fun k => n k.center
  rw [dye, h.render_eq (.inr ⟨d, rfl⟩), ite_eq_right n]
  intro w o
  rw [ite_eq_right (mt o.symm.center n), ite_eq_right n, o.jac_eq h.toLocal]

lemma stain (i) (l : p.Lifts y (post i)) : p.dye y = p.stain i := by
  have c := post_center i
  have n : ¬ Clear (post i) := fun a => a.not_center c
  rw [dye, h.render_eq l, ite_eq_left c, (post_site i).reach (by norm_num) n]
  intro w o
  rw [ite_eq_left (o.center c), ite_eq_left c, o.symm.reach n]

lemma dye_bud (i) (r : rad y < p.size) : p.dye (p.budChart i y) = jac (p.budChart i) y * 2 := by
  obtain ⟨x, rfl⟩ := bud_onto y
  rw [rad_bud] at r
  rw [← h.bud_chart i r]
  by_cases n : x = 0
  · rw [n, add_zero, bud_zero]
    exact h.stain (some i) (.inr ⟨not_deck_pin i, rfl⟩)
  have c : ¬ Center (pin i + x) := by
    rw [add_comm, center_add_iff (center_pin i), h.small_center r]
    exact n
  rw [h.dyed c, h.jac_pin i r n]

lemma pale (t : rad x < p.size) (l : p.Lifts y x) : p.dye y = p.J := by
  by_cases n : x = 0
  · subst x; exact h.stain none l
  rw [← (lifts_iff (mt (h.small_deck t).mp n)).mp l,
    h.dyed (mt (h.small_center t).mp n), h.area_brim t n]

lemma dye_collar (r : 1 - rsq y < p.ratio * p.size ^ 2) : p.dye y = p.J := by
  obtain ⟨_, t, l⟩ := h.in_collar ⟨h.size_pos, le_rfl⟩ r
  exact h.pale t l

lemma dye_av (l : Limited y) : AvRegAt p.dye y ∧ Above (p.dye y) := by
  rcases h.focus l with ⟨x, a, rfl⟩ | ⟨i, e⟩
  · refine ⟨(h.chart a).descend ((jac_av (h.avr a).map).congr ?_), ?_⟩
    · exact (clear_eventually a).mono fun _ c => h.dyed c.not_center
    · rw [h.dyed a.not_center]; exact h.above a
  cases i
  · have eq : p.dye =ᶠ[aNhd y] fun _ => p.J := by
      filter_upwards [e (rad_basis_zero.mem_of_mem h.size_above)]
      rintro _ ⟨v, r, k⟩
      exact h.pale r (by simpa [post] using k)
    exact ⟨(AvRegAt.const (by ptrop [h.J_bdd])).congr eq,
      (of_aNhd eq).symm ▸ (show Above p.J from ⟨h.J_pos, h.J_fat⟩)⟩
  · rename_i i
    obtain ⟨v, r, k⟩ := of_aNhd (e (rad_basis_zero.mem_of_mem h.size_above.div_two))
    have u : ∀ᶠ z in aNhd (bud v), rad z < p.size := by
      filter_upwards [(rad_basis _).mem_of_mem h.size_above.div_two] with z s
      have q := rad_triangle z (bud v) 0
      simp only [sub_zero, rad_bud] at q
      simp only [mem_ofPred] at r
      linear_combination q + s + r
    have v' : rad v < p.size := (rad_bud v ▸ of_aNhd u)
    rw [← (lifts_iff (h.small_pin v' i)).mp k, h.bud_chart i v']
    have f := h.flower i (of_aNhd u)
    refine ⟨f.descend (((jac_av f.av.map).mul (AvRegAt.const (by ptrop))).congr
      (u.mono fun _ v => h.dye_bud i v)), ?_⟩
    rw [h.dye_bud i (of_aNhd u)]
    exact f.above.mul ⟨zero_lt_two, by ctrop⟩

lemma dye_bounds (y) : Limited (p.dye y) ∧ Above (p.dye y) := by
  rcases le_total (rsq y) 1 with s | s
  · obtain ⟨a, b⟩ := h.dye_av (show Limited y by ptrop [s])
    exact ⟨a.limited, b⟩
  · rw [h.dye_collar ((sub_nonpos.mpr s).trans_lt (h.ratio_above.mul h.size_above.sq).pos)]
    exact ⟨by ptrop [h.J_bdd], h.J_pos, h.J_fat⟩

lemma dye_regular : Regular p.dye := by
  have f : RegularOn p.dye {y | rsq y < 2} :=
    regularOn_of_av (fun _ (r : rsq _ < _) => by ptrop [r])
      fun _ (r : rsq _ < _) => (h.dye_av (by ptrop [r])).1
  have g : RegularOn p.dye {y | 1 < rsq y} :=
    (RegularOn.const _).congr fun _ s =>
      h.dye_collar ((sub_neg.mpr s).trans (h.ratio_above.mul h.size_above.sq).pos)
  apply (f.union g ((OpenRep.Iio _).preimage regular_rsq.ni)
    ((OpenRep.Ioi _).preimage regular_rsq.ni)).mono
  exact fun y _ => (le_or_gt (rsq y) 1).imp_left fun s => s.trans_lt one_lt_two

end Positive

/-! ## The equator -/

lemma spin (h : p.Positive)
    (area : ∀ x, Clear x → jac p.proj x = p.J)
    {d} (D : 0 < d)
    (depth : ∀ s v, dirDerivWithin univ v (fun x => rsq (p.proj x)) (s, -(1 / 4)) = 2 * (d * v.2)) :
    ∀ s, p.proj (s, -(1 / 4)) = rot (-s) p.anchor := by
  let f (s : 𝓡) := p.proj (s, -(1 / 4))
  have dx (s : 𝓡) (v) :
      HasRegularDerivAlongAt (s, -(1 / 4)) v p.proj (fderiv 𝓡 p.proj (s, -(1 / 4)) v) :=
    ⟨(h.avr (equator_clear s)).reg, dirDerivWithin_univ ..⟩
  have radial (s v) : dot (f s) (fderiv 𝓡 p.proj (s, -(1 / 4)) v) = d * v.2 :=
    mul_left_cancel₀ two_ne_zero ((Asymptotic.CDAt.rsq (dx s v)).eqn.symm.trans (depth s v))
  let k := p.J / d / (2 * cpi)
  have kp := mul_pos zero_lt_two cpi_pos
  have K : 0 < k := div_pos (div_pos h.J_pos D) kp
  have speed (s) : fderiv 𝓡 p.proj (s, -(1 / 4)) (1, 0) + (2 * cpi * k) • perp (f s) = 0 := by
    have id (z u v : Plane) : dot z v • u + wedge u v • perp z = dot z u • v := by
      ext <;> simp [wedge, dot, perp] <;> ring
    unfold k
    rw [mul_div_cancel₀ _ kp.ne']
    refine smul_right_injective _ D.ne' ?_
    dsimp only
    rw [smul_add, smul_zero, smul_smul, mul_div_cancel₀ _ D.ne',
      ← area _ (equator_clear s), jac]
    let A := fderiv 𝓡 p.proj (s, -(1 / 4))
    have e := id (f s) (A (1, 0)) (A (0, 1))
    simpa only [A, radial, mul_zero, zero_smul, mul_one] using e
  have fixed (s) : rot (k * s) (f s) = f 0 := by
    have F : Regular f :=
      h.local_reg.comp (.prod .id (.const _)) (fun s _ => (equator_clear s).not_center)
    have g : Regular (fun s => rot (k * s) (f s)) := by fun_prop
    suffices rot (k * s) (f s) = rot (k * 0) (f 0) by simpa
    refine (g.ni.mono (subset_univ _)).eq_of_deriv_zero (fun t _ => ?_)
    have u : HasRegularDerivAlongAt t 1 (fun s => k * s) k := by jets; simp
    have i : HasRegularDerivAlongAt t 1 (fun s => (s, -(1 / 4 : 𝓡))) (1, 0) := by jets; rfl
    have j := Asymptotic.CDAt.rot u
      (HasRegularDerivAlongAt.comp (f := fun s => (s, -(1 / 4 : 𝓡))) (dx t _) i)
    rw [← rot_perp, ← rot_smul, ← rot_add_right, speed t] at j
    simpa only [rot_apply_zero] using j.hasDerivAt.hasDerivWithinAt
  have z : f 0 ≠ 0 := by
    intro e
    have r := radial 0 (0, 1)
    rw [e, dot_zero_left, mul_one] at r
    exact D.ne r
  have e (s) : f s = rot (-(k * s)) (f 0) := by rw [← fixed s, rot_neg_rot]
  have period (s) : s ∈ cInt ↔ k * s ∈ cInt := by
    have nd (t) : ¬ Deck (t, -(1 / 4)) := fun a => (equator_clear t).not_center a.center
    have torus : f s = f 0 ↔ s ∈ cInt := by
      rw [show f s = f 0 ↔ Orb (s, -(1 / 4)) (0, -(1 / 4)) from h.fiber (nd _) (nd _)]
      simp [Orb, Deck]; exact fun a _ => a
    obtain ⟨t, -, q⟩ := polar (f 0)
    rw [← torus, e s, ← q, rot_smul, rot_circ, smul_right_inj (rad_pos.mpr z).ne',
      circ_eq, add_sub_cancel_right, neg_mem_iff]
  have g : 1 ≤ k := one_le_int (by simpa using (period 1).mp (one_mem _)) K
  have l : 1 ≤ k⁻¹ := one_le_int
    ((period _).mpr (by rw [mul_inv_cancel₀ K.ne']; exact one_mem _)) (inv_pos.mpr K)
  have q : k = 1 := ((one_le_inv₀ K).mp l).antisymm g
  intro s
  change f s = rot (-s) (f 0)
  rw [e s, q, one_mul]

end Pillow

namespace Kite
open Density Density.Positive

/-! ## Area adjustment -/

def wash (y) := (draft.dye y)⁻¹

lemma positive : Density.Positive wash :=
  ⟨draft_positive.dye_regular.inv (fun y _ => (draft_positive.dye_bounds y).2.pos.ne'),
    fun y => inv_pos.mpr (draft_positive.dye_bounds y).2.pos⟩

lemma ordinary : Density.Ordinary wash := by
  refine Density.avr positive.reg
    (fun y l => (draft_positive.dye_av l).1.inv (draft_positive.dye_av l).2.fat) positive.pos ?_
  intro y
  unfold wash
  ptrop [(draft_positive.dye_bounds y).1, (draft_positive.dye_bounds y).2.pos]

def norming := (factor wash (axis 1))⁻¹

lemma norming_above : Above norming := by
  have l := (ordinary.factor_avr (show Limited (axis 1) by unfold axis; ptrop)).limited
  exact ⟨inv_pos.mpr (positive.factor_pos _),
    by unfold norming; ptrop [l, ordinary.fat (axis 1)]⟩

lemma norming_bdd : Limited norming := by unfold norming; ptrop [ordinary.fat (axis 1)]

def finish (x) := norming • Density.map wash x

def J := norming ^ 2

lemma finish_av : AvReg finish := (AvReg.const norming_bdd).smul ordinary.map_avr

lemma finish_jac (x) : jac finish x = J / draft.dye x := by
  unfold finish
  rw [jac_comp (g := (norming • ·)) _ (positive.regular_map.regAt univ_mem).diff,
    jac_smul, positive.jac_eq, wash, div_eq_mul_inv]
  · rfl
  · fun_prop

def cost (t : 𝓡) := 2 * t * avg wash (axis t)

lemma radial_finish (x) (t : 𝓡) (e : rsq x = t ^ 2) :
    rsq (finish x) = J * intervalIntegral 0 t cost := by
  rw [finish, rsq_smul, J, show intervalIntegral 0 t cost = _ from (positive.area_axis t).symm]
  apply congrArg (_ * ·)
  rw [le_antisymm_iff, positive.radial_le, positive.radial_le, e, rsq_axis]; exact ⟨le_rfl, le_rfl⟩

lemma budget : J * intervalIntegral 0 1 cost = 1 := by
  rw [← radial_finish (axis 1) _ (rsq_axis 1), finish, rsq_smul, norming, rsq_map,
    rsq_axis, one_pow, mul_one, ← mul_pow, inv_mul_cancel₀ (positive.factor_pos _).ne', one_pow]

lemma cost_ni : NearlyInternal cost := ni_ray positive.reg _

lemma wash_collar {x} (s : 1 - rsq x < draft.ratio * draft.size ^ 2) :
    wash x = draft.J⁻¹ := by rw [wash, draft_positive.dye_collar s]

lemma finish_collar {x} (s : 1 - rsq x < draft.ratio * draft.size ^ 2) (r : rsq x ≤ 1) :
    rsq (finish x) = 1 - J * draft.J⁻¹ * (1 - rsq x) := by
  have b : rad x ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [sq_rad]
  have e : intervalIntegral (rad x) 1 cost = (1 - rsq x) * draft.J⁻¹ := by
    rw [intervalIntegral_eq_sub (F := fun t => t ^ 2 * draft.J⁻¹) (by fun_prop)]
    · rw [sub_mul, sq_rad, one_pow]
    intro t k
    have u : rsq x ≤ rsq (axis t) := by
      rw [rsq_axis, ← sq_rad]
      exact pow_le_pow_left₀ (rad_nonneg x) ((uIcc_of_le b ▸ k).1) _
    rw [cost, avg_congr (σ := fun _ => draft.J⁻¹) (fun _ f =>
      wash_collar ((sub_le_sub_left (u.trans_eq f.symm) _).trans_lt s)), avg_const]
    exact (by simpa using ((hasDerivAt_id' t).pow 2).mul_const draft.J⁻¹ :
      HasDerivAt _ _ t).hasDerivWithinAt
  rw [radial_finish _ _ (sq_rad x).symm]
  have f : intervalIntegral 0 (rad x) cost + intervalIntegral
    (rad x) 1 cost = intervalIntegral 0 1 cost :=
    intervalIntegral_add_adjacent (cost_ni.mono (subset_univ _)) (cost_ni.mono (subset_univ _))
  rw [e] at f
  linear_combination J * f + budget

lemma finish_brim {x} (r : rad x < draft.size) (n : x ≠ 0) :
    finish (draft.proj x) = brim (J / 2) x := by
  let y := draft.proj x
  have e : rsq y = 1 - draft.ratio * rsq x := draft_positive.brim_rsq r n
  have s : 1 - rsq y < draft.ratio * draft.size ^ 2 := by
    rw [e, sub_sub_cancel, ← sq_rad]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ r (rad_nonneg x) (by decide))
      draft_positive.ratio_above.pos
  have b : rsq y ≤ 1 := e.trans_le
    (sub_le_self _ (mul_nonneg draft_positive.ratio_above.pos.le (rsq_nonneg _)))
  have u : rsq (finish y) = 1 - J / 2 * rsq x := by
    rw [finish_collar s b, e, sub_sub_cancel, Pillow.ratio]
    field_simp [draft_positive.J_pos.ne']
  have m : Density.map wash y = factor wash y • y := by
    apply map_on_circle draft.J⁻¹
    intro z e
    exact wash_collar (by rwa [e])
  let a := norming * factor wash y
  have ap := mul_pos norming_above.pos (positive.factor_pos y)
  have f : finish y = a • y := by rw [finish, m, smul_smul]
  change finish y = _
  rw [brim, double, ← u, ← rad, f, rad_smul, abs_of_pos ap]
  have v : y = (rad y / rsq (mirror x)) • cmul (mirror x) (mirror x) := by
    rw [rad, e]
    exact draft_positive.brim_chart r n
  exact (congrArg (a • ·) v).trans (by rw [smul_smul, mul_div_assoc])

def quilt : Pillow where
  proj x := finish (draft.proj x)
  J := J
  budChart i y := finish (draft.budChart i y)
  size := min draft.size norming⁻¹

lemma depth (s v) :
    dirDerivWithin univ v (fun x => rsq (quilt.proj x)) (s, -(1 / 4)) =
      2 * (J * cost (1 / 2) / 3 * v.2) := by
  let t (x : Plane) := (2 + 2 * x.2) / 3
  let x : Plane := (s, -(1 / 4))
  have u : HasRegularDerivAlongAt x v t (2 * v.2 / 3) := by unfold t; jets; ring
  have d := ((hasDerivAt_intervalIntegral cost_ni 0 _).const_mul J).comp_hasFDerivAt
    x u.reg.diff.hasFDerivAt
  rw [dirDerivWithin_univ, (d.congr_of_eventuallyEq ?_).fderiv]
  · rw [smul_apply, ← dirDerivWithin_univ, u.eqn,
      show t x = 1 / 2 by norm_num [t, x], smul_eq_mul]
    ring
  · filter_upwards [continuous_snd.continuousAt (Icc_mem_nhds
      (by norm_num : -(7 / 24) < x.2) (by norm_num : x.2 < -(5 / 24)))] with z hz
    exact radial_finish _ _ (draft_strip hz.1 hz.2)

lemma good : quilt.Good := by
  have j : Above J := norming_above.sq
  have w : Above quilt.size := draft_positive.size_above.min
    ⟨inv_pos.mpr norming_above.pos, by ptrop [norming_bdd, norming_above.pos]⟩
  have l : quilt.size ≤ draft.size := min_le_left ..
  have lift {f : Plane → Plane} {x} (h : AvRegAt f x) :=
    (finish_av h.limited).comp h
  have loc : quilt.Local := {
    J_pos := j.pos
    J_bdd := by change norming ^ 2 ≼ₐ 1; ptrop [norming_bdd]
    J_fat := j.fat
    deck x _ d := congrArg finish (draft_positive.deck x d)
    even x := congrArg finish (draft_positive.even x)
    avr a := lift (draft_positive.avr a)
    size_bounds := ⟨w.pos, l.trans draft_positive.size_bounds.2⟩
    size_fat := w.fat
    bud_chart i _ r := congrArg finish (draft_positive.bud_chart i (r.trans_le l))
    bud_avr i _ r := lift (draft_positive.bud_avr i (r.trans_le l))
    brim_range := by
      have k : quilt.size * norming ≤ 1 :=
        (le_div_iff₀ norming_above.pos).mp (by rw [one_div]; exact min_le_right ..)
      change norming ^ 2 / 2 * _ ≤ _
      linear_combination (pow_le_pow_left₀ (mul_nonneg w.pos.le norming_above.pos.le) k 2) / 2
    brim_chart r n := finish_brim (r.trans_le l) n
  }
  have jacobian {f : Plane → Plane} {x} (h : AvRegAt f x) :
      jac (fun y => finish (f y)) x = J / draft.dye (f x) * jac f x := by
    rw [jac_comp (finish_av h.limited).reg.diff h.reg.diff, finish_jac]
  have area (x) (a : Clear x) : jac quilt.proj x = quilt.J := by
    refine (jacobian (draft_positive.avr a)).trans ?_
    rw [draft_positive.dyed a.not_center, div_mul_cancel₀ _ (draft_positive.above a).pos.ne']
    rfl
  have slope : 0 < J * cost (1 / 2) / 3 :=
    div_pos (mul_pos j.pos (mul_pos (by norm_num) (positive.avg_pos _))) (by norm_num)
  apply loc.good area _ (fun h => Pillow.spin h area slope depth)
  intro i y r
  have f := draft_positive.flower i (r.trans_le l)
  refine (jacobian f.av).trans ?_
  rw [draft_positive.dye_bud i (r.trans_le l), show quilt.J = J by rfl]
  field_simp [f.above.pos.ne']

end Kite

theorem exists_pillow : ∃ p : Pillow, p.Good := ⟨_, Kite.good⟩

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
