module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Sweep
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Digits
import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull

/-!
# Index cuts

One cut (stem) per thickness list. At live indices these are exactly
projection kernels through *all* residual frames.

We realize these cuts using joins of sensors for individual walls. One
inclusion follows from killing all these sensors in final projection.
For equality we argue by induction: adding a new wall gives a gain by
projecting instead through the old index in a suitable frame; this gain
saturates the budget from the determinant formula.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

variable {s : Study} {x y : TI} {l : Wall}

namespace Study
variable (s : Study)

private def walls (w : WI) : s.L :=
  ⨆ l : w.support, (s.sweep default l (w l)).cut

/-- Index cut. -/
def stem (x : TI) : s.L := s.walls x.1 ⊔ s.X.dcut x.2

private lemma walls_zero : s.walls 0 = ⊥ := by
  simp [walls]

private lemma stem_zero_wall (d : DI) :
    s.stem (0, d) = s.X.dcut d := by simp [stem, walls_zero]

lemma stem_zero : s.stem 0 = ⊥ :=
  (s.stem_zero_wall 0).trans s.dcut_zero

private lemma walls_le {w : WI} {z : s.L} (h : ∀ l ∈ w.support,
    (s.sweep default l (w l)).cut ≤ z) : s.walls w ≤ z :=
  iSup_le fun l => h _ l.prop

private lemma sweep_le_walls {w : WI} {d : ℝ} (he : d = w l) (hd : d ≠ 0) :
    (s.sweep default l d).cut ≤ s.walls w := by
  subst d
  exact le_iSup_of_le (⟨l, Finsupp.mem_support_iff.mpr hd⟩ : w.support) le_rfl

private lemma sweep_le_stem {d : ℝ} (he : d = x.1 l) (hd : d ≠ 0) :
    (s.sweep default l d).cut ≤ s.stem x :=
  (s.sweep_le_walls he hd).trans le_sup_left

private lemma grow (hl : x.1 l = 0) (t) :
    s.stem x ≤ s.stem (x + TI.wall l.1 l.2 t) := by
  classical
  unfold stem
  simp only [Prod.snd_add, TI.wall_snd, add_zero, Prod.fst_add, TI.wall_fst, Prod.mk.eta]
  refine sup_le_sup (s.walls_le ?_) le_rfl
  intro m hm
  have hm' := Finsupp.mem_support_iff.mp hm
  have hne : l ≠ m := by rintro rfl; exact hm' hl
  exact s.sweep_le_walls (by simp [hne]) hm'

private lemma thick_pos (hx : s.p.Index s.E x) (hl : l ∈ x.1.support) :
    0 < x.1 l :=
  lt_of_le_of_ne (hx.wi.nonneg _) (Ne.symm (Finsupp.mem_support_iff.mp hl))

lemma stem_tagged [GeometryAPI] (hx : s.p.Index s.E x) :
    Tagged s.Z (s.stem x) := by
  apply Tagged.sup _ (s.dcut_tagged hx.di)
  exact Tagged.iSup (fun l => .level
    (s.sweep_valid _ (ray_wall hx.wi l.prop) (s.thick_pos hx l.prop)).listed _)

/-- Expected remaining length. -/
private def remainder (x : TI) := s.p.ρ x * max (s.p.w x) 0

private lemma remainder_nonneg (x) : 0 ≤ s.remainder x :=
  mul_nonneg (s.p.ρ_nonneg _) (le_max_right ..)

private lemma remainder_zero (hx : s.p.Index s.E x) (hd : ¬ s.p.Live s.E x) :
    s.remainder x = 0 :=
  le_antisymm (not_lt.mp (mt (s.p.live_iff hx).mpr hd)) (s.remainder_nonneg x)

private lemma remainder_live (hx : s.p.Live s.E x) :
    s.remainder x = s.p.ρ x * s.p.w x := by
  rw [remainder, max_eq_left hx.pos.le]

private lemma remainder_base {d : DI} (hd : 0 ≤ d) :
    len (s.stem (0, d)) = 1 - s.remainder (0, d) := by
  rw [s.stem_zero_wall, s.dcut_len hd, remainder, s.p.ρ_congr (x := (0, d)) (y := 0) rfl, s.p.ρ_zero]
  rw [eq_sub_iff_add_eq, ← mul_add]
  convert inv_mul_cancel₀ s.Wpos.ne' using 2
  change min _ _ + max ((s.p.W : ℝ) - DI.wt d) 0 = _
  rcases le_total (DI.wt d) (s.p.W : ℝ) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]

end Study

namespace Hatch
variable (h : Hatch s x)

/-- Remainder lost to any one additional wall charge. -/
lemma loss {j} (hj : h.r.row j = l.1) (t : ℝ) :
    (s.p.ρ x * s.p.w x) -
      s.p.ρ (x + TI.wall l.1 l.2 t) * s.p.w x =
    s.p.ρ x * s.p.w x * (min t (h.r.a j) / h.r.a j) := by
  rw [h.live.ρ_wall, ← hj, h.span_row]
  have ha := h.ready.apos j
  rcases le_total t (h.r.a j) with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr ((div_le_one ha).mpr hle))]
    ring
  · rw [min_eq_right hle, div_self ha.ne',
      max_eq_right (sub_nonpos.mpr ((one_le_div ha).mpr hle))]
    ring

private lemma remainder_loss {j} (hj : h.r.row j = l.1) (t : ℝ) :
    s.remainder x - s.remainder (x + TI.wall l.1 l.2 t) =
      s.p.ρ x * s.p.w x * (min t (h.r.a j) / h.r.a j) := by
  rw [s.remainder_live h.live, Study.remainder, s.p.w_wall, max_eq_left h.live.pos.le]
  exact h.loss hj t

variable [GeometryAPI] [ProjectionAPI]

private lemma le_ker (hy : s.p.Index s.E y) (hyx : y ≤ x) :
    s.stem y ≤ h.p.ker := by
  refine sup_le (s.walls_le ?_)
    ((s.dcut_mono hy.di.nonneg hyx.2).trans h.dcut_le_ker)
  intro l hl
  exact h.sweep_kill _ (ray_wall hy.wi hl) (s.thick_pos hy hl) (hyx.1 l)

omit [GeometryAPI] in
private lemma len_ker : len h.p.ker = 1 - s.remainder x := by
  rw [h.epi.len_ker, s.total_one, h.total, s.remainder_live h.live]

private lemma exact_ker_of_ge (hx : 1 - s.remainder x ≤ len (s.stem x)) :
    s.stem x = h.p.ker :=
  eq_of_len (h.le_ker h.live.index le_rfl) (h.len_ker.le.trans hx)

end Hatch

namespace Study
variable [GeometryAPI] [ProjectionAPI] (s : Study)

private lemma step (hx : s.p.Index s.E x) (hr : Ray s.p.g l.1) (hl : x.1 l = 0)
    {t : ℝ} (ht : 0 < t)
    (ih : 1 - s.remainder x ≤ len (s.stem x)) :
    1 - s.remainder (x + TI.wall l.1 l.2 t) ≤ len (s.stem (x + TI.wall l.1 l.2 t)) := by
  let y := x + TI.wall l.1 l.2 t
  have hg : s.stem x ≤ s.stem y := s.grow hl t
  by_cases hxt : s.p.Live s.E x
  · obtain ⟨h, j, hj⟩ := s.hatch_probe hxt ⟨hr.toPrimitive, hr.cols⟩
    have hgain := h.sweep_gain default hr ht hj
      (lt_min ht (h.ready.apos j)) (min_le_right ..) (by rw [hl, zero_add]; exact min_le_left ..)
    have hi : (s.sweep default l t).cut ≤ s.stem y :=
      s.sweep_le_stem (by simp [y, hl]) ht.ne'
    have hg' := hgain.trans (len_mono (h.p.map_mono hi))
    rw [← h.remainder_loss hj t, h.p.len_map,
      ← h.exact_ker_of_ge ih, inf_eq_right.mpr hg] at hg'
    rw [← sub_add_sub_cancel 1 (s.remainder x)]
    exact (add_le_add ih hg').trans_eq (add_sub_cancel ..)
  · rw [s.remainder_zero hx hxt, sub_zero] at ih
    exact (sub_le_self _ (s.remainder_nonneg y)).trans (ih.trans (len_mono hg))

private lemma stem_lower (hx : s.p.Index s.E x) :
    1 - s.remainder x ≤ len (s.stem x) := by
  refine hx.wi.induction (P := fun w =>
    1 - s.remainder (w, x.2) ≤ len (s.stem (w, x.2)))
    (s.remainder_base hx.di.nonneg).ge ?_
  intro w l t hw hr hl ht _ ih
  have e : (w, x.2) + TI.wall l.1 l.2 t = (w + Finsupp.single l t, x.2) :=
    Prod.ext rfl (add_zero _)
  rw [← e]
  exact s.step (x := (w, x.2)) (l := l) ⟨hw, hx.di⟩ ⟨hr.1, hr.2⟩ hl ht ih

lemma stem_top (hx : s.p.Index s.E x) (hd : ¬ s.p.Live s.E x) :
    s.stem x = ⊤ := by
  have h := s.stem_lower hx
  apply eq_of_len le_top
  rwa [s.remainder_zero hx hd, sub_zero, ← s.total_one, ← len_top] at h

end Study

variable [GeometryAPI] [ProjectionAPI]

lemma Hatch.ker (h : Hatch s x) : h.p.ker = s.stem x :=
  (h.exact_ker_of_ge (s.stem_lower h.live.index)).symm

namespace Study
variable (s : Study)

lemma stem_len (hx : s.p.Index s.E x) :
    len (⊤ : s.L) - len (s.stem x) = s.p.ρ x * max (s.p.w x) 0 := by
  change _ = s.remainder x
  by_cases hd : s.p.Live s.E x
  · obtain ⟨h⟩ := s.hatch_nonempty hd
    rw [← h.ker, h.len_ker, len_top, s.total_one, sub_sub_cancel]
  · rw [s.stem_top hx hd, s.remainder_zero hx hd, sub_self]

lemma stem_cost [AngleAPI.{1,0}] (hx : s.p.Index s.E x) :
    s.X.cost (s.stem x) = 0 := by
  by_cases hd : s.p.Live s.E x
  · obtain ⟨h⟩ := s.hatch_nonempty hd
    rw [← h.ker, h.cost_ker]
  · rw [s.stem_top hx hd, s.cost_top]

lemma le_stem (hx : s.p.Index s.E x) {z : s.L}
    (h : ∀ u : Hatch s x, z ≤ u.p.ker) : z ≤ s.stem x := by
  by_cases hd : s.p.Live s.E x
  · obtain ⟨u⟩ := s.hatch_nonempty hd
    rw [← u.ker]
    exact h u
  · rw [s.stem_top hx hd]; exact le_top

lemma stem_mono (hx : s.p.Index s.E x) (hy : s.p.Index s.E y) (hxy : x ≤ y) :
    s.stem x ≤ s.stem y :=
  s.le_stem hy (fun h => h.le_ker hx hxy)

lemma stem_sup (hx : s.p.Index s.E x) (hy : s.p.Index s.E y) :
    s.stem (x ⊔ y) = s.stem x ⊔ s.stem y := by
  refine le_antisymm (sup_le (s.walls_le ?_) ?_)
    (sup_le (s.stem_mono hx (hx.sup hy) le_sup_left) (s.stem_mono hy (hx.sup hy) le_sup_right))
  · intro l hl
    rcases max_choice (x.1 l) (y.1 l) with he | he
    · exact (s.sweep_le_stem (x := x) he (Finsupp.mem_support_iff.mp hl)).trans le_sup_left
    · exact (s.sweep_le_stem (x := y) he (Finsupp.mem_support_iff.mp hl)).trans le_sup_right
  · exact (s.dcut_sup hx.di.nonneg hy.di.nonneg).le.trans
      (sup_le_sup le_sup_right le_sup_right)

end Study

namespace Hatch
variable (h : Hatch s x)

lemma len_map (z : s.L) (hz : s.stem x ≤ z) :
    len (h.p.map z) = len z - len (s.stem x) := by
  rw [h.p.len_map, h.ker, inf_eq_right.mpr hz]

lemma len_join (z : s.L) :
    len (h.p.map z) = len (s.stem x ⊔ z) - len (s.stem x) := by
  rw [← h.len_map _ le_sup_left, ← h.ker, h.p.map_sup, h.p.map_ker, bot_sup_eq]

lemma comap_map (z : s.L) : h.p.comap (h.p.map z) = s.stem x ⊔ z := by
  rw [h.p.comap_map, h.ker]

lemma comap_map_of_le {z : s.L} (hz : s.stem x ≤ z) : h.p.comap (h.p.map z) = z := by
  rw [h.comap_map, sup_eq_right.mpr hz]

lemma stem_le_comap (z : h.Y.L) : s.stem x ≤ h.p.comap z := by
  rw [← h.ker]
  exact h.p.ker_le _

lemma stem_digit (p : Nat.Primes) {t : ℝ} (ht : 0 ≤ t) :
    s.stem (x + TI.digit p t) = h.p.comap (h.Y.cone.lim (fun i =>
      (s.tape i).pcut (h.page i).dim p t (s.p.w x))) := by
  have hd : 0 ≤ Finsupp.single p t := Finsupp.single_nonneg.mpr ht
  rw [← h.dcut_single, ← h.digit _ hd, h.comap_map]
  unfold Study.stem
  simp only [Prod.fst_add, TI.digit_fst, add_zero, Prod.snd_add, TI.digit_snd,
    sup_assoc, sup_eq_right.mpr (s.dcut_mono h.digit_nonneg (le_add_of_nonneg_right hd))]

/-- Image of a wall increment. -/
@[expose] def ledge (l : Wall) (t : ℝ) : h.Y.L :=
  h.p.map (s.stem (x + TI.wall l.1 l.2 t))

/-- Width conditions for a mixed test on a wall increment. -/
structure Faced (l : Wall) (j : s.Ax) (t : ℝ) : Prop where
  ray : Ray s.p.g l.1
  row : h.r.row j = l.1
  rat : RatReal t
  pos : 0 < t
  bound : t ≤ h.r.a j

namespace Faced
variable {h} {j : s.Ax} {t : ℝ} (hf : h.Faced l j t)
include hf

omit [GeometryAPI] [ProjectionAPI] in
lemma index : s.p.Index s.E (x + TI.wall l.1 l.2 t) :=
  h.live.index.add (TI.legal_wall hf.ray.toNormed hf.ray.cols l.2 hf.pos.le hf.rat)

lemma le : s.stem x ≤ s.stem (x + TI.wall l.1 l.2 t) :=
  s.stem_mono h.live.index hf.index (le_add_of_nonneg_right (TI.wall_nonneg _ _ hf.pos.le))

lemma comap : h.p.comap (h.ledge l t) = s.stem (x + TI.wall l.1 l.2 t) :=
  h.comap_map_of_le hf.le

lemma len_ledge :
    len (h.ledge l t) = s.p.ρ x * s.p.w x * (t / h.r.a j) := by
  rw [ledge, h.len_map _ hf.le]
  have hd := h.loss hf.row t
  have hu := s.stem_len h.live.index
  have hv := s.stem_len hf.index
  rw [min_eq_left hf.bound] at hd
  rw [s.p.w_wall] at hv
  rw [max_eq_left h.live.pos.le] at hu hv
  rw [← hd, ← hu, ← hv]
  abel

/-- Pure tests on any band feed into the ledge. -/
lemma veil_le {B : Box} (hw : B.mass ≤ s.p.w x) :
    h.veil B l j t ≤ h.ledge l t := by
  have hd : 0 < x.1 l + t := add_pos_of_nonneg_of_pos (h.live.index.wi.nonneg l) hf.pos
  refine (h.sweep_fill hw hf.ray hd hf.row hf.pos hf.bound le_rfl).trans ?_
  apply h.p.map_mono
  apply s.le_stem hf.index
  intro u
  exact u.sweep_kill B.band hf.ray hd (by simp)

end Faced
end Hatch

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
