module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Pad
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointOps
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Marked
import OAI.NumberTheory.BSD.RADCOM.C07.E.Intensity
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Energy formula for free-variable layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

open MeasureTheory
open scoped Quaternion RealInnerProductSpace

section

variable {G : QGroup} (f : Profile G)

def heat (q : ℍ) : ℝ := ∫ z, ‖z.s + q‖ ^ 2 * f z ∂kappa G

def moment (q : ℍ) : ℝ := ∫ z, 2 * ⟪z.s, q⟫ * f z ∂kappa G

theorem heat_int (q : ℍ) : Integrable (fun z => ‖z.s + q‖ ^ 2 * f z) (kappa G) :=
  (f.weight _ (by fun_prop) (fun _ => sq_nonneg _)).integrable

private theorem expn (q : ℍ) (z) :
    2 * ⟪z.s, q⟫ * f z =
      ‖z.s + q‖ ^ 2 * f z - z.R * f z - ‖q‖ ^ 2 * f z := by
  rw [norm_add_sq_real, Z.norm_s_sq]
  ring

theorem heat_eq (q : ℍ) :
    heat f q = f.comass + f.mass * ‖q‖ ^ 2 + moment f q := by
  rw [moment, funext (expn f q), integral_sub ((heat_int f q).sub' f.integrable_R)
      (f.integrable.const_mul _),
    integral_sub (heat_int f q) f.integrable_R, integral_const_mul]
  unfold heat Profile.mass Profile.comass
  ring

theorem moment_int (q : ℍ) : Integrable (fun z => 2 * ⟪z.s, q⟫ * f z) (kappa G) := by
  rw [funext (expn f q)]
  exact ((heat_int f q).sub f.integrable_R).sub (f.integrable.const_mul _)

theorem moment_neg (q : ℍ) : moment f (-q) = - moment f q := by
  simp only [moment, inner_neg_right, mul_neg, neg_mul, integral_neg]

theorem moment_quat (q : Fin 4 → ℚ) :
    moment f (quat q) = ∑ j, q j * moment f (qb j) := by
  simp only [moment, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (moment_int f (qb j)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [quat, inner_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right]; ring

theorem Close.heat_le {f g : Profile G} {ε q}
    (h : Close f g ε q) (le : f ≤ g) :
    heat g (-q) - heat f (-q) ≤ ε ^ 2 * (g.mass - f.mass) := by
  rw [heat, heat, ← integral_sub (heat_int g _) (heat_int f _), Profile.mass,
    Profile.mass, ← integral_sub g.integrable f.integrable, ← integral_const_mul]
  refine integral_mono ((heat_int g _).sub' (heat_int f _))
    ((g.integrable.sub' f.integrable).const_mul _) ?_
  intro z
  dsimp only
  rw [← mul_sub, ← sub_eq_add_neg]
  rcases (le z).eq_or_lt with e | gt
  · rw [e, sub_self, mul_zero, mul_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.2 z gt) _)
    (sub_nonneg.mpr gt.le)

end

private theorem slice_prod {T : Tower} [T.Laws] [Pen.Laws] {W : Coh}
    [W.Linear KB] [W.Strict] [W.Metric] [Pen.FamilyService]
    {U V : Pen T W.C} {s} (hu : U.Family) (hv : V.Family) (hd : Disjoint U.supp V.supp)
    (hs : s ⊆ V.supp)
    {x : HMat ℕ} (hx : x.Width (U.supp ∪ s)) :
    W.d ((U.prod V).obj x) = W.d ((U.prod (V.slice s 0)).obj x) := by

  have h₀ := (hu.prod hv hd).slice (show U.supp ∪ s ⊆ (U.prod V).supp from
    Finset.union_subset_union Finset.Subset.rfl hs) .zero
  have h1 := hv.slice hs .zero
  have h₂ := hu.prod h1 (hd.mono_right hs)
  have j := (hu.product hv hd).slice_snd hu.toWidths hs 0
  have k := (hu.product h1 j.disjoint).toJoint
  obtain ⟨a,ha,-⟩ := j.compare k h₀.lex h₂.lex hu.fine.board h1.fine.board
  simpa only [Pen.slice_obj, add_zero] using
    W.d_iso (ha.on ⟨h₀.mem hx, h₂.mem hx⟩) (ha.isIso ⟨h₀.mem hx, h₂.mem hx⟩)

namespace Scene

variable [EvalTheory] (s : Scene)

theorem rkH : s.H.rk = 1 :=
  s.reference.rank s.famH.zero_mem

theorem dH {x} (hx : x ∈ s.H.dom) : s.D.d (s.H.obj x) = ⟪x, s.Cov⟫ := by
  rw [(s.reference.semi hx).eq, s.reference.rank hx, mul_one]

theorem dH0 : s.D.d (s.H.obj 0) = 0 := by
  rw [s.dH s.famH.zero_mem, inner_zero_left]

theorem deltaH [Pen.FamilyService] {x : HMat ℕ} (hx : x.Width s.m.refs) :
    s.H.delta x = ⟪x, s.Cov⟫ := by
  rw [← s.suppH] at hx
  rw [← s.dH (s.famH.mem hx), s.famH.d (s.famH.mem hx), s.dH0, zero_add]

namespace Pad

variable {s} (p : s.Pad) {f : Profile s.G}

abbrev rho := p.rf.fam.ρ

theorem rho_pos : 0 < p.rho := p.ready.ρ_pos

theorem rkL [PhaseRF.PrSlotTheory] (hf : s.Test f) :
    (p.L f).rk = p.rho * f.mass := by
  rw [Pen.rk, Coh.r, ((p.onLayer hf).layer .zero).eta,
    Sheet.Ob.rk_mul, s.i.rk, Coh.rk_eta, Coh.rk_eta,
    (s.axis.renewal.valid.event .zero).rank, mul_one,
    p.ready.ps.rank (p.old hf).1, inf_eq_left.mpr hf.le,
    p.ready.haar, Intensity.m_haar]

variable [Pen.FamilyService]

theorem deltaL (hf : s.Test f) {x : HMat ℕ} (hx : x.Width {va}) :
    (p.L f).delta x = x.diagonal va * (p.rho * f.comass) := by
  have h := ((p.onLayer hf).layer hx).degree
  rw [(p.famL hf).d ((p.unary hf).mem hx),
    ((p.onLayer hf).layer .zero).degree, HMat.diagonal_zero, zero_mul,
    add_zero, add_right_inj] at h
  exact h

theorem dLR0 (hf : s.Test f) :
    s.D.d ((p.LR f).obj 0) = s.D.d ((p.L f).obj 0) := by
  have h := p.famL hf
  rw [LR, h.obj_prod_zero s.famH (p.disj hf), s.D.d_mul (h.bun h.zero_mem),
    s.dH0, s.reference.rank s.famH.zero_mem]
  ring

open QMat (unitRow)

theorem deltaLR_test [Pen.Laws] (hf : s.Test f) (i : Fin s.d) (j : Fin 4) :
    (p.LR f).delta (unitRow s.m.vl + unitRow (s.m.mu i j)).sq =
      p.rho * heat f (qb j) := by
  have mix := s.axis.renewal.mixes rfl (s.lane i) (s.ok.dir i) j (va_ne_μ _ _)
  have hs : {s.m.mu i j} ⊆ s.H.supp := by rw [s.suppH]; simp
  have hx : (unitRow s.m.vl + unitRow (s.m.mu i j)).sq.Width
      ((p.L f).supp ∪ {s.m.mu i j}) := by
    rw [p.suppL hf]
    exact ((Row.unit (by exact Finset.mem_singleton_self _) s.marks.color_vl).add_union
      (Row.unit (Finset.mem_singleton_self _) (s.marks.color_mu i j))).sq.width
  have h := slice_prod (p.famL hf) s.famH (p.disj hf) hs hx
  have hb := p.famLR hf

  have h' := h.trans (mix.eq p.ready (p.old hf) hf.le _)
  change s.D.d ((p.LR f).obj _) =
    s.D.d ((p.L f).obj 0) + p.rho * heat f (qb j) at h'
  rwa [hb.d (hb.mem (hx.mono (Finset.union_subset_union Finset.Subset.rfl hs))),
    p.dLR0 hf, add_right_inj] at h'

theorem deltaLR_vl (hf : s.Test f) :
    (p.LR f).delta (unitRow s.m.vl).sq = p.rho * f.comass := by
  have hx : (unitRow s.m.vl).sq.Width {va} :=
    (Row.unit (Finset.mem_singleton_self _) s.marks.color_vl).sq.width
  have hh := (p.famL hf).delta_prod s.famH (p.disj hf)
    ((p.suppL hf).symm ▸ hx.on) (HMat.on_zero _)
  rw [map_zero, s.rkH, mul_one, mul_zero, zero_add, add_zero,
    p.deltaL hf hx, QMat.sq_unitRow, HMat.diagonal_diagId,
    ite_eq_left (show va ∈ ({s.m.vl} : Finset ℕ) from Finset.mem_singleton_self _), one_mul] at hh
  rwa [QMat.sq_unitRow]

variable [PhaseRF.PrSlotTheory]

theorem deltaLR_H (hf : s.Test f) {x : HMat ℕ} (hx : x.Width s.m.refs) :
    (p.LR f).delta x = p.rho * f.mass * ⟪x, s.Cov⟫ := by
  have hh := (p.famL hf).delta_prod s.famH (p.disj hf) (HMat.on_zero _)
    (s.suppH.symm ▸ hx.on)
  rwa [zero_add, s.deltaH hx, map_zero, zero_mul, add_zero, p.rkL hf] at hh

variable [Pen.Laws]

private theorem deltaLR_cross (hf : s.Test f) (i : Fin s.d) (j : Fin 4) :
    (p.LR f).delta ((unitRow s.m.vl).cross (unitRow (s.m.mu i j))) =
      p.rho * moment f (qb j) := by
  have h := p.deltaLR_test hf i j
  rw [QMat.sq_add, map_add, map_add, heat_eq,
    p.deltaLR_vl hf, p.deltaLR_H hf (s.marks.rowMu' i j).sq.width,
    inner_axis, s.base.entry, ← Quaternion.inner_def, real_inner_self_eq_norm_sq] at h
  linear_combination h

theorem deltaLR_err (hf : s.Test f) (i : Fin s.d) (q : Fin 4 → ℚ) :
    (p.LR f).delta (err s.m i q).sq = p.rho * heat f (-quat q) := by
  have cross : (p.LR f).delta ((unitRow s.m.vl).cross (refRow s.m i q)) =
      p.rho * moment f (quat q) := by
    rw [refRow, QMat.cross_sum, map_sum, moment_quat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [QMat.cross_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul,
      p.deltaLR_cross hf, smul_eq_mul, mul_left_comm]
  rw [err, QMat.sq_sub, map_sub, map_add, cross, p.deltaLR_vl hf,
    p.deltaLR_H hf (s.marks.rowRef' i q).sq.width, inner_ref s.base.entry,
    heat_eq, norm_neg, moment_neg]
  ring

abbrev factor := s.D.r p.z * p.rho

omit [Pen.Laws] [PhaseRF.PrSlotTheory] [Pen.FamilyService] in
theorem factor_nonneg : 0 ≤ p.factor :=
  mul_nonneg (s.D.r_nonneg _) p.rho_pos.le

omit [Pen.Laws] in
theorem rk_zLR (hf : s.Test f) :
    (p.zLR f).rk = p.factor * f.mass := by
  rw [zLR, (p.famLR hf).rk_tensL p.bunZ, LR,
    (p.famL hf).rk_prod s.famH (p.disj hf), p.rkL hf, s.rkH, factor]
  ring

theorem delta_zLR (hf : s.Test f) (i : Fin s.d) (q : Fin 4 → ℚ) :
    (p.zLR f).delta (err s.m i q).sq = p.factor * heat f (-quat q) := by
  rw [zLR, (p.famLR hf).delta_tensL p.bunZ, smul_apply,
    smul_eq_mul, p.deltaLR_err hf, ← mul_assoc]

end Pad
end Scene

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
