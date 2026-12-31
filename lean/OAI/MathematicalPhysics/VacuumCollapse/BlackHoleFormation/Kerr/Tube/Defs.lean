module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Truncated cylinders

A `Tube` has inner wall `x = a` and moving outer wall `x = b t`. Estimates use
closed domains `dom T`, i.e. compact tubes over `[0, T]`.

Includes a smooth parametrization `cell` and (for positive T) unique
differentiability, using a thickened parametrization with a local section.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set
open scoped ContDiff

@[expose] public section

structure Tube where
  /-- Inner wall. -/
  a : ℝ
  /-- Outer wall at initial time. -/
  δ : ℝ

namespace Tube
open SmoothBranching.Extensions

variable (u : Tube) {t s T : ℝ} {z : V 4} {y : V 3}

/-- Outer wall. -/
def b (t : ℝ) : ℝ := u.δ * Real.exp t

def dom (T : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Icc 0 T ∧ x z ∈ Icc (u.b (z 0)) u.a}

/-- Strict inequalities version. -/
def core (T : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Ioo 0 T ∧ x z ∈ Ioo (u.b (z 0)) u.a}

/-- Spatial annulus at time `t`. -/
def shell (t : ℝ) : Set (V 3) := rad ⁻¹' Icc (2-u.a) (2-u.b t)

/-- Section at time `t`, as a set of spacetime points. -/
def face (t : ℝ) : Set (V 4) :=
  {z | z 0 = t ∧ x z ∈ Icc (u.b t) u.a}

structure Good (T : ℝ) : Prop where
  xpos : 0 < u.δ
  tnonneg : 0 ≤ T
  inner : u.a ∈ Icc 0.5 0.66
  outer : u.b T ≤ 0.1

lemma mem_dom : z ∈ u.dom T ↔ z 0 ∈ Icc 0 T ∧ x z ∈ Icc (u.b (z 0)) u.a := Iff.rfl

lemma mem_core : z ∈ u.core T ↔ z 0 ∈ Ioo 0 T ∧ x z ∈ Ioo (u.b (z 0)) u.a := Iff.rfl

lemma mem_face : z ∈ u.face t ↔ z 0 = t ∧ x z ∈ Icc (u.b t) u.a := Iff.rfl

lemma mem_shell : y ∈ u.shell t ↔ rad y ∈ Icc (2-u.a) (2-u.b t) := Iff.rfl

lemma mem_shell' : y ∈ u.shell t ↔ 2 - rad y ∈ Icc (u.b t) u.a :=
  (and_comm.trans (and_congr le_sub_comm sub_le_comm))

lemma tx_face : tx t y ∈ u.face t ↔ y ∈ u.shell t := by
  rw [mem_face, tx_zero, x_tx, mem_shell', and_iff_right rfl]

lemma tx_dom : tx t y ∈ u.dom T ↔ t ∈ Icc 0 T ∧ y ∈ u.shell t := by
  rw [mem_dom, tx_zero, x_tx, mem_shell']

lemma face_subset (ht : t ∈ Icc 0 T) : u.face t ⊆ u.dom T := by
  rintro z ⟨rfl, hz⟩
  exact ⟨ht, hz⟩

lemma dom_mono (ht : t ≤ T) : u.dom t ⊆ u.dom T :=
  fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans ht⟩, hz.2⟩

lemma core_subset : u.core T ⊆ u.dom T :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

@[simp] lemma b_zero : u.b 0 = u.δ := by rw [b, Real.exp_zero, mul_one]

lemma contDiff_b {k : ℕ∞ω} : ContDiff ℝ k u.b :=
  contDiff_const.mul Real.contDiff_exp

lemma continuous_b : Continuous u.b := (u.contDiff_b (k := 1)).continuous

lemma hasDerivAt_b (t : ℝ) : HasDerivAt u.b (u.b t) t :=
  (Real.hasDerivAt_exp _).const_mul _

lemma isClosed_dom : IsClosed (u.dom T) :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter
    ((isClosed_le (u.continuous_b.comp (continuous_apply 0)) continuous_x).inter
      (isClosed_le continuous_x continuous_const))

lemma isOpen_core : IsOpen (u.core T) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_lt (u.continuous_b.comp (continuous_apply 0)) continuous_x).inter
      (isOpen_lt continuous_x continuous_const))

lemma isCompact_dom : IsCompact (u.dom T) := by
  let r := -( |u.δ| * Real.exp T )
  refine ((isCompact_Icc (a := (0:ℝ)) (b := T) |>.prod (isCompact_rad_le (2-r))).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset u.isClosed_dom ?_
  intro z hz
  have hr : r ≤ u.b (z 0) := by
    apply neg_le.mpr
    rw [b, ← neg_mul]
    exact mul_le_mul (neg_le_abs _) (Real.exp_le_exp.mpr hz.1.2) (Real.exp_pos _).le (abs_nonneg _)
  exact ⟨(z 0, sp z), ⟨hz.1, le_sub_comm.mp (hr.trans hz.2.1)⟩, tx_sp z⟩

lemma isCompact_shell : IsCompact (u.shell t) :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    fun _ h => h.2

lemma image_shell : tx t '' u.shell t = u.face t := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact u.tx_face.mpr hy
  · rintro z ⟨rfl, hz⟩
    exact ⟨_, u.mem_shell'.mpr hz, tx_sp z⟩

lemma isCompact_face : IsCompact (u.face t) := by
  rw [← image_shell]
  exact u.isCompact_shell.image (continuous_const.tx continuous_id)

namespace Good
variable {u} (h : u.Good T)
include h

lemma top_mem : T ∈ Icc 0 T := right_mem_Icc.mpr h.tnonneg

lemma zero_mem : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr h.tnonneg

lemma b_pos (t : ℝ) : 0 < u.b t := mul_pos h.xpos (Real.exp_pos _)

lemma b_mono : Monotone u.b :=
  fun _ _ hst => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) h.xpos.le

lemma mono (ht : t ∈ Icc 0 T) : u.Good t :=
  ⟨h.xpos, ht.1, h.inner, (h.b_mono ht.2).trans h.outer⟩

lemma gap : u.b T < u.a :=
  h.outer.trans_lt ((by norm_num : (0.1:ℝ) < 0.5).trans_le h.inner.1)

lemma a_lt : u.a < 2 := h.inner.2.trans_lt (by norm_num)

lemma x_pos (hz : z ∈ u.dom T) : 0 < x z :=
  (h.b_pos _).trans_le hz.2.1

lemma x_lt (hz : z ∈ u.dom T) : x z < 2 :=
  hz.2.2.trans_lt h.a_lt

lemma shell_anti (hst : s ≤ t) : u.shell t ⊆ u.shell s :=
  fun _ hy => ⟨hy.1, hy.2.trans (sub_le_sub_left (h.b_mono hst) _)⟩

lemma polar_mem {ρ : ℝ} {n : V 3} (hρ : ρ ∈ Icc (u.b T) u.a) (hn : rad n = 1) :
    polar T ρ n ∈ u.face T := by
  rw [mem_face, x_polar _ (hρ.2.trans_lt h.a_lt) hn]
  exact ⟨rfl, hρ⟩

lemma face_nonempty : (u.face T).Nonempty :=
  ⟨polar T _ (Pi.single 0 1), h.polar_mem (left_mem_Icc.mpr h.gap.le)
    (by rw [rad_eq_one, dotProduct_single, Pi.single_eq_same, mul_one])⟩

lemma nonempty : (u.dom T).Nonempty := h.face_nonempty.mono (u.face_subset h.top_mem)

end Good

/-! ## Parametrization -/

/-- Interpolating x coordinate, with parameter in [0,1]. -/
def lerp (t q : ℝ) : ℝ := u.b t + (u.a - u.b t)*q

/-- Cylinder point of given time, radial fraction, angle. -/
def cell (t q : ℝ) (n : V 3) : V 4 := polar t (u.lerp t q) n

/-- Radial fraction, 0 at the outer wall, 1 at the inner wall. -/
def frac (z : V 4) : ℝ := (x z - u.b (z 0)) / (u.a - u.b (z 0))

lemma cell_repr' (h : u.b (z 0) < u.a) :
    u.cell (z 0) (u.frac z) (ang z) = z := by
  rw [cell, lerp, frac, mul_div_cancel₀ _ (sub_pos.mpr h).ne', add_sub_cancel, polar_repr]

variable {k : ℕ∞ω}

lemma contDiff_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t q : E → ℝ} {n : E → V 3} (ht : ContDiff ℝ k t) (hq : ContDiff ℝ k q)
    (hn : ContDiff ℝ k n) :
    ContDiff ℝ k (fun y => u.cell (t y) (q y) (n y)) :=
  let hb := u.contDiff_b.comp ht
  contDiff_polar ht (hb.add ((contDiff_const.sub hb).mul hq)) hn

lemma continuous_cell {A : Type*} [TopologicalSpace A]
    {t q : A → ℝ} {n : A → V 3} (ht : Continuous t) (hq : Continuous q)
    (hn : Continuous n) :
    Continuous (fun y => u.cell (t y) (q y) (n y)) :=
  let hb := u.continuous_b.comp ht
  ht.tx ((continuous_const.sub (hb.add ((continuous_const.sub hb).mul hq))).smul hn)

namespace Good

variable {u} (h : u.Good T)
include h

lemma lerp_mem {q : ℝ} (hq : q ∈ Icc 0 1) : u.lerp T q ∈ Icc (u.b T) u.a :=
  ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.gap.le) hq.1),
    le_sub_iff_add_le'.mp (mul_le_of_le_one_right (sub_nonneg.mpr h.gap.le) hq.2)⟩

lemma lerp_open {q : ℝ} (hq : q ∈ Ioo 0 1) : u.lerp T q ∈ Ioo (u.b T) u.a :=
  ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h.gap) hq.1),
    lt_sub_iff_add_lt'.mp (mul_lt_of_lt_one_right (sub_pos.mpr h.gap) hq.2)⟩

lemma cell_face {q : ℝ} {n : V 3} (hq : q ∈ Icc 0 1) (hn : rad n = 1) :
    u.cell T q n ∈ u.face T :=
  h.polar_mem (h.lerp_mem hq) hn

lemma cell_dom {q : ℝ} {n : V 3} (ht : t ∈ Icc 0 T)
    (hq : q ∈ Icc 0 1) (hn : rad n = 1) :
    u.cell t q n ∈ u.dom T :=
  u.face_subset ht ((h.mono ht).cell_face hq hn)

lemma cell_core {q : ℝ} {n : V 3} (ht : t ∈ Ioo 0 T)
    (hq : q ∈ Ioo 0 1) (hn : rad n = 1) :
    u.cell t q n ∈ u.core T := by
  have hr := (h.mono (Ioo_subset_Icc_self ht)).lerp_open hq
  rw [mem_core, cell, x_polar _ (hr.2.trans h.a_lt) hn]
  exact ⟨ht, hr⟩

lemma frac_mem (hz : z ∈ u.dom T) : u.frac z ∈ Icc 0 1 :=
  let hp := sub_pos.mpr (h.mono hz.1).gap
  ⟨div_nonneg (sub_nonneg.mpr hz.2.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hz.2.2 _)⟩

lemma cell_repr (hz : z ∈ u.dom T) :
    u.cell (z 0) (u.frac z) (ang z) = z :=
  u.cell_repr' (h.mono hz.1).gap

lemma contDiffAt_frac (hz : z ∈ u.dom T) : ContDiffAt ℝ k u.frac z :=
  let hb := (u.contDiff_b (k := k) |>.comp (contDiff_apply ℝ ℝ 0)).contDiffAt (x := z)
  ((contDiffAt_x (h.x_lt hz)).sub hb).div (contDiffAt_const.sub hb)
    (sub_pos.mpr (h.mono hz.1).gap).ne'

lemma closure_core (hp : 0 < T) : closure (u.core T) = u.dom T := by
  refine Subset.antisymm (closure_minimal u.core_subset u.isClosed_dom) ?_
  intro z hz
  let F (p : ℝ × ℝ) := u.cell p.1 p.2 (ang z)
  have hf : MapsTo F (Ioo 0 T ×ˢ Ioo 0 1) (u.core T) :=
    fun _ hp' => h.cell_core hp'.1 hp'.2 (rad_ang (h.x_lt hz))
  have hc : Continuous F := u.continuous_cell continuous_fst continuous_snd continuous_const
  have hm : (z 0, u.frac z) ∈ closure (Ioo 0 T ×ˢ Ioo 0 1) := by
    rw [closure_prod_eq, closure_Ioo hp.ne, closure_Ioo zero_ne_one]
    exact ⟨hz.1, h.frac_mem hz⟩
  rw [← h.cell_repr hz]
  exact hf.closure hc hm

end Good
end Tube
end

namespace Tube

open Filter Topology

public lemma Good.unique {u : Tube} {T : ℝ} (h : u.Good T) (hp : 0 < T) :
    UniqueDiffOn ℝ (u.dom T) := by
  let C (p : ℝ × ℝ × V 3) := u.cell p.1 p.2.1 p.2.2
  let F (p : ℝ × ℝ × V 3) := C (p.1, p.2.1, dir p.2.2)
  let G (z : V 4) := (z 0, u.frac z, sp z)
  let D : Set (ℝ × ℝ × V 3) := Icc 0 T ×ˢ Icc 0 1 ×ˢ {0}ᶜ
  have hD : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc hp).prod
      ((uniqueDiffOn_Icc zero_lt_one).prod isClosed_singleton.isOpen_compl.uniqueDiffOn)
  have hi : MapsTo F D (u.dom T) := fun _ hp' =>
    h.cell_dom hp'.1 hp'.2.1 (rad_dir hp'.2.2)
  intro z hz
  have hzm := x_lt_iff.mp (h.x_lt hz)
  have hm : G z ∈ D := ⟨hz.1, h.frac_mem hz, hzm⟩
  have hb : Continuous (fun w : V 4 => u.b (w 0)) := u.continuous_b.comp (continuous_apply 0)
  have he : F ∘ G =ᶠ[𝓝 z] id :=
    (hb.continuousAt.eventually (gt_mem_nhds (h.mono hz.1).gap)).mono fun _ hw => u.cell_repr' hw
  have hdG : DifferentiableAt ℝ G z :=
    (differentiableAt_apply _ _).prodMk
      (((h.contDiffAt_frac hz).differentiableAt one_ne_zero).prodMk (differentiable_sp z))
  have hdC : Differentiable ℝ C :=
    (u.contDiff_cell contDiff_fst contDiff_snd.fst contDiff_snd.snd).differentiable one_ne_zero
  have hdF : DifferentiableAt ℝ F (G z) :=
    (hdC _).comp (G z)
      (differentiableAt_fst.prodMk (differentiableAt_snd.fst.prodMk
        ((differentiableAt_dir hm.2.2).comp (G z) (f := fun p => p.2.2) differentiableAt_snd.snd)))
  have heq := ((hdF.hasFDerivAt.comp z hdG.hasFDerivAt).congr_of_eventuallyEq
      he.symm).unique (hasFDerivAt_id z)
  have hsurj : Function.Surjective (fderiv ℝ F (G z)) :=
    fun v => ⟨fderiv ℝ G z v, DFunLike.congr_fun heq v⟩
  exact ((hdF.hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt
    (hD _ hm) hsurj.denseRange).mono hi.image_subset).congr_pt he.self_of_nhds

end Tube

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
