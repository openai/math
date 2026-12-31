module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraRootDesign
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraSpectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Design of the root indices

The result is `exists_rootDesign`, at the end. See IV
§ "Prescribing the instability indices".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Quadratic feedback model

For each label i, two roots are to live on one line, with desired
indices `a i ≤ b i`. Variables: v, w and (u j, z j) for slots j.
The label lines have all auxiliary variables w, z zero, and u =
v times a unit vector. Linear forms can thus take independently
assigned slopes on the lines.

We use homogenizer h; the ordinary problem has h = 1. The pair on
line i will have v = -3 and 3 if the indices have like parity, else
1 and 3.

With w and z forced to vanish by feedback as in IV § "Prescribing
the instability indices", the z equations u j * (u j - v) = 0 are
binary selectors and the w equation identifies the label lines and
the two scalar roots on each.

The linearization at a root preserves the "radial" block spanned
by variation along the label line and w. Modulo the radial block
it splits by slot j. Each block has form `[0 -L; S -D]`.
We program L so the first a i slot blocks are saddles and the rest
have positive determinant. Then we program damping D so:
- all those positive-determinant blocks sink on the lower root;
- just enough source on the upper root to make up twice the half-gap
  rounded down.
The radial block sinks except when the extra odd unit is needed.
-/

section
namespace IndexDesign

structure Plan where
  m : ℕ
  n : ℕ
  labels : m ≤ n
  a : Fin m → ℕ
  b : Fin m → ℕ
  order : ∀ i, a i ≤ b i
  slots : ∀ i, b i ≤ n

namespace Plan
variable (p : Plan)

abbrev Label := Fin p.m
abbrev Slot := Fin p.n

def mid (i : p.Label) := (p.a i + p.b i) / 2

def odd (i : p.Label) : Bool := (p.a i + p.b i) % 2 == 1

def target (i : p.Label) (upper : Bool) := if upper then p.b i else p.a i

def step (i : p.Label) (upper : Bool) : ℝ :=
  if upper then 3 else if p.odd i then 1 else -3

def slot (i : p.Label) : p.Slot := i.castLE p.labels

theorem slot_injective : Function.Injective p.slot :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val p.n) h)

abbrev Blocks := Fin (p.n + 1)
abbrev Coord := p.Blocks × Fin 2
def dim := Fintype.card p.Coord
theorem dim_pos : 0 < p.dim := Fintype.card_pos

def index : p.Coord ≃ Fin p.dim := Fintype.equivFin _
abbrev Space := V p.dim
abbrev Aug := ℝ × p.Space
abbrev Row := p.Aug →ₗ[ℝ] ℝ
abbrev Form := p.Aug →ₗ[ℝ] p.Row

-- Tabulate the coordinates in v, w, u j, z j order.

def table {α : Type} (x y : α) (f g : p.Slot → α) (q : p.Coord) : α :=
  Fin.cases (if q.2 = 0 then x else y) (fun j => if q.2 = 0 then f j else g j) q.1

def pack {α : Type} (x y : α) (f g : p.Slot → α) : Fin p.dim → α :=
  fun k => p.table x y f g (p.index.symm k)

def h : p.Row := LinearMap.fst _ _ _
def coord (q : p.Coord) : p.Row :=
  (LinearMap.proj (p.index q)).comp (LinearMap.snd _ _ _)

def v : p.Row := p.coord (0, 0)
def w : p.Row := p.coord (0, 1)
def u (j : p.Slot) : p.Row := p.coord (j.succ, 0)
def z (j : p.Slot) : p.Row := p.coord (j.succ, 1)

theorem ext_aug {x y : p.Aug} (hh : p.h x = p.h y)
    (hv : p.v x = p.v y) (hw : p.w x = p.w y)
    (hu : ∀ j, p.u j x = p.u j y) (hz : ∀ j, p.z j x = p.z j y) : x = y := by
  refine Prod.ext hh (funext (p.index.surjective.forall.mpr ?_))
  rintro ⟨k, a⟩
  cases k using Fin.cases with
  | zero => revert a; exact Fin.forall_fin_two.mpr ⟨hv, hw⟩
  | succ j => revert a; exact Fin.forall_fin_two.mpr ⟨hu j, hz j⟩

/-- Select a label by weighted mass one among selected slots. -/
def wt (j : p.Slot) : ℝ := if j.val < p.m then 1 else 2

def T : p.Row := (∑ j, p.wt j • p.u j) - p.v

/-- Interpolate slopes on the label lines. -/
def fit (f : p.Label → ℝ) : p.Row :=
  ∑ i, f i • p.u (p.slot i)

def bend (i : p.Label) : ℝ := if p.odd i then 2 else 0

def H : p.Row := (3 : ℝ) • p.h - p.fit p.bend

def side (i : p.Label) (j : p.Slot) : ℝ := if j = p.slot i then 1 else -1

def sign (i : p.Label) (j : p.Slot) : ℝ := if j.val < p.a i then -1 else 1

def L (j : p.Slot) := p.fit (fun i => p.sign i j * p.side i j)

def active (i : p.Label) (j : p.Slot) : ℝ := if j.val < p.mid i then 10 else 0

def D (j : p.Slot) : p.Row :=
  (20 : ℝ) • p.h - p.fit (fun i => p.active i j)

def mark (i : p.Label) : ℝ := 1 + (i.val : ℝ) / p.m

variable (C K : ℝ)

/-- Damping for radial block; chosen last to label total trace. -/
def R : p.Row := C • p.h + p.fit p.mark - ∑ j, p.D j

-- Forms are bilinear, not symmetrized.

def mass : p.Form :=
  p.w.smulRight p.w + ∑ j, (p.z j).smulRight (p.z j)

def force : p.Form :=
  p.v.smulRight p.v - p.H.smulRight p.H - (4 : ℝ) • p.T.smulRight p.T -
    (p.R C).smulRight p.w

def gv : p.Form := -p.v.smulRight p.w
def gw : p.Form := p.force C - K • p.mass
def gu (j : p.Slot) : p.Form :=
  -(p.L j).smulRight (p.z j) - (p.u j).smulRight p.w
def gz (j : p.Slot) : p.Form :=
  (p.u j).smulRight (p.u j - p.v) - (p.D j).smulRight (p.z j)

def forms := p.pack p.gv (p.gw C K) p.gu p.gz

def G : p.Aug →ₗ[ℝ] p.Aug →ₗ[ℝ] p.Space :=
  LinearMap.mk₂ ℝ (fun x y k => p.forms C K k x y)
    (fun _ _ _ => funext fun _ => by rw [map_add]; rfl)
    (fun _ _ _ => funext fun _ => by rw [map_smul]; rfl)
    (fun _ _ _ => funext fun _ => map_add _ _ _)
    (fun _ _ _ => funext fun _ => map_smul _ _ _)

theorem G_coord (x y : p.Aug) (q : p.Coord) :
    p.G C K x y (p.index q) = p.table p.gv (p.gw C K) p.gu p.gz q x y := by
  change p.forms _ _ _ _ _ = _
  rw [forms, pack, Equiv.symm_apply_apply]

theorem mass_eval (x y : p.Aug) :
    p.mass x y = p.w x * p.w y + ∑ j, p.z j x * p.z j y := by
  simp only [mass, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem force_eval (x y : p.Aug) :
    p.force C x y = p.v x * p.v y - p.H x * p.H y -
      4 * (p.T x * p.T y) - p.R C x * p.w y := rfl

theorem gv_eval (x y : p.Aug) :
    p.gv x y = -(p.v x * p.w y) := rfl

theorem gw_eval (x y : p.Aug) :
    p.gw C K x y = p.force C x y - K * p.mass x y := rfl

theorem gu_eval (j : p.Slot) (x y : p.Aug) :
    p.gu j x y = -(p.L j x * p.z j y) - p.u j x * p.w y := rfl

theorem gz_eval (j : p.Slot) (x y : p.Aug) :
    p.gz j x y = p.u j x * (p.u j y - p.v y) - p.D j x * p.z j y := rfl

/-- u lies along the line with parameter v. -/
def Aligned (i : p.Label) (x : p.Aug) : Prop :=
  ∀ j, p.u j x = if j = p.slot i then p.v x else 0

theorem T_eval (x : p.Aug) :
    p.T x = (∑ j, p.wt j * p.u j x) - p.v x := by
  simp only [T, LinearMap.sub_apply, LinearMap.sum_apply]
  rfl

theorem fit_eval (f : p.Label → ℝ) (x : p.Aug) :
    p.fit f x = ∑ i, f i * p.u (p.slot i) x := by
  rw [fit, LinearMap.sum_apply]
  rfl

theorem H_eval (x : p.Aug) :
    p.H x = 3 * p.h x - p.fit p.bend x := rfl

theorem R_eval (x : p.Aug) :
    p.R C x = C * p.h x + p.fit p.mark x - ∑ j, p.D j x := by
  rw [R, LinearMap.sub_apply, LinearMap.sum_apply]
  rfl

namespace Aligned
variable {p} {i : p.Label} {x : p.Aug} (a : p.Aligned i x)
include a

theorem t_zero : p.T x = 0 := by
  have hw : p.wt (p.slot i) = 1 := ite_eq_left i.isLt
  unfold Aligned at a
  simp [T_eval, a, hw]

theorem slope (f : p.Label → ℝ) :
    p.fit f x = f i * p.v x := by
  unfold Aligned at a
  simp [fit_eval, a, p.slot_injective.eq_iff]

theorem bend_eval : p.H x = 3 * p.h x - p.bend i * p.v x := by rw [H_eval, a.slope]

theorem l_eval (j : p.Slot) :
    p.L j x = p.sign i j * p.side i j * p.v x := a.slope _

theorem d_eval (j : p.Slot) :
    p.D j x = 20 * p.h x - p.active i j * p.v x := by
  rw [D, LinearMap.sub_apply, a.slope]
  rfl

end Aligned

section Point
variable (i : p.Label) (b : Bool)

/-- Proposed (untranslated) root, with homogenizer set to one. -/
def point : p.Aug :=
  (1, p.pack (p.step i b) 0 (fun j => if j = p.slot i then p.step i b else 0) (fun _ => 0))

theorem coord_point (q : p.Coord) :
    p.coord q (p.point i b) = p.table (p.step i b) 0
      (fun j => if j = p.slot i then p.step i b else 0) (fun _ => 0) q := by
  change (p.point i b).2 (p.index q) = _
  simp only [point, pack, Equiv.symm_apply_apply]

theorem h_point : p.h (p.point i b) = 1 := rfl
theorem v_point : p.v (p.point i b) = p.step i b := p.coord_point i b (0, 0)
theorem w_point : p.w (p.point i b) = 0 := p.coord_point i b (0, 1)
theorem z_point (j : p.Slot) : p.z j (p.point i b) = 0 := p.coord_point i b (j.succ, 1)

theorem aligned_point : p.Aligned i (p.point i b) := by
  intro j
  rw [v_point]
  exact p.coord_point i b (j.succ, 0)

end Point

end Plan
end IndexDesign
end

/-!
## Roots of the homogeneous quadratic system

As in IV, take the penalty coefficient K large. The w equation
(force = K * mass) then forces the auxiliary variables w,z to
vanish; the argument uses compactness on the sphere:

* If mass vanishes, force is nonnegative, and the z equations hold,
  then we land on a label line (`selector`).
* There we have an open condition (`Gate`) under which the v and u
  equations force mass to vanish.
* Outside the gate, with z equations and force nonnegative, the
  ratio force/mass is well-defined and bounded; for large K the w
  equation cannot hold there.
* Hence any exact zero lies on a label line. The scalar equation for
  force to vanish there leaves precisely two solutions per label,
  neither at infinity.
-/

section
namespace IndexDesign.Plan

variable {p : Plan} {x : p.Aug} {C K : ℝ}

theorem zero_iff :
    p.G C K x x = 0 ↔
      p.gv x x = 0 ∧ p.gw C K x x = 0 ∧
        (∀ j, p.gu j x x = 0) ∧ ∀ j, p.gz j x x = 0 := by
  rw [funext_iff, p.index.surjective.forall]
  simp only [G_coord, Pi.zero_apply]
  rw [Prod.forall, Fin.forall_fin_succ]
  simp only [Fin.forall_fin_two]
  rw [forall_and, and_assoc]
  rfl

theorem mass_nn (x : p.Aug) : 0 ≤ p.mass x x := by
  rw [mass_eval]
  exact add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem mass_zero :
    p.mass x x = 0 ↔ p.w x = 0 ∧ ∀ j, p.z j x = 0 := by
  have h (j) (_ : j ∈ Finset.univ) := mul_self_nonneg (p.z j x)
  rw [mass_eval, add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (Finset.sum_nonneg h),
      Finset.sum_eq_zero_iff_of_nonneg h]
  simp

theorem singleton {s : Finset p.Slot}
    (h : |(∑ j ∈ s, p.wt j) - 1| < 1) :
    ∃ i : p.Label, s = {p.slot i} := by
  have hn : s.card ≠ 0 := by
    intro e
    rw [Finset.card_eq_zero.mp e] at h
    norm_num at h
  have hb : ∑ j ∈ s, p.wt j < 2 := by linarith [(abs_lt.mp h).2]
  have hlt : (s.card : ℝ) < 2 := by
    rw [show (s.card : ℝ) = ∑ _j ∈ s, (1 : ℝ) by simp]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) hb
    unfold wt
    split <;> norm_num
  have : s.card < 2 := by exact_mod_cast hlt
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  rw [Finset.sum_singleton, wt] at hb
  split at hb
  · exact ⟨⟨j.val, ‹_›⟩, rfl⟩
  · exact (lt_irrefl _ hb).elim

theorem weight_close {s v h : ℝ}
    (hv : v ≠ 0)
    (hb : 0 ≤ v ^ 2 - h ^ 2 - 4 * (((s - 1) * v) ^ 2)) : |s - 1| < 1 := by
  rw [mul_pow] at hb
  rw [← abs_one (α := ℝ), ← sq_lt_sq, one_pow, abs_one]
  have hv' := sq_pos_of_ne_zero hv
  rw [← mul_lt_mul_iff_left₀ hv']
  linarith [sq_nonneg h]

theorem selector (hx : x ≠ 0) (hm : p.mass x x = 0)
    (hf : 0 ≤ p.force C x x) (hg : ∀ j, p.gz j x x = 0) :
    p.v x ≠ 0 ∧ ∃ i, p.Aligned i x := by
  obtain ⟨hw, hz⟩ := mass_zero.mp hm
  simp only [gz_eval, hz, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero] at hg
  rw [force_eval, hw, mul_zero, sub_zero, ← sq, ← sq, ← sq] at hf
  have hv : p.v x ≠ 0 := by
    intro e
    simp only [e, or_self] at hg
    have hh : p.H x = 0 := by
      rw [e] at hf
      by_contra h
      linarith [sq_pos_of_ne_zero h, sq_nonneg (p.T x)]
    simp [H_eval, fit_eval, hg] at hh
    exact hx (p.ext_aug hh e hw hg hz)
  let s := Finset.univ.filter (fun j => p.u j x = p.v x)
  have hu (j) : p.u j x = if j ∈ s then p.v x else 0 := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    split
    · assumption
    · exact (hg j).resolve_right ‹_›
  have ht : p.T x = ((∑ j ∈ s, p.wt j) - 1) * p.v x := by
    rw [T_eval, sub_mul, one_mul, Finset.sum_mul]
    simp [hu]
  rw [ht] at hf
  obtain ⟨i, hi⟩ := singleton (weight_close hv hf)
  exact ⟨hv, i, fun j => by simp only [hu, hi, Finset.mem_singleton]⟩

def Gate (p : Plan) : Set p.Aug :=
  {x | p.v x ≠ 0 ∧ ∀ j, p.L j x ≠ 0}

theorem in_gate (hx : x ≠ 0) (hm : p.mass x x = 0)
    (hf : 0 ≤ p.force C x x) (hg : ∀ j, p.gz j x x = 0) : x ∈ Gate p := by
  obtain ⟨hv, i, a⟩ := selector hx hm hf hg
  refine ⟨hv, fun j => ?_⟩
  have hs : p.sign i j ≠ 0 := by unfold sign; split <;> simp
  have ht : p.side i j ≠ 0 := by unfold side; split <;> simp
  rw [a.l_eval]
  exact mul_ne_zero (mul_ne_zero hs ht) hv

theorem force_mass_zero (h : x ∈ Gate p) (hg : p.G C K x x = 0) :
    p.mass x x = 0 := by
  obtain ⟨hv, _, hu, _⟩ := zero_iff.mp hg
  rw [gv_eval, neg_eq_zero, mul_eq_zero] at hv
  have hw := hv.resolve_left h.1
  simp only [gu_eval, hw, mul_zero, sub_zero, neg_eq_zero, mul_eq_zero] at hu
  exact mass_zero.mpr ⟨hw, fun j => (hu j).resolve_left (h.2 j)⟩

theorem gate_open : IsOpen (Gate p) := by
  have ht (f : p.Row) : IsOpen {x | f x ≠ 0} :=
    isOpen_ne_fun f.continuous_of_finiteDimensional continuous_const
  rw [Gate, Set.ofPred_and, Set.ofPred_forall]
  exact (ht _).inter (isOpen_iInter_of_finite fun _ => ht _)

theorem cont (B : p.Form) : Continuous fun x => B x x :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp B).continuous_of_finiteDimensional.clm_apply
    continuous_id

theorem sphere_mass_zero (p : Plan) (C : ℝ) :
    ∃ K, ∀ x ∈ Metric.sphere 0 1, p.G C K x x = 0 → p.mass x x = 0 := by
  let s := Metric.sphere 0 1 ∩
    ((Gate p)ᶜ ∩ {x | 0 ≤ p.force C x x ∧ ∀ j, p.gz j x x = 0})
  have hs : IsCompact s := by
    refine (isCompact_sphere _ _).inter_right (gate_open.isClosed_compl.inter ?_)
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le continuous_const (cont _)).inter
      (isClosed_iInter fun _ => isClosed_eq (cont _) continuous_const)
  have hm : ∀ x ∈ s, p.mass x x ≠ 0 := by
    rintro x ⟨hx, hout, hf, hg⟩ h
    exact hout (in_gate (fun he => by simp [he] at hx) h hf hg)
  obtain ⟨M, hM⟩ := hs.bddAbove_image
    ((cont (p.force C)).continuousOn.div (cont p.mass).continuousOn hm)
  obtain ⟨K, hK⟩ := exists_gt (max 0 M)
  obtain ⟨hpos, hgt⟩ := max_lt_iff.mp hK
  refine ⟨K, fun x hx hg => force_mass_zero ?_ hg⟩
  obtain ⟨_, hf, _, hz⟩ := zero_iff.mp hg
  rw [gw_eval, sub_eq_zero] at hf
  by_contra hout
  have hxs : x ∈ s := ⟨hx, hout, hf.symm ▸ mul_nonneg hpos.le (mass_nn x), hz⟩
  have hle : p.force C x x / p.mass x x ≤ M := hM (Set.mem_image_of_mem _ hxs)
  rw [hf, mul_div_cancel_right₀ _ (hm x hxs)] at hle
  exact hgt.not_ge hle

theorem force_zero {i : p.Label} (a : p.Aligned i x) (hw : p.w x = 0) :
    p.force C x x = 0 ↔ ∃ b, p.v x = p.h x * p.step i b := by
  let d : ℝ := if p.odd i then -3 else 1
  have hd : d ≠ 0 := by unfold d; split <;> norm_num
  have e : p.force C x x =
      d * ((p.v x - p.h x * p.step i false) * (p.v x - p.h x * p.step i true)) := by
    rw [force_eval, a.bend_eval, a.t_zero, hw]
    cases ho : p.odd i <;> simp [bend, d, step, ho] <;> ring
  rw [e, mul_eq_zero, or_iff_right hd, mul_eq_zero, sub_eq_zero, sub_eq_zero, Bool.exists_bool]

theorem point_root (p : Plan) (C K : ℝ) (i : p.Label) (b : Bool) :
    p.G C K (p.point i b) (p.point i b) = 0 := by
  have a := p.aligned_point i b
  have hw := p.w_point i b
  have hz := p.z_point i b
  refine zero_iff.mpr ⟨?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp [gv_eval, hw]
  · rw [gw_eval, mass_zero.mpr ⟨hw, hz⟩, mul_zero, sub_zero, force_zero a hw]
    exact ⟨b, by rw [v_point, h_point, one_mul]⟩
  · simp [gu_eval, hz, hw]
  · rw [gz_eval, hz, mul_zero, sub_zero, a j]
    split <;> simp

theorem roots (p : Plan) (C : ℝ) :
    ∃ K, ∀ x : p.Aug, x ≠ 0 → p.G C K x x = 0 →
      ∃ i b, x = x.1 • p.point i b := by
  obtain ⟨K, hK⟩ := sphere_mass_zero p C
  refine ⟨K, fun x hx hg => ?_⟩
  have hm : p.mass x x = 0 := by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    specialize hK (‖x‖⁻¹ • x) (by simp [norm_smul, hn])
      (by rw [map_smul, map_smul, LinearMap.smul_apply, hg, smul_zero, smul_zero])
    rw [map_smul, map_smul, LinearMap.smul_apply] at hK
    simpa [hn] using hK
  obtain ⟨_, hf, _, hsel⟩ := zero_iff.mp hg
  rw [gw_eval, hm, mul_zero, sub_zero] at hf
  obtain ⟨_, i, a⟩ := selector hx hm hf.ge hsel
  obtain ⟨hw, hz⟩ := mass_zero.mp hm
  obtain ⟨b, he⟩ := (force_zero a hw).mp hf
  refine ⟨i, b, ?_⟩
  change x = p.h x • p.point i b
  refine p.ext_aug ?_ ?_ ?_ (fun j => ?_) (fun j => ?_)
  · rw [map_smul, h_point, smul_eq_mul, mul_one]
  · rw [map_smul, v_point, he, smul_eq_mul]
  · rw [map_smul, w_point, smul_zero, hw]
  · rw [map_smul, p.aligned_point i b j, v_point, a j]
    split
    · exact he
    · exact (smul_zero _).symm
  · rw [map_smul, z_point, smul_zero, hz]

end IndexDesign.Plan
end

/-!
## Spectral calculation for two-by-two feedback blocks
-/

section
namespace IndexDesign

/-- The block `[0 -l; s -d]`. -/
structure Block where
  l : ℝ
  s : ℝ
  d : ℝ

namespace Block
variable (b : Block)

def det : ℝ := b.l * b.s

/-- Sufficient inequalities for a real hyperbolic pair with given index. -/
inductive Index (b : Block) : ℕ → Prop
| saddle : b.det < 0 → Index b 1
| sink : 0 < b.det → b.det ≤ 20 → 10 ≤ b.d → Index b 0
| source : 0 < b.det → b.det ≤ 20 → b.d ≤ -10 → Index b 2

-- explicitly produce spectral pair.

def disc := b.d ^ 2 - 4 * b.det
def hi := (Real.sqrt b.disc - b.d) / 2
def lo := (-Real.sqrt b.disc - b.d) / 2

theorem pair_trace : b.hi + b.lo = -b.d := by
  unfold hi lo
  ring

theorem pair_det (h : 0 ≤ b.disc) : b.hi * b.lo = b.det := by
  have e : (Real.sqrt b.disc) ^ 2 = b.d ^ 2 - 4 * b.det := Real.sq_sqrt h
  unfold hi lo
  linear_combination - e / 4

theorem disc_big (hm : b.det ≤ 20) (hd : 10 ≤ |b.d|) : 0 ≤ b.disc := by
  have he := pow_le_pow_left₀ (by norm_num) hd 2
  rw [sq_abs] at he
  unfold disc
  linarith

theorem disc_nn {k : ℕ} (h : b.Index k) : 0 ≤ b.disc := by
  cases h with
  | saddle h =>
    exact sub_nonneg.mpr ((mul_neg_of_pos_of_neg (by norm_num) h).le.trans (sq_nonneg _))
  | sink _ hm hd => exact b.disc_big hm (hd.trans (le_abs_self _))
  | source _ hm hd => exact b.disc_big hm ((le_neg.mpr hd).trans (neg_le_abs _))

def pos (a : ℝ) : ℕ := if 0 < a then 1 else 0

theorem pair_count {k : ℕ} (h : b.Index k) :
    b.hi ≠ 0 ∧ b.lo ≠ 0 ∧ pos b.hi + pos b.lo = k := by
  have hd := b.pair_det (b.disc_nn h)
  cases h with
  | saddle h =>
    rcases mul_neg_iff.mp (hd.trans_lt h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁.ne', h₂.ne, by simp [pos, h₁, h₂.not_gt]⟩
    · exact ⟨h₁.ne, h₂.ne', by simp [pos, h₁.not_gt, h₂]⟩
  | sink h _ ht =>
    rcases mul_pos_iff.mp (h.trans_eq hd.symm) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · linarith [b.pair_trace]
    · exact ⟨h₁.ne, h₂.ne, by simp [pos, h₁.not_gt, h₂.not_gt]⟩
  | source h _ ht =>
    rcases mul_pos_iff.mp (h.trans_eq hd.symm) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁.ne', h₂.ne', by simp [pos, h₁, h₂]⟩
    · linarith [b.pair_trace]

def poly (t : ℝ) := t * (t + b.d) + b.det

def Spec (p : ℝ → ℝ) (k : ℕ) (τ : ℝ) : Prop :=
  ∃ z : Multiset ℂ, (∀ t : ℝ, (p t : ℂ) = (z.map ((t : ℂ) - ·)).prod) ∧
    (∀ w ∈ z, w.re ≠ 0) ∧
    (z.filter (fun w => 0 < w.re)).card = k ∧ (z.map Complex.re).sum = τ

theorem spec_real (a : ℝ) (ha : a ≠ 0) : Spec (fun t => t - a) (pos a) a := by
  refine ⟨{(a : ℂ)}, ?_⟩
  simp [ha, Multiset.filter_singleton, pos]
  split <;> simp

theorem spec_mul {p q : ℝ → ℝ} {k l : ℕ} {τ υ : ℝ}
    (h : Spec p k τ) (g : Spec q l υ) : Spec (fun t => p t * q t) (k + l) (τ + υ) := by
  obtain ⟨z, hz, hnz, rfl, rfl⟩ := h
  obtain ⟨w, hw, hnw, rfl, rfl⟩ := g
  refine ⟨z + w, fun t => ?_, fun v hv => ?_, ?_, ?_⟩
  · rw [Complex.ofReal_mul, Multiset.map_add, Multiset.prod_add, hz, hw]
  · exact (Multiset.mem_add.mp hv).elim (hnz _) (hnw _)
  · simp
  · simp

theorem spec_block {k : ℕ} (h : b.Index k) : Spec b.poly k (-b.d) := by
  obtain ⟨h₁, h₂, hk⟩ := b.pair_count h
  have he : b.poly = fun t => (t - b.hi) * (t - b.lo) := by
    funext t
    unfold poly
    rw [← b.pair_det (b.disc_nn h), ← neg_neg b.d, ← b.pair_trace]
    ring
  rw [he, ← hk, ← b.pair_trace]
  exact spec_mul (spec_real _ h₁) (spec_real _ h₂)

variable {ι : Type} [LinearOrder ι]

theorem spec_all (B : ι → Block) (k : ι → ℕ) (h : ∀ i, (B i).Index (k i)) (s : Finset ι) :
    Spec (fun t => ∏ i ∈ s, (B i).poly t) (∑ i ∈ s, k i) (∑ i ∈ s, -(B i).d) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact spec_mul ((B i).spec_block (h i)) ih

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : E ≃ₗ[ℝ] (ι × Fin 2 → ℝ)) (A : E →L[ℝ] E) (B : ι → Block)

/-- In coordinates e, A is block upper triangular with diagonal blocks B. -/
def Rows : Prop :=
  ∀ (i : ι) (x : E), (∀ j > i, ∀ a, e x (j, a) = 0) →
    e (A x) (i, 0) = -(B i).l * e x (i, 1) ∧
    e (A x) (i, 1) = (B i).s * e x (i, 0) - (B i).d * e x (i, 1)

variable {e A B} [Fintype ι]

theorem det_rows (h : Rows e A B) (t : ℝ) :
    (t • 1 - A).det = ∏ i, (B i).poly t := by
  let F := (t • 1 - A).toLinearMap
  let M := (e.toLinearMap ∘ₗ F ∘ₗ e.symm.toLinearMap).toMatrix'
  have col (i : ι) (p : ι × Fin 2) (hp : p.1 ≤ i) :
      let v : ι × Fin 2 → ℝ := Pi.single p 1
      M (i, 0) p = t * v (i, 0) - (-(B i).l * v (i, 1)) ∧
      M (i, 1) p = t * v (i, 1) - ((B i).s * v (i, 0) - (B i).d * v (i, 1)) := by
    intro v
    let x := e.symm v
    have hx : e x = v := e.apply_symm_apply _
    have he (r) : M r p = t * e x r - e (A x) r := by
      unfold M
      rw [LinearMap.toMatrix'_apply]
      change e (t • x - A x) r = _
      rw [map_sub, map_smul]
      rfl
    obtain ⟨h₁, h₂⟩ := h i x (fun j hj a => by
      rw [hx]; exact Pi.single_eq_of_ne (fun he => (hp.trans_lt hj).ne' (congrArg Prod.fst he)) _)
    rw [he, he, h₁, h₂, hx]
    exact ⟨rfl, rfl⟩
  have tri : M.BlockTriangular Prod.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ (hij : j < i)
    have hc := col i (j, b) hij.le
    simp [hij.ne'] at hc
    revert a
    exact Fin.forall_fin_two.mpr hc
  change LinearMap.det F = _
  rw [← LinearMap.det_conj F e, ← LinearMap.det_toMatrix', tri.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let u : Fin 2 ≃ {p : ι × Fin 2 // p.1 = i} :=
    ⟨fun a => ⟨(i, a), rfl⟩, fun p => p.val.2, fun _ => rfl,
      fun p => Subtype.ext (Prod.ext p.property.symm rfl)⟩
  rw [← Matrix.det_submatrix_equiv_self u, Matrix.det_fin_two]
  change M (i, 0) (i, 0) * M (i, 1) (i, 1) - M (i, 0) (i, 1) * M (i, 1) (i, 0) = _
  have hc := col i (i, 0) le_rfl
  have hd := col i (i, 1) le_rfl
  rw [hc.1, hc.2, hd.1, hd.2]
  simp [poly, det]

theorem flow [FiniteDimensional ℝ E] (h : Rows e A B)
    (k : ι → ℕ) (hk : ∀ i, (B i).Index (k i)) :
    FlowIndex (∑ i, k i) A ∧ eigTrace A = -(∑ i, (B i).d) := by
  obtain ⟨z, he, hn, hc, ht⟩ := spec_all B k hk Finset.univ
  have hz : eig A = z := eig_eq A fun t => by rw [det_rows h]; exact he t
  rw [FlowIndex, eigTrace, hz, ← Finset.sum_neg_distrib]
  exact ⟨⟨hn, hc⟩, ht⟩

end Block
end IndexDesign
end

/-!
## Linearization of the feedback model
-/

section
namespace IndexDesign.Plan

-- First choose coordinates for block triangularity:
-- subtract v from u j at the single slot j of label i.

variable (p : Plan) (i : p.Label)

def transverse (j : p.Slot) : p.Row :=
  p.u j - if j = p.slot i then p.v else 0

def obs : p.Space →ₗ[ℝ] (p.Coord → ℝ) :=
  (LinearMap.pi (p.table p.v p.w (p.transverse i) p.z)).comp (LinearMap.inr ℝ _ _)

theorem obs_kernel (x : p.Space) (hx : p.obs i x = 0) : x = 0 := by
  have hv : p.v (0, x) = 0 := congrFun hx (0, 0)
  have hy : ((0, x) : p.Aug) = 0 := by
    refine p.ext_aug rfl hv (congrFun hx (0, 1)) ?_ (fun j => congrFun hx (j.succ, 1))
    intro j
    have h : p.transverse i j (0, x) = 0 := congrFun hx (j.succ, 0)
    rw [transverse, LinearMap.sub_apply, sub_eq_zero] at h
    rw [h]
    split
    · exact hv
    · rfl
  exact congrArg Prod.snd hy

def shear : p.Space ≃ₗ[ℝ] (p.Coord → ℝ) :=
  (p.obs i).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).mpr (p.obs_kernel i))
    (by rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]; rfl)

-- Identify the blocks at the root.

variable (b : Bool) (C : ℝ)

def radial : Block :=
  let r := p.point i b
  ⟨p.v r, 2 * (p.v r + p.bend i * p.H r), p.R C r⟩

def lateral (j : p.Slot) : Block :=
  let r := p.point i b
  ⟨p.L j r, p.side i j * p.v r, p.D j r⟩

def block (k : p.Blocks) : Block :=
  Fin.cases (p.radial i b C) (p.lateral i b) k

/-- J the formal derivative at the point, holding homogenizer fixed. -/
def Jac (K : ℝ) (J : p.Space →L[ℝ] p.Space) : Prop :=
  ∀ x, J x = p.G C K (p.point i b) (0, x) + p.G C K (0, x) (p.point i b)

section
variable {p i b C} {K : ℝ} {J : p.Space →L[ℝ] p.Space}
  (h : p.Jac i b C K J) (x : p.Space)

local notation "r" => p.point i b

include h

theorem entry (q : p.Coord) :
    let f := p.table p.gv (p.gw C K) p.gu p.gz q
    p.coord q (0, J x) = f r (0, x) + f (0, x) r := by
  change J x (p.index q) = _
  rw [h x, Pi.add_apply, G_coord, G_coord]

theorem v_action :
    p.v (0, J x) = -p.v r * p.w (0, x) := by
  refine (entry h x (0, 0)).trans ?_
  change p.gv _ _ + p.gv _ _ = _
  simp [gv_eval, w_point]

theorem transverse_action (j : p.Slot) :
    p.transverse i j (0, J x) = -p.L j r * p.z j (0, x) := by
  have hu : p.u j (0, J x) = p.gu j r (0, x) + p.gu j (0, x) r := entry h x (j.succ, 0)
  rw [transverse, LinearMap.sub_apply, hu, gu_eval, gu_eval, p.aligned_point i b j,
      w_point, z_point, mul_zero, mul_zero, neg_zero, sub_zero, add_zero]
  split
  · rw [v_action h, neg_mul, neg_mul, sub_neg_eq_add, sub_add_cancel]
  · rw [LinearMap.zero_apply, zero_mul, sub_zero, sub_zero, neg_mul]

theorem z_action (j : p.Slot) :
    p.z j (0, J x) = p.side i j * p.v r * p.transverse i j (0, x) -
      p.D j r * p.z j (0, x) := by
  refine (entry h x (j.succ, 1)).trans ?_
  change p.gz j _ _ + p.gz j _ _ = _
  rw [gz_eval, gz_eval, p.aligned_point i b j, z_point, side, transverse,
      LinearMap.sub_apply, mul_zero, sub_zero]
  split
  · rw [sub_self, mul_zero, add_zero, one_mul]
  · rw [LinearMap.zero_apply, sub_zero, zero_sub, zero_mul, neg_one_mul, zero_sub,
        mul_comm (p.u j _), add_comm, sub_eq_add_neg]

theorem w_action (a : p.Aligned i (0, x)) :
    p.w (0, J x) = 2 * (p.v r + p.bend i * p.H r) * p.v (0, x) -
      p.R C r * p.w (0, x) := by
  refine (entry h x (0, 1)).trans ?_
  change p.gw C K _ _ + p.gw C K _ _ = _
  have hh : p.H (0, x) = -(p.bend i * p.v (0, x)) := by
    rw [a.bend_eval, show p.h (0, x) = 0 from rfl, mul_zero, zero_sub]
  simp only [gw_eval, mass_eval, force_eval, z_point, w_point, a.t_zero, hh,
    zero_mul, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
  ring

theorem rows : Block.Rows (p.shear i) J (p.block i b C) := by
  intro k y he
  cases k using Fin.cases with
  | zero =>
    refine ⟨v_action h y, w_action h y ?_⟩
    intro j
    have hz : p.transverse i j (0, y) = 0 := he _ j.succ_pos 0
    rw [transverse, LinearMap.sub_apply, sub_eq_zero] at hz
    rw [hz]
    split <;> rfl
  | succ j =>
    exact ⟨transverse_action h y j, z_action h y j⟩

end

-- Calculate indices per block.

def extra := if b ∧ p.odd i then 1 else 0

def count (j : p.Slot) :=
  if j.val < p.a i then 1 else if b ∧ j.val < p.mid i then 2 else 0

theorem radial_det :
    (p.radial i b C).det = if p.odd i then (if b then -18 else 6) else 18 := by
  change p.v _ * (2 * (p.v _ + p.bend i * p.H _)) = _
  rw [(p.aligned_point i b).bend_eval, h_point, v_point]
  cases ho : p.odd i <;> cases b <;> norm_num [bend, step, ho]

theorem radial_index (h : 10 ≤ p.R C (p.point i b)) :
    (p.radial i b C).Index (p.extra i b) := by
  unfold extra
  split
  · apply Block.Index.saddle
    rename_i hy
    rw [radial_det, ite_eq_left hy.2, ite_eq_left hy.1]
    norm_num
  · rename_i hno
    have hd : (p.radial i b C).det ∈ Set.Ioc 0 20 := by
      rw [radial_det]
      split
      · rename_i ho
        rw [ite_eq_right (fun hb => hno ⟨hb, ho⟩)]
        constructor <;> norm_num
      · constructor <;> norm_num
    exact .sink hd.1 hd.2 h

variable (j : p.Slot)

theorem lateral_det :
    (p.lateral i b j).det = p.sign i j * (p.step i b) ^ 2 := by
  change p.L j _ * (p.side i j * p.v _) = _
  rw [(p.aligned_point i b).l_eval, v_point, side]
  split <;> ring

theorem lateral_d :
    (p.lateral i b j).d = 20 - p.active i j * p.step i b := by
  change p.D j _ = _
  rw [(p.aligned_point i b).d_eval, h_point, v_point, mul_one]

theorem lateral_index : (p.lateral i b j).Index (p.count i b j) := by
  have hs : p.step i b ^ 2 ∈ Set.Ioc (0 : ℝ) 20 := by
    unfold step
    split_ifs <;> constructor <;> norm_num
  unfold count
  split
  · apply Block.Index.saddle
    rw [lateral_det, sign, ite_eq_left ‹_›, neg_one_mul]
    exact neg_neg_of_pos hs.1
  have hd : (p.lateral i b j).det ∈ Set.Ioc 0 20 := by
    rw [lateral_det, sign, ite_eq_right ‹_›, one_mul]
    exact hs
  split
  · rename_i hy
    apply Block.Index.source hd.1 hd.2
    rw [lateral_d, active, ite_eq_left hy.2, step, ite_eq_left hy.1]
    norm_num
  · rename_i hn
    apply Block.Index.sink hd.1 hd.2
    rw [lateral_d, active]
    split
    · rename_i hm
      rw [step, ite_eq_right (fun hb => hn ⟨hb, hm⟩)]
      split <;> norm_num
    · rw [zero_mul]
      norm_num

theorem count_false : ∑ j, p.count i false j = p.a i := by
  simp [count, Fin.card_filter_val_lt, (p.order i).trans (p.slots i)]

theorem count_both :
    (∑ j, p.count i false j) + (∑ j, p.count i true j) = p.mid i * 2 := by
  have h : p.a i ≤ p.mid i ∧ p.mid i ≤ p.n := by
    unfold mid
    have := p.order i
    have := p.slots i
    omega
  have e (j : p.Slot) : p.count i false j + p.count i true j =
      if j.val < p.mid i then 2 else 0 := by
    by_cases h' : j.val < p.a i
    · simp [count, h', h'.trans_le h.1]
    simp [count, h']
  rw [← Finset.sum_add_distrib]
  simp [e, ← Finset.sum_filter, Fin.card_filter_val_lt, h.2]

theorem total_count :
    p.extra i b + ∑ j, p.count i b j = p.target i b := by
  cases b
  · simp [extra, count_false, target]
  · have h := count_both p i
    rw [count_false, mid] at h
    simp [extra, odd, target]
    split <;> omega

theorem flow {K : ℝ} {J : p.Space →L[ℝ] p.Space}
    (hC : 10 ≤ p.R C (p.point i b)) (h : p.Jac i b C K J) :
    FlowIndex (p.target i b) J ∧ eigTrace J = -(C + p.mark i * p.step i b) := by
  let k : p.Blocks → ℕ := Fin.cases (p.extra i b) (p.count i b)
  have hk (q) : (p.block i b C q).Index (k q) := by
    cases q using Fin.cases with
    | zero => exact radial_index _ _ _ _ hC
    | succ j => exact lateral_index _ _ _ j
  obtain ⟨hi, ht⟩ := Block.flow (rows h) k hk
  rw [Fin.sum_univ_succ] at hi ht
  constructor
  · rw [← total_count]
    exact hi
  · change eigTrace J = -(p.R C (p.point i b) + ∑ j, p.D j (p.point i b)) at ht
    rw [ht, R_eval, h_point, (p.aligned_point i b).slope, v_point, mul_one, sub_add_cancel]

theorem mark_range : p.mark i ∈ Set.Ico 1 2 := by
  have h : (i.val : ℝ) < p.m := by exact_mod_cast i.isLt
  have h' : (0 : ℝ) < p.m := lt_of_le_of_lt (Nat.cast_nonneg _) h
  exact ⟨le_add_of_nonneg_right (by positivity), by
    unfold mark; linarith [(div_lt_one h').mpr h]⟩

theorem mark_inj : Function.Injective p.mark := by
  intro l r e
  have h : 0 < p.m := Fin.pos l
  rw [mark, mark, add_right_inj, div_left_inj' (by positivity), Nat.cast_inj] at e
  exact Fin.ext e

theorem upper_iff :
    b = true ↔ 2 < p.mark i * p.step i b := by
  obtain ⟨h, g⟩ := mark_range p i
  cases b <;> simp [step]
  · split <;> linarith
  · linarith

theorem distinct {l : p.Label} {c : Bool}
    (h : p.mark i * p.step i b = p.mark l * p.step l c) : i = l ∧ b = c := by
  have he : b = c := Bool.eq_iff_iff.mpr (by rw [upper_iff p i, upper_iff p l, h])
  subst c
  refine ⟨mark_inj p ?_, rfl⟩
  have h₁ := (mark_range p i).1
  have h₂ := (mark_range p l).1
  unfold step at h
  split_ifs at h <;> linarith

theorem metadata :
    ∃ (C : ℝ) (trace : p.Label → Bool → ℝ),
      (∀ i b l c, trace i b = trace l c → i = l ∧ b = c) ∧
      ∀ i b K J, p.Jac i b C K J →
        FlowIndex (p.target i b) J ∧ eigTrace J = trace i b := by
  obtain ⟨C, hC⟩ := (Set.finite_range
    (fun q : p.Label × Bool => 10 - p.R 0 (p.point q.1 q.2))).bddAbove
  refine ⟨C, fun i b => -(C + p.mark i * p.step i b),
    fun i b _ _ h => distinct p i b (add_left_cancel (neg_inj.mp h)),
    fun i b _ _ h => flow p i b C ?_ h⟩
  have hc : 10 - p.R 0 (p.point i b) ≤ C := hC ⟨(i, b), rfl⟩
  rw [R_eval, h_point, mul_one] at hc ⊢
  linarith

end IndexDesign.Plan
end

/-! ## Pairing and recentering at a sink -/

namespace IndexDesign

theorem pairing {m : ℕ} (k : Fin (2 * m) → ℕ) :
    ∃ (p : Plan) (e : Fin (2 * m) ≃ p.Label × Bool),
      ∀ i, p.target (e i).1 (e i).2 = k i := by
  let f : Fin m × Bool ≃ Fin (2 * m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm])
  have h (i : Fin m) : ∃ s : Bool ≃ Bool, k (f (i, s false)) ≤ k (f (i, s true)) := by
    rcases le_total (k (f (i, false))) (k (f (i, true))) with l | r
    · exact ⟨Equiv.refl _, l⟩
    · exact ⟨Equiv.swap false true, r⟩
  choose s hs using h
  let g := ((Equiv.refl _).prodShear s).trans f
  obtain ⟨N, hN⟩ := (Set.finite_range k).bddAbove
  let p : Plan :=
    { m := m
      n := max m N
      labels := le_max_left _ _
      a := fun i => k (g (i, false))
      b := fun i => k (g (i, true))
      order := hs
      slots := fun _ => (hN (Set.mem_range_self _)).trans (le_max_right _ _) }
  refine ⟨p, g.symm, g.surjective.forall.mpr ?_⟩
  rintro ⟨i, b⟩
  rw [g.symm_apply_apply]
  cases b <;> rfl

section translate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (G : ℝ × E →ₗ[ℝ] ℝ × E →ₗ[ℝ] E)

def D : ℝ × E →ₗ[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((G + G.flip).compl₂ (LinearMap.inr ℝ _ _))

theorem D_apply (x : ℝ × E) (v : E) :
    D G x v = G x (0, v) + G (0, v) x := rfl

theorem recenter {ι : Type} (k : ι → ℕ) (i₀ : ι) (p : ι → ℝ × E)
    (hh : ∀ i, (p i).1 = 1)
    (hr : ∀ i, G (p i) (p i) = 0)
    (ha : ∀ x, x ≠ 0 → G x x = 0 → ∃ i, x = x.1 • p i)
    (hi : ∀ i, FlowIndex (k i) (D G (p i)))
    (ht : Function.Injective (fun i => eigTrace (D G (p i))))
    (h : k i₀ = 0) :
    ∃ A Q y, Hurwitz A ∧ RootDesign (E := E) A Q k y ∧ y i₀ = 0 := by
  let A := D G (p i₀)
  let Q := (2 : ℝ)⁻¹ • ((D G).comp (LinearMap.inr ℝ _ _)).toContinuousLinearMap
  let y (i) := (p i).2 - (p i₀).2
  have hQ (v : E) : Q v = (2 : ℝ)⁻¹ • D G (0, v) := rfl
  have diag (v : E) : Q v v = G (0, v) (0, v) := by
    rw [hQ, smul_apply, D_apply, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  have shift (i) : p i₀ + (0, y i) = p i :=
    Prod.ext (by simp [hh]) (add_sub_cancel _ _)
  have jac (i) : A + (2 : ℝ) • Q (y i) = D G (p i) := by
    rw [hQ, smul_inv_smul₀ (by norm_num), ← shift i, map_add]
  have hs := hi i₀
  rw [h, flowIndex_zero_iff] at hs
  refine ⟨A, Q, y, hs, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, sub_self _⟩
  · intro v w
    rw [hQ, smul_apply, D_apply, hQ, smul_apply, D_apply, add_comm]
  · intro v hv
    rw [diag] at hv
    by_contra hn
    obtain ⟨i, he⟩ := ha _ (fun e => hn (congrArg Prod.snd e)) hv
    rw [Prod.fst, zero_smul] at he
    exact hn (congrArg Prod.snd he)
  · intro i j e
    apply ht
    dsimp only
    rw [← jac, ← jac, e]
  · intro v
    let x := p i₀ + (0, v)
    have hx : x.1 = 1 := by simp [x, hh]
    have he : A v + Q v v = G x x := by
      rw [diag, D_apply]
      simp only [x, map_add, LinearMap.add_apply, hr, zero_add]
      ac_rfl
    rw [he]
    constructor
    · intro hz
      obtain ⟨i, h⟩ := ha x (fun e => by simp [e] at hx) hz
      rw [hx, one_smul, ← shift i] at h
      exact ⟨i, congrArg Prod.snd (add_left_cancel h)⟩
    · rintro ⟨i, rfl⟩
      unfold x
      rw [shift, hr]
  · intro i
    rw [jac]
    exact hi i
  · simpa only [jac] using ht

end translate

end IndexDesign

open IndexDesign

/-- Every list of even length containing zero occurs as the instability
indices of the roots of a field A x + Q(x,x), with Q having trivial
zero set. Traces distinguish the roots. -/
public theorem exists_rootDesign {m : ℕ} (k : Fin (2 * m) → ℕ)
    (i₀ : Fin (2 * m)) (h : k i₀ = 0) :
    ∃ (d : ℕ) (A : V d →L[ℝ] V d) (Q : V d →L[ℝ] V d →L[ℝ] V d)
      (y : Fin (2 * m) → V d),
      0 < d ∧ Hurwitz A ∧ RootDesign A Q k y ∧ y i₀ = 0 := by
  obtain ⟨p, e, he⟩ := pairing k
  obtain ⟨C, trace, hd, hf⟩ := p.metadata
  obtain ⟨K, hk⟩ := p.roots C
  let r (i) := p.point (e i).1 (e i).2
  let G := p.G C K
  have calc_spec (i) := hf (e i).1 (e i).2 K (D G (r i)) (D_apply G (r i))
  have hi (i) : FlowIndex (k i) (D G (r i)) := by rw [← he]; exact (calc_spec i).1
  have ht : Function.Injective (fun i => eigTrace (D G (r i))) := by
    intro i j heq
    obtain ⟨h₁, h₂⟩ := hd _ _ _ _ ((calc_spec i).2.symm.trans (heq.trans (calc_spec j).2))
    exact e.injective (Prod.ext h₁ h₂)
  obtain ⟨A, Q, y, hs, hroot, hy⟩ := recenter G k i₀ r (fun _ => rfl)
    (fun _ => p.point_root ..) (by
      intro x hx hz
      obtain ⟨l, b, heq⟩ := hk x hx hz
      exact ⟨e.symm (l, b), by simpa only [r, e.apply_symm_apply]⟩)
    hi ht h
  exact ⟨p.dim, A, Q, y, p.dim_pos, hs, hroot, hy⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
