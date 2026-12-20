module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Row labels for variation

A row with rational quaternionic coefficients uses only finitely many
imaginary labels (axis, quaternion basis index). One can peel any such label
to a fresh axis. Real linear relations persist when applying this in parallel.

`Pays`: given rows can pay (span) for a row x with a certain coefficient
bound, with real coefficients. Thus the squares also dominate.

`QPays`: with quaternion coefficients. It reduces to `Pays` after replacing
each row by four rows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open QMat (scalar unitRow)
open scoped Quaternion

variable {x : QRow ℕ} {b : ℚ} {E : Type*} {v : E → QRow ℕ} {s : Finset E}

def Pays (x : QRow ℕ) (v : E → QRow ℕ) (s : Finset E) (b : ℚ) : Prop :=
  ∃ c : E → ℝ, x = ∑ e ∈ s, c e • v e ∧ ∑ e ∈ s, c e ^ 2 ≤ (b : ℝ)

def QPays (x : QRow ℕ) (v : E → QRow ℕ) (s : Finset E) (b : ℚ) : Prop :=
  ∃ c : E → ℍ, x = ∑ e ∈ s, scalar (c e) * v e ∧ ∑ e ∈ s, ‖c e‖ ^ 2 ≤ (b : ℝ)

private theorem quad_sum (f : E → HMat ℕ) (y : QCol ℕ) :
    (∑ e ∈ s, f e).quad y = ∑ e ∈ s, (f e).quad y :=
  map_sum (⟨⟨fun M => M.quad y, HMat.zero_quad y⟩, fun _ _ => HMat.add_quad _ _ y⟩ :
    HMat ℕ →+ ℝ) f s

theorem Pays.le (h : Pays x v s b) :
    x.sq ≤ b • ∑ e ∈ s, (v e).sq := by
  obtain ⟨c, rfl, hc⟩ := h
  intro y
  rw [QMat.sq_quad, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad, quad_sum]
  simp only [QMat.sum_mul, QMat.smul_mul, QMat.sq_quad]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _) ?_
  simp only [norm_smul]
  apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq ..)
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simpa using hc

def rot (x : QRow ℕ) (k : Fin 4) : QRow ℕ :=
  scalar (qb k) * x

private theorem rot_repr (x : QRow ℕ) (q : ℍ) :
    ∑ k, (qb.repr q k) • rot x k = scalar q * x := by
  apply QMat.ext
  intro i j
  simp only [rot, QMat.sum_apply, QMat.smul_apply, QMat.scalar_mul_apply,
    ← smul_mul_assoc, ← Finset.sum_mul]
  rw [qb.sum_repr]

theorem QPays.rot (h : QPays x v s b) :
    Pays x (fun ek : E × Fin 4 => RankVar.rot (v ek.1) ek.2) (s ×ˢ Finset.univ) b := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨fun ek => qb.repr (c ek.1) ek.2, ?_, ?_⟩
  · simp only [Finset.sum_product, rot_repr]
  · simp only [Finset.sum_product, qb.repr_apply_apply, qb.sum_sq_inner_right]
    exact hc

private theorem qb_mem (k) : qb k ∈ qRatH := by fin_cases k <;> simp

variable {S : Finset ℕ} {L : Finset (ℕ × Fin 4)}

/-- Rational quaternionic labels on S. -/
structure Label (S : Finset ℕ) (x : QRow ℕ) : Prop where
  cols : x.Cols S
  rat : x.EntriesIn qRatH

theorem Label.axis {i : ℕ} (hi : i ∈ S) : Label S (unitRow i) where
  cols := QMat.cols_unitRow hi
  rat := by
    intro k j
    rw [QMat.unitRow_apply]
    split
    · exact one_mem _
    · exact zero_mem _

theorem Label.sub {y} (hx : Label S x) (hy : Label S y) : Label S (x-y) :=
  ⟨hx.cols.sub hy.cols, hx.rat.sub hy.rat⟩

theorem Label.mul (hx : Label S x) {q} (hq : q ∈ qRatH) : Label S (scalar q * x) where
  cols := hx.cols.mul _
  rat := by
    intro k j
    rw [QMat.scalar_mul_apply]
    exact mul_mem hq (hx.rat ..)

theorem Label.rot (hx : Label S x) (k) : Label S (RankVar.rot x k) :=
  hx.mul (qb_mem k)

def digit (i : ℕ) (k : Fin 4) : QRow ℕ →ₗ[ℝ] ℝ where
  toFun x := inner ℝ (qb k) (x () i)
  map_add' := by simp [inner_add_right]
  map_smul' := by simp [inner_smul_right]

private theorem digit_rot (i j : ℕ) (k l : Fin 4) :
    digit i k (rot (unitRow j) l) = if (i,k) = (j,l) then 1 else 0 := by
  by_cases h : i = j
  · subst j
    change inner ℝ (qb k) _ = _
    simp [rot, QMat.unitRow_apply, orthonormal_iff_ite.mp qb.orthonormal]
  · change inner ℝ (qb k) _ = _
    simp [rot, QMat.unitRow_apply, h]

theorem digit_axis (i j : ℕ) {k : Fin 4} (hk : k ≠ 0) : digit i k (unitRow j) = 0 := by
  have he : rot (unitRow j) 0 = unitRow j := by apply QMat.ext; simp [rot]
  rw [← he, digit_rot]
  simp [hk]

theorem Label_digit_mem (hx : Label S x) (i : ℕ) (k : Fin 4) :
    (digit i k x : ℍ) ∈ qRatH := by
  have h : qb k * star (x () i) ∈ qRatH :=
    mul_mem (qb_mem k) (star_mem (hx.rat ..))
  apply coe_mem_qRatH.mpr
  change ∃ r : ℚ, (r : ℝ) = inner ℝ (qb k) _
  rw [Quaternion.inner_def]
  exact (mem_qRatH.mp h).1

/-- Only imaginary labels from L. -/
def Uses (L : Finset (ℕ × Fin 4)) (x : QRow ℕ) : Prop :=
  ∀ i k, k ≠ 0 → (i,k) ∉ L → digit i k x = 0

def all (S : Finset ℕ) := S ×ˢ Finset.univ.erase (0 : Fin 4)

theorem Label.uses (hx : Label S x) : Uses (all S) x := by
  intro i k hk h
  have hi : i ∉ S := by simpa [all, hk] using h
  change inner ℝ (qb k) (x () i) = 0
  rw [hx.cols.eq_zero hi, inner_zero_right]

theorem Uses.ray (h : Uses ∅ x) (hx : Label S x) (hS : ∀ i ∈ S, color i = .E) :
    x.Ray .E := by
  constructor
  · intro _ i hi
    exact (hS i (hx.cols hi)).symm
  · rintro ⟨⟩ i
    change x () i ∈ qRat
    rw [eq_qRatH_inf]
    refine ⟨hx.rat .., ?_⟩
    have he : x () i = ∑ k, digit i k x • qb k := by
      change _ = ∑ k, inner ℝ (qb k) (x () i) • qb k
      simpa only [qb.repr_apply_apply] using (qb.sum_repr (x () i)).symm
    rw [he, Finset.sum_eq_single (0 : Fin 4)]
    · rw [qb_zero]
      rw [Algebra.smul_def, mul_one]
      exact coe_mem_qReal _
    · intro k _ hk
      rw [h i k hk (by simp), zero_smul]
    · simp

/-- Spread a single imaginary label to a new axis. -/
def peel (i : ℕ) (k : Fin 4) (j : ℕ) : QRow ℕ →ₗ[ℝ] QRow ℕ :=
  LinearMap.id - (digit i k).smulRight (rot (unitRow i) k - unitRow j)

theorem peel_eq (i k j x) :
    peel i k j x = x - digit i k x • (rot (unitRow i) k - unitRow j) := rfl

theorem Uses.peel {i k} (h : Uses (insert (i,k) L) x) (j) :
    Uses L (peel i k j x) := by
  intro i' k' hk' hL
  rw [peel_eq, map_sub, map_smul, map_sub, digit_rot, digit_axis _ _ hk']
  split
  next he =>
    cases he
    simp
  next he =>
    rw [h _ _ hk' (by rw [Finset.mem_insert]; exact not_or.mpr ⟨he,hL⟩)]
    simp

theorem Label.peel (hx : Label S x) {T : Finset ℕ} (ht : S ⊆ T)
    {i j} (hi : i ∈ S) (hj : j ∈ T) (k) : Label T (peel i k j x) := by
  rw [peel_eq]
  have hr := ((Label.axis (ht hi)).rot k).sub (Label.axis hj)
  exact Label.sub ⟨hx.cols.mono ht,hx.rat⟩
    ⟨hr.cols.smul _,hr.rat.smul (Label_digit_mem hx i k)⟩

theorem Pays.peel_axis {axis : ℕ} (h : Pays (unitRow axis) v s b)
    (i) {k} (hk : k ≠ 0) (j) :
    Pays (unitRow axis) (fun e => peel i k j (v e)) s b := by
  obtain ⟨c,hx,hc⟩ := h
  refine ⟨c,?_,hc⟩
  have he := congrArg (peel i k j) hx
  rw [map_sum, peel_eq, digit_axis _ _ hk, zero_smul, sub_zero] at he
  simpa only [map_smul] using he

theorem quad_rot (A : HMat ℕ) (x : QRow ℕ) (k) :
    A.quad (rot x k).adj = A.quad x.adj := by
  unfold HMat.quad rot
  rw [QMat.adj_mul]
  -- scalar(q) similarity
  simp only [QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc]
  rw [QMat.tr_mul_comm]
  simp only [QMat.mul_assoc, QMat.adj_scalar]
  rw [← QMat.scalar_mul, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    qb.orthonormal.1]
  simp

open Filter Topology

/-- Approximating a quaternionic label by rational ones. -/
theorem approx (q : ℍ) {ε : ℝ} (he : 0 < ε) : ∃ t ∈ qRatH, dist t q < ε := by
  let d k := qb.repr q k
  have h (k) : ∃ f : ℕ → ℚ, Tendsto (fun n => (f n : ℝ)) atTop (𝓝 (d k)) := by
    obtain ⟨g,-,-,hg⟩ := Real.exists_seq_rat_strictMono_tendsto (d k)
    exact ⟨g,hg⟩
  choose f hf using h
  have hs := tendsto_finsetSum Finset.univ fun k _ => (hf k).smul_const (qb k)
  rw [show ∑ k, d k • qb k = q from qb.sum_repr q] at hs
  obtain ⟨n,hn⟩ := (hs.eventually (Metric.ball_mem_nhds q he)).exists
  refine ⟨_, ?_, hn⟩
  refine sum_mem fun k _ => ?_
  rw [Rat.cast_smul_eq_qsmul]
  rw [Rat.smul_def]
  exact mul_mem (qRat_le qRatH (mem_qRat.mpr ⟨_,rfl⟩)) (qb_mem k)

end OAI.NumberTheory.BSD.RADCOM.RankVar
