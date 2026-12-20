module
public import OAI.NumberTheory.BSD.C11.B.Slope.Sweep
public import OAI.NumberTheory.BSD.C11.B.QCell
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
public import OAI.NumberTheory.BSD.C05.Flags.GradeFlag
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.C11.Slope

/-! Mesh estimates on a product -/

namespace Mesh

variable {I : Type*} [Fintype I] {M : I → Type*} [∀ i, RankLat (M i)]
  (d : ∀ i, Degree (M i))
open Degree

lemma put_pi (z : ℝ) : (pi d).put z = ∑ i, (d i).put z := by
  simp [Degree.put_eq, Degree.call_pi, WProd.total_eq, Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma coord_opt {z : ℝ} {y : LatPi M} (h : (pi d).Opt z y) (i : I) :
    (d i).Opt z (y i) := by
  refine (d i).opt_iff.mpr ⟨h.reg i, ?_⟩
  have e := h.eq
  simp only [call_pi, d_pi _ h.reg, WProd.len_eq, one_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib] at e
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => (d j).le_call (h.reg j) z)).mp e i
    (Finset.mem_univ i)

variable (m : Mesh)

lemma area_pi : m.area (pi d) = ∑ i, m.area (d i) := by
  simp only [area, lower, call_pi, put_pi, Finset.mul_sum, Finset.sum_add_distrib]
  exact congrArg₂ _ Finset.sum_comm Finset.sum_comm

lemma overlap_pi (P : ℝ → LatPi M) (u : LatPi M) :
    m.overlap (pi d) P u = ∑ i, m.overlap (d i) (fun z => P z i) (u i) := by
  rw [overlap, put_pi]
  simp only [overlap, lower, upper]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · simp_rw [WProd.len_eq, one_mul, Finset.mul_sum]
    exact Finset.sum_comm
  · simp_rw [WProd.len_eq, one_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_comm

end Mesh

open C10 QHerm

variable {ι : Type} [Fintype ι] {L M : Type*} [RankLat L] [RankLat M]
  {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ} {x : QCol ι} {i : L → M} {h : Degree M}
  {g : Grading L} {a : ℝ} {X : QHerm ι}

structure Lift (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (x : QCol ι) (i : L → M) (h : Degree M) (g : Grading L) : Prop where
  box : BoxBase D W
  hor : Horizontal D W x i h
  reg : D.GradingRegular g

def reserve (R : Ray a X x) (D : QDegree ι L) (g : Grading L) : ℝ :=
  ∑ j, total (g.Cell j) * R.K (D.cellMean g j)

lemma reserve_nonneg (R : Ray a X x) (D : QDegree ι L) (g : Grading L) :
    0 ≤ reserve R D g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (total_nonneg _) (R.K_nonneg _)

namespace Lift
variable (k : Lift D W x i h g)

def slice (j : g.I) : Slice D W where
  box := k.box
  A := g.lo j
  B := g.hi j
  hA := (k.reg j).1
  hB := (k.reg j).2
  le := g.le j
  g := D.cellMean g j
  d_eq := D.total_smul_cellMean g j

-- These two names let us keep the grading itself reducible and still
-- have instance inference for interval lattices.
def bottom (_k : Lift D W x i h g) (j : g.I) : M := i (g.lo j)
def upper (_k : Lift D W x i h g) (j : g.I) : M := i (g.hi j)
instance endpoints (j : g.I) : Fact (k.bottom j ≤ k.upper j) := ⟨k.hor.embed.mono (g.le j)⟩

/-- Horizontal grading. -/
abbrev G : Grading M where
  I := g.I
  lo := k.bottom
  hi := k.upper
  le j := k.hor.embed.mono (g.le j)
  before h := k.hor.embed.mono (g.before h)
  tele f := by simpa only [k.hor.embed.top, k.hor.embed.bot] using! g.tele (fun y => f (i y))

lemma regular : h.GradingRegular k.G :=
  fun j => ⟨(k.hor.agree _ (k.reg j).1).1, (k.hor.agree _ (k.reg j).2).1⟩

def cell (j : g.I) : Degree (k.G.Cell j) := h.cell k.regular j

def graded : Degree k.G.Gr := h.graded k.regular

lemma cell_top (j : g.I) :
    (k.cell j).d ⊤ = (D.probe x).d (g.hi j) - (D.probe x).d (g.lo j) := by
  rw [cell, Degree.d_cell_top]
  exact congrArg₂ _ (k.hor.agree _ (k.reg j).2).2 (k.hor.agree _ (k.reg j).1).2

lemma cell_total (j : g.I) : total (k.G.Cell j) = total (g.Cell j) :=
  congrArg₂ (· - ·) (k.hor.len_eq (g.hi j)) (k.hor.len_eq (g.lo j))

lemma cell_mean (j : g.I) : (k.cell j).mean = (D.cellMean g j).eval x := by
  rw [Degree.mean, k.cell_top, k.cell_total, ← D.cellMean_probe, Degree.cellMean]

lemma realizes (j : g.I) :
    (k.slice j).Realizes x (k.cell j) (fun U => k.G.grade (i U) j) := by
  let : Fact (i (k.slice j).A ≤ i (k.slice j).B) := ⟨k.G.le j⟩
  refine (k.slice j).realizes k.hor _ (fun U => ?_)
  change i (g.lo j) ⊔ (i (g.hi j) ⊓ i U) = i (g.lo j ⊔ (U ⊓ g.hi j))
  rw [k.hor.embed.sup, k.hor.embed.inf, inf_comm]

lemma closed : k.graded.Closed := k.hor.closed.graded k.regular

lemma top : k.graded.d ⊤ = 0 :=
  (Degree.d_graded_top _ k.regular).trans (k.hor.d_top k.box)

def fee (f : g.I → Bool → ℝ) : ℝ :=
  ∑ j, (f j true * (k.cell j).call 0 - f j false * (k.cell j).put 0)

def token (y : M) : ℝ := pair (indic (k.G.grade y)) k.graded.probe

variable {e : Biform ι} {J : Type*} [Fintype J]

private lemma mesh_bound (b : BoxField a D W) (du : DualVariation a D W e)
    (R : Ray a X x) (Q : Charge D J) (f : g.I → Bool → ℝ)
    (hf : ∀ j s, Q.Best X (f j s) ((k.slice j).endpt s))
    (m : Mesh) (P : ℝ → k.G.Gr) (hP : ∀ z, k.graded.Opt z (P z)) :
    e (rankOne x) X + (reserve R D g + 2 * R.w * m.area k.graded +
      (∑ l, Q.b l * m.overlap k.graded P (k.G.grade (i (Q.U l)))) + k.fee f) ≤ 0 := by
  rw [show k.graded = Degree.pi k.cell from rfl]
  simp only [Mesh.area_pi, Mesh.overlap_pi, Finset.mul_sum]
  rw [Finset.sum_comm, reserve, fee]
  simp only [← Finset.sum_add_distrib]
  exact sweep b du m R Q k.slice g.tele hf (fun C j =>
    (k.slice j).bill_lower m R C Q (f j) (k.realizes j)
      (fun z => Mesh.coord_opt k.cell (hP z) j))

/-- Fundamental comparison, allowing arbitrary rank and cut rewards.
Horizontal graded energy need not be assumed finite. -/
theorem comparison (b : BoxField a D W) (du : DualVariation a D W e)
    (R : Ray a X x) (Q : Charge D J) (f : g.I → Bool → ℝ)
    (hf : ∀ j s, Q.Best X (f j s) ((k.slice j).endpt s)) :
    k.graded.Finite ∧
    e (rankOne x) X + reserve R D g + R.w * size k.graded.probe ^ 2 +
      (∑ l, Q.b l * k.token (i (Q.U l))) + k.fee f ≤ 0 := by
  let B := -(e (rankOne x) X + reserve R D g + k.fee f)
  obtain ⟨fin,h⟩ := Mesh.pass k.graded (B := B) (fun l => k.G.grade (i (Q.U l)))
    (mul_pos two_pos R.w_pos) Q.nn k.closed (fun m P hP => by
      unfold B
      cash only [k.mesh_bound b du R Q f hf m P hP])
  refine ⟨fin, ?_⟩
  simp_rw [fin.size_sq, token, pair_comm _ k.graded.probe]
  unfold B at h
  cash only [h]

lemma means_le (fin : k.graded.Finite) :
    ∑ j, total (g.Cell j) * ((D.cellMean g j).eval x)^2 ≤ size k.graded.probe ^ 2 := by
  have cf : (Degree.pi (fun j => (k.cell j).center)).Finite :=
    (Degree.finite_pi _).mpr (fun j => ((Degree.finite_pi k.cell).mp fin j).center)
  have h := cf.energy_nonneg
  rw [Degree.energy_pi_center k.cell fin, show Degree.pi k.cell = k.graded from rfl] at h
  simp only [k.cell_mean, k.cell_total] at h
  rw [fin.size_sq]
  cash only [h]

lemma call_le (fin : k.graded.Finite) :
    k.graded.call 0 ≤ size k.graded.probe * √(total L) := by
  refine k.graded.call_le (fun y hy => ?_)
  rw [zero_mul, sub_zero]
  refine (fin.supports.d_le hy).trans ((pair_le ..).trans
    (mul_le_mul_of_nonneg_left ?_ (size_nonneg _)))
  apply Real.le_sqrt_of_sq_le
  rw [indic, size_sq_ind, ← k.hor.total_eq, ← k.G.total_gr]
  exact len_mono le_top

lemma d_le_token (fin : k.graded.Finite) {y : M} (hy : h.reg y) : h.d y ≤ k.token y := by
  rw [token, pair_comm]
  exact (h.d_le_grade k.regular hy).trans (fin.supports.d_le (h.reg_grade k.regular hy))

lemma token_bot : k.token ⊥ = 0 := by
  rw [token, k.G.grade_bot, indic, ind_bot, pair_zero_left]

lemma token_top (fin : k.graded.Finite) : k.token ⊤ = 0 := by
  rw [token, k.G.grade_top, indic, ind_top, pair_anchor_left, fin.len_probe, k.top]
  ring

lemma spread_token (v : F M) :
    spread k.token v = pair (k.G.gradeF v) k.graded.probe := by
  rw [← spread_pair]
  simp only [spread, layer, token, indic, k.G.cut_gradeF, k.G.grade_top]

lemma spread_le (fin : k.graded.Finite) {u : F M} (hu : h.Simple u) (v : F M) :
    h.spread u ≤ spread k.token v + dist u v * size k.graded.probe := by
  rw [k.spread_token]
  have gm := h.gradeMap_grade k.regular
  calc
    _ ≤ k.graded.spread (k.G.gradeF u) := gm.spread_le hu
    _ ≤ pair (k.G.gradeF u) k.graded.probe := by
      rw [pair_comm]
      exact fin.supports _ (gm.simple hu)
    _ ≤ _ := by
      rw [add_comm, ← sub_le_iff_le_add]
      exact (le_trans (le_abs_self _) (abs_pair_sub_left ..)).trans
        (mul_le_mul_of_nonneg_right (k.G.dist_gradeF_le ..) (size_nonneg _))

lemma bins (b : BoxField a D W) (du : DualVariation a D W e)
    (R : Ray a X x) (Q : Charge D J) (q : ℝ)
    (lo hi : g.I → ℝ) (hl : Antitone lo)
    (ha : ∀ j, Q.Best X (q-hi j) (g.lo j)) (hb : ∀ j, Q.Best X (q-lo j) (g.hi j))
    {δ : ℝ} (hδ : 0 ≤ δ) (hbin : ∀ j, hi j - lo j ≤ δ) :
    k.graded.Finite ∧
    e (rankOne x) X + reserve R D g + R.w * size k.graded.probe ^ 2 +
      (∑ l, Q.b l * k.token (i (Q.U l))) ≤
    (D.probe x).spread (g.flag lo) + δ * √(total L) * size k.graded.probe := by
  let f (j : g.I) (s : Bool) := if s then q-hi j else q-lo j
  obtain ⟨fin,hf⟩ := k.comparison b du R Q f (fun j s => by
    cases s
    · exact hb j
    · exact ha j)
  refine ⟨fin, ?_⟩
  calc
    _ ≤ -k.fee f := by cash only [hf]
    _ = -k.fee f + q * k.graded.d ⊤ := by rw [k.top, mul_zero, add_zero]
    _ ≤ (D.probe x).spread (g.flag lo) + δ * k.graded.call 0 := by
      rw [Degree.spread, g.spread_flag (D.probe x).d_bot hl]
      simp_rw [← k.cell_top]
      rw [show k.graded = Degree.pi k.cell from rfl, Degree.d_pi_top, Degree.call_pi,
        Finset.mul_sum, Finset.mul_sum, fee, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      simp only [Degree.put_eq, f, Bool.false_eq_true, ↓reduceIte]
      cash only [mul_le_mul_of_nonneg_right (hbin j) ((k.cell j).call_nonneg 0)]
    _ ≤ _ := by
      rw [mul_assoc, mul_comm (√(total L))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (k.call_le fin) hδ)

lemma mixSq_le (fin : k.graded.Finite) (R : Ray a X x)
    {y : QCol ι} (hY : rankOne y ≤ X) :
    a⁻¹ * D.mixSq g y x ≤ reserve R D g + R.w * size k.graded.probe ^ 2 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (k.means_le fin) R.w_pos.le))
  rw [QDegree.mixSq, reserve, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [mul_left_comm a⁻¹, mul_left_comm R.w, ← mul_add]
  exact mul_le_mul_of_nonneg_left (R.mixed_le _ hY) (total_nonneg _)

end Lift

/-! The forms needed downstream. -/

lemma young (m z : ℝ) {w : ℝ} (hw : 0 < w) : m * z ≤ w * z^2 + m^2/(4*w) := by
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  cash only [sq_nonneg (m-2*w*z)]

variable {e : Biform ι} {J : Type*} [Fintype J]
  (b : BoxField a D W) (du : DualVariation a D W e) (R : Ray a X x)
  (reg : D.GradingRegular g) (Q : Charge D J) (q : ℝ)
  (lo hi : g.I → ℝ) (hl : Antitone lo)
  (ha : ∀ j, Q.Best X (q-hi j) (g.lo j)) (hb : ∀ j, Q.Best X (q-lo j) (g.hi j))
  {δ : ℝ} (hδ : 0 ≤ δ) (hbin : ∀ j, hi j - lo j ≤ δ)
include b du R reg hl ha hb hδ hbin

lemma proxy_stairs (hδ' : δ ≤ 1) {y : QCol ι} (hY : rankOne y ≤ X) :
    e (rankOne x) X + (1-δ) * (a⁻¹ * D.mixSq g y x) +
      (∑ l, Q.b l * (D.d (Q.U l)).eval x) ≤
    (D.probe x).spread (g.flag lo) + δ * ((√(total L))^2/(4*R.w)) := by
  obtain ⟨_,_,i,h,H⟩ := b.horizontal x
  have k : Lift D W x i h g := ⟨b.toBoxBase,H,reg⟩
  obtain ⟨fin,c⟩ := k.bins b du R Q q lo hi hl ha hb hδ hbin
  have pay :
      (∑ l, Q.b l * (D.d (Q.U l)).eval x) ≤ ∑ l, Q.b l * k.token (i (Q.U l)) := by
    refine Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left ?_ (Q.nn l))
    have hh := H.agree _ (Q.reg l)
    rw [← QDegree.d_probe, ← hh.2]
    exact k.d_le_token fin hh.1
  cash only [c, pay,
    mul_le_mul_of_nonneg_left (k.mixSq_le fin R hY) (sub_nonneg.mpr hδ'),
    mul_nonneg hδ (reserve_nonneg R D g),
    mul_le_mul_of_nonneg_left (young (√(total L)) (size k.graded.probe) R.w_pos) hδ]

lemma proxy_bridge (H : Horizontal D W x i h) (v : F M)
    (hv : ∀ τ : M → ℝ, τ ⊥ = 0 → τ ⊤ = 0 →
      spread τ v = ∑ l, Q.b l * τ (i (Q.U l)))
    {u : F M} (hu : h.Simple u) {w : ℝ} (hw : 0 < w) (hw' : w ≤ R.w) :
    e (rankOne x) X + h.spread u - (dist u v + δ * √(total L))^2/(4*w) ≤
      (D.probe x).spread (g.flag lo) := by
  have k : Lift D W x i h g := ⟨b.toBoxBase,H,reg⟩
  obtain ⟨fin,c⟩ := k.bins b du R Q q lo hi hl ha hb hδ hbin
  rw [← hv _ k.token_bot (k.token_top fin)] at c
  cash only [c, k.spread_le fin hu v, reserve_nonneg R D g,
    mul_le_mul_of_nonneg_right hw' (sq_nonneg (size k.graded.probe)),
    young (dist u v + δ * √(total L)) (size k.graded.probe) hw]

end OAI.NumberTheory.BSD.C11.Slope
