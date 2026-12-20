module
public import OAI.NumberTheory.BSD.C09.Spread.Peel
public import OAI.NumberTheory.BSD.C09.Pivot.Numeric
import OAI.NumberTheory.BSD.C09.Center.Properties
public import OAI.NumberTheory.BSD.C09.Spread.Smoothing
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

/-!
# Scalar spreading

Applies the finite telescoping estimate to consecutive rows in one
spreading column, using the uniform finite-width bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Frobenius Quaternion Topology

namespace OAI.NumberTheory.BSD.C09.Sprinkle

open Sum Filter Function QHerm Pivot

structure Batch (N : Numerics) (ι η : Type) where
  P : WGraph ι
  D : QHerm ι
  p : QCol ι
  k : ℝ
  w : η → ℝ

namespace Batch

variable {N : Numerics} {ι η : Type} (B : Batch N ι η)

def part (J : Finset η) : Batch N ι J :=
  { B with w := B.w ∘ Subtype.val }

def r : QCol (ι ⊕ η) :=
  Matrix.of (Sum.elim (fun i => B.p i) (fun j _ => (B.k * B.w j : ℝ)))

def base : QHerm (ι ⊕ η) := fan N.a B.D B.p B.k B.w

def A (s : ℝ) : QHerm (ι ⊕ η) :=
  B.base - zeta B.k s • rankOne B.r

/-- Probe width, after scaling. -/
def T (s : ℝ) (j : η) :=
  g B.k s ^ 2 / B.w j ^ 2 + N.a * B.k * g B.k s

section Matrices
variable (J : Finset η)

theorem part_base :
    (B.part J).base = B.base.submatrix (Sum.map id Subtype.val) := by
  classical
  apply QHerm.ext; apply Matrix.ext
  rintro (i|i) (j|j) <;>
    simp [base, part, fan_ll, fan_lr, fan_rl, fan_rr]

theorem part_r :
    (B.part J).r = B.r.submatrix (Sum.map id Subtype.val) id := by
  apply Matrix.ext; rintro (i|i) _ <;> rfl

theorem part_A (s : ℝ) :
    (B.part J).A s = (B.A s).submatrix (Sum.map id Subtype.val) := by
  rw [A, part_base, part_r]
  rfl

variable (j : η)

private theorem r_right : B.r (inr j) () = ((B.k * B.w j : ℝ) : ℍ) := rfl

variable [DecidableEq η]

private theorem base_column [DecidableEq ι] (i : ι ⊕ η) :
    B.base i (inr j) =
      B.w j • B.r i () + if i = inr j then (((N.a : ℝ)⁻¹ : ℝ) : ℍ) else 0 := by
  rcases i with i|i
  · simp [base, fan_lr, r]
  · rw [base, fan_rr, r_right, Algebra.smul_def, Algebra.smul_def]
    change (↑(B.w i * B.w j) : ℍ) * _ + _ = (↑(B.w j) : ℍ) * _ + _
    rw [← Quaternion.coe_mul, ← Quaternion.coe_mul,
      show B.w i * B.w j * B.k = B.w j * (B.k * B.w i) by ac_rfl]
    simp only [inr.injEq]

theorem column [DecidableEq ι] {s : ℝ} (hs : 0 < g B.k s) (i : ι ⊕ η) :
    B.A s i (inr j) =
      (B.w j / g B.k s) • B.r i () + if i = inr j then (((N.a : ℝ)⁻¹ : ℝ) : ℍ) else 0 := by
  have coeff : B.w j / g B.k s = B.w j - zeta B.k s * (B.k * B.w j) := by
    cash only [hs] unfold [g,zeta]
  have cross : rankOne B.r i (inr j) = (B.k * B.w j) • B.r i () := by
    rw [rankOne_apply, r_right, Quaternion.star_coe, ← Quaternion.coe_commutes,
      Algebra.smul_def]; rfl
  rw [A, sub_m, Matrix.sub_apply, base_column, smul_m, Matrix.smul_apply, cross,
      smul_smul, coeff, sub_smul, add_sub_right_comm]

theorem diag {s : ℝ} (hs : 0 < g B.k s) (hw : 0 < B.w j) :
    B.A s (inr j) (inr j) =
      ((B.w j / g B.k s) * (B.w j / g B.k s)) • ((B.T s j / N.a : ℝ) : ℍ) := by
  classical
  have sc (x y : ℝ) : x • (y : ℍ) = ((x*y : ℝ) : ℍ) := by
    rw [Algebra.smul_def, Quaternion.coe_mul]; rfl
  rw [column B j hs, r_right, ite_eq_left rfl, sc, sc, ← Quaternion.coe_add]
  congr 1
  have ha := N.a_pos
  unfold T
  field_simp
  ring

def perm : (ι ⊕ J) ⊕ Unit → ι ⊕ ↥(insert j J) :=
  Sum.elim (Sum.map id (fun i => ⟨i, Finset.mem_insert_of_mem i.property⟩))
    (fun _ => inr ⟨j, Finset.mem_insert_self ..⟩)

theorem perm_bijective (hj : j ∉ J) : Bijective (perm (ι := ι) J j) := by
  constructor
  · rintro ((i|⟨i,hi⟩)|_) ((l|⟨l,hl⟩)|_)
    all_goals simp [perm]
    · rintro rfl; exact hj hi
    · rintro rfl; exact hj hl
  · rintro (i|⟨i,hi⟩)
    · exact ⟨inl (inl i), rfl⟩
    · rcases Finset.mem_insert.mp hi with rfl|h
      · exact ⟨inr (), rfl⟩
      · exact ⟨inl (inr ⟨i,h⟩), rfl⟩

theorem split (hj : j ∉ J) {s : ℝ} (hs : 0 < g B.k s) (hw : 0 < B.w j) :
    ((B.part (insert j J)).A s).submatrix (perm J j) =
      (N.aug ((B.part J).A s) (B.part J).r (B.T s j)).weight
        (Sum.elim 1 (fun _ => B.w j / g B.k s)) := by
  classical
  let f : ι ⊕ J → ι ⊕ η := Sum.map id Subtype.val
  have lab :
      Sum.map id Subtype.val ∘ perm J j = Sum.elim f (fun _ => inr j) := by
    funext i; rcases i with ((i|i)|i) <;> rfl
  have cross (i) :
      B.A s (f i) (inr j) = (B.w j / g B.k s) • B.r (f i) () := by
    have ne : f i ≠ inr j := by
      rcases i with i|i
      · simp [f]
      · exact fun h => hj ((inr.inj h).symm ▸ i.property)
    rw [column B j hs, ite_eq_right ne, add_zero]
  rw [part_A, submatrix_submatrix, lab, part_A, part_r]
  apply QHerm.ext; apply Matrix.ext
  rintro (i|_) (l|_)
  all_goals simp [-Quaternion.coe_div]
  · rfl
  · exact cross i
  · rw [← star_apply, cross, star_smul, star_trivial (B.w j / _)]
  · exact B.diag j hs hw

end Matrices

section Probe

variable [Fintype ι]

section
variable [Fintype η]

def v (s : ℝ) := N.V (B.P.join 0) (B.A s)
def slope (s : ℝ) := N.R (B.P.join 0) (B.A s) B.r
def loss (s t : ℝ) := N.Rt (B.P.join 0) (B.A s) B.r t

end

variable [N.CenterBasic]

theorem recurrence [DecidableEq η] (J : Finset η) (j : η) (hj : j ∉ J)
    {s : ℝ} (hs : 0 < g B.k s) (hw : 0 < B.w j) :
    ((B.part (insert j J)).v s - (B.part J).v s) * g B.k s ^ 2 =
      B.w j ^ 2 * (N.a * B.k * g B.k s * (B.part J).v s -
        (B.part J).loss s (B.T s j)) := by
  let e := Equiv.ofBijective _ (perm_bijective (ι := ι) J j hj)
  have bg : ((B.part (insert j J)).P.join 0).sub e = ((B.part J).P.join 0).aug 0 :=
    Edges.ext (by rintro ((i|i)|_) ((l|l)|_) <;> rfl)
  unfold v loss Numerics.Rt
  rw [← N.V_reindex _ _ e, bg]
  rw [show ⇑e = perm J j from rfl, split B J j hj hs hw, N.V_weight]
  · simp only [Fintype.prod_sum_type, elim_inl, Pi.one_apply, one_pow, Finset.prod_const_one,
      Fintype.prod_unique, elim_inr, one_mul]
    generalize N.V _ (N.aug ((B.part J).A s) _ _) = y
    unfold T; field_simp; ring
  · rintro (i|_); exact zero_lt_one; exact div_pos hw hs
  · rintro (i|_) l ne
    · exact (ne rfl).elim
    · cases l <;> rfl

theorem v_empty (s : ℝ) :
    (B.part ∅).v s = N.V B.P (sink B.D B.p B.k s) := by
  have bd : B.base.submatrix inl = B.D := QHerm.ext (Matrix.ext (fan_ll N.a B.D B.p B.k B.w))
  have h : Bijective (inl : ι → ι ⊕ ↥(∅ : Finset η)) :=
    ⟨inl_injective, by rintro (i|⟨i,hi⟩); exact ⟨i,rfl⟩; simp at hi⟩
  rw [v, ← N.V_reindex _ _ (Equiv.ofBijective _ h), part_A]
  change N.V B.P ((B.A s).submatrix inl) = _
  rw [A, submatrix_sub, bd, sink, neg_smul, ← sub_eq_add_neg]
  rfl

theorem v_univ [Fintype η] :
    (B.part Finset.univ).v 0 = N.V (B.P.join 0) B.base := by
  let e := Equiv.sumCongr (Equiv.refl ι) (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := η)))
  have bg : ((B.part Finset.univ).P.join 0) = (B.P.join 0).sub e :=
    Edges.ext (by rintro (i|i) (l|l) <;> rfl)
  rw [v, bg, part_A, A, zeta, zero_div, zero_smul, sub_zero]
  exact N.V_reindex _ _ e

end Probe

variable [Fintype ι] [Fintype η]

/-- A cost that uniformly bounds M even after adding one rank-one unit. -/
def cost (L : ℝ) : ℝ :=
  N.M B.D * Real.exp (N.a * (|B.k| * L + (‖B.p‖ ^ 2 + B.k ^ 2 * L)))

structure Bounds (H L : ℝ) : Prop where
  one : 1 ≤ H
  length : L ≤ H
  k : |B.k| ≤ H
  upper : g B.k L ≤ H
  lower : H⁻¹ ≤ g B.k L
  room : H⁻¹ ≤ L - mass B.w
  cost : B.cost L ≤ H

theorem m_eq :
    N.M B.base = N.M B.D * Real.exp (N.a * (B.k * mass B.w)) := by
  rw [base, fan, M_transfer, Real.exp_add]
  congr 1
  congr 1
  simp [QHerm.diag, mass, ← Finset.sum_mul]
  ring

theorem norm_eq :
    ‖B.r‖ ^ 2 = ‖B.p‖ ^ 2 + B.k ^ 2 * mass B.w := by
  rw [Matrix.frobenius_norm_sq, Matrix.frobenius_norm_sq, Fintype.sum_sum_type]
  simp [r, mul_pow, mass, Finset.mul_sum]

variable {B} {H L : ℝ}

theorem Bounds.pos (h : B.Bounds H L) : 0 < H := zero_lt_one.trans_le h.one

theorem Bounds.part (h : B.Bounds H L) (J : Finset η) :
    (B.part J).Bounds H L := by
  refine ⟨h.one,h.length,h.k,h.upper,h.lower,h.room.trans (sub_le_sub_left ?_ _),h.cost⟩
  have eq : mass (B.part J).w = ∑ j ∈ J, B.w j ^ 2 :=
    (Finset.sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => B.w j ^ 2)).symm
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem Bounds.mass_le (h : B.Bounds H L) : mass B.w ≤ L :=
  sub_nonneg.mp ((inv_pos.mpr h.pos).le.trans h.room)

theorem Bounds.gb (h : B.Bounds H L) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ L) :
    g B.k s ∈ Set.Icc H⁻¹ H := by
  rw [Set.mem_Icc]
  have h1 : H⁻¹ ≤ g B.k 0 ∧ g B.k 0 ≤ H := by simp [g]; exact ⟨inv_le_one_of_one_le₀ h.one,h.one⟩
  rcases le_total 0 B.k with hk|hk
  · have m : Monotone (g B.k) := fun _ _ hx => add_le_add_right (mul_le_mul_of_nonneg_left hx hk) _
    exact ⟨h1.1.trans (m hs), (m hs').trans h.upper⟩
  · have m : Antitone (g B.k) := fun _ _ hx => add_le_add_right (mul_le_mul_of_nonpos_left hx hk) _
    exact ⟨h.lower.trans (m hs'), (m hs).trans h1.2⟩

theorem Bounds.gpos (h : B.Bounds H L) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ L) :
    0 < g B.k s :=
  (inv_pos.mpr h.pos).trans_le (h.gb hs hs').1

theorem Bounds.envelope (h : B.Bounds H L) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ L) :
    N.M (B.A s + rankOne B.r) ≤ H := by
  have hA : B.A s ≤ B.base := sub_le_self _ (smul_nonneg
    (div_nonneg hs (h.gpos hs hs').le) (rankOne_nonneg _))
  refine le_trans (N.M_mono (add_le_add_left hA _)) (le_trans ?_ h.cost)
  rw [N.M_add, trace_rankOne, norm_eq, m_eq, mul_assoc, ← Real.exp_add, ← mul_add, Batch.cost]
  have nm := (N.M_pos B.D).le
  have nn : 0 ≤ mass B.w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ml := h.mass_le
  gcongr
  exact le_abs_self _

omit [Fintype ι] [Fintype η] in
theorem A_difference {s t : ℝ} (hs : 0 < g B.k s) (ht : 0 < g B.k t) :
    B.A t = B.A s - ((t-s) / (g B.k s * g B.k t)) • rankOne B.r := by
  have e : zeta B.k t = zeta B.k s + (t-s) / (g B.k s * g B.k t) := by
    unfold zeta; field_simp; unfold g; ring
  rw [A, A, e, add_smul, sub_add_eq_sub_sub]

variable [N.Centered] [N.Varies]

theorem Bounds.path (h : B.Bounds H L) :
    Smoothing.Path H B.k L B.v B.slope where
  k_bound := h.k
  bounds s hs hs' := by
    rw [← g]
    refine ⟨h.gpos hs hs', ?_, (h.gb hs hs').2, ?_, N.R_nonneg .., ?_⟩
    · simpa only [← div_le_iff₀ h.pos, one_div] using (h.gb hs hs').1
    · rw [v, abs_of_nonneg (N.V_nonneg ..)]
      exact (N.V_le_M ..).trans ((N.M_mono (le_add_of_nonneg_right (rankOne_nonneg _))).trans
        (h.envelope hs hs'))
    · exact (Wide.bound ..).trans (h.envelope hs hs')
  slope s t hs st ht := by
    have sp := h.gpos hs (st.trans ht)
    have tp := h.gpos (hs.trans st) ht
    have pos := mul_pos sp tp
    have hd := div_nonneg (sub_nonneg.mpr st) pos.le
    dsimp only [v, Batch.slope]
    rw [A_difference sp tp, ← g, ← g, mul_assoc]
    have sec := Wide.secant N (B.P.join 0) (B.A s) B.r hd
    refine ⟨?_, ?_, N.R_mono _ _ (sub_le_self _ (smul_nonneg hd (rankOne_nonneg _)))⟩
    · rw [mul_comm _ (t-s), ← div_le_iff₀ pos, mul_div_right_comm]
      exact sec.1
    · rw [mul_comm _ (t-s), ← le_div_iff₀ pos, mul_div_right_comm]
      exact sec.2

end Batch

namespace Batch

variable (N : Numerics) [N.Centered] [N.Varies] [Single N]

theorem eventually_loss {H h : ℝ} (hH : 0 < H) (hh : 0 < h) :
    ∀ᶠ t : ℝ in atTop, ∀ {ι η : Type} [Fintype ι] [Fintype η] {B : Batch N ι η} {L : ℝ},
      B.Bounds H L → ∀ {s}, 0 ≤ s → s + h ≤ L →
      B.slope (s+h) - h ≤ B.loss s t := by
  filter_upwards [Wide.lower N H hh (div_pos hh (mul_pos hH hH))] with t ht
  intro ι η _ _ B L hb s hs hs'
  have sl : s ≤ L := (le_add_of_nonneg_right hh.le).trans hs'
  have g₁ := hb.gpos hs sl
  have g₂ := hb.gpos (add_nonneg hs hh.le) hs'
  rw [slope, A_difference g₁ g₂, add_sub_cancel_left, loss, sub_le_iff_le_add]
  refine le_trans (N.R_mono _ _ ?_) (ht _ _ _ (hb.envelope hs sl))
  refine sub_le_sub_left (smul_le_smul_of_nonneg_right
    (div_le_div_of_nonneg_left hh.le (mul_pos g₁ g₂) ?_) (rankOne_nonneg _)) _
  exact mul_le_mul (hb.gb hs sl).2 (hb.gb (add_nonneg hs hh.le) hs').2 g₂.le hH.le

theorem approximate {H ε : ℝ} (hH : 1 ≤ H) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι η : Type} [Fintype ι] [Fintype η] {B : Batch N ι η} {L : ℝ},
      B.Bounds H L → (∀ j, 0 < B.w j ∧ B.w j ≤ δ) →
      |N.V (B.P.join 0) B.base - g B.k (mass B.w) ^ N.a *
        N.V B.P (sink B.D B.p B.k (mass B.w))| ≤ ε := by
  classical
  obtain ⟨h,hh,smooth⟩ := Smoothing.smooth H hH N.a ε hε
  have hp := zero_lt_one.trans_le hH
  obtain ⟨t,et⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_loss N hp hh))
  let cut := t + N.a * H * H
  have cp : 0 < cut := add_pos (et t le_rfl).1 (mul_pos (mul_pos N.a_pos hp) hp)
  refine ⟨Real.sqrt (min h (H⁻¹ ^ 2 / cut)), by positivity, ?_⟩
  intro ι η _ _ B L hb tiny
  rw [← v_univ B, ← v_empty B]
  refine smooth (v := fun J => (B.part J).v) (S := fun J => (B.part J).slope)
    (m := fun j => B.w j ^ 2) (k := B.k)
    (fun J => (hb.part J).path) ?_ (hb.mass_le.trans hb.length) ?_
  case refine_2 => rw [add_comm]; exact le_sub_iff_add_le.mp hb.room
  intro J j hj
  obtain ⟨hw,small⟩ := tiny j
  obtain ⟨mh,mc⟩ := le_min_iff.mp ((Real.le_sqrt hw.le (by positivity)).mp small)
  refine ⟨⟨sq_nonneg _,mh⟩,?_⟩
  intro s hs hs'
  have sl : s ≤ L := (le_add_of_nonneg_right hh.le).trans hs'
  have w : t ≤ B.T s j := by
    have gg := hb.gb hs sl
    have budget : cut ≤ g B.k s ^ 2 / B.w j ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hw), mul_comm]
      exact ((le_div_iff₀ cp).mp mc).trans (pow_le_pow_left₀ (by positivity) gg.1 _)
    have lk : -B.k ≤ H := (neg_le_abs _).trans hb.k
    have gg0 := (hb.gpos hs sl).le
    have err : N.a * (-B.k) * g B.k s ≤ N.a * H * H := by gcongr; exact gg.2
    cash only [budget,err] unfold [T,cut]
  exact ⟨_, (et _ w).2 (hb.part J) hs hs', N.Rt_le ..,
    recurrence B J j hj (hb.gpos hs sl) hw⟩

end Batch

namespace Batch

variable {N : Numerics} {α : Type} {l : Filter α} {I J : α → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

structure Run (l : Filter α) (B : ∀ i, Batch N (I i) (J i)) (m r k s : ℝ) : Prop where
  D : Tendsto (fun i => N.M (B i).D) l (𝓝 m)
  p : Tendsto (fun i => ‖(B i).p‖) l (𝓝 r)
  diag : Tendsto (fun i => (B i).k) l (𝓝 k)
  tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j, 0 < (B i).w j ∧ (B i).w j ≤ ε
  mass_limit : Tendsto (fun i => mass (B i).w) l (𝓝 s)

variable {B : ∀ i, Batch N (I i) (J i)} {m r k s : ℝ}

theorem Run.bounded (h : Run l B m r k s) (hg : 0 < g k s) :
    ∃ H L : ℝ, 1 ≤ H ∧ ∀ᶠ i in l, (B i).Bounds H L := by
  obtain ⟨L,sL,hL⟩ : ∃ L : ℝ, s < L ∧ 0 < g k L := by
    have t : Tendsto (g k) (𝓝[>] s) (𝓝 (g k s)) :=
      tendsto_g tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    exact ((show ∀ᶠ L in 𝓝[>] s, s < L from self_mem_nhdsWithin).and
      (t.eventually (lt_mem_nhds hg))).exists
  let c := m * Real.exp (N.a * (|k| * L + (r^2 + k^2*L)))
  have tc : Tendsto (fun i => (B i).cost L) l (𝓝 c) :=
    h.D.mul (((h.diag.abs.mul_const _).add ((h.p.pow 2).add
      ((h.diag.pow 2).mul_const _))).const_mul _).rexp
  have tg := tendsto_g h.diag (tendsto_const_nhds (x := L))
  have hi : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop L,
    eventually_gt_atTop |k|, eventually_gt_atTop (g k L), eventually_gt_atTop c,
    hi.eventually (gt_mem_nhds hL), hi.eventually (gt_mem_nhds (sub_pos.mpr sL))]
    with H h1 hl hk hu hc hg' hr
  refine ⟨L,h1,?_⟩
  filter_upwards [h.diag.abs.eventually (ge_mem_nhds hk), tg.eventually (ge_mem_nhds hu),
    tg.eventually (le_mem_nhds hg'), (h.mass_limit.const_sub L).eventually (le_mem_nhds hr),
    tc.eventually (ge_mem_nhds hc)] with i hki hui hli hri hci
  exact ⟨h1,hl,hki,hui,hli,hri,hci⟩

section
variable {ι η : Type} [Fintype ι] [Fintype η] (B : Batch N ι η)

def value := N.V (B.P.join 0) B.base

def target := g B.k (mass B.w) ^ N.a * N.V B.P (sink B.D B.p B.k (mass B.w))

theorem target_le [N.CenterBasic] (hg : 0 < g B.k (mass B.w)) :
    B.target ≤ g B.k (mass B.w) ^ N.a * N.M B.D := by
  refine mul_le_mul_of_nonneg_left ((N.V_le_M ..).trans (N.M_mono ?_)) (pow_nonneg hg.le _)
  rw [sink, neg_smul, ← sub_eq_add_neg]
  exact sub_le_self _ (smul_nonneg
    (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hg.le)
    (rankOne_nonneg _))

theorem value_mono [N.Varies] {d : ℝ} (h : B.k ≤ d) :
    B.value ≤ ({ B with k := d } : Batch N ι η).value := by
  refine N.V_mono _ (transfer_mono ?_ _ _ _)
  exact (block_le_block _ _ _).mpr ⟨le_rfl, scalar_le_scalar.mpr (add_le_add_left h _)⟩

end

variable [N.Centered] [N.Varies] [Single N]

theorem Run.error (h : Run l B m r k s) (hg : 0 < g k s) :
    Tendsto (fun i => (B i).value - (B i).target) l (𝓝 0) := by
  obtain ⟨H,L,hH,hb⟩ := h.bounded hg
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,approx⟩ := approximate N hH (half_pos hε)
  filter_upwards [hb,h.tiny δ hδ] with i hb' ht
  rw [Real.dist_eq, sub_zero]
  exact (approx hb' ht).trans_lt (half_lt_self hε)

theorem Run.upper (h : Run l B m r k s) (hg : 0 < g k s)
    {ε : ℝ} (he : g k s ^ N.a * m < ε) :
    ∀ᶠ i in l, (B i).value < ε := by
  have tg := tendsto_g h.diag h.mass_limit
  have sum := (error h hg).add ((tg.pow N.a).mul h.D)
  rw [zero_add] at sum
  filter_upwards [tg.eventually (lt_mem_nhds hg), sum.eventually (gt_mem_nhds he)] with i hp hi
  change _ + _ < _ at hi
  refine lt_of_le_of_lt ?_ hi
  exact (sub_add_cancel _ _).symm.le.trans (add_le_add_right ((B i).target_le hp) _)

theorem Run.zero (h : Run l B m r k s) (hg : g k s ≤ 0) :
    Tendsto (fun i => (B i).value) l (𝓝 0) := by
  rcases l.eq_or_neBot with hl|hl
  · rw [hl]; exact tendsto_bot
  have ns : 0 ≤ s := ge_of_tendsto' h.mass_limit
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have ps : 0 < s := by cash only [ns,hg] unfold [g]
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall (fun _ =>
    hx.trans_le (N.V_nonneg ..)), ?_⟩
  intro ε hε
  obtain ⟨x,hx,he⟩ : ∃ x : ℝ, 0 < x ∧ x ^ N.a * m < ε := by
    have t := (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).pow N.a).mul_const m)
    rw [zero_pow N.pos.ne', zero_mul] at t
    exact ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
      (t.eventually (gt_mem_nhds hε))).exists
  let d := (x - 1) / s
  have hd : g d s = x := by rw [g, div_mul_cancel₀ _ ps.ne', add_sub_cancel]
  have kd : k < d := by cash -zeta only [ps,hx,hg,hd] unfold [g]
  let C (i : α) : Batch N (I i) (J i) := { B i with k := d }
  have hc : Run l C m r d s := ⟨h.D,h.p,tendsto_const_nhds,h.tiny,h.mass_limit⟩
  rw [← hd] at hx he
  filter_upwards [hc.upper hx he, h.diag.eventually (ge_mem_nhds kd)] with i hi hi'
  exact lt_of_le_of_lt ((B i).value_mono hi') hi

end Batch

variable (N : Numerics) [N.Centered] [N.Varies]

theorem scalarLimit [Single N] : ScalarLimit N where
  single {α} {l} {I J} _ _ P D p k w {m r k₀ s val} hd hp hk ht hs hpos hneg := by
    let B (i) : Batch N (I i) (J i) := ⟨P i,D i,p i,k i,w i⟩
    have run : Batch.Run l B m r k₀ s := ⟨hd,hp,hk,ht,hs⟩
    change Tendsto (fun i => (B i).value) l (𝓝 val)
    rcases le_or_gt (g k₀ s) 0 with hg|hg
    · rw [hneg hg]
      exact run.zero hg
    · have h : Tendsto (fun i => (B i).target) l (𝓝 val) := hpos hg
      simpa only [sub_add_cancel, zero_add] using (run.error hg).add h

theorem spread [N.Rigid] [Critical N] : N.Pivot ∧ N.Spread := by
  have := single N
  have hp := pivot N
  have := scalarLimit N
  have := thinLimit N
  have : N.SpreadBase := {
    mixedV_lipschitz P := lipschitz N P
    mixedV_mono P := Pivot.mono N P
    V_tendsto_expand P _ _ _ _ hD hn := tendsto_expand N P hD hn
    mixedV_tendsto_expandMixed P _ _ h _ _ _ _ hD hn := tendsto_expandMixed N P h hD hn }
  exact ⟨hp,SpreadExit.spread N⟩

end OAI.NumberTheory.BSD.C09.Sprinkle
