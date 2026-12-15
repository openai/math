module
public import OAI.NumberTheory.Beal.Degree.SingularValues
import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

section hinge

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
variable {v : AbsoluteValue K ℝ}
variable {A B : GL n K} {d e : n → Kˣ}

/--
The diagonal of a triangular representative is majorized (in log-price) by the
singular values. Replace low-price rows with diagonal rows at a price threshold
to witness the left-hand side as a determinant. After an isometric column
change the entries have column bounds giving the right-hand side.
-/
private theorem hinge_max (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, max (sp v (e i)) (sp v u) ≤ ∑ i, max (sp v (d i)) (sp v u) := by
  obtain ⟨R,ρ,ir,t,td⟩ := he
  let M : Matrix n n K := .of fun i j =>
    if sp v u ≤ sp v (e i) then (A*R) i j else if i=j then (u : K) else 0
  have mt : Tri ρ M := by
    intro i j
    unfold M; rw [of_apply]
    split
    · exact t i j
    · split
      · exact fun _ => Or.inl ‹_›
      · exact fun h => (h rfl).elim
  have md : v M.det = exp (∑ i, max (sp v (e i)) (sp v u)) := by
    rw [mt.det, map_prod, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold M; rw [of_apply]
    split
    · rw [td, max_eq_left ‹_›, exp_sp]
    · rename_i h
      rw [ite_eq_left rfl, max_eq_right (le_of_not_ge h), exp_sp]
  obtain ⟨P,Q,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← md, exp_sum]
  have md' : v (M * (Q⁻¹).val).det = v M.det := by
    rw [det_mul, map_mul, ← exp_lcd, hq.inv.lcd_zero hv, exp_zero, mul_one]
  rw [← md']
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v u ≤ sp v (e i)
  · have heq : (M * (Q⁻¹).val) i j = (P * dia d) i j := by
      calc
        _ = (A * R * Q⁻¹) i j := by
          rw [Matrix.mul_apply, Units.val_mul, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by unfold M; rw [of_apply, ite_eq_left hi]
        _ = _ := by rw [hA, mul_inv_cancel_right]
    rw [heq, mul_dia, map_mul]
    apply le_trans (mul_le_of_le_one_left (v.nonneg _) (hp.1 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_left ..)
  · have heq : (M * (Q⁻¹).val) i j = (u : K) * (Q⁻¹) i j := by
      rw [Matrix.mul_apply]
      simp [M, hi, ite_mul]
    rw [heq, map_mul]
    apply le_trans (mul_le_of_le_one_right (v.nonneg _) (hq.2 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_right ..)

private theorem hinge (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, |sp v (e i) - sp v u| ≤ ∑ i, |sp v (d i) - sp v u| := by
  have h (x y : ℝ) : |x-y| = max x y + max x y - x - y := by
    rcases le_total y x with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy), max_eq_left hy]
      abel
    · rw [abs_of_nonpos (sub_nonpos.mpr hy), max_eq_right hy]
      abel
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [he.sum hv, hs.sum hv]
  have H := hinge_max hv hs he u
  exact sub_le_sub_right (sub_le_sub_right (add_le_add H H) _) _

private theorem absmid (x y z t : ℝ) (h : x + y = z + z) :
    |z-t| ≤ (|x-t| + |y-t|) / 2 := by
  rw [le_div_iff₀' (by norm_num), ← abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), ← abs_mul]
  rw [two_mul, sub_add_sub_comm, ← h, ← sub_add_sub_comm]
  exact abs_add_le ..

private def energy (v : AbsoluteValue K ℝ) (d : n → Kˣ) : ℝ :=
  ∑ j, ∑ i, |sp v (d i) - sp v (d j)|

/-- Main energy comparison. At $u=e_j$ the midpoint hinge saves the jth shift,
so summing hinges there gains the sum of absolute shifts over all indices.
-/
private theorem mid_energy (hv : IsNonarchimedean v)
    (hs : Sing v A d) (r m : n → Kˣ) (hr : Sing v (dia r * A) d)
    (hm : ∀ i, sp v (m i) = sp v (r i) / 2)
    (he : TDiag v (dia m * A) e) :
    energy v e + ∑ i, |sp v (m i)| ≤ energy v d := by
  let a := m⁻¹ * e
  let b := r * a
  have ha := he.left m⁻¹
  rw [map_inv, inv_mul_cancel_left] at ha
  have hb := ha.left r
  let F (u : Kˣ) i := (|sp v (a i) - sp v u| + |sp v (b i) - sp v u|) / 2
  have ea i : sp v (a i) = -sp v (m i) + sp v (e i) := by
    rw [← sp_inv, ← sp_mul]; rfl
  have eb i : sp v (b i) = sp v (m i) + sp v (e i) := by
    rw [show b i = r i * a i from rfl, sp_mul, ea, hm]; ring
  have low u i : |sp v (e i) - sp v u| ≤ F u i :=
    absmid _ _ _ _ (by rw [ea, eb]; abel)
  have spike i : F (e i) i = |sp v (m i)| := by
    unfold F
    rw [ea, eb, add_sub_cancel_right, add_sub_cancel_right, abs_neg, add_self_div_two]
  have high u : ∑ i, F u i ≤ ∑ i, |sp v (d i) - sp v u| := by
    unfold F
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    exact (div_le_div_of_nonneg_right
      (add_le_add (hinge hv hs ha u) (hinge hv hr hb u)) (by norm_num)).trans_eq (add_self_div_two _)
  unfold energy
  calc
    _ ≤ ∑ j, ∑ i, F (e j) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (low (e j) i))
        (Finset.mem_univ j))
      rw [sub_self, abs_zero, sub_zero, spike]
    _ ≤ ∑ j, ∑ i, |sp v (d i) - sp v (e j)| := Finset.sum_le_sum fun j _ => high (e j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        le_trans (Finset.sum_le_sum fun i _ =>
          (abs_sub_comm (sp v (d j)) _).le.trans (low (d j) i)) (high (d j))

end hinge

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/--
Basic laws required of the function of leg matrices.
`left` is a price upper bound for applying local maps.
`mid` is joint midpoint quasiconvexity for row scalings.
-/
structure MatrixPrice (v : AbsoluteValue K ℝ) (f : (∀ j, GL (D j) K) → ℝ) : Prop where
  left (A B : ∀ j, GL (D j) K) (b : J → ℝ) (hb : ∀ j, Size v (A j) (exp (b j))) :
    f (A*B) ≤ f B + ∑ j, b j
  mid (A : ∀ j, GL (D j) K) (r m : ∀ j, D j → Kˣ)
      (hm : ∀ j i, sp v (m j i) = sp v (r j i) / 2) :
    f (fun j => dia (m j) * A j) ≤
      max (f A) (f (fun j => dia (r j) * A j))

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ}

theorem MatrixPrice.iso (hf : MatrixPrice v f) (A B : ∀ j, GL (D j) K) (ha : ∀ j, Iso v (A j)) :
    f (A * B) ≤ f B := by
  simpa using hf.left A B (fun _ => 0) (fun j => exp_zero ▸ (ha j).1)

private def total (v : AbsoluteValue K ℝ) (d : ∀ j, D j → Kˣ) : ℝ := ∑ j, energy v (d j)

private theorem min_energy (hv : IsNonarchimedean v) (f : (∀ j, GL (D j) K) → ℝ)
    (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      (∀ j, Sing v (B j) (d j)) ∧
      ∀ C e, f C ≤ f B → (∀ j, lcd v (C j) = lcd v (B j)) →
        (∀ j, Sing v (C j) (e j)) → total v d ≤ total v e + δ := by
  let S : Set ℝ := {x | ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
    (∀ j, Sing v (B j) (d j)) ∧ x = total v d}
  have hn : S.Nonempty := by
    choose d hd using fun j => exists_sing hv (A j)
    exact ⟨total v d,A,d,le_rfl,fun _ => rfl,hd,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, d, _, _, _, rfl⟩
    unfold total energy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨_,⟨B,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hδ)
  refine ⟨B,d,hf,hl,hd,fun C e hc hl' he => ?_⟩
  have heS : total v e ∈ S :=
    ⟨C,e,hc.trans hf,fun j => (hl' j).trans (hl j),he,rfl⟩
  exact h.le.trans (add_le_add_left (csInf_le hb heS) _)

/-- There is a tuple B in the given price sublevel and with fixed determinant prices that
conjugates every allowed symmetry into the exp(2δ)-ball.
-/
private theorem near_center (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v))
    (hf : MatrixPrice v f) (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      ∀ U, (∀ j, Iso v (U j)) → f (B * U) ≤ f B →
      ∀ j, Size v (B j * U j * (B j)⁻¹) (exp (2 * δ)) := by
  obtain ⟨B,d,hBA,hBl,hBd,hmin⟩ := min_energy hv f A hδ
  refine ⟨B,hBA,hBl,?_⟩
  intro U hu hu'
  choose r hr using fun j => exists_sing hv (B j * U j * (B j)⁻¹)
  choose P Q hp hq heq using hr
  choose m hm using fun j i => ho (sp v (r j i) / 2)
  let C j := dia (m j) * (Q j * B j)
  have hr j : Sing v (B j * U j * (B j)⁻¹) (r j) := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia (r j) * (Q j * B j) = (P j)⁻¹ * (B j * U j) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc : f C ≤ f B := by
    apply (hf.mid (Q*B) r m hm).trans
    refine max_le (hf.iso Q B hq) ?_
    rw [show (fun j => dia (r j) * (Q*B) j) = P⁻¹ * (B*U) from funext endpoint]
    exact (hf.iso P⁻¹ (B*U) (fun j => (hp j).inv)).trans hu'
  have hcl j : lcd v (C j) = lcd v (B j) := by
    have m0 : lcd v (dia (m j)) = 0 := by
      rw [lcd_dia]
      simp_rw [hm j]
      rw [← Finset.sum_div, (hr j).sum hv, lcd_mul, lcd_mul, lcd_inv, (hu j).lcd_zero hv,
        add_zero, add_neg_cancel, zero_div]
    unfold C
    rw [lcd_mul, lcd_mul, m0, (hq j).lcd_zero hv, zero_add, zero_add]
  choose e he het using fun j => exists_sing_tri hv (C j)
  let Dm j := ∑ i, |sp v (m j i)|
  have energy_ok : total v e + ∑ j, Dm j ≤ total v d := by
    unfold total
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mid_energy hv ((hBd j).left hv (hq j)) (r j) (m j) ?_ (hm j) (het j)
    rw [endpoint]
    exact ((hBd j).right hv (hu j)).left hv (hp j).inv
  have cost : ∑ j, Dm j ≤ δ := by
    have := energy_ok.trans (hmin C e hc hcl he)
    exact le_of_add_le_add_left this
  intro j
  have cj : Dm j ≤ δ :=
    (Finset.single_le_sum (f := Dm)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)).trans cost
  refine (hr j).size hv (fun i => ?_)
  rw [← div_le_iff₀' (by norm_num), ← hm j i]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |sp v (m j i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans cj)

/-- Quantitative span in dual form: a test on the given matrices controls
the test on every matrix unit. `loss` is a log-price additive loss. -/
def SpanTest {n Γ : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (U : Γ → GL n K) (loss : ℝ) : Prop :=
  ∀ (x : n → n → K) (b : ℝ),
    (∀ g, v (∑ i, ∑ j, x i j * U g i j) ≤ exp b) →
    ∀ i j, v (x i j) ≤ exp (b + loss)

private theorem inv_of_span {n Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v)
    {U : Γ → GL n K} {loss : ℝ}
    (hs : SpanTest v U loss) (B : GL n K) (b : ℝ)
    (h : ∀ g, Size v (B * U g * B⁻¹) (exp b)) :
    Size v B⁻¹ (exp (b + loss - lcd v B / Fintype.card n)) := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v (B p.1 p.2)) Finset.univ_nonempty
  have hbm : Size v B (v (B j i)) := fun j i => hm (j,i) (Finset.mem_univ _)
  have lb : exp (lcd v B / Fintype.card n) ≤ v (B j i) := by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn (v.nonneg _)
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact hbm.det_le hv
  intro k l
  rw [exp_sub, le_div_iff₀' (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right lb (v.nonneg _)).trans
  rw [← map_mul]
  refine hs (fun i k => B j i * (B⁻¹) k l) b ?_ i k
  intro g
  apply le_trans _ (h g j l)
  refine (congrArg v ?_).le
  rw [mul_assoc, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, mul_comm _ (U g i k)]

open Filter Topology

theorem det_bound [∀ j, Nonempty (D j)]
    (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v)) (hf : MatrixPrice v f)
    {Γ : Type} (U : Γ → ∀ j, GL (D j) K)
    (hu : ∀ g j, Iso v (U g j)) (hi : ∀ B g, f (B * U g) ≤ f B)
    (loss : J → ℝ) (hs : ∀ j, SpanTest v (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) K) :
    f 1 + ∑ j, (lcd v (A j) / Fintype.card (D j) - loss j) ≤ f A := by
  let fees δ j := 2*δ + loss j - lcd v (A j) / Fintype.card (D j)
  let bound δ := f A + ∑ j, fees δ j
  have ct : Continuous bound :=
    continuous_const.add (continuous_finsetSum _ fun _ _ =>
      ((continuous_const.mul continuous_id').add continuous_const).sub continuous_const)
  have pos (δ : ℝ) (hδ : 0 < δ) : f 1 ≤ bound δ := by
    obtain ⟨B,hBA,hBl,hconj⟩ := near_center hv ho hf A hδ
    rw [← inv_mul_cancel B]
    refine (hf.left _ _ (fees δ) ?_).trans (add_le_add_left hBA _)
    intro j
    unfold fees
    rw [← hBl]
    apply inv_of_span hv (hs j)
    exact fun g => hconj _ (hu g) (hi B g) j
  have clim : Tendsto bound (𝓝[>] 0) (𝓝 (bound 0)) :=
    (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  have atZero : f 1 ≤ bound 0 := ge_of_tendsto clim (eventually_nhdsWithin_of_forall pos)
  rw [← le_sub_iff_add_le, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa only [bound, fees, mul_zero, zero_add, neg_sub] using atZero

end SAT

end OAI.NumberTheory.Beal.Degree
