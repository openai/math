module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Weight
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Regular

/-! # First valuation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Obj


open Layout Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]


variable {p : Mat S A} {i : Mat B S} {J : ℝ}

/-- First-order weight excess, in absolute row units. -/
def score (P : Obj E A L) (J : ℝ) :=
  J * (w (E.rank J) P.val - mass A)

lemma score_mono (hJ : 0 < J) {P Q : Obj E A L} (h : P ≤ Q) :
    score P J ≤ score Q J :=
  mul_le_mul_of_nonneg_left (sub_le_sub
    ((Env.Laws.isRank hJ).w_mono (P.valid.finite hJ) (Q.valid.finite hJ) h) le_rfl) hJ.le

lemma score_move (hJ : 0 < J) (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    score (move e r P) J = score P J := by
  have k := P.valid.finite hJ
  rw [score, score, move_val, (Env.Laws.isRank hJ).w_rel (k.iso e),
    (Env.Laws.isRank hJ).w_iso k, e.mass_eq]

lemma score_grade (hJ : 0 < J) (g : Grade p i) (P : Obj E S L) :
    score P J = score (proj g.proj P) J + score (ker g P) J := by
  rw [score, (Env.Laws.isRank hJ).w_grade (P.valid.finite hJ) g, g.mass_eq,
    add_sub_add_comm, mul_add]
  rfl

lemma score_sum (hJ : 0 < J) (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    score (sum b P Q) J = score P J + score Q J := by
  rw [score_grade hJ (.std b), proj_sum, ker_sum]

lemma score_atom (hJ : 0 < J) {x : X A L} (hx : E.Gen x) :
    score (atom hx) J = mass A * E.T x J := by
  rw [score, atom_val, (Env.Laws.isRank hJ).w_atom (hx.fair.rank hJ),
    E.real_rank, Env.T]
  ring

lemma score_proj_atom (hJ : 0 < J) (g : Proj p) {x : X S L} (hx : E.Gen x) :
    score (proj g (atom hx)) J = mass A * E.T (X.push p x) J := by
  rw [score, proj_val, atom_val, (Env.Laws.isRank hJ).w_proj (hx.fair.rank hJ) g,
    E.real_rank, Env.T]
  ring

lemma score_lift (hJ : 0 < J) (P : Obj E A L) (t) :
    score (lift P t) J = Real.exp (t / J) * score P J +
      mass A * (J * (Real.exp (t / J) - 1)) := by
  rw [score, lift_val, (Env.Laws.isRank hJ).w_lift (P.valid.finite hJ), score]
  ring

/-! ## Convergence -/

lemma spot_anti {P : Obj E A L} (s : Spot P) (hJ : 0 < J) {J' : ℝ} (h : J ≤ J') :
    score P J' ≤ score P J := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  rw [score_proj_atom (hJ.trans_le h), score_proj_atom hJ]
  exact mul_le_mul_of_nonneg_left
    (Env.Laws.anti (hx.fair.push g.bal _) hJ h) (mass_pos A).le

lemma score_lim_atom {x : X A L} (hx : E.Gen x) :
    Tendsto (score (atom hx)) atTop (𝓝 (mass A * E.v x)) := by
  refine ((Env.Laws.lim hx).const_mul (mass A)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  exact (score_atom hJ hx).symm

lemma le_proj_sum (b : Bal A B) (P : Obj E (A.sum B) L) :
    P ≤ sum b (proj (.std b) P) (proj (.std₂ b) P) := by
  rw [le_val, sum_val, proj_val, proj_val]
  exact fun _ _ _ h => ⟨Form.im_mem _ h, Form.im_mem _ h⟩

lemma spot_lower {P : Obj E A L} (s : Spot P) :
    ∃ c : ℝ, ∀ J, 1 ≤ J → c ≤ score P J := by
  obtain ⟨B, b, x, hx, rfl⟩ := s.std
  let Q := proj (.std₂ b) (atom hx)
  refine ⟨mass (A.sum B) * E.v x - score Q 1, fun J h => ?_⟩
  have hJ := zero_lt_one.trans_le h
  rw [sub_le_iff_le_add]
  calc
    _ ≤ score (atom hx) J := le_of_tendsto (score_lim_atom hx)
      ((eventually_ge_atTop J).mono (fun _ => spot_anti (spot_atom hx) hJ))
    _ ≤ _ := score_mono hJ (le_proj_sum b (atom hx))
    _ ≤ _ := by
      rw [score_sum hJ]
      exact add_le_add le_rfl (spot_anti (spot_proj ..) zero_lt_one h)

lemma score_lim_spot {P : Obj E A L} (s : Spot P) :
    ∃ c : ℝ, Tendsto (score P) atTop (𝓝 c) := by
  let f := fun J => score P (max 1 J)
  have hf : Antitone f := fun _ _ h =>
    spot_anti s (zero_lt_one.trans_le (le_max_left ..)) (max_le_max le_rfl h)
  have hb : BddBelow (Set.range f) := by
    obtain ⟨c,h⟩ := spot_lower s
    exact ⟨c, Set.forall_mem_range.mpr fun _ => h _ (le_max_left ..)⟩
  refine ⟨_, (tendsto_atTop_ciInf hf hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with J hJ
  exact congrArg (score P) (max_eq_right hJ)

lemma score_lim_exists (P : Obj E A L) : ∃ c : ℝ, Tendsto (score P) atTop (𝓝 c) := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  obtain ⟨_, h⟩ := score_lim_spot s
  obtain ⟨_, k⟩ := score_lim_spot (s.project (.std b))
  refine ⟨_, (h.sub k).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [score_grade hJ (.std b) Y, add_sub_cancel_left]

/-- First valuation (V₀). -/
def firstVal (E : Env X) : Value E :=
  fun A _ P => limUnder atTop (score P) / mass A

lemma score_lim (P : Obj E A L) :
    Tendsto (score P) atTop (𝓝 (mass A * firstVal E P)) := by
  obtain ⟨c,h⟩ := score_lim_exists P
  rw [firstVal, mul_div_cancel₀ _ (mass_ne _), h.limUnder_eq]
  exact h

lemma score_div_lim (P : Obj E A L) :
    Tendsto (fun J => score P J / mass A) atTop (𝓝 (firstVal E P)) := by
  simpa [mass_ne A] using (score_lim P).div_const (mass A)

/-! ## Value properties -/

lemma first_atom {x : X A L} (hx : E.Gen x) : firstVal E (atom hx) = E.v x :=
  mul_left_cancel₀ (mass_ne A) (tendsto_nhds_unique (score_lim _) (score_lim_atom hx))

lemma first_proj_atom (h : Proj p) {x : X S L} (hx : E.Gen x) :
    firstVal E (proj h (atom hx)) = E.v (X.push p x) := by
  have k : Tendsto (E.T (X.push p x)) atTop (𝓝 (firstVal E (proj h (atom hx)))) := by
    refine (score_div_lim _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with J hJ
    simp [score_proj_atom hJ, mass_ne A]
  exact k.limUnder_eq.symm

lemma first_sup {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    firstVal E (atom hx ⊔ atom hy) = E.v (x ⊔ y) := by
  rw [← sup_via_sum, sum_atom, first_proj_atom, X.push_sum]
  simp [X.push_id]

lemma first_δ {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    δ (firstVal E) (atom hx) ((atom hy).lift (-t)) = E.rawCall x y t := by
  rw [δ, lift_atom, first_sup, first_atom]; rfl

lemma score_div_ten {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) (hJ : 0 < J) :
    score (ten P Q) J / mass (A.prod B) =
      score P J / mass A + score Q J / mass B +
        (score P J / mass A) * (score Q J / mass B) * J⁻¹ := by
  obtain ⟨_, p, g, x, hx, rfl⟩ := s
  obtain ⟨_, q, k, y, hy, rfl⟩ := t
  rw [ten_proj_atom, score_proj_atom hJ, score_proj_atom hJ, score_proj_atom hJ, X.push_ten]
  simp only [mul_div_cancel_left₀ _ (mass_ne _), Env.T,
    Env.Laws.prod (hx.fair.push g.bal p) (hy.fair.push k.bal q) hJ, ENNReal.toReal_mul]
  field_simp
  ring

lemma first_ten {P : Obj E A L} {Q : Obj E B M} (s : Spot P) (t : Spot Q) :
    firstVal E (ten P Q) = firstVal E P + firstVal E Q := by
  have h := ((score_div_lim P).add (score_div_lim Q)).add
    (((score_div_lim P).mul (score_div_lim Q)).mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at h
  exact tendsto_nhds_unique (score_div_lim _)
    (h.congr' ((eventually_gt_atTop 0).mono (fun _ hJ => (score_div_ten s t hJ).symm)))

lemma first_grade (g : Grade p i) (P : Obj E S L) :
    mass S * firstVal E P =
      mass A * firstVal E (proj g.proj P) + mass B * firstVal E (ker g P) :=
  tendsto_nhds_unique (score_lim _) (((score_lim _).add (score_lim _)).congr'
    ((eventually_gt_atTop 0).mono (fun _ h => (score_grade h g P).symm)))

lemma first_grade_tail (g : Grade p i) (P : Obj E S L) {y : X C M} (hy : E.Gen y) :
    mass S * firstVal E (ten P (atom hy)) =
      mass A * firstVal E (ten (proj g.proj P) (atom hy)) +
      mass B * firstVal E (ten (ker g P) (atom hy)) := by
  rw [proj_ten_atom, ker_ten_atom]
  apply mul_left_cancel₀ (mass_ne C)
  simpa only [mass_prod, mul_assoc, mul_add, mul_left_comm (mass C)]
    using first_grade (g.prod_right C) (ten P (atom hy))

lemma first_tail (P : Obj E A L) {y : X B M} (hy : E.Gen y) :
    firstVal E (ten P (atom hy)) = firstVal E P + E.v y := by
  obtain ⟨C, b, Y, s, rfl⟩ := P.restrict
  have h := first_grade_tail (.std b) Y hy
  rw [first_ten s (spot_atom _), first_ten (s.project _) (spot_atom _), first_atom,
    mul_add, first_grade (.std b) Y, mass_sum, add_mul, add_add_add_comm, ← mul_add,
    ← mul_add] at h
  exact mul_left_cancel₀ (mass_ne A) (add_left_cancel h.symm)

private lemma exp_lim (t : ℝ) : Tendsto (fun J => Real.exp (t / J)) atTop (𝓝 1) := by
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop
    (a := t) tendsto_id)

private lemma lift_lim (t : ℝ) :
    Tendsto (fun J => J * (Real.exp (t / J) - 1)) atTop (𝓝 t) := by
  have lim := (exp_lim t).const_mul t
  rw [mul_one] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [mul_comm J, ← div_le_iff₀ hJ]
    exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
  · filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [mul_comm J, ← le_div_iff₀ hJ, mul_div_right_comm]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t / J))) (Real.exp_pos (t / J)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    rw [add_mul, neg_mul, one_mul] at h
    linarith only [h]

lemma regular_first (E : Env X) [E.Laws] : Regular (firstVal E) where
  mono h := (mul_le_mul_iff_right₀ (mass_pos _)).mp
    (le_of_tendsto_of_tendsto (score_lim _) (score_lim _)
      ((eventually_gt_atTop 0).mono (fun _ hJ => score_mono hJ h)))
  move_eq e r P := by
    refine tendsto_nhds_unique (score_div_lim _) ((score_div_lim P).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [score_move hJ, e.mass_eq]
  lift_eq {A _} P t := by
    have h := ((exp_lim t).mul (score_lim P)).add ((lift_lim t).const_mul (mass A))
    rw [one_mul, ← mul_add] at h
    exact mul_left_cancel₀ (mass_ne A) (tendsto_nhds_unique (score_lim _)
      (h.congr' ((eventually_gt_atTop 0).mono fun _ hJ => (score_lift hJ P t).symm)))
  grade := first_grade
  zero A L := by
    refine tendsto_nhds_unique (score_div_lim _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with J hJ
    rw [← origin, score_atom hJ, Env.T, Env.Laws.origin hJ]
    simp
  atom_eq := first_atom
  tail := first_tail

end OAI.NumberTheory.BSD.RADCOM.PP
