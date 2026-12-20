module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Path
import OAI.NumberTheory.HeckeWeil.Money

/-! Null duration accounting.

For candidate walks preceding a selected candidate we specify a rejection
duration for each. Show most total product probability remains when these
durations are required to fit on the factor tape in each position.
Use HW.M.Walk for the precise rejection cost; here use a basic exponential
bound for concentration of total rejection duration.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory Real

variable {g n k : ℕ} {I : ℝ}

namespace Trial

variable (t : Trial g n I)
include t

lemma ticket_sum (k : ℕ) :
    ∑ a, ticket g n k I a =
      1 - (nullModel g n I).P.real ((nullRoute g n I).pass k) := by
  let w := (nullRoute g n I).walk t
  exact (Finset.sum_attach (ticks (horizon g n))
      (fun a => (nullModel g n I).P.real (w.reject (η k) a))).trans
    (w.reject_sum (η k) (nullModel g n I))

lemma ticket_hi (k : ℕ) : ∑ a, ticket g n k I a ≤ 1 := by
  rw [t.ticket_sum]
  exact sub_le_self _ measureReal_nonneg

variable (h : Env g n k)
include h

lemma pass_le :
    (nullModel g n I).P.real ((nullRoute g n I).pass k) ≤ T g n ^ (-20 : ℝ) := by
  apply (Walk.pass_upper (η k) (t.coins.brownian t)).trans
  change exp (η k / 2 - horizon g n * dt g n I / 8) ≤ _
  money only [t, h.rich]

lemma ticket_lo : 1 - T g n ^ (-20 : ℝ) ≤ ∑ a, ticket g n k I a := by
  rw [t.ticket_sum]
  exact sub_le_sub_left (t.pass_le h) _

/-- Mean duration in ticks on rejection (not charging passes). -/
lemma ticket_mean :
    I / sizeN g n * ∑ a : Duration g n, (a.val : ℝ) * ticket g n k I a ≤
      η k + η k ^ 3 := by
  let w := (nullRoute g n I).walk t
  let P := (nullModel g n I).P
  let α := η k ^ 5
  have ap : 0 < α := pow_pos h.ηpos _
  have c := Walk.cost (t.coins.brownian t) h.ηpos.le ap.le ap.le
    (pow_le_one₀ h.ηpos.le h.ηlt.le)
  have e : ∑ a ∈ w.ticks, w.time a * P.real (w.reject (η k) a) =
      2 * (I / sizeN g n * ∑ a : Duration g n, (a.val : ℝ) * ticket g n k I a) := by
    rw [← Finset.sum_attach, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      change a.val * dt g n I * ticket g n k I a = _
      unfold dt; ring
  rw [e] at c
  have fac : 0 < α * (1 - α) / 2 := by money only [h.big]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  apply le_of_mul_le_mul_left _ fac
  apply c.trans
  change α * (η k + α + dt g n I / 2) + (nullModel g n I).P.real ((nullRoute g n I).pass k) +
      horizon g n * ((1 + horizon g n * dt g n I) * exp (-α ^ 2 / (2 * dt g n I))) ≤ _
  have a : α + dt g n I / 2 ≤ η k ^ 4 := by money only [t, h.rich]
  have b : horizon g n * ((1 + horizon g n * dt g n I) * exp (-α ^ 2 / (2 * dt g n I))) ≤
      T g n ^ (-20 : ℝ) := by money only [t, h.rich]
  rw [add_assoc (η k) α]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl a) ap.le)
    (t.pass_le h)) b).trans
  have e' : α * η k ^ 4 + T g n ^ (-20 : ℝ) + T g n ^ (-20 : ℝ) +
      α * α * (η k + η k ^ 3) ≤ α * η k ^ 3 := by money only [h.rich]
  linear_combination e'

lemma ticket_exp :
    ∑ a : Duration g n, exp (√(T g n) / sizeN g n * a.val) * ticket g n k I a ≤
      exp (√(T g n) / I * (η k + η k ^ 2)) := by
  let b := √(T g n) / sizeN g n
  let v := (1 + η k ^ 2) * (√(T g n) / I)
  let c := v * (I / sizeN g n)
  have cv : c = (1 + η k ^ 2) * b := by
    have := t.pos
    unfold c v b
    field_simp
  have bound (a : Duration g n) : exp (b * a.val) ≤ c * a.val + 1 := by
    rw [cv, mul_assoc]
    have x : 0 ≤ b * a.val := by unfold b; positivity
    have y : b * a.val ≤ η k ^ 2 := by money only [h.rich, tick_le a.prop]
    have z : |b * a.val| ≤ 1 := by
      rw [abs_of_nonneg x]
      exact y.trans (pow_le_one₀ h.ηpos.le h.ηlt.le)
    linear_combination (le_abs_self _).trans (abs_exp_sub_one_sub_id_le z) +
      (mul_le_mul_of_nonneg_right y x)
  apply (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (bound a)
    (ticket_nonneg ..))).trans
  simp only [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine le_trans (add_le_add ?_ (t.ticket_hi k)) (Real.add_one_le_exp _)
  unfold c
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (t.ticket_mean h) (by money only [t.pos])).trans
  unfold v
  rw [mul_comm _ (√(T g n) / I), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by money only [t.pos])
  have : η k ^ 3 + η k ^ 2 * (η k + η k ^ 3) ≤ η k ^ 2 := by money only [h.big]
  linear_combination this

end Trial

namespace Load

variable {C : Type*} [Fintype C]

def mass (k : ℕ) (info : C → ℝ) (a : C → Duration g n) : ℝ :=
  ∏ c, ticket g n k (info c) (a c)

lemma mass_nonneg (k : ℕ) (info : C → ℝ) (a : C → Duration g n) :
    0 ≤ mass k info a :=
  Finset.prod_nonneg fun _ _ => ticket_nonneg ..

variable {info : C → ℝ} (t : ∀ c, Trial g n (info c))
include t

lemma mass_hi (k : ℕ) (P : (C → Duration g n) → Prop) [Fintype (Subtype P)] :
    ∑ a : Subtype P, mass k info a.val ≤ 1 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp : ∀ x, _ ↔ P x)]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => mass_nonneg ..)).trans
  unfold mass
  rw [← Fintype.prod_sum (fun c => ticket g n k (info c))]
  simpa using Finset.prod_le_prod₀
    (fun c _ => Finset.sum_nonneg (fun a _ => ticket_nonneg k (info c) a))
    (fun c (_ : c ∈ Finset.univ) => (t c).ticket_hi k)

variable (h : Env g n k)
include h

section
variable [DecidableEq C]

lemma sum_lo (bound : (Fintype.card C : ℝ) ≤ T g n ^ 6) :
    1 - T g n ^ (-10 : ℝ) ≤ ∑ a : C → Duration g n, mass k info a := by
  unfold mass
  rw [← Fintype.prod_sum (fun c => ticket g n k (info c))]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => by money only [h.rich])
    (fun c _ => (t c).ticket_lo h))
  rw [Finset.prod_const, Finset.card_univ, sub_eq_add_neg 1 (_ ^ (-20 : ℝ))]
  refine le_trans ?_ (one_add_mul_le_pow (by money only [h.rich]) _)
  money only [h.rich, bound]

lemma tilt_sum (s : Finset C) (e : ∀ c ∈ s, info c = I) :
    ∑ a : C → Duration g n,
      exp (√(T g n) / sizeN g n * ∑ c ∈ s, ((a c).val : ℝ)) * mass k info a ≤
        exp (s.card * (√(T g n) / I * (η k + η k ^ 2))) := by
  let f c (z : Duration g n) :=
    (if c ∈ s then exp (√(T g n) / sizeN g n * z.val) else 1) *
    ticket g n k (info c) z
  calc
    _ = ∑ a : C → Duration g n, ∏ c, f c (a c) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold f mass
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, ← exp_sum, Finset.mul_sum]
    _ ≤ _ := by
      rw [← Fintype.prod_sum]
      rw [exp_nat_mul, ← Finset.prod_const, ← Fintype.prod_ite_mem s]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by split <;> positivity) (ticket_nonneg ..)) (fun c _ => ?_)
      split
      · next hc =>
          rw [← e c hc]
          simpa only [f, ite_eq_left hc] using (t c).ticket_exp h
      · next hc =>
          simpa only [f, ite_eq_right hc, one_mul] using (t c).ticket_hi k

lemma overload (s : Finset C) (e : ∀ c ∈ s, info c = I) (bound : s.card ≤ seats g n k I) :
    ∑ a : C → Duration g n,
      (if horizon g n + ∑ c ∈ s, (a c).val ≤ sizeN g n then 0 else mass k info a) ≤
        T g n ^ (-20 : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · have : horizon g n ≤ sizeN g n := by money only [h.rich]
    simp [this]
    positivity
  have tI : Trial g n I := (e c hc) ▸ (t c)
  let b := √(T g n) * (1 - 1 / T g n)
  apply le_of_mul_le_mul_left _ (exp_pos b)
  refine le_trans (le_trans ?_ (tilt_sum t h s e)) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split
    · rw [mul_zero]
      exact mul_nonneg (exp_pos _).le (mass_nonneg ..)
    · next over =>
        apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) (mass_nonneg ..)
        have le : (sizeN g n : ℝ) - horizon g n ≤ ∑ c ∈ s, ((a c).val : ℝ) := by
          rw [sub_le_iff_le_add']
          exact_mod_cast (not_le.mp over).le
        refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
        apply le_of_eq
        unfold b
        rw [cast_size, cast_horizon]
        have := T_pos g n
        field_simp
  · have rate : (s.card : ℝ) * (√(T g n) / I * (η k + η k ^ 2)) ≤
        √(T g n) * ((1 - δ k 0.9) * (1 + η k)) := by
      refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr bound).trans (tI.count h))
        (by money only [tI.pos,h.big])).trans_eq ?_
      have := tI.pos
      have := h.kpos
      unfold η
      field_simp
    apply (exp_le_exp.mpr rate).trans
    have e' : (1 - δ k 0.9) * (1 + η k) ≤ (1 - 1 / T g n) - η k := by
      have : 1 / T g n + 2 * η k ≤ δ k 0.9 := by money only [h.rich]
      have nn : 0 ≤ δ k 0.9 * η k := by money only [h.big]
      linear_combination this + nn
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left e' (sqrt_nonneg _))).trans
    rw [mul_sub, sub_eq_add_neg, exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    money only [h.rich]

end

/-- Sum product weight over admissible durations. A constraint set `s i`
is the candidates preceding selection at one position. -/
lemma fit {P : Type*} [Fintype P]
    (cb : (Fintype.card C : ℝ) ≤ T g n ^ 6)
    (pb : (Fintype.card P : ℝ) ≤ T g n ^ 6)
    (s : P → Finset C) (I : P → ℝ)
    (e : ∀ i, ∀ c ∈ s i, info c = I i)
    (bound : ∀ i, (s i).card ≤ seats g n k (I i))
    (Good : (C → Duration g n) → Prop) [Fintype (Subtype Good)]
    (fit : ∀ a, (∀ i, horizon g n + ∑ c ∈ s i, (a c).val ≤ sizeN g n) → Good a) :
    1 - η k ≤ ∑ a : Subtype Good, mass k info a.val := by
  classical
  let bad i (a : C → Duration g n) := if horizon g n + ∑ c ∈ s i, (a c).val ≤ sizeN g n
    then 0 else mass k info a
  have nn i a : 0 ≤ bad i a := by unfold bad; split; exact le_rfl; exact mass_nonneg ..
  have cover (a : C → Duration g n) : mass k info a ≤
      (if Good a then mass k info a else 0) + ∑ i, bad i a := by
    split
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => nn ..)
    · next no =>
        obtain ⟨i, hi⟩ := not_forall.mp (mt (fit a) no)
        rw [zero_add]
        exact le_trans (le_of_eq (ite_eq_right hi : bad i a = _).symm)
          (Finset.single_le_sum (fun j _ => nn j a) (Finset.mem_univ i))
  have l := (sum_lo t h cb).trans (Finset.sum_le_sum (fun a _ => cover a))
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_subtype _ (by simp : ∀ x, _ ↔ Good x), Finset.sum_comm] at l
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (overload t h (s i) (e i) (bound i) : ∑ a, bad i a ≤ _))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at u
  have slack : T g n ^ (-10 : ℝ) + Fintype.card P * T g n ^ (-20 : ℝ) ≤ η k := by
    money only [h.rich,pb]
  linarith only [l,u,slack]

end Load

end OAI.NumberTheory.BSD.RADCOM.Find.Search
