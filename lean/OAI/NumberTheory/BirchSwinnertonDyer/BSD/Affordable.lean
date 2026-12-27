module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Subquadratic growth rules
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Real BSD.Bound

namespace BSD.P5

variable {ι κ : Type*} {T f g : ι → ℝ}

theorem lin_pace (T : ι → ℝ) : Lin T (fun i => pace (T i)) :=
  (Lin.const _ _).add (Lin.refl _).abs

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.pace (h : Lin T f) : Lin T (fun i => pace (f i)) :=
  h.trans (lin_pace _)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.pace_bound (h : Lin T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, pace (f i) ≤ C * pace (T i) := by
  obtain ⟨C,hC,h⟩ := h.pace
  exact ⟨C+1, by positivity, fun i =>
    (le_abs_self _).trans <| (h i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pace_pos _).le)⟩

theorem spiral_mono {x y : ℝ} (h : pace x ≤ pace y) : spiral x ≤ spiral y := by
  rw [spiral, spiral, div_le_div_iff₀ (logpace_pos _) (logpace_pos _)]
  have xp := pace_pos x
  have yp := pace_pos y
  have hx := log_nonneg (one_le_pace x)
  have := log_le_sub_one_of_pos (div_pos yp xp)
  rw [log_div yp.ne' xp.ne', le_sub_iff_add_le, le_div_iff₀ xp] at this
  rw [logpace, logpace]
  nlinarith

theorem spiral_le_mul {x y c : ℝ} (hc : 1 ≤ c) (h : pace x ≤ c * pace y) :
    spiral x ≤ c * spiral y := by
  rcases le_total (pace x) (pace y) with h' | h'
  · exact (spiral_mono h').trans (le_mul_of_one_le_left (spiral_pos _).le hc)
  · have h₁ := (pace_pos x).trans_le h
    rw [spiral, spiral, ← mul_div_assoc]
    exact div_le_div₀ h₁.le h (logpace_pos _) (by unfold logpace; gcongr)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.spiral_bound (h : Lin T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, spiral (f i) ≤ C * spiral (T i) := by
  obtain ⟨C,hc,hC⟩ := h.pace_bound
  exact ⟨1+C, by positivity, fun i => spiral_le_mul (by linarith)
    ((hC i).trans (by gcongr; linarith))⟩

theorem sublin_spiral (T : ι → ℝ) : Sublin T (fun i => spiral (T i)) :=
  ⟨1,fun i => by rw [one_mul, abs_of_pos (spiral_pos _)]⟩

namespace Sublin

theorem bound (h : Sublin T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, |f i| ≤ C * spiral (T i) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨pace C, by positivity, fun i => (hC i).trans (by
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

theorem comp (h : Sublin T f) (r : κ → ι) :
    Sublin (fun i => T (r i)) (fun i => f (r i)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun i => h _⟩

theorem lin (h : Sublin T f) : Lin T f := by
  obtain ⟨C,hc,hC⟩ := h.bound
  exact ⟨C,hc.le,fun i => (hC i).trans (by gcongr; apply spiral_le_pace)⟩

theorem of_le (h : Sublin T f) (hl : ∀ i, |g i| ≤ |f i|) : Sublin T g := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun i => (hl i).trans (h i)⟩

theorem const (T : ι → ℝ) (c : ℝ) : Sublin T (fun _ => c) :=
  ⟨|c|,fun _ => le_mul_of_one_le_right (abs_nonneg _) (one_le_spiral _)⟩

theorem add (h : Sublin T f) (g' : Sublin T g) :
    Sublin T (fun i => f i + g i) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g'⟩ := g'
  exact ⟨C+D, fun i => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h i) (g' i))⟩

theorem const_mul (h : Sublin T f) (c : ℝ) : Sublin T (fun i => c * f i) := by
  obtain ⟨C,h⟩ := h
  refine ⟨|c| * C,fun i => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem mul_lin (h : Sublin T f) (g' : Lin T g) :
    Subquad T (fun i => f i * g i) := by
  obtain ⟨C,hc,h⟩ := h.bound
  obtain ⟨D,_,g'⟩ := g'
  refine ⟨C*D,fun i => ?_⟩
  rw [abs_mul, mul_mul_mul_comm C]
  exact mul_le_mul (h i) (g' i) (abs_nonneg _) (by positivity)

end Sublin

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Lin.subquad (h : Lin T f) : Subquad T f := by
  simpa only [one_mul] using (Sublin.const T 1).mul_lin h

namespace Subquad

theorem bound (h : Subquad T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, |f i| ≤ C * (spiral (T i) * pace (T i)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨pace C, by positivity, fun i => (hC i).trans (by
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

theorem of_le (h : Subquad T f) (hl : ∀ i, |g i| ≤ |f i|) : Subquad T g := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun i => (hl i).trans (h i)⟩

theorem const (T : ι → ℝ) (c : ℝ) : Subquad T (fun _ => c) :=
  (Lin.const T c).subquad

theorem comp (h : Subquad T f) (r : κ → ι) :
    Subquad (fun i => T (r i)) (fun i => f (r i)) := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun i => h _⟩

theorem mono {u : ι → ℝ} (h : Subquad T f) (hu : Lin u T) : Subquad u f := by
  obtain ⟨C,hc,hC⟩ := hu.spiral_bound
  obtain ⟨D,hd,hD⟩ := hu.pace_bound
  obtain ⟨K,hk,hK⟩ := h.bound
  refine ⟨K*(C*D), fun i => (hK i).trans ?_⟩
  rw [mul_assoc, mul_mul_mul_comm C]
  gcongr
  · exact hC _
  · exact hD _

theorem add (h : Subquad T f) (g' : Subquad T g) :
    Subquad T (fun i => f i + g i) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g'⟩ := g'
  exact ⟨C+D, fun i => (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h i) (g' i))⟩

theorem const_mul (h : Subquad T f) (c : ℝ) : Subquad T (fun i => c * f i) := by
  obtain ⟨C,h⟩ := h
  refine ⟨|c| * C,fun i => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem poly (h : Subquad T f) : Poly T f := by
  obtain ⟨C,hC⟩ := h
  exact ((Poly.const T C).mul
    ((sublin_spiral T).lin.poly.mul (lin_pace T).poly)).of_le' hC

end Subquad

namespace Rate.Allows

variable {R : Rate} {U : ι → ℝ}

theorem of_lin (h : Lin T f) : R.Allows T f := by
  cases R
  · exact h
  · exact h.subquad
  · exact h.poly

theorem poly (h : R.Allows T f) : Poly T f := by
  cases R
  · exact Lin.poly h
  · exact Subquad.poly h
  · exact h

theorem const (R : Rate) (T : ι → ℝ) (c : ℝ) : R.Allows T (fun _ => c) :=
  of_lin (Lin.const _ _)

theorem of_le (h : R.Allows T f) (hl : ∀ i, |g i| ≤ |f i|) : R.Allows T g := by
  cases R
  · exact Lin.of_le h hl
  · exact Subquad.of_le h hl
  · exact Poly.of_le h hl

theorem abs (h : R.Allows T f) : R.Allows T (fun i => |f i|) := h.of_le (by simp)

theorem comp (h : R.Allows T f) (r : κ → ι) :
    R.Allows (fun i => T (r i)) (fun i => f (r i)) := by
  cases R
  · exact Lin.comp h r
  · exact Subquad.comp h r
  · exact Poly.comp h r

theorem mono (h : R.Allows T f) (hu : Lin U T) : R.Allows U f := by
  cases R
  · exact Lin.mono h hu
  · exact Subquad.mono h hu
  · exact Poly.mono h hu.poly

theorem add (h : R.Allows T f) (g' : R.Allows T g) :
    R.Allows T (fun i => f i + g i) := by
  cases R
  · exact Lin.add h g'
  · exact Subquad.add h g'
  · exact Poly.add h g'

theorem envelope (h : R.Allows T f) :
    ∃ u : ℝ → ℝ, R.Allows id u ∧ (∀ t, 0 ≤ u t) ∧ (∀ i, |f i| ≤ u (T i)) := by
  cases R
  · obtain ⟨C,hc,hC⟩ := h
    exact ⟨_,(lin_pace id).const_mul C,fun t => mul_nonneg hc (pace_pos _).le,hC⟩
  · obtain ⟨C,hc,hC⟩ := Subquad.bound h
    exact ⟨_,((sublin_spiral id).mul_lin (lin_pace id)).const_mul C,
      fun t => by positivity, hC⟩
  · obtain ⟨P,hP⟩ := h
    exact ⟨_, (Poly.refl id).abs.growth P, fun _ => P.nonneg _, hP⟩

end Rate.Allows

end BSD.P5

/-!
# Basic rules for linear and subquadratic price
-/

namespace BSD.P5

variable {ι κ : Type*} {T : ι → ℝ} {C : Type*} [Category* C] [Preadditive C] [Price C]
variable {R : Rate} {X Y Z : ι → C} {f g : ∀ i, X i ⟶ Y i}

theorem cheap_iff : Cheap T f ↔
    ∀ M : ℝ, ∃ K : ℝ, ∀ i, price (f i) (K * pace (T i)) (exp (-M * pace (T i))) := by
  constructor
  · intro h M
    obtain ⟨s, ⟨K,_,hK⟩, h⟩ := h M
    exact ⟨K, fun i => price_mono (h i) ((le_abs_self _).trans (hK i)) le_rfl⟩
  · intro h M
    obtain ⟨K,hK⟩ := h M
    exact ⟨_,(lin_pace T).const_mul K,hK⟩

theorem subQ_iff : SubQ T f ↔
    ∀ M : ℝ, ∃ K : ℝ, ∀ i,
      price (f i) (K * (spiral (T i) * pace (T i))) (exp (-M * pace (T i))) := by
  constructor
  · intro h M
    obtain ⟨s, ⟨K,hK⟩, h⟩ := h M
    exact ⟨K, fun i => price_mono (h i) ((le_abs_self _).trans (hK i)) le_rfl⟩
  · intro h M
    obtain ⟨K,hK⟩ := h M
    exact ⟨_, ((sublin_spiral T).mul_lin (lin_pace T)).const_mul K, hK⟩

namespace Affordable

theorem envelope (h : Affordable R T f) (M : ℝ) :
    ∃ s, R.Allows id s ∧ (∀ t, 0 ≤ s t) ∧
      (∀ i, price (f i) (s (T i)) (exp (-M * pace (T i)))) := by
  obtain ⟨s,k,h⟩ := h M
  obtain ⟨u,hu,p,hb⟩ := k.envelope
  exact ⟨u,hu,p,fun i => price_mono (h i) ((le_abs_self _).trans (hb i)) le_rfl⟩

theorem reindex (h : Affordable R T f) (r : κ → ι) :
    Affordable R (fun i => T (r i)) (fun i => f (r i)) := by
  intro M
  obtain ⟨s,k,h⟩ := h M
  exact ⟨_, k.comp r, fun i => h _⟩

theorem rescale (h : Affordable R T f) {U : ι → ℝ} (h₁ : Lin U T) (h₂ : Lin T U) :
    Affordable R U f := by
  obtain ⟨K,_,hK⟩ := h₂.pace_bound
  intro M
  obtain ⟨s,k,h⟩ := h (|M| * K)
  refine ⟨s,k.mono h₁,fun i => price_mono (h i) le_rfl (exp_le_exp.mpr ?_)⟩
  rw [neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
  gcongr
  exact le_abs_self _
  exact hK _

theorem of_cheap (h : Cheap T f) : Affordable R T f := by
  intro M
  obtain ⟨s,k,h⟩ := h M
  exact ⟨s,.of_lin k,h⟩

theorem subQ (h : Cheap T f) : SubQ T f := of_cheap h

theorem mild (h : Affordable R T f) : Mild T f := by
  intro M
  obtain ⟨s,k,h⟩ := h M
  exact ⟨s,k.poly,h⟩

theorem congr (h : Affordable R T f) (h' : ∀ i, f i = g i) : Affordable R T g :=
  funext h' ▸ h

theorem of_price {s : ι → ℝ} (hs : R.Allows T s) (hf : ∀ i, price (f i) (s i) 0) :
    Affordable R T f :=
  fun _ => ⟨s,hs,fun i => price_mono (hf i) le_rfl (exp_pos _).le⟩

theorem id (X : ι → C) : Affordable R T (fun i => 𝟙 (X i)) :=
  of_price (.const _ _ 0) (fun _ => price_id _)

theorem zero : Affordable R T (fun i => (0 : X i ⟶ Y i)) :=
  of_price (.const _ _ 0) (fun _ => price_zero _)

theorem neg (h : Affordable R T f) : Affordable R T (fun i => -f i) := by
  intro M
  obtain ⟨s,k,h⟩ := h M
  exact ⟨s,k,fun i => price_neg (h i)⟩

end Affordable

/-- Loss allocation: spend at tolerance smaller by the reciprocal of any exponential bound. -/
theorem allocation {n : ι → ℝ} (hn : ExpLin T n) (M : ℝ) :
    ∃ M' : ℝ, ∀ i, n i * exp (-M' * pace (T i)) ≤ exp (-M * pace (T i)) := by
  obtain ⟨K,_,hK⟩ := hn.bound
  refine ⟨K + M, fun i => ?_⟩
  have hl : n i ≤ exp (K * pace (T i)) := (le_abs_self _).trans (hK i)
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem Affordable.comp {g : ∀ i, Y i ⟶ Z i}
    (hf : Affordable R T f) (hg : Affordable R T g) :
    Affordable R T (fun i => f i ≫ g i) := by
  intro M
  obtain ⟨M',hM⟩ := allocation (ExpLin.const T 2) M
  obtain ⟨s,k,h⟩ := hf M'
  obtain ⟨s',k',h'⟩ := hg M'
  exact ⟨_, k.add k', fun i =>
    price_mono (price_comp (h i) (h' i)) le_rfl (by simpa [two_mul] using hM i)⟩

theorem Affordable.add (hf : Affordable R T f) (hg : Affordable R T g) :
    Affordable R T (fun i => f i + g i) := by
  intro M
  obtain ⟨M',hM⟩ := allocation (ExpLin.const T 2) M
  obtain ⟨s,k,h⟩ := hf M'
  obtain ⟨s',k',h'⟩ := hg M'
  refine ⟨fun i => |s i| + |s' i| + log 2,
    (k.abs.add k'.abs).add (.const _ _ _), fun i => ?_⟩
  refine price_mono (price_add (h i) (h' i) ?_) le_rfl (by simpa [two_mul] using hM i)
  dsimp only
  rw [exp_add, exp_log (by norm_num : (0:ℝ)<2), mul_two]
  gcongr
  · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem Affordable.sub (hf : Affordable R T f) (hg : Affordable R T g) :
    Affordable R T (fun i => f i - g i) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem price_sum {X Y : C} {F : κ → (X ⟶ Y)} {s b : κ → ℝ} {t : ℝ} {S : Finset κ}
    (h : ∀ k ∈ S, price (F k) (s k) (b k))
    (hs : ∑ k ∈ S, exp (s k) ≤ exp t) :
    price (∑ k ∈ S, F k) t (∑ k ∈ S, b k) := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simpa using (price_zero (X:=X) (Y:=Y) t)
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk] at hs
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have h₀ := h k (Finset.mem_insert_self _ _)
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simpa using price_mono h₀ (exp_le_exp.mp (by simpa using hs)) (le_refl (b k))
    · let d := ∑ j ∈ S, exp (s j)
      have e : exp (log d) = d := exp_log (Finset.sum_pos (fun _ _ => exp_pos _) ne)
      have hi := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (t := log d) e.ge
      exact price_add h₀ hi (by rw [e]; exact hs)

theorem price_sum_uniform {X Y : C} {F : κ → (X ⟶ Y)} {s b : ℝ} {S : Finset κ}
    (h : ∀ k ∈ S, price (F k) s b) :
    price (∑ k ∈ S, F k) (s + ell S.card) (S.card * b) := by
  simpa using price_sum h (t:=s + ell S.card) (by
    rw [exp_add, exp_ell]
    simp
    nlinarith [exp_pos s])

theorem Affordable.sum {K : ι → Type*} [∀ i, Fintype (K i)] {F : ∀ i, K i → (X i ⟶ Y i)}
    (hc : ExpLin T (fun i => (Fintype.card (K i) : ℝ)))
    (h : Affordable R (fun p : Sigma K => T p.1) (fun p => F p.1 p.2)) :
    Affordable R T (fun i => ∑ j, F i j) := by
  intro M
  obtain ⟨M',hM⟩ := allocation hc M
  obtain ⟨s,k,_,h⟩ := h.envelope M'
  refine ⟨_, (k.comp T).add (.of_lin hc.ell), fun i => ?_⟩
  simpa using price_mono
    (price_sum_uniform (F:=F i) (S:=Finset.univ)
      (b:=exp (-M' * pace (T i))) (fun j _ => h ⟨i,j⟩))
    le_rfl (by simpa using hM i)

theorem Affordable.cases (p : ι → Prop)
    (h₁ : Affordable R (fun i : {i // p i} => T i) (fun i => f i))
    (h₂ : Affordable R (fun i : {i // ¬p i} => T i) (fun i => f i)) :
    Affordable R T f := by
  intro M
  obtain ⟨s,k,n,h⟩ := h₁.envelope M
  obtain ⟨s',k',n',h'⟩ := h₂.envelope M
  refine ⟨_, (k.add k').comp T, fun i => ?_⟩
  by_cases hi : p i
  · exact price_mono (h ⟨i,hi⟩) (le_add_of_nonneg_right (n' _)) le_rfl
  · exact price_mono (h' ⟨i,hi⟩) (le_add_of_nonneg_left (n _)) le_rfl

private theorem selector_aux {κ : Type*} [Finite κ] [Nonempty κ] {X Y : κ → C}
    (F : ∀ i, X i ⟶ Y i) (b : ℝ) :
    ∃ i, ∀ r, price (F i) r b → ∀ j, price (F j) r b := by
  classical
  let := Fintype.ofFinite κ
  let A (i : κ) := {r | price (F i) r b}
  obtain ⟨i,_,hi⟩ := Finset.exists_minimalFor A _ Finset.univ_nonempty
  refine ⟨i, fun r h j => ?_⟩
  by_contra hn
  have lt : A j ≤ A i := by
    intro s hs
    have le : r ≤ s := le_of_not_gt (fun hh => hn <| price_mono hs hh.le le_rfl)
    exact price_mono h le le_rfl
  exact hn (hi (Finset.mem_univ _) lt h)

/-- Check jointly over a finite-at-each-index family by selecting a single subindex.
No cost for taking the supremum. -/
theorem Affordable.of_selector {K : ι → Type*} [∀ i, Finite (K i)]
    {X Y : Sigma K → C} {F : ∀ j : Sigma K, X j ⟶ Y j}
    (h : ∀ (p : ι → Prop) (k : ∀ i : {i // p i}, K i),
      Affordable R (fun i : {i // p i} => T i) (fun i => F ⟨_, k i⟩)) :
    Affordable R (fun j => T j.fst) F := by
  intro M
  let p i := Nonempty (K i)
  let b i := exp (-M * pace (T i))
  choose k hk using fun i : {i // p i} =>
    letI : Nonempty (K i) := i.2
    selector_aux (fun j => F ⟨i,j⟩) (b i)
  obtain ⟨s,hs,g⟩ := h p k M
  let r (j : Sigma K) : {i // p i} := ⟨j.1, ⟨j.2⟩⟩
  exact ⟨_,hs.comp r, fun j => hk (r j) _ (g _) j.2⟩

theorem Affordable.of_selector_nonempty {K : ι → Type*} [∀ i, Finite (K i)]
    [∀ i, Nonempty (K i)] {X Y : Sigma K → C} {F : ∀ j : Sigma K, X j ⟶ Y j}
    (h : ∀ k : ∀ i, K i, Affordable R T (fun i => F ⟨_, k i⟩)) :
    Affordable R (fun j => T j.fst) F := by
  intro M
  choose k hk using fun i => selector_aux (fun j => F ⟨i,j⟩) (exp (-M * pace (T i)))
  obtain ⟨s,hs,g⟩ := h k M
  exact ⟨_,hs.comp Sigma.fst, fun j => hk _ _ (g j.1) j.2⟩

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
