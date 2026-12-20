module

public import OAI.NumberTheory.BSD.C02.Chime.Moves

/-!
# Cash convergence API

For limits of tests in Bell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Bell

open RankCircuits Filter Topology

variable {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A]
  [CommRing B] [Algebra (Cp p) B]
  {ι : Type*}

/-- Approximate in both directions with arbitrarily small cash. -/
def Settles (l : Filter ι) (x : ι → Bell p A) (a : Bell p A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, x i ≤ a * cash ε ∧ a ≤ x i * cash ε

namespace Settles
variable {l : Filter ι} {x y z : ι → Bell p A} {a b c : Bell p A}

lemma const (a : Bell p A) : Settles l (fun _ => a) a :=
  fun _ h => .of_forall fun _ => by
    have v := le_mul_of_one_le_right' (a := a) (one_le_cash h.le)
    exact ⟨v, v⟩

lemma congr (hx : Settles l x a) (h : x =ᶠ[l] y) : Settles l y a :=
  fun _ he => by
    filter_upwards [hx _ he, h] with i g e
    rwa [← e]

lemma comp (hx : Settles l x a) {κ : Type*} {l' : Filter κ}
    {f : κ → ι} (hf : Tendsto f l' l) :
    Settles l' (fun i => x (f i)) a :=
  fun _ he => hf.eventually (hx _ he)

lemma mul (hx : Settles l x a) (hy : Settles l y b) :
    Settles l (fun i => x i * y i) (a * b) := by
  intro ε h
  filter_upwards [hx _ (half_pos h), hy _ (half_pos h)] with i hi hj
  constructor
  · exact (mul_le_mul' hi.1 hj.1).trans_eq (by
      rw [mul_mul_mul_comm, ← cash_add, add_halves])
  · exact (mul_le_mul' hi.2 hj.2).trans_eq (by
      rw [mul_mul_mul_comm, ← cash_add, add_halves])

lemma prod {κ : Type*} {s : Finset κ} {x : κ → ι → Bell p A} {a : κ → Bell p A}
    (hx : ∀ j ∈ s, Settles l (x j) (a j)) :
    Settles l (fun i => ∏ j ∈ s, x j i) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact const _
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hx j (Finset.mem_insert_self ..)).mul
      (ih fun _ h => hx _ (Finset.mem_insert_of_mem h))

lemma map (hx : Settles l x a) (f : Bell p A → Bell p B)
    (hm : Monotone f) (hc : ∀ y ε, f (y * cash ε) = f y * cash ε) :
    Settles l (fun i => f (x i)) (f a) :=
  fun _ he => (hx _ he).mono fun _ ⟨h,g⟩ =>
    ⟨(hm h).trans_eq (hc ..), (hm g).trans_eq (hc ..)⟩

lemma send (hx : Settles l x a) (f : A →ₐ[Cp p] B) :
    Settles l (fun i => send f (x i)) (send f a) :=
  hx.map _ (Bell.send f).monotone' (by simp)

lemma move (hx : Settles l x a) (f : Site ≃ Site) (hf) :
    Settles l (fun i => move f hf (x i)) (move f hf a) :=
  hx.map _ (Bell.move f hf).monotone' (by simp)

lemma slide (hx : Settles l x a) (d) :
    Settles l (fun i => slide d (x i)) (slide d a) :=
  hx.move _ _

section
variable [l.NeBot]

lemma le (hx : Settles l x a) (hy : Settles l y b) (h : ∀ᶠ i in l, x i ≤ y i) :
    a ≤ b := by
  refine le_of_cash fun ε he => ?_
  obtain ⟨i, ⟨xi, yi⟩, hi⟩ := (((hx _ (half_pos he)).and (hy _ (half_pos he))).and h).exists
  exact (xi.2.trans (mul_le_mul_left (hi.trans yi.1) _)).trans_eq
    (by rw [mul_assoc, ← cash_add, add_halves])

lemma unique (hx : Settles l x a) (hy : Settles l x b) : a = b :=
  le_antisymm (hx.le hy (.of_forall fun _ => le_rfl))
    (hy.le hx (.of_forall fun _ => le_rfl))

lemma eq (hx : Settles l x a) (hy : Settles l y b) (h : x =ᶠ[l] y) : a = b :=
  (hx.congr h).unique hy

lemma stock (hx : Settles l x a) (h : ∀ᶠ i in l, (x i).Stock) : a.Stock :=
  ⟨(const _).le hx (h.mono fun _ hi => hi.pos),
    (hx.mul hx).eq hx (h.mono fun _ hi => hi.idem)⟩

lemma absorbs (hx : Settles l x a) (hy : Settles l y b)
    (h : ∀ᶠ i in l, (x i).Absorbs (y i)) : a.Absorbs b :=
  (hx.mul hy).le hx h

lemma mix (hx : Settles l x a) (hy : Settles l y b) (hz : Settles l z c)
    {s : ℝ} (h : ∀ᶠ i in l, Mix s (x i) (y i) (z i)) : Mix s a b c := by
  refine Mix.approx fun ε he => ?_
  obtain ⟨i, hi, xi, yi, zi⟩ := (h.and ((hx _ he).and ((hy _ he).and (hz _ he)))).exists
  exact hi.mono xi.1 yi.1 (by rw [mul_cash_le_iff, neg_neg]; exact zi.2)

end

lemma cash {r : ℝ} {f : ι → ℝ} (hf : Tendsto f l (𝓝 r)) :
    Settles l (fun i => cash (f i)) (cash r : Bell p A) := by
  intro ε he
  filter_upwards [(Metric.tendsto_nhds.mp hf) ε he] with i hi
  rw [Real.dist_eq, abs_lt] at hi
  rw [← cash_add, ← cash_add]
  exact ⟨cash_le (by linarith), cash_le (by linarith)⟩

end Settles

/-- Cash-Cauchy completeness for arbitrary nets. -/
lemma exists_settles {l : Filter ι} (x : ι → Bell p A)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ S ∈ l, ∀ i ∈ S, ∀ j ∈ S, x i ≤ x j * cash ε) :
    ∃ a, Settles l x a := by
  rcases eq_or_ne l ⊥ with rfl | h
  · exact ⟨1, fun _ _ => eventually_bot⟩
  have : l.NeBot := ⟨h⟩
  let e (n : ℕ) := 1 / (n+1:ℝ)
  choose S hs near using fun n => hc (e n) (by unfold e; positivity)
  have hsub (n : ℕ) : ∃ i, ∀ k ≤ n, i ∈ S k := by
    apply Eventually.exists (f := l)
    exact (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => hs k
  choose i hi using hsub
  obtain ⟨a, ha⟩ := exists_limit (fun n => x (i n)) (by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k, fun m hm n hn =>
      (near k _ (hi m k hm) _ (hi n k hn)).trans
        (mul_le_mul_right (cash_le hk.le) _)⟩)
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨k, hk : e k < ε/2⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, ⟨l₁, l₂⟩, km⟩ := ((ha _ (half_pos hε)).and (eventually_ge_atTop k)).exists
  have im := hi m k km
  filter_upwards [hs k] with j hj
  constructor
  · refine (near k _ hj _ im).trans ((mul_le_mul_left l₁ _).trans ?_)
    rw [mul_assoc, ← cash_add]
    exact mul_le_mul_right (cash_le (by linarith)) _
  · refine l₂.trans ((mul_le_mul_left (near k _ im _ hj) _).trans ?_)
    rw [mul_assoc, ← cash_add]
    exact mul_le_mul_right (cash_le (by linarith)) _

end OAI.NumberTheory.BSD.C02.Bell
