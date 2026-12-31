module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Budget
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.MaskBaire
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI

/-!
# Payment bound

If a catalog of entries bounds pencil prices, points paid with a fixed
budget have quadratic height bounded by a constant times tolerance squared.
The price may be anywhere over the billing ring, provided it sees the allowed
denominators. This last requirement may be omitted in unit mode.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Trop

variable {k : Type} [Field k] {R S T : CommAlgCat.{0} k}

lemma Charges.price_bound {f : R ⟶ S} {s : Set (R × ℝ)} {D : Trop k S} {t}
    (h : Charges s f D t) (a : Price k S) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x p, (x, p) ∈ s → a (Trop.pair k (f x)) ≤ C*p) :
    a D ≤ 2*C*t := by
  have h2 : 0 ≤ 2*C := by positivity
  induction h with
  | @pair x y p hx hy hu e he v hv eqn =>
    obtain ⟨u, hu⟩ := hu
    obtain ⟨v, rfl⟩ := hv
    have hxy : f x = ((u * v^e : Sˣ) : S) := by simp [eqn, hu]
    have hd : prin k u + e • Trop.pair k (v : S) ≤ Trop.pair k (f y) + Trop.pair k (f x) := by
      rw [← hu, hxy, pair_unit (k := k) (x := v)]
      refine Trop.le_iff.mpr fun z => ?_
      rw [map_add, map_nsmul, eval_sup, map_zero, map_add]
      rcases le_total (eval z (prin k v)) 0 with h|h
      · rw [sup_eq_left.mpr h, smul_zero, add_zero]
        rw [pair_unit (k := k) (x := u), eval_sup, map_zero, pair_unit, eval_sup, map_zero]
        exact le_add_of_le_of_nonneg le_sup_right le_sup_left
      · rw [sup_eq_right.mpr h, pair_unit, pair_unit, prin_mul, prin_pow,
          eval_sup, eval_sup, map_zero, map_add, map_nsmul]
        exact le_add_of_nonneg_of_le le_sup_left le_sup_right
    have ht := (a.mono hd).trans ((map_add a _ _).le.trans (add_le_add (hb _ _ hy) (hb _ _ hx)))
    rw [map_add, Price.prin_eq, map_nsmul, nsmul_eq_mul, zero_add] at ht
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm _ (e:ℝ)]
    exact ht.trans (by ring_nf; exact le_rfl)
  | nonpos hd ht =>
    exact (a.mono hd).trans (by rw [map_zero]; exact mul_nonneg h2 ht)
  | add _ _ ih jh => rw [map_add, mul_add]; exact add_le_add ih jh
  | smul _ hq ih =>
    rw [map_smul, Rat.smul_def, mul_left_comm (2*C)]
    exact mul_le_mul_of_nonneg_left ih (by exact_mod_cast hq)

namespace Budget

variable [Points k] {f : R ⟶ S} {d : Deco S} {c : Cost R} {n : ℕ}

/-- Admissible test of a payment. -/
@[expose]
def Test (d : Deco S) (g : S ⟶ T) : Prop :=
  (∃ e, d.mer ≫ e = g) ∨ d.unitBills

omit [Points k] in
private lemma tuple_le (u : Option (Fin n) → S) (hu) :
    of_tuple k u hu ≤ ∑ i, pair k (u i) := by
  refine le_of_exp fun t => ?_
  rw [exp_eval_of_tuple]
  refine Finset.sup_le fun i hi => ?_
  have h : pair k (u i) ≤ ∑ j, pair k (u j) :=
    Finset.single_le_sum (f := fun i => pair k (u i)) (fun _ _ => pair_nonneg ..) hi
  have hexp := WithZero.exp_le_exp.mpr (Trop.le_iff.mp h t)
  rw [exp_eval_pair] at hexp
  exact le_trans le_sup_right hexp

omit [Points k] in
lemma Power.covers {v : S} {t} (h : Power c f v t) (hv : IsUnit v) (ht : 0 ≤ t) :
    c.Covers f (pair k v) t := by
  obtain ⟨_, _, _, _, hx, hy, hu, he, eqn, h⟩ := h
  exact ⟨ht, (Charges.pair hx hy hu he hv eqn).le le_rfl h⟩

lemma UnitCost.exists_term {A : BillAtom k n} {p : Phi S} {t}
    (h : UnitCost c A f p t) (ht : 0 ≤ t) :
    ∃ D, A.Term (𝟙 S) p D ∧ c.Covers f D ((n+1)*t) := by
  obtain ⟨u, hu, h1, hp⟩ := h
  refine ⟨_, hu.isTerm, ?_⟩
  have hall (i) : c.Covers f (pair k (u i)) t := by
    cases i with
    | none => rw [h1, pair_one]; exact .nonpos le_rfl ht
    | some i => exact (hp i).2.covers (hp i).1 ht
  exact (Cost.Covers.sum (I := Finset.univ) (fun i _ => hall i)).le (tuple_le ..)
    (by simp)

lemma CoordCost.test {A : BillAtom k n} {p : Phi S} {t}
    (h : CoordCost c A f d p t) {g : S ⟶ T} (hg : Test d g) :
    ∃ D, A.Term (𝟙 T) (Phi.map g p) D ∧ c.Covers (f ≫ g) D ((n+1)*t) := by
  obtain ⟨_, hu, hc⟩ := h.cov
  rcases hg with ⟨e, rfl⟩ | hmode
  · rw [← Category.assoc]
    exact ⟨_, (hu.isTerm.post e).apply, (hc.post e).le le_rfl
      (le_mul_of_one_le_left hc.1 (le_add_of_nonneg_left (by positivity)))⟩
  · obtain ⟨_, hu, hc⟩ := (h.unitCost hmode).exists_term hc.1
    exact ⟨_, hu.push g, hc.post g⟩

variable [Points.HeightAPI k]

private def rate (A : BillAtom k n) : ℝ := 2 * A.term_bound.choose * (n + 1 : ℝ)

private lemma rate_nonneg (A : BillAtom k n) : 0 ≤ rate A := by
  have := A.term_bound.choose_spec.1
  unfold rate
  positivity

private def factor (b : Budget R) :=
  ∑ p ∈ b.finite.toFinset, rate p.2

private lemma factor_nonneg (b : Budget R) : 0 ≤ factor b :=
  Finset.sum_nonneg fun _ _ => rate_nonneg _

private def single (b : Budget R) : ℝ := b.bound * √(factor b * b.cost.bound)

/-- Uniform constant depending on the budget. -/
def factorBound (b : Budget R) : ℝ := b.length * single b

private lemma single_nonneg (b : Budget R) : 0 ≤ single b :=
  mul_nonneg b.nonneg (Real.sqrt_nonneg _)

lemma factorBound_nonneg (b : Budget R) : 0 ≤ b.factorBound :=
  mul_nonneg (Nat.cast_nonneg _) (single_nonneg b)

@[simp]
lemma factorBound_map (b : Budget R) (j : R ⟶ S) :
    (b.map j).factorBound = b.factorBound := Eq.trans rfl rfl

variable {b : Budget R} {t : ℝ} {p : Phi S} {g : S ⟶ T}

private lemma allowed_bound (h : b.Allows f d t p) (ht : 0 ≤ t)
    (a : Price k T) (hmany : ManyUnits k T) (hg : Test d g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x r, (x, r) ∈ b.cost.entries → a (pair k (g (f x))) ≤ C*r) :
    ‖a.q.of (Phi.map g p)‖ ≤ single b * √C * t := by
  obtain ⟨n, A, z, m, p, hA, hz, hm, h, rfl⟩ := h
  obtain ⟨D, hD, hcost⟩ := h.test hg
  have hu := A.term_bound.choose_spec
  have hμ : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 :
      (m:ℝ)⁻¹^2 * a.q (Phi.map g p) ≤
        factor b * b.cost.bound * C * t^2 := calc
    _ ≤ (m:ℝ)⁻¹^2 * (A.term_bound.choose * (2*C*(b.cost.bound*((n+1)*(m*t)^2)))) :=
      mul_le_mul_of_nonneg_left
        ((hu.2 a hmany hD).trans (mul_le_mul_of_nonneg_left
          (hcost.2.price_bound a hC hb) hu.1.le)) (sq_nonneg _)
    _ = rate A * b.cost.bound * C * t^2 := by unfold rate; field_simp
    _ ≤ _ := by
      have := b.cost.nonneg
      gcongr
      exact Finset.single_le_sum (f := fun p => rate p.2)
        (fun _ _ => rate_nonneg _) (b.finite.mem_toFinset.mpr hA)
  apply le_of_sq_le_sq _
    (mul_nonneg (mul_nonneg (single_nonneg _) (Real.sqrt_nonneg _)) ht)
  rw [RatPSD.norm_of_sq, Phi.map_lcq_smul, map_smul]
  apply (a.q_lcq_le hmany _ _).trans
  rw [RatPSD.smul, Rat.cast_inv, Rat.cast_natCast]
  have hn := (LCQ.norm_map_le g.hom.toRingHom z).trans hz
  apply (mul_le_mul (sq_le_sq₀ (norm_nonneg _) b.nonneg |>.mpr hn) h1
    (mul_nonneg (sq_nonneg _) (a.q.nonneg _)) (sq_nonneg _)).trans
  rw [single, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (factor_nonneg _) b.cost.nonneg),
    Real.sq_sqrt hC]
  exact le_of_eq (by ring)

lemma Pays.bound (h : b.Pays f d p t)
    (a : Price k T) (hmany : ManyUnits k T) (hg : Test d g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x r, (x, r) ∈ b.cost.entries → a (pair k (g (f x))) ≤ C*r) :
    ‖a.q.of (Phi.map g p)‖ ≤ b.factorBound * √C * t := by
  obtain ⟨ht, h⟩ := h
  unfold factorBound
  generalize b.length = n at *
  induction h with
  | zero =>
    rw [map_zero, map_zero, norm_zero]
    have := single_nonneg b
    positivity
  | of h =>
    rw [Nat.cast_one, one_mul]
    exact allowed_bound h ht a hmany hg hC hb
  | add _ _ ih jh =>
    rw [map_add, map_add, Nat.cast_add, add_mul, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih jh)

end Budget

namespace Cost

variable {d : Deco R} {I : Type*} {s : Set (R × ℝ)} {c : Cost R}

lemma Approved.bounded_family (h : Approved d s) (f : I → R → ℝ)
    (hz : ∀ i, f i 0 ≤ 0)
    (hsub : ∀ i a b, f i (a - b) ≤ f i a + f i b)
    (hc : ∀ m, d.Trusted m → ∀ i (n : ℕ), m.Closed {a | f i a ≤ n})
    (hb : ∀ a, ∃ C, ∀ i, f i a ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a p, (a, p) ∈ s → f i a ≤ C*p := by
  induction h with
  | empty => exact ⟨0, le_rfl, fun _ _ _ h => h.elim⟩
  | pack hm hx =>
    obtain ⟨C, hC, h⟩ := hx.bounded_family f hz hsub (hc _ hm) hb
    refine ⟨C, hC, ?_⟩
    rintro i _ _ ⟨j, he⟩
    cases he
    exact h i j
  | union h g ih jh =>
    obtain ⟨C, hC, h'⟩ := ih
    obtain ⟨D, hD, g'⟩ := jh
    refine ⟨max C D, le_max_of_le_left hC, fun i a p hm => ?_⟩
    rcases hm with hm | hm
    · exact (h' i a p hm).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
        (zero_le_one.trans (h.price hm)))
    · exact (g' i a p hm).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
        (zero_le_one.trans (g.price hm)))

lemma Valid.bounded_family (h : c.Valid d) (f : I → R → ℝ)
    (hz : ∀ i, f i 0 ≤ 0)
    (hsub : ∀ i a b, f i (a - b) ≤ f i a + f i b)
    (hc : ∀ m, d.Trusted m → ∀ i (n : ℕ), m.Closed {a | f i a ≤ n})
    (hb : ∀ a, ∃ C, ∀ i, f i a ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i a p, (a, p) ∈ c.entries → f i a ≤ C*p :=
  Approved.bounded_family h f hz hsub hc hb

lemma Valid.bounded (h : c.Valid d) (f : R → ℝ)
    (hz : f 0 ≤ 0)
    (hsub : ∀ a b, f (a - b) ≤ f a + f b)
    (hc : ∀ m, d.Trusted m → ∀ n : ℕ, m.Closed {a | f a ≤ n}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a p, (a, p) ∈ c.entries → f a ≤ C*p := by
  obtain ⟨C, hC, h⟩ := h.bounded_family (fun _ : Unit => f)
    (fun _ => hz) (fun _ => hsub) (fun m hm _ => hc m hm) (fun a => ⟨f a, fun _ => le_rfl⟩)
  exact ⟨C, hC, h ()⟩
