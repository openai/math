module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Model

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Insertion

open T Bell MvPolynomial

local notation "PairS" => Pair Site

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable (P : Price Site T)
variable {D : Type} [CommRing D] [Algebra K D]
variable {Y I J : Type} [Fintype Y] [Fintype I] [Fintype J]

open scoped Classical in
/-- Coordinate form. -/
def coord (y : Y) : Y → ℤ := Pi.single y 1

omit [Fintype Y] in
lemma coord_ne {x y : Y} (h : x ≠ y) : coord y x = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

lemma coord_unit : coord () = fun _ => 1 := by funext ⟨⟩; simp [coord]

@[simp] lemma lin_coord (y : Y) (z : Y → D) : combo (coord y) z = z y := by
  classical
  simp [combo, coord, Pi.single_apply, ite_smul]

@[simp] lemma lin_unit (z : Unit → D) :
    combo (fun _ => 1) z = z () := by simp [combo]

variable [SaleAPI]

variable (r : Y → PairS) (a : I → PairS) (A : I → Y → ℤ)

/-- Model tap product, with coordinate taps appended. -/
def tab : Bell P (MvPolynomial Y K) :=
  model P K a A * pipe P r X

lemma model_taps (i : I) : (tab P r a A).Has (combo (A i) X) (a i) :=
  (model_has a A i).stay _

lemma model_row (y : Y) : (tab P r a A).Has (X y) (r y) :=
  (pipe_has r X y).right _

lemma tab_price : (tab P r a A).eval (roots K K r) = cost P r a A := by
  rw [← price_via, tab, ← bill, bill_basis, cost]

lemma model_addTaps (b : J → PairS) (B : J → Y → ℤ) :
    tab P r a A * pipe P b (fun j => combo (B j) X) =
      tab P r (Sum.elim a b) (Sum.elim A B) := by
  rw [tab, tab, model_sum, mul_right_comm]
  rfl

lemma cost_empty [IsEmpty I] : cost P r a A = 0 := by
  rw [cost, model, pipe, Fintype.prod_empty, bill_one, ← cash_zero, price_cash, EReal.coe_zero]

section

variable {r a A} {b : J → PairS} {B : J → Y → ℤ}

variable {P} in
lemma model_taps_of_mem {p : PairS} {c : Y → ℤ} (h : ∃ i, a i = p ∧ A i = c) :
    (tab P r a A).Has (combo c X) p := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact model_taps P r a A i

lemma cost_mono (h : ∀ i, (tab P r b B).Has (combo (A i) X) (a i)) :
    cost P r a A ≤ cost P r b B := by
  rw [← tab_price, ← tab_price]
  have hge : 1 ≤ model P K b B := pipe_ge _ _
  suffices tab P r a A ≤ tab P r b B from this _
  rw [tab]
  refine le_trans (mul_le_mul_right (show pipe P r X ≤ tab P r b B from
    (one_mul _).ge.trans (mul_le_mul_left hge _)) _) ?_
  rw [mul_comm]
  exact (pipe_eq h).le

lemma cost_mono_reindex (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    cost P r a A ≤ cost P r b B :=
  cost_mono P fun i => model_taps_of_mem (h i)

end

lemma cost_nonneg : 0 ≤ cost P r a A := by
  rw [← cost_empty P r Empty.elim Empty.elim]
  exact cost_mono P isEmptyElim

/-- One-variable cost with many taps. -/
def scalar (c : PairS) (a : I → PairS) : EReal :=
  cost P (fun _ : Unit => c) a (fun _ _ => 1)

lemma scalar_base (c : PairS) (a : I → PairS) (h : ∀ i, a i = c) : scalar P c a = 0 := by
  unfold scalar
  refine le_antisymm ?_ (cost_nonneg P _ _ _)
  rw [← cost_empty P (fun _ : Unit => c) Empty.elim Empty.elim]
  refine cost_mono P fun i => ?_
  rw [lin_unit, h i]
  exact model_row P (fun _ => c) _ _ ()

lemma scalar_increment (c : PairS) (a : I → PairS) (b : J → PairS)
    (x : Bell P D) (z : D) (w : Feat (D →ₗ[K] K))
    (hc : x.Has z c) (ha : ∀ i, x.Has z (a i)) :
    (x * pipe P b (fun _ => z)).eval w + scalar P c a ≤
      x.eval w + scalar P c (Sum.elim a b) := by
  have h := incremental_cost (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1)
    x (fun _ => z) (fun _ => hc) (by simpa using ha) w
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → ℤ) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h

variable {P} in
lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.Bell.price_prod {ι : Type*} (s : Finset ι) (x : ι → Bell P K) :
    price (∏ i ∈ s, x i) = ∑ i ∈ s, (x i).price := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← cash_zero, price_cash, EReal.coe_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, price_mul, ih]

lemma diagonal {ι : Y → Type} [∀ y, Fintype (ι y)] (d : ∀ y, ι y → PairS) :
    cost P r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, scalar P (r y) (d y) := by
  unfold scalar cost
  rw [← price_prod, ← bill_diagonal r]
  simp only [model, pipe, send_prod, tap_send, lin_unit, lin_coord, plant_X, Fintype.prod_sigma]

/-- Package the root-and-tap system on coefficient field. -/
def fieldFeat : Feat K :=
  (roots K K r).onF (Feature.prod fun i => tapFeat (combo (A i) X) (a i))

lemma cost_sale : cost P r a A = sale P (fieldFeat r a A) := by
  rw [cost, bill, model, pipe, price_via]
  simp_rw [tap]
  rw [← bell_prod]
  rfl

lemma cost_convex (r' : Y → PairS) (a' : I → PairS) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    cost P (s • r + t • r') (s • a + t • a') A ≤
      s * cost P r a A + t * cost P r' a' A := by
  obtain rfl : s = 1 - t := by linarith
  have h : Moves (fun u => fieldFeat (K := K) ((1 - u) • r + u • r') ((1 - u) • a + u • a') A) :=
    Moves.both (Moves.rooting (fun i => Rides.segment (r i) (r' i)))
      (Moves.prod (fun i => Moves.tapping _ (Rides.segment (a i) (a' i)))) _
  simp_rw [cost_sale]
  simpa using h.chord P 0 1 ⟨ht, sub_nonneg.mp hs⟩

omit [SaleAPI] [Field K] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.move_add_rel (F : Feat K) (e b : Site) (x y : F.X) :
    (F.move (· + e)).v.rel b x y ↔ F.v.rel (b - e) x y :=
  ⟨fun h => h _ (sub_add_cancel _ _), fun h _ eqn => by
    rw [← eqn, add_sub_cancel_right] at h; exact h⟩

variable [Price.ScoreRules]

omit [SaleAPI] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.sale_translate (F : Feat K) (e : Site) :
    sale P (F.move (· + e)) = sale P F := by
  have := Quiet.full T
  have bx (s : Set F.X) : Box (F.move (· + e)).v s ↔ Box F.v s := by
    constructor
    · intro h x hx; apply h x; intro b
      obtain ⟨y, hy, g⟩ := hx (b - e)
      exact ⟨y, hy, (move_add_rel F e b x y).mpr g⟩
    · intro h x hx; apply h x; intro b
      obtain ⟨y, hy, g⟩ := hx (b + e)
      exact ⟨y, hy, g b rfl⟩
  let k : F.boxes ≃ (F.move (· + e)).boxes := (Equiv.refl _).subtypeEquiv (fun _ => (bx _).symm)
  refine k.iSup_comp.symm.trans (iSup_congr fun s => congrArg costEmb ?_)
  exact P.score_transl Quiet.ultra (F.fin s).sep (F.fin s).hs (F.fin s).val e

omit [SaleAPI] [Price.ScoreRules] in
private lemma field_rel (b : Site) (x y : (Y → ℕ) × (I → ℕ)) :
    (fieldFeat (K := K) r a A).v.rel b x y ↔
      (∀ i, b = (r i).site → x.1 i = y.1 i) ∧ (∀ i, b = (a i).site → x.2 i = y.2 i) := Iff.rfl

/-- Invariance under common translation, including vertical (by homogeneity). -/
lemma cost_translate (d : PairS) :
    cost P (fun y => r y + d) (fun i => a i + d) A = cost P r a A := by
  rw [cost_sale, cost_sale, ← sale_translate P (fieldFeat r a A) d.site]
  refine sale_match (I := (Y → ℕ) × (I → ℕ)) id id
    ⟨?_, fun x _ => ⟨x, rfl⟩, fun x _ => ⟨x, rfl⟩, fun _ => rfl, ?_⟩
  · intro b x y
    exact (field_rel _ _ _ _ x y).trans (((move_add_rel (fieldFeat r a A) d.site b x y).trans
      ((field_rel _ _ _ _ _ _).trans (by simp [sub_eq_iff_eq_add]))).symm)
  · rintro ⟨f, g⟩ h
    let p := ∏ i, combo (A i) (X (R := K)) ^ g i
    let e := Finsupp.equivFunOnFinite.symm f
    change p.coeff e ≠ 0 at h
    have hp : IsHomogeneous p (∑ i, g i) := .prod _ _ _ fun i _ => by
      simpa only [one_mul] using (combo_hom (A := K) (A i)).pow (g i)
    have he : e.degree = ∑ i, g i := by
      by_contra hn; exact h (hp.coeff_eq_zero hn)
    have he' : ∑ i, (f i : ℝ) = ∑ i, (g i : ℝ) := by
      rw [degree_eq] at he; exact_mod_cast (show ∑ i, f i = ∑ i, g i from he)
    change (∑ i, (f i : ℝ) * -((r i).b + d.b)) + (∑ i, (g i : ℝ) * ((a i).b + d.b)) =
      (∑ i, (f i : ℝ) * -(r i).b) + ∑ i, (g i : ℝ) * (a i).b
    simp only [neg_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, he']
    ring

end OAI.NumberTheory.HeckeWeil.Prism.Insertion
