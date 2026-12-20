module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Shift
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {Y : Type}

/-- Evaluate at zero. -/
def park (K A Y : Type) [Field K] [CommRing A] [Algebra K A] :
    MvPolynomial Y A →ₐ[K] A :=
  AlgHom.restrictScalars K ({ constantCoeff with commutes' := fun _ => coeff_zero_C _ } :
    MvPolynomial Y A →ₐ[A] A)

@[simp] lemma park_X (i : Y) : park K A Y (X i) = 0 := constantCoeff_X _ _

@[simp] lemma park_C (a : A) : park K A Y (C a) = a := coeff_zero_C _

private lemma coeff_mul_low {p : MvPolynomial Y A} {n} (hp : p.IsHomogeneous n)
    (q : MvPolynomial Y A) (d : Y →₀ ℕ) (h : d.degree ≤ n) :
    (p * q).coeff d = p.coeff d * q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (d, 0) (by simp)]
  rintro ⟨e, f⟩ he hne
  obtain rfl : e + f = d := Finset.mem_antidiagonal.mp he
  have hdeg : e.degree ≠ n := by
    intro eqn; rw [map_add, eqn] at h
    have : f = 0 := f.degree_eq_zero_iff.mp (by omega)
    simp [this] at hne
  simp [hp.coeff_eq_zero hdeg]

variable [Fintype Y]

lemma degree_eq (d : Y →₀ ℕ) : d.degree = ∑ i, d i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (by simp)

lemma trunks_degree (r : Y → Pair Site) :
    (trunks K A r).v.Score (fun d : Y →₀ ℕ => (d.degree : ℝ)) := by
  simp only [degree_eq, Nat.cast_sum]
  exact scoreWeightSum (fun i (d : Y →₀ ℕ) => (d i : ℝ)) _
    (fun i _ => .site (r i).site fun _ _ h => congrArg _ (h i rfl))

variable [SaleAPI]

/-- The face step of increment. -/
lemma bill_face (r : Y → Pair Site)
    (F : Feat (MvPolynomial Y A)) (n : F.X → ℕ)
    (hom : ∀ x, (F.val x).IsHomogeneous (n x))
    (score : F.v.Score (fun x => -(n x : ℝ)))
    (w : Bell P (MvPolynomial Y A)) :
    bill r (bell P F) * w.send (park K A Y) ≤ bill r (bell P F * w) := by
  cases w; rename_i G
  rw [← bill_mul, send_bell, send_bell, ← bell_mul, ← bell_mul, bill_bell, bill_bell]
  let H := (trunks K A r).onF (F * G)
  let ω (v : (Y →₀ ℕ) × F.X × G.X) := (v.1.degree : ℝ) - n v.2.1
  have hs : H.v.Score ω := by
    exact ((trunks_degree (K := K) (A := A) r).comap Prod.fst le_sup_left).add
      (score.comap (fun v : H.X => v.2.1) (fun _ _ _ h => h.2.1))
  have hn : ∀ v, H.val v ≠ 0 → 0 ≤ ω v := by
    rintro ⟨(d : Y →₀ ℕ), x, y⟩ h
    change 0 ≤ (d.degree : ℝ) - n x
    rw [sub_nonneg, Nat.cast_le]
    by_contra! lt
    apply h
    change (F.val x * G.val y).coeff d = 0
    rw [coeff_mul_low (hom x) _ _ lt.le, (hom x).coeff_eq_zero lt.ne, zero_mul]
  refine le_trans (le_of_eq ?_) (face_le hs hn)
  refine eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl) ?_
  rintro ⟨(d : Y →₀ ℕ), x, y⟩
  change (F.val x * C ((G.val y).coeff 0)).coeff d =
    if (d.degree : ℝ) - n x = 0 then (F.val x * G.val y).coeff d else 0
  rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [sub_eq_zero, Nat.cast_inj]
  split
  · rename_i h; rw [coeff_mul_low (hom x) _ _ h.le]
  · rename_i h; rw [(hom x).coeff_eq_zero h, zero_mul]

variable {I J : Type} [Fintype I] [Fintype J]

/-- Install a family of taps. -/
def pipe (P : Price Site T) (a : I → Pair Site) (y : I → A) :=
  ∏ i, tap P (y i) (a i)

lemma pipe_ge (a : I → Pair Site) (y : I → A) : 1 ≤ pipe P a y :=
  Finset.one_le_prod (fun _ _ => Has.tap_ge _ _)

lemma pipe_send (a : I → Pair Site) (y : I → A) (f : A →ₐ[K] B) :
    (pipe P a y).send f = pipe P a (fun i => f (y i)) := by
  simp [pipe, send_prod, tap_send]

lemma pipe_sum (a : I → Pair Site) (b : J → Pair Site) (y : I → A) (z : J → A) :
    pipe P (Sum.elim a b) (Sum.elim y z) = pipe P a y * pipe P b z := by
  rw [pipe, Fintype.prod_sum_type]; rfl

lemma pipe_has (a : I → Pair Site) (y : I → A) (i : I) :
    (pipe P a y).Has (y i) (a i) := by
  classical
  rw [pipe, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (Has.self ..).stay _

lemma pipe_eq {a : I → Pair Site} {y : I → A} {x : Bell P A}
    (h : ∀ i, x.Has (y i) (a i)) : x * pipe P a y = x := by
  classical
  unfold pipe
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, ← mul_assoc, (h i).tap_eq, ih]

lemma pipe_mono {a : I → Pair Site} {b : J → Pair Site} {y : I → A} {z : J → A}
    (h : ∀ i, (pipe P b z).Has (y i) (a i)) : pipe P a y ≤ pipe P b z :=
  calc
    _ = 1 * pipe P a y := (one_mul _).symm
    _ ≤ pipe P b z * pipe P a y := mul_le_mul_left (pipe_ge b z) _
    _ = _ := pipe_eq h

lemma bill_basis (r : Y → Pair Site) (w : Bell P (MvPolynomial Y A)) :
    bill r (w * pipe P r X) = bill r w := by
  classical
  unfold pipe
  induction (Finset.univ : Finset Y) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm (tap _ _ _), ← mul_assoc, bill_tap, ih]

namespace Insertion

section

omit [SaleAPI]

/-- Integral linear combination. -/
def combo {Z : Type} [AddCommGroup Z] (c : Y → ℤ) (z : Y → Z) := ∑ i, c i • z i

lemma combo_add (c : Y → ℤ) (y z : Y → A) :
    combo c (fun i => y i + z i) = combo c y + combo c z := by
  simp [combo, smul_add, Finset.sum_add_distrib]

lemma map_combo {Z W : Type} [AddCommGroup Z] [AddCommGroup W] {F : Type*} [FunLike F Z W]
    [AddMonoidHomClass F Z W] (f : F) (c : Y → ℤ) (z : Y → Z) :
    f (combo c z) = combo c (fun i => f (z i)) := by simp [combo]

lemma combo_hom (c : Y → ℤ) : IsHomogeneous (combo c X : MvPolynomial Y A) 1 := by
  apply IsHomogeneous.sum
  intro i _
  simpa [zsmul_eq_mul] using isHomogeneous_C_mul_X (c i : A) i

end

/-- Independent linear model: tap integral linear forms on polynomial variables. -/
def model (P : Price Site T) (A : Type) [CommRing A] [Algebra K A]
    (a : I → Pair Site) (L : I → Y → ℤ) : Bell P (MvPolynomial Y A) :=
  pipe P a (fun i => combo (L i) X)

/-- Independent linear model cost. -/
def cost (P : Price Site T) (r : Y → Pair Site) (a : I → Pair Site) (L : I → Y → ℤ) : EReal :=
  (bill r (model P K a L)).price

variable (r : Y → Pair Site) (a : I → Pair Site) (L : I → Y → ℤ)
    (b : J → Pair Site) (M : J → Y → ℤ)

lemma model_sum : model P A (Sum.elim a b) (Sum.elim L M) =
    model P A a L * model P A b M := by
  unfold model pipe
  rw [Fintype.prod_sum_type]; rfl

lemma model_has (i : I) : (model P A a L).Has (combo (L i) X) (a i) :=
  pipe_has a (fun i => combo (L i) X) i

lemma model_cash {u : ℝ} (h : cost P r a L = u) :
    bill r (model P A a L) = cash u := by
  have e : bill r (model P K a L) = cash u := price_inj.mp (h.trans (price_cash _).symm)
  have := congrArg (send (Algebra.ofId K A)) e
  rw [← bill_map, send_cash, model, pipe_send] at this
  have he (i : Y) : mapAlgHom (Algebra.ofId K A) (X i) = X i := map_X ..
  simpa only [map_combo, he, model] using this

lemma model_face (w : Bell P (MvPolynomial Y A)) :
    bill r (model P A a L) * w.send (park K A Y) ≤ bill r (model P A a L * w) := by
  let f (i : I) : Feat (MvPolynomial Y A) := tapFeat (combo (L i) X) (a i)
  have eqn : model P A a L = bell P (Feature.prod f) := (bell_prod _).symm
  rw [eqn]
  refine bill_face r _ (fun d : I → ℕ => ∑ i, d i) ?_ ?_ w
  · intro (d : I → ℕ)
    exact IsHomogeneous.prod _ _ _ (fun i _ => by
      change IsHomogeneous (combo (L i) X ^ d i : MvPolynomial Y A) (d i)
      simpa using (combo_hom (A := A) (L i)).pow (d i))
  · change (Feature.prod f).v.Score (fun d : I → ℕ => -((∑ i, d i : ℕ) : ℝ))
    simp_rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine scoreWeightSum (fun i (d : I → ℕ) => -(d i : ℝ)) _ (fun i _ =>
      .site (a i).site (fun x y h => ?_))
    rw [show x i = y i from h i rfl]

lemma park_roll (z : Y → A) :
    ((model P A b M).send ((roll z).restrictScalars K)).send (park K A Y) =
      pipe P b (fun j => combo (M j) z) := by
  rw [model, send_comp, pipe_send]
  simp only [map_combo, AlgHom.comp_apply, AlgHom.restrictScalars_apply, roll_X,
    map_add, park_X, park_C, zero_add]

/-- Restoring old taps after rolling. -/
lemma reset (x : Bell P A) (z : Y → A)
    (ha : ∀ i, x.Has (combo (L i) z) (a i)) :
    model P A a L * x.send (includeC K A Y) ≤
      ((model P A a L).send ((roll z).restrictScalars K)) * x.send (includeC K A Y) := by
  let w := (model P A a L).send ((roll z).restrictScalars K)
  have hw : 1 ≤ w := by unfold w; rw [model, pipe_send]; exact pipe_ge _ _
  let s := x.send (includeC K A Y)
  change _ * s ≤ w * s
  calc
    _ ≤ model P A a L * (w * s) := mul_le_mul_right
      ((one_mul s).ge.trans (mul_le_mul_left hw s)) _
    _ = _ := by
      rw [mul_comm]
      apply pipe_eq
      intro i
      have h := (model_has (P := P) (A := A) a L i).send ((roll z).restrictScalars K)
      simp only [AlgHom.restrictScalars_apply, map_combo, roll_X, combo_add] at h
      have g := (ha i).send (includeC K A Y)
      rw [map_combo] at g
      exact (by simpa only [includeC_apply, add_sub_cancel_right, s, w] using
        (h.stay s).sub (g.right w))

/-- Comparison: start with a system that has taps on some signals
and some linear forms of them. Model this with independent variables
rooted at these signal placements, tapping these linear forms.
Then cost to add further taps (on further linear forms of these signals)
is at most cost to add them in the model. -/
lemma increment (x : Bell P A) (z : Y → A) (hr : ∀ i, x.Has (z i) (r i))
    (ha : ∀ i, x.Has (combo (L i) z) (a i)) :
    (x * pipe P b (fun j => combo (M j) z)) * bill r (model P A a L) ≤
      x * bill r (model P A (Sum.elim a b) (Sum.elim L M)) := by
  rw [mul_comm x (bill _ _), mul_comm x (pipe _ _ _),
    mul_right_comm (pipe _ _ _), mul_comm (pipe _ _ _), ← park_roll, model_sum]
  refine (mul_le_mul_left (model_face r a L _) x).trans ?_
  refine le_trans ?_ (bill_roll r x z hr _)
  rw [send_mul, ← bill_mul, ← bill_mul]
  apply bill_mono
  rw [mul_right_comm, mul_right_comm ((model P A a L).send _)]
  exact mul_le_mul_left (reset a L x z ha) _

lemma bill_model_send (f : A →ₐ[K] B) :
    bill r (model P B a L) = (bill r (model P A a L)).send f := by
  have he (i : Y) : mapAlgHom f (X i) = X i := map_X ..
  simp only [model, ← bill_map, pipe_send, map_combo, he]

lemma incremental_cost (x : Bell P A) (z : Y → A) (hr : ∀ i, x.Has (z i) (r i))
    (ha : ∀ i, x.Has (combo (L i) z) (a i)) (u : Feat (A →ₗ[K] K)) :
    (x * pipe P b (fun j => combo (M j) z)).eval u + cost P r a L ≤
      x.eval u + cost P r (Sum.elim a b) (Sum.elim L M) := by
  have det (w : Bell P A) (c : Bell P K) :
      (w * c.send (Algebra.ofId K A)).eval u = w.eval u + c.price := by
    rw [← price_via, via_mul_send, price_mul, price_via]
    intro i a b
    change u.val i (a * algebraMap K A b) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have h := increment r a L b M x z hr ha
  rw [bill_model_send _ _ _ (Algebra.ofId K A),
    bill_model_send r (Sum.elim a b) _ (Algebra.ofId K A)] at h
  have hh := le_def.mp h u
  rw [det, det] at hh
  exact hh

lemma cost_model_eq :
    (model P K a L).eval (roots K K r) = cost P r a L := by
  rw [cost, bill, price_via]

end Insertion

end OAI.NumberTheory.HeckeWeil.Prism
