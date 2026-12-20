module

public import OAI.NumberTheory.HeckeWeil.Prism.MaskAPI
public import OAI.NumberTheory.HeckeWeil.Prism.Bell.Tap
public import OAI.NumberTheory.HeckeWeil.Prism.Motion
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {Y : Type}

/-- Coefficient embedding as K-algebra map. -/
def includeC (K A Y : Type) [Field K] [CommRing A] [Algebra K A] :
    A →ₐ[K] MvPolynomial Y A :=
  (Algebra.ofId A (MvPolynomial Y A)).restrictScalars K

@[simp] lemma includeC_apply (x : A) : includeC K A Y x = C x := rfl

variable (K A) in
/-- Insert polynomial in one variable. -/
def plant (i : Y) : MvPolynomial Unit A →ₐ[K] MvPolynomial Y A :=
  (rename (fun _ => i)).restrictScalars K

@[simp] lemma plant_X (i : Y) (u) : plant K A i (X u) = X i := rename_X ..

lemma prod_monomials {I : Type} (s : Finset I) (d : I → Y →₀ ℕ) (a : I → A) :
    ∏ i ∈ s, monomial (d i) (a i) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, Finset.prod_insert h, ih, MvPolynomial.monomial_mul_monomial]

variable [Fintype Y]

lemma coeff_plant (f : Y → MvPolynomial Unit A) (d : Y →₀ ℕ) :
    (∏ i, plant K A i (f i)).coeff d =
      ∏ i, (f i).coeff (Finsupp.single () (d i)) := by
  classical
  have p (i : Y) (v : Unit →₀ ℕ) :
      plant K A i (monomial v ((f i).coeff v)) =
        monomial (Finsupp.single i (v ())) ((f i).coeff v) := by
    unfold plant; rw [AlgHom.restrictScalars_apply, rename_monomial]
    rw [show v = Finsupp.single () (v ()) by ext; simp]
    rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
  have hprod : (∏ i, plant K A i (f i)) =
      ∏ i, plant K A i (∑ v ∈ (f i).support, monomial v ((f i).coeff v)) :=
    Finset.prod_congr rfl fun i _ => congrArg (plant K A i) ((f i).as_sum)
  rw [hprod]
  simp_rw [map_sum, p]
  rw [Finset.prod_univ_sum]
  simp_rw [prod_monomials, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (fun i => Finsupp.single () (d i))]
  · rw [ite_eq_left]
    ext; simp
  · intro x _ h; apply ite_eq_right
    rintro rfl
    apply h; ext; simp [Finsupp.single_apply]
  · intro h
    simp only [Fintype.mem_piFinset, mem_support_iff, ne_eq, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, ite_self]

variable (r : Y → Pair Site)

/-- Total root fee for requested multi-degree. -/
def coeffFee (d : Y →₀ ℕ) : ℝ := ∑ i, (d i : ℝ) * -(r i).b

lemma coeffFee_add (d e : Y →₀ ℕ) :
    coeffFee r (d + e) = coeffFee r d + coeffFee r e := by
  simp [coeffFee, add_mul, Finset.sum_add_distrib, add_comm]

lemma coeffFee_single (i : Y) (n : ℕ) :
    coeffFee r (Finsupp.single i n) = (n : ℝ) * -(r i).b := by
  classical
  simp [coeffFee, Finsupp.single_apply]

variable (K A) in
/-- Roots in finitely-supported coordinates. -/
@[implicit_reducible] def trunks : Feat (MvPolynomial Y A →ₗ[K] A) :=
  { (roots K A r).comap Finsupp.equivFunOnFinite Finsupp.equivFunOnFinite.injective with
    s := coeffFee r
    val := fun d => (lcoeff A d).restrictScalars K }

lemma trunks_val (d : Y →₀ ℕ) (x : MvPolynomial Y A) :
    (trunks K A r).val d x = x.coeff d := rfl

lemma trunks_rel (a) (d e : Y →₀ ℕ) :
    (trunks K A r).v.rel a d e ↔ (∀ i, a = (r i).site → d i = e i) := Iff.rfl

variable [SaleAPI]

/-- Bill polynomial roots. -/
def bill (r : Y → Pair Site) (x : Bell P (MvPolynomial Y A)) : Bell P A :=
  via (roots K A r) x

lemma bill_mul (r : Y → Pair Site) (x : Bell P (MvPolynomial Y A)) (y : Bell P A) :
    bill r (x * y.send (includeC K A Y)) = bill r x * y :=
  via_mul_send (fun _ _ a => by rw [mul_comm, mul_comm _ a]; exact coeff_C_mul ..) _ _

lemma bill_mono : Monotone (bill (P := P) (A := A) r) := via_mono _

lemma bill_cash (x : Bell P (MvPolynomial Y A)) (c : ℝ) :
    bill r (x * cash c) = bill r x * cash c := via_cash ..

lemma bill_trunks (x : Bell P (MvPolynomial Y A)) :
    bill r x = via (trunks K A r) x := by
  cases x
  unfold bill
  rw [via_bell, via_bell]; symm
  refine eq_congr (fun p => (Finsupp.equivFunOnFinite p.1, p.2))
    (fun p => ⟨(Finsupp.equivFunOnFinite.symm p.1, p.2),
      Prod.ext (Finsupp.equivFunOnFinite.apply_symm_apply p.1) rfl⟩)
    (fun _ _ _ => Iff.rfl) (fun _ => rfl) ?_
  intro p
  exact congrArg (fun d => AddMonoidAlgebra.coeff _ d) (Finsupp.equivFunOnFinite.symm_apply_apply p.1).symm

lemma bill_bell (F : Feat (MvPolynomial Y A)) :
    bill r (bell P F) = bell P ((trunks K A r).onF F) := by rw [bill_trunks, via_bell]

lemma bill_one : (bill r 1 : Bell P A) = 1 := by
  classical
  rw [bill_trunks, via_one]
  refine eq_match (fun _ => (0 : Y →₀ ℕ)) id
    ⟨fun _ _ _ => ⟨fun _ => trivial, fun _ _ _ => rfl⟩, ?_, fun x _ => ⟨x, rfl⟩, ?_, ?_⟩
  · intro d h
    change (1 : MvPolynomial Y A).coeff d ≠ 0 at h
    exact ⟨(), of_not_not fun e => h (by rw [coeff_one, ite_eq_right e])⟩
  · exact fun _ => AddMonoidAlgebra.coeff_one_zero
  · exact fun _ _ => show coeffFee r 0 = 0 by simp [coeffFee]

lemma bill_include (x : Bell P A) :
    bill r (x.send (includeC K A Y)) = x := by
  simpa [bill_one] using bill_mul r 1 x

lemma bill_map (x : Bell P (MvPolynomial Y A)) (f : A →ₐ[K] B) :
    bill r (x.send (mapAlgHom f)) = (bill r x).send f := by
  cases x
  rw [send_bell, bill_bell, bill_bell, send_bell]
  exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl) (fun _ => rfl)
    (fun _ => coeff_map ..)

/-- Own tap free by decreasing requested exponent. -/
lemma bill_tap (i : Y) (x : Bell P (MvPolynomial Y A)) :
    bill r (x * tap P (X i) (r i)) = bill r x := by
  cases x; rename_i F
  rw [tap, ← bell_mul, bill_bell, bill_bell]
  conv_rhs =>
    rw [← mul_one (bell P _), ← detach_fan (r i).site ℕ, ← bell_mul]
  refine eq_match (I := ((Y →₀ ℕ) × F.X) × ℕ)
    (fun x => (x.1.1 + Finsupp.single i x.2, x.1.2, x.2)) id
    ⟨?_, ?_, fun x _ => ⟨x, rfl⟩, ?_, ?_⟩
  · rintro a ⟨⟨d, x⟩, m⟩ ⟨⟨e, z⟩, n⟩
    refine and_assoc.symm.trans ?_
    refine and_congr_left fun h => and_congr_left fun _ => ?_
    change (∀ j, a = (r j).site → (d + Finsupp.single i m) j = (e + Finsupp.single i n) j) ↔
      (∀ j, a = (r j).site → d j = e j)
    change a = (r i).site → m = n at h
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    by_cases hji : i = j
    · subst j; simp [h hj]
    · simp [hji]
  · rintro ⟨(d : Y →₀ ℕ), x, (n : ℕ)⟩ h
    change (F.val x * X i ^ n).coeff d ≠ 0 at h
    rw [X_pow_eq_monomial, coeff_mul_monomial'] at h
    split at h
    · rename_i le
      exact ⟨((d - Finsupp.single i n, x), n), Prod.ext (tsub_add_cancel_of_le le) rfl⟩
    · contradiction
  · rintro ⟨⟨d, x⟩, n⟩
    change (F.val x * X i ^ n).coeff (d + Finsupp.single i n) = (F.val x).coeff d * 1
    rw [X_pow_eq_monomial, coeff_mul_monomial]
  · rintro ⟨⟨d, x⟩, n⟩ _
    change coeffFee r (d + Finsupp.single i n) + (F.s x + n * (r i).b) =
      coeffFee r d + F.s x + 0
    rw [coeffFee_add, coeffFee_single]; ring

/-- Factoring across variables. -/
lemma bill_diagonal (x : Y → Bell P (MvPolynomial Unit A)) :
    bill r (∏ i, (x i).send (plant K A i)) =
    ∏ i, bill (fun _ => r i) (x i) := by
  obtain ⟨F, rfl⟩ : ∃ F, x = fun i => bell P (F i) := ⟨fun i => (x i).rep,
    funext fun i => (bell_rep (x i)).symm⟩
  simp_rw [send_bell, ← bell_prod, bill_bell, ← bell_prod]
  refine eq_congr (fun (p : (Y →₀ ℕ) × _) i =>
    (Finsupp.single () (p.1 i), p.2 i)) ?_ ?_ ?_ (fun p => coeff_plant _ _)
  · intro (q : ∀ i, (Unit →₀ ℕ) × (F i).X)
    refine ⟨(Finsupp.equivFunOnFinite.symm (fun i => ((q i).1 : Unit →₀ ℕ) ()), fun i => (q i).2),
      funext fun i => Prod.ext ?_ rfl⟩
    exact Finsupp.ext fun _ => Finsupp.single_eq_same
  · rintro a ⟨(d : Y →₀ ℕ), x⟩ ⟨(e : Y →₀ ℕ), z⟩
    change (∀ i, a = (r i).site → d i = e i) ∧ (∀ i, (F i).v.rel a (x i) (z i)) ↔
      ∀ i, (∀ u, a = (r i).site → Finsupp.single () (d i) u = Finsupp.single () (e i) u) ∧
        (F i).v.rel a (x i) (z i)
    simp [forall_and]
  · rintro ⟨(d : Y →₀ ℕ), x⟩
    change coeffFee r d + ∑ i, (F i).s (x i) =
      ∑ i, (coeffFee (fun _ => r i) (Finsupp.single () (d i)) + (F i).s (x i))
    simp [coeffFee, Finset.sum_add_distrib]

omit [SaleAPI]

/-- Affine motion. -/
def Rides (a : ℝ → Pair Site) : Prop :=
  ∀ t, a t = (1 - t) • a 0 + t • a 1

lemma Rides.segment (a b : Pair Site) : Rides (fun t => (1 - t) • a + t • b) := by
  intro t; simp

lemma Rides.const (a : Pair Site) : Rides (fun _ => a) := by
  intro t; simp [← add_smul]

lemma Rides.site {a} (h : Rides a) (t) :
    (a t).site = Stops.run t ((a 0).site, (a 1).site) := congrArg Pair.site (h _)

lemma Rides.b {a} (h : Rides a) : Traces (fun t => (a t).b) := by
  intro u v t
  dsimp
  rw [h ((1 - t) * u + t * v), h u, h v]
  simp only [Pair.add_b, Pair.smul_b, smul_eq_mul]
  ring

lemma Moves.tapping (y : A) {a} (h : Rides a) :
    Moves (fun t => tapFeat y (a t)) := by
  refine atom _ h.site ?_ (fun n : ℕ => y ^ n)
  intro n u v t
  linear_combination (n : ℝ) * h.b u v t

lemma Moves.rooting {r : ℝ → Y → Pair Site} (h : ∀ i, Rides (r · i)) :
    Moves (fun t => roots K A (r t)) := by
  unfold roots
  refine map (pi (f := fun i t => .atom (r t i).site (fun n : ℕ => n * -(r t i).b) id)
    (fun i => atom _ (h i).site ?_ id)) _
  intro n u v t
  linear_combination -(n : ℝ) * (h i).b u v t

attribute [irreducible] bill

end OAI.NumberTheory.HeckeWeil.Prism
