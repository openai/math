module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods

/-!
# Pure bases of the space of periods

The ambient vector space `Periods p V` for finite dimensional V.
Expansion, induction, universal property.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods

open Module Function

variable {p : Nat.Primes} {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module ℚ_[p] V] [Module ℚ_[p] W]

section Basis
variable {ι : Type*} [Fintype ι] (b : Basis ι ℚ_[p] V)

lemma sum_coord (x : Periods p V) :
    ∑ i, x (b.coord i) • pure p V (b i) = x := by
  ext l
  have e : ∑ i, l (b i) • b.coord i = l := by
    classical
    apply b.ext
    intro j
    simp
  rw [sum_apply, ← congrArg x e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_apply, pure_apply, smul_eq_mul, map_smul, Algebra.smul_def, mul_comm]

lemma ext_coord {x y : Periods p V} (h : ∀ i, x (b.coord i) = y (b.coord i)) :
    x = y := by
  rw [← sum_coord b x, ← sum_coord b y]
  simp only [h]

lemma coord_sum (c : ι → BDR p) (i : ι) :
    (∑ j, c j • pure p V (b j)) (b.coord i) = c i := by
  classical
  simp [sum_apply, pure_apply, Basis.coord_apply, Finsupp.single_apply]

@[no_expose] def pureBasis : Basis ι (BDR p) (Periods p V) :=
  Basis.ofEquivFun {
    toFun x i := x (b.coord i)
    invFun c := ∑ j, c j • pure p V (b j)
    left_inv := sum_coord b
    right_inv c := funext (coord_sum b c)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma pureBasis_repr (x : Periods p V) (i : ι) :
    (pureBasis b).repr x i = x (b.coord i) :=
  Basis.ofEquivFun_repr_apply ..

lemma pureBasis_apply (i : ι) : pureBasis b i = pure p V (b i) := by
  classical
  apply (pureBasis b).ext_elem
  intro j
  simp [Basis.repr_self, pureBasis_repr, pure_apply, Basis.coord_apply, Finsupp.single_apply]

lemma coord_mem_iff (N : Submodule ℚ_[p] (BDR p)) (x : Periods p V) :
    (∀ i, x (b.coord i) ∈ N) ↔ ∀ l, x l ∈ N := by
  refine ⟨fun h l => ?_, fun h _ => h _⟩
  rw [← sum_coord b x, sum_apply]
  exact N.sum_mem fun i _ => by
    rw [smul_apply, pure_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def]
    exact N.smul_mem _ (h i)

lemma coord_fil_iff (i : ℤ) (x : Periods p V) :
    (∀ j, x (b.coord j) ∈ BDR.fil p i) ↔ x ∈ fil p V i :=
  coord_mem_iff b ((BDR.fil p i).restrictScalars ℚ_[p]) x

end Basis

variable (p V) in
lemma pure_injective : Injective (pure p V) := by
  intro v w e
  let b := Module.Free.chooseBasis ℚ_[p] V
  exact b.ext_elem fun i =>
    (algebraMap ℚ_[p] (BDR p)).injective (DFunLike.congr_fun e (b.coord i))

variable (p) in
lemma pure_mem_fil (v : V) : pure p V v ∈ fil p V 0 := by
  intro l
  rw [pure_apply, BDR.mem_fil_zero]
  exact (BDR.plus p).algebraMap_mem _

lemma smul_pure_mem_fil {i : ℤ} {c : BDR p} (hc : c ∈ BDR.fil p i) (v : V) :
    c • pure p V v ∈ fil p V i :=
  add_zero i ▸ smul_mem_fil hc (pure_mem_fil p v)

variable [Module.Finite ℚ_[p] V]

instance : Module.Finite (BDR p) (Periods p V) :=
  .of_basis (pureBasis (finBasis ℚ_[p] V))

variable (p V) in
lemma finrank_eq : finrank (BDR p) (Periods p V) = finrank ℚ_[p] V :=
  (finrank_eq_card_basis (pureBasis (finBasis ℚ_[p] V))).trans (Fintype.card_fin _)

/-- Additive induction on pure terms; the allowed coefficients can be
restricted (e.g., to a period ring, or a filtration step). -/
@[elab_as_elim] lemma induction_on {P : Periods p V → Prop}
    (S : BDR p → Prop) (x : Periods p V) (hx : ∀ l, S (x l))
    (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ c v, S c → P (c • pure p V v)) : P x := by
  rw [← sum_coord (finBasis ℚ_[p] V) x]
  exact Finset.sum_induction _ P add (by simpa using term _ 0 (hx 0)) (fun _ _ => term _ _ (hx _))

@[elab_as_elim] lemma induction {P : Periods p V → Prop} (x : Periods p V)
    (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ (c : BDR p) v, P (c • pure p V v)) : P x :=
  induction_on (fun _ => True) x (fun _ => trivial) add (fun _ _ _ => term ..)

@[elab_as_elim] lemma fil_induction {P : Periods p V → Prop}
    {i : ℤ} (x : Periods p V) (hx : x ∈ fil p V i)
    (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ c v, c ∈ BDR.fil p i → P (c • pure p V v)) : P x :=
  induction_on (· ∈ BDR.fil p i) x hx add term

section Extend
variable {M : Type*} [AddCommMonoid M] [Module (BDR p) M]

lemma ext_map {f g : Periods p V →ₗ[BDR p] M}
    (h : ∀ v, f (pure p V v) = g (pure p V v)) : f = g :=
  (pureBasis (finBasis ℚ_[p] V)).ext (by simpa only [pureBasis_apply] using fun _ => h _)

variable [Module ℚ_[p] M] [IsScalarTower ℚ_[p] (BDR p) M]

/-- Extension of maps on pure vectors. -/
@[no_expose] def extend (f : V →ₗ[ℚ_[p]] M) : Periods p V →ₗ[BDR p] M :=
  (pureBasis (finBasis ℚ_[p] V)).constr (BDR p) (fun i => f (finBasis ℚ_[p] V i))

lemma extend_pure (f : V →ₗ[ℚ_[p]] M) (v : V) :
    extend f (pure p V v) = f v := by
  let g := ((extend f).restrictScalars ℚ_[p]).comp (pure p V)
  have e : g = f := by
    apply (finBasis ℚ_[p] V).ext
    intro i
    change extend f (pure p V _) = _
    rw [← pureBasis_apply, extend, Basis.constr_basis]
  exact LinearMap.congr_fun e v

lemma extend_add (f g : V →ₗ[ℚ_[p]] M) :
    extend (f+g) = extend f + extend g :=
  ext_map (by simp [extend_pure])

lemma extend_smul (c : BDR p) (f : V →ₗ[ℚ_[p]] M) :
    extend (c • f) = c • extend f :=
  ext_map (by simp [extend_pure])

variable (p V M) in
def extendEquiv : (V →ₗ[ℚ_[p]] M) ≃ₗ[BDR p] (Periods p V →ₗ[BDR p] M) where
  toFun := extend
  invFun g := (g.restrictScalars ℚ_[p]).comp (pure p V)
  map_add' := extend_add
  map_smul' := extend_smul
  left_inv f := LinearMap.ext (extend_pure f)
  right_inv _ := ext_map (fun _ => extend_pure ..)

end Extend
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods
