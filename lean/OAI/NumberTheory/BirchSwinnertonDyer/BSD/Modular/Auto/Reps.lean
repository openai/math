module

public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# A lightweight API for coset representatives and their permutations

With explicit indexing to make concrete transfer formulas easy to use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

variable {B ι κ : Type*} [Group B]

/-- Representatives of L/K. If K not contained in L,
means representatives of L/(L∩K). -/
structure Reps (K L : Subgroup B) (f : ι → B) : Prop where
  mem (i : ι) : f i ∈ L
  inj {i j : ι} : (f i)⁻¹ * f j ∈ K → i = j
  cover (x : B) : x ∈ L → ∃ i, (f i)⁻¹ * x ∈ K

variable {K L : Subgroup B} {f : ι → B}

lemma coset_symm {x y : B} (h : x⁻¹ * y ∈ K) : y⁻¹ * x ∈ K := by
  simpa using K.inv_mem h

lemma coset_trans {x y z : B} (h : x⁻¹ * y ∈ K) (h' : y⁻¹ * z ∈ K) :
    x⁻¹ * z ∈ K := by
  simpa using K.mul_mem h h'

lemma coset_left {x y : B} (h : x⁻¹ * y ∈ K) (g : B) : (g*x)⁻¹ * (g*y) ∈ K := by
  simpa using h

lemma coset_smul_eq {V : Type*} [MulAction B V] {v : V}
    (hv : ∀ k ∈ K, k • v = v) {x y : B} (h : x⁻¹ * y ∈ K) :
    x • v = y • v := by
  rw [smul_eq_iff_eq_inv_smul, ← mul_smul, hv _ h]

/-- If a family occupies distinct left cosets and another family hits
all of them, with both indexed by the same finite type, they match up. -/
lemma perm_coset_of_cover [Finite ι] {g : ι → B}
    (hf : ∀ {i j}, (f i)⁻¹ * f j ∈ K → i = j)
    (h : ∀ i, ∃ j, (g j)⁻¹ * f i ∈ K) :
    ∃ e : Equiv.Perm ι, ∀ i, (g (e i))⁻¹ * f i ∈ K := by
  choose e he using h
  have hi : Function.Injective e := by
    intro i j hij
    exact hf (coset_trans (coset_symm (he i)) (hij.symm ▸ he j))
  exact ⟨.ofBijective e ⟨hi, Finite.surjective_of_injective hi⟩, he⟩

lemma smul_sum_of_perm {V : Type*} [AddCommMonoid V] [DistribMulAction B V]
    [Fintype ι] {v : V} (hv : ∀ k ∈ K, k • v = v) {b : B}
    (h : ∃ e : Equiv.Perm ι, ∀ i, (f (e i))⁻¹ * (b * f i) ∈ K) :
    b • (∑ i, f i • v) = ∑ i, f i • v := by
  obtain ⟨e, he⟩ := h
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [← mul_smul, coset_smul_eq hv (he i)]

namespace Reps

variable (hf : Reps K L f)
include hf

lemma nonempty : Nonempty ι :=
  (hf.cover 1 L.one_mem).nonempty

lemma uniq {i j} {x} (hi : (f i)⁻¹ * x ∈ K) (hj : (f j)⁻¹ * x ∈ K) : i = j :=
  hf.inj <| coset_trans hi <| coset_symm hj

lemma factor {x : B} (hx : x ∈ L) : ∃ i, ∃ k ∈ K, x = f i * k := by
  obtain ⟨i, hi⟩ := hf.cover x hx
  exact ⟨i, _, hi, (mul_inv_cancel_left ..).symm⟩

lemma compare {g : κ → B} (hg : Reps K L g) :
    ∃ e : ι ≃ κ, ∀ i, (g (e i))⁻¹ * f i ∈ K := by
  choose e he using fun i => hg.cover _ (hf.mem i)
  choose d hd using fun j => hf.cover _ (hg.mem j)
  exact ⟨⟨e, d, fun i => hf.uniq (hd _) (coset_symm (he i)),
    fun j => hg.uniq (he _) (coset_symm (hd j))⟩, he⟩

lemma left {b : B} (hb : b ∈ L) : Reps K L (fun i => b * f i) where
  mem i := L.mul_mem hb (hf.mem i)
  inj h := hf.inj (by simpa using h)
  cover x hx := by
    simpa [mul_assoc] using hf.cover _ (L.mul_mem (L.inv_mem hb) hx)

lemma perm {b : B} (hb : b ∈ L) :
    ∃ e : Equiv.Perm ι, ∀ i, (f (e i))⁻¹ * (b * f i) ∈ K :=
  (hf.left hb).compare hf

lemma reindex (e : κ ≃ ι) : Reps K L (fun i => f (e i)) where
  mem _ := hf.mem _
  inj h := e.injective (hf.inj h)
  cover x hx := by
    obtain ⟨i, hi⟩ := hf.cover x hx
    exact ⟨e.symm i, by simpa using hi⟩

lemma congr {g : ι → B} (hm : ∀ i, g i ∈ L) (he : ∀ i, (g i)⁻¹ * f i ∈ K) :
    Reps K L g where
  mem := hm
  inj h := hf.inj (coset_trans (coset_symm (he _)) (coset_trans h (he _)))
  cover x hx := (hf.cover x hx).imp fun i hi => coset_trans (he i) hi

lemma trans {M : Subgroup B} {g : κ → B} (hg : Reps L M g)
    (hkl : K ≤ L) (hlm : L ≤ M) :
    Reps K M (fun i : ι × κ => g i.2 * f i.1) where
  mem i := M.mul_mem (hg.mem _) (hlm (hf.mem _))

  inj := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hi : (g a)⁻¹ * (g a * f i) ∈ L := by simpa using hf.mem i
    have hj : (g b)⁻¹ * (g b * f j) ∈ L := by simpa using hf.mem j
    have e := hg.uniq (coset_trans hi (hkl h)) hj
    subst b
    have e : i = j := hf.inj (by simpa using h)
    rw [e]
  cover x hx := by
    obtain ⟨a, ha⟩ := hg.cover _ hx
    obtain ⟨i, hi⟩ := hf.cover _ ha
    exact ⟨(i, a), by simpa [mul_assoc] using hi⟩

lemma map {C : Type*} [Group C] {p : B →* C} (hp : Function.Injective p) :
    Reps (K.map p) (L.map p) (fun i => p (f i)) where
  mem i := ⟨_, hf.mem i, rfl⟩
  inj := by simpa [← map_inv, ← map_mul, Subgroup.mem_map_iff_mem hp] using @hf.inj
  cover := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [← map_inv, ← map_mul, Subgroup.mem_map_iff_mem hp] using hf.cover x hx

lemma comap {C : Type*} [Group C] (p : C →* B) {g : ι → C} (he : ∀ i, p (g i) = f i) :
    Reps (K.comap p) (L.comap p) g where
  mem i := by simpa [he] using hf.mem i
  inj := by simpa [he] using @hf.inj
  cover x hx := by simpa [he] using hf.cover (p x) hx

lemma fixed_sum {V : Type*} [AddCommMonoid V] [DistribMulAction B V] [Fintype ι]
    {v : V} (hv : ∀ k ∈ K, k • v = v) {b} (hb : b ∈ L) :
    b • (∑ i, f i • v) = ∑ i, f i • v :=
  smul_sum_of_perm hv (hf.perm hb)

lemma sum_eq {V : Type*} [AddCommMonoid V] [MulAction B V] [Fintype ι] [Fintype κ]
    {v : V} (hv : ∀ k ∈ K, k • v = v) {g : κ → B} (hg : Reps K L g) :
    ∑ i, f i • v = ∑ j, g j • v := by
  obtain ⟨e, he⟩ := hf.compare hg
  exact Fintype.sum_equiv e _ _ (fun i => (coset_smul_eq hv (he i)).symm)

omit hf

lemma quotient (K L : Subgroup B) :
    Reps K L (fun i : L ⧸ K.subgroupOf L => (i.out : B)) where
  mem i := i.out.property
  inj {i j} h := by
    have hh : i.out⁻¹ * j.out ∈ K.subgroupOf L := h
    simpa using QuotientGroup.eq.mpr hh
  cover x hx := by
    let y : L := ⟨x, hx⟩
    let i : L ⧸ K.subgroupOf L := y
    exact ⟨i, show i.out⁻¹ * y ∈ K.subgroupOf L from
      QuotientGroup.eq.mp (Quotient.out_eq _)⟩

lemma exists_fin (K L : Subgroup B) [(K.subgroupOf L).FiniteIndex] :
    ∃ n : ℕ, ∃ f : Fin n → B, Reps K L f :=
  ⟨_, _, (quotient K L).reindex (Finite.equivFin _).symm⟩

include hf

lemma card_eq : Nat.card ι = K.relIndex L := by
  obtain ⟨e, _⟩ := hf.compare (quotient K L)
  exact Nat.card_congr e

lemma finite_iff : Finite ι ↔ (K.subgroupOf L).FiniteIndex := by
  obtain ⟨e, _⟩ := hf.compare (quotient K L)
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  exact Equiv.finite_iff e

end Reps

/-- A list of distinct cosets closed under multiplication.
With finite indexing gives a subgroup of the normalizer quotient. -/
structure Deck (K : Subgroup B) (f : ι → B) : Prop where
  nonempty : Nonempty ι
  normal (i : ι) : f i ∈ Subgroup.normalizer K
  inj {i j : ι} : (f i)⁻¹ * f j ∈ K → i = j
  mul (i j : ι) : ∃ k, (f k)⁻¹ * (f i * f j) ∈ K

lemma Reps.deck (hf : Reps K L f) (h : ∀ i, f i ∈ Subgroup.normalizer K) :
    Deck K f where
  nonempty := hf.nonempty
  normal := h
  inj := hf.inj
  mul i j := hf.cover _ (L.mul_mem (hf.mem i) (hf.mem j))

lemma coset_right_iff {x y g : B} (hg : g ∈ Subgroup.normalizer K) :
    (x*g)⁻¹ * (y*g) ∈ K ↔ x⁻¹ * y ∈ K := by
  simpa [mul_assoc] using (Subgroup.mem_normalizer_iff''.mp hg (x⁻¹ * y)).symm

lemma coset_inv {x y : B} (h : x⁻¹ * y ∈ K) (hx : x ∈ Subgroup.normalizer K) :
    (x⁻¹)⁻¹ * y⁻¹ ∈ K := by
  simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hx _).mp (coset_symm h)

namespace Deck

variable [Finite ι] (hf : Deck K f)
include hf

lemma perm (i : ι) :
    ∃ e : Equiv.Perm ι, ∀ j, (f (e j))⁻¹ * (f i * f j) ∈ K :=
  perm_coset_of_cover (fun h => hf.inj (by simpa using h)) (hf.mul i)

lemma perm_right (j : ι) :
    ∃ e : Equiv.Perm ι, ∀ i, (f (e i))⁻¹ * (f i * f j) ∈ K :=
  perm_coset_of_cover (fun h => hf.inj ((coset_right_iff (hf.normal j)).mp h))
    (fun i => hf.mul i j)

lemma one : ∃ i, f i ∈ K := by
  obtain ⟨i⟩ := hf.nonempty
  obtain ⟨e, he⟩ := hf.perm i
  exact ⟨e.symm i, by simpa using he (e.symm i)⟩

lemma inv (i : ι) : ∃ j, (f j)⁻¹ * (f i)⁻¹ ∈ K := by
  obtain ⟨k, hk⟩ := hf.one
  obtain ⟨e, he⟩ := hf.perm i
  have hj := he (e.symm k)
  rw [Equiv.apply_symm_apply] at hj
  exact ⟨_, by simpa using K.inv_mem (K.mul_mem hk hj)⟩

/-- Preimage in normalizer. -/
def sub (hf : Deck K f) : Subgroup B where
  carrier := {x | ∃ i, (f i)⁻¹ * x ∈ K}
  one_mem' := hf.one.imp fun i hi => by simpa using hi
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hk⟩ := hf.mul i j
    exact ⟨k, coset_trans hk <| coset_trans
      ((coset_right_iff (hf.normal j)).mpr hi) (coset_left hj x)⟩
  inv_mem' := by
    rintro x ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hf.inv i
    exact ⟨j, coset_trans hj (coset_inv hi (hf.normal i))⟩

lemma reps : Reps K hf.sub f where
  mem i := ⟨i, by simp⟩
  inj := hf.inj
  cover _ h := h

lemma le_sub : K ≤ hf.sub := by
  obtain ⟨i, hi⟩ := hf.one
  exact fun _ hx => ⟨i, K.mul_mem (K.inv_mem hi) hx⟩

lemma sub_le : hf.sub ≤ L ↔ K ≤ L ∧ ∀ i, f i ∈ L := by
  constructor
  · exact fun h => ⟨hf.le_sub.trans h, fun i => h (hf.reps.mem i)⟩
  · rintro ⟨hk, hm⟩ x hx
    obtain ⟨i, k, hk', rfl⟩ := hf.reps.factor hx
    exact L.mul_mem (hm i) (hk hk')

lemma le_normalizer : hf.sub ≤ Subgroup.normalizer K :=
  hf.sub_le.mpr ⟨Subgroup.le_normalizer, hf.normal⟩

end Deck

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
