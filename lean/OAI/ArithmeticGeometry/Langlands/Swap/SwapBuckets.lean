module

public import OAI.NumberTheory.Langlands.Traffic
import Mathlib.Data.Set.Card.Arithmetic

/-!
Finite bucketing lemmas for sparse swaps.
-/

public section
namespace OAI.ArithmeticGeometry.Langlands.Swap

open NumberTheory.Langlands
open Function

variable {Ω I J : Type} {m : ℕ}

theorem exists_inj [Finite Ω] [Finite J] [Nonempty J] (s : Set Ω)
    (h : s.ncard ≤ Nat.card J) : ∃ f : Ω → J, s.InjOn f := by
  have : s.encard ≤ (Set.univ : Set J).encard := by
    rw [← s.toFinite.cast_ncard_eq, ← Set.univ.toFinite.cast_ncard_eq, Set.ncard_univ]
    exact_mod_cast h
  obtain ⟨f, -, hf⟩ := s.toFinite.exists_injOn_of_encard_le this
  exact ⟨f, hf⟩

theorem extend [Finite Ω] [Finite J] {s : Set Ω} {f : Ω → J}
    (hinj : s.InjOn f) (h : Nat.card Ω = Nat.card J) : ∃ e : Ω ≃ J, ∀ x ∈ s, e x = f x := by
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite J
  have hmap : Set.MapsTo f s (Finset.univ : Finset J) := fun _ _ => Finset.mem_univ _
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (by simpa [Nat.card_eq_fintype_card]
    using h) hmap hinj
  exact ⟨e.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)), he⟩

theorem fill [Finite Ω] [Finite J] (f : Ω → I) (p : Ω → J) (s : Set Ω) (hm : 0 < m)
    (ht : ∀ i, {x | f x = i}.ncard = Nat.card J * m)
    (hp : ∀ i j, {x | f x = i ∧ p x = j ∧ x ∈ s}.ncard ≤ m) :
    ∃ e : Ω ≃ I × (J × Fin m), (∀ x, (e x).1 = f x) ∧ (∀ x ∈ s, (e x).2.1 = p x) := by
  have : NeZero m := ⟨hm.ne'⟩
  choose k hk using fun i j => exists_inj (J := Fin m) _ (by rw [Nat.card_fin]; exact hp i j)
  have this (i : I) : ∃ e : {x // f x = i} ≃ J × Fin m, ∀ x, x.val ∈ s → (e x).1 = p x := by
    let v (x : {x // f x = i}) := (p x, k i (p x) x)
    have hv : Set.InjOn v {x | x.val ∈ s} := by
      intro x hx y hy h
      have h1 : p x = p y := congrArg Prod.fst h
      have h2 : k i (p x) x = k i (p y) y := congrArg Prod.snd h
      rw [h1] at h2
      exact Subtype.ext (hk _ _ ⟨x.property, h1, hx⟩ ⟨y.property, rfl, hy⟩ h2)
    obtain ⟨e, he⟩ := extend hv (by
      rw [Nat.card_prod, Nat.card_fin]
      exact (Nat.card_coe_set_eq _).trans (ht i))
    exact ⟨e, fun x hx => congrArg Prod.fst (he x hx)⟩
  choose e he using this
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ _)),
    fun _ => rfl, fun x hx => he _ ⟨x, rfl⟩ hx⟩

theorem size_ofProd [Finite Ω] [Nonempty Ω] (e : Ω ≃ I × J) :
    (Reading.ofProd e).part.size = Nat.card J := by
  rw [← (Reading.ofProd e).balanced.cell_eq Classical.ofNonempty]
  exact Partn.cell_eq_of_equiv e (fun _ _ => Iff.rfl) _

theorem exists_refine [Finite Ω] [Nonempty Ω] (f : Ω → I)
    (h : ∀ i, m ∣ {x | f x = i}.ncard) :
    ∃ r : Reading Ω, Partn.ofFun f ≤ r.part ∧ r.part.size = m := by
  choose n hn using h
  have this (i : I) : Nonempty ({x // f x = i} ≃ Fin (n i) × Fin m) := by
    rw [← Finite.card_eq, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
    exact (Nat.card_coe_set_eq _).trans (hn i)
  let e : Ω ≃ ((i : I) × Fin (n i)) × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun i => (this i).some).trans (Equiv.sigmaProdDistrib _ _).symm)
  exact ⟨.ofProd e,
    Partn.le_def.mpr fun _ _ h => congrArg Sigma.fst h,
    (size_ofProd e).trans (Nat.card_fin _)⟩


theorem dvd_all [Finite Ω] [Finite I] (f g : Ω → I)
    (hr : ∀ j, m ∣ {x | g x = j}.ncard)
    (ho : ∀ i j, i ≠ j → m ∣ {x | f x = i ∧ g x = j}.ncard)
    (i j) : m ∣ {x | f x = i ∧ g x = j}.ncard := by
  classical
  let := Fintype.ofFinite I
  by_cases hij : i = j
  · subst i
    let A (i) := {x | f x = i ∧ g x = j}
    have hrj := hr j
    have ha : {x | g x = j} = ⋃ i, A i := by ext; simp [A]
    have hd : Pairwise (Disjoint on A) := by
      intro k l h
      exact Set.disjoint_left.mpr fun _ hk hl => h (hk.1.symm.trans hl.1)
    rw [ha, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd, finsum_eq_sum_of_fintype,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hrj
    apply (Nat.dvd_add_right ?_).mp hrj
    exact Finset.dvd_sum fun i hi => ho i j (Finset.mem_erase.mp hi).1
  · exact ho i j hij

theorem connect [Finite Ω] {a b : I → Ω} (ha : Injective a) (hb : Injective b) :
    ∃ e : Equiv.Perm Ω, ∀ i, e (a i) = b i := by
  let f := Function.extend a b id
  have hf (i) : f (a i) = b i := ha.extend_apply _ _ _
  have : Set.InjOn f (Set.range a) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hf, hf] at h
    exact congrArg _ (hb h)
  obtain ⟨e, he⟩ := extend this rfl
  exact ⟨e, fun i => (he _ (Set.mem_range_self _)).trans (hf _)⟩

/-- Assign one port at each vertex to each of its neighbors, and exhibit a permutation
of (vertex, port) pairs swapping the two ports of each edge. -/
theorem ports [Finite I] [Finite J] [Nonempty J] (N : I → Set I)
    (hs : ∀ i j, j ∈ N i → i ∈ N j) (h : ∀ i, (N i).ncard ≤ Nat.card J) :
    ∃ (k : I → I → J) (e : Equiv.Perm (I × J)), (∀ i, (N i).InjOn (k i)) ∧
      ∀ i j, j ∈ N i → e (i, k i j) = (j, k j i) := by
  choose k hk using fun i => exists_inj _ (h i)
  let T := {x : I × I // x.2 ∈ N x.1}
  let a (x : T) := (x.val.1, k x.val.1 x.val.2)
  let b (x : T) := (x.val.2, k x.val.2 x.val.1)
  have ha : Injective a := by
    rintro ⟨⟨i,j⟩, hij⟩ ⟨⟨i',j'⟩, hij'⟩ h
    obtain ⟨rfl, hj⟩ : i = i' ∧ k i j = k i' j' := Prod.mk.inj h
    cases hk i hij hij' hj
    rfl
  have hb : Injective b := by
    rintro ⟨⟨i,j⟩, hij⟩ ⟨⟨i',j'⟩, hij'⟩ h
    obtain ⟨rfl, hi⟩ : j = j' ∧ k j i = k j' i' := Prod.mk.inj h
    cases hk j (hs _ _ hij) (hs _ _ hij') hi
    rfl
  obtain ⟨e, he⟩ := connect ha hb
  exact ⟨k, e, hk, fun i j hj => he ⟨(i,j), hj⟩⟩

variable [Finite Ω]

/-- Residual points for the traffic across each edge modulo `m`. -/
structure Residue (f : Ω → I) (σ : Ω → Ω) (m : ℕ) where
  moved : Set Ω
  inv : ∀ x ∈ moved, σ x ∈ moved
  ne : ∀ x ∈ moved, f x ≠ f (σ x)
  small : ∀ i j, ({x | f x = i ∧ f (σ x) = j} ∩ moved).ncard ≤ m
  bulk : ∀ i j, i ≠ j → m ∣ ({x | f x = i ∧ f (σ x) = j} \ moved).ncard

theorem residue [LinearOrder I] (f : Ω → I) {σ : Ω → Ω} (hs : Involutive σ)
    (hm : 0 < m) : Nonempty (Residue f σ m) := by
  let E i j := {x | f x = i ∧ f (σ x) = j}
  choose T hT hcard using fun i j => Set.exists_subset_card_eq (Nat.mod_le (E i j).ncard m)
  let s := {x | (f x < f (σ x) ∧ x ∈ T (f x) (f (σ x))) ∨
    (f (σ x) < f x ∧ σ x ∈ T (f (σ x)) (f x))}
  have inv (x) : σ x ∈ s ↔ x ∈ s := by simp [s, hs x, or_comm]
  have ne (x) (h : x ∈ s) : f x ≠ f (σ x) :=
    Or.elim h (fun h => h.1.ne) (fun h => h.1.ne')
  have cardLt (i j) (h : i < j) : (E i j ∩ s).ncard = (E i j).ncard % m := by
    have : E i j ∩ s = T i j := by
      ext x
      by_cases hx : x ∈ E i j
      · simp [hx, s, hx.1, hx.2, h, h.not_gt]
      · simpa [hx] using mt (@hT i j x) hx
    rw [this, hcard]
  have congr (A B : Set Ω) (h : ∀ x, x ∈ A ↔ σ x ∈ B) : A.ncard = B.ncard := by
    apply Set.ncard_congr (fun x _ => σ x) (fun x => (h x).mp) (by simp [hs.injective.eq_iff])
    exact fun x hx => ⟨σ x, (h _).mpr (by rwa [hs]), hs x⟩
  have card (i j) (hij : i ≠ j) : (E i j ∩ s).ncard = (E i j).ncard % m := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact cardLt _ _ h
    · rw [congr _ (E j i ∩ s), cardLt _ _ h, congr (E i j) (E j i)] <;>
        simp [E, hs _, inv, and_comm]
  refine ⟨⟨s, fun x => (inv x).mpr, ne, ?_, ?_⟩⟩
  · intro i j
    change (E i j ∩ s).ncard ≤ m
    by_cases h : i = j
    · have : E i j ∩ s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        ne x hx.2 (hx.1.1.trans (h.trans hx.1.2.symm))
      simp [this]
    · rw [card i j h]
      exact (Nat.mod_lt _ hm).le
  · intro i j hij
    have : E i j \ s = E i j \ (E i j ∩ s) := by ext; simp
    change m ∣ (E i j \ s).ncard
    rw [this, Set.ncard_sdiff Set.inter_subset_left, card i j hij]
    exact Nat.dvd_sub_mod _

/-- Bucket and pair the residual traffic. -/
theorem bucket [Nonempty Ω] [Finite I] [LinearOrder I] {f : Ω → I} {σ : Ω → Ω}
    (hs : Involutive σ) (R : Residue f σ m) (hm : 0 < m) {D : ℕ} (hD : 0 < D)
    (ht : ∀ i, {x | f x = i}.ncard = (2 * D) * m)
    (hn : ∀ i, ((f ∘ σ) '' {x | f x = i}).ncard ≤ D) :
    ∃ t c : Reading Ω, t.part.size = m ∧ c.part.size = 2 * m ∧
      Partn.ofFun f ≤ t.part ∧ c ≤ t ∧ ∀ x ∈ R.moved, c.part.same x (σ x) := by
  let N i := (f ∘ σ) '' {x | f x = i}
  have hsym i j : j ∈ N i → i ∈ N j := by
    rintro ⟨x, hx, hx'⟩
    exact ⟨σ x, hx', (congrArg f (hs x)).trans hx⟩
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨k, u, hk, hu⟩ := ports (J := Fin D) N hsym fun i => (Nat.card_fin _).symm ▸ hn i
  let p x := (k (f x) (f (σ x)), decide (f x < f (σ x)))
  have hp i j : {x | f x = i ∧ p x = j ∧ x ∈ R.moved}.ncard ≤ m := by
    rcases Set.eq_empty_or_nonempty {x | f x = i ∧ p x = j ∧ x ∈ R.moved}
      with h|⟨x, hx, px, -⟩
    · simp [h]
    · refine le_trans (Set.ncard_le_ncard ?_) (R.small i (f (σ x)))
      rintro y ⟨hy, py, hmy⟩
      refine ⟨⟨hy, hk i ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩ ?_⟩, hmy⟩
      simpa [p, hy, hx] using congrArg Prod.fst (py.trans px.symm)
  obtain ⟨e, ef, ep⟩ := fill f p R.moved hm (fun i => by
    rw [ht, Nat.card_prod, Nat.card_fin, mul_comm 2]; simp) hp
  let bin : Ω ≃ ((I × Fin D) × Bool) × Fin m :=
    (e.trans (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))
  let choice (b : Bool) := if b then u else Equiv.refl _
  let pair : Ω ≃ (I × Fin D) × Bool × Fin m :=
    (bin.trans (Equiv.prodCongr (Equiv.prodCongrLeft choice) (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)
  have label x (hx : x ∈ R.moved) :
      (pair x).1 = choice (p x).2 (f x, (p x).1) := by
    change choice (e x).2.1.2 ((e x).1, (e x).2.1.1) = _
    rw [ef, ep x hx]
  have inv x (hx : x ∈ R.moved) (hlt : f x < f (σ x)) : (pair x).1 = (pair (σ x)).1 := by
    rw [label x hx, label _ (R.inv x hx)]
    simpa [choice, p, hs x, hlt, hlt.not_gt] using hu _ _ ⟨x,rfl,rfl⟩
  refine ⟨.ofProd bin, .ofProd pair,
    by rw [size_ofProd, Nat.card_fin], by rw [size_ofProd, Nat.card_prod]; simp,
    Partn.le_def.mpr ?_, Reading.le_def.mpr (Partn.le_def.mpr ?_), ?_⟩
  · intro x y h
    change f x = f y
    rw [← ef, ← ef y]
    exact congrArg (fun a => a.1.1) (show (bin x).1 = (bin y).1 from h)
  · intro x y h
    exact congrArg (fun a => choice a.2 a.1) (show (bin x).1 = (bin y).1 from h)
  · intro x hx
    change (pair x).1 = (pair (σ x)).1
    rcases lt_or_gt_of_ne (R.ne x hx) with h|h
    · exact inv x hx h
    · simpa only [hs x] using (inv _ (R.inv x hx) (by rwa [hs])).symm

end OAI.ArithmeticGeometry.Langlands.Swap
