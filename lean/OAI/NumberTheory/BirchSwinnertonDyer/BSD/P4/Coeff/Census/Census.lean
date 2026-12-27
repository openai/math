module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimImpl.PrimaryImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Count

/-!
# Counting the promoted alphabet

Gaussian actions and complex conjugation determine a coefficient system.
For a stamped primary we can write its Gaussian actions on path columns:
lifts by paths of the basis columns, plus the given kernel. The columns are
integral, thus also cost only countable choices. Finish by closing under
sum and isomorphism.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Census

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common
open scoped _root_.Matrix
variable {A B C : Coeff}

private abbrev Traces (s : Shape) :=
  ∀ ℓ : Nat.Primes, GalAbs ℚ → s → ℚ_[ℓ]

open TruncPath in
open scoped Analytic in
private lemma voucher_traces :
    ∃ T : ∀ s, Set (Traces s), (∀ s, (T s).Countable) ∧
      ∀ (A B C : Coeff) (i : A ⟶ B) (p : B ⟶ C), Vouch i p →
      ∀ j, ∃ y ∈ T B.ι, ∃ x : B.ι → ℤ, p.matrix *ᵥ x = Pi.single j 1 ∧
        ∀ ℓ, ∀ g ∈ gaussSub, B.actQ ℓ g *ᵥ (fun i => (x i : ℚ_[ℓ])) = y ℓ g := by
  refine ⟨fun s => _, fun s => countable_label_outputs s, ?_⟩
  intro A B C i p h j
  obtain ⟨k⟩ := vouch_iff.mp h
  let v := k.parcel j
  let c := v.arc
  let y : Traces B.ι := fun ℓ g =>
    v.label.read _ (galQ v.X v.d v.a v.b ℓ g (cls _ _ c))
  refine ⟨y, ⟨v.X,v.curve,v.d,v.a,v.b,v.label,c,fun _ _ => rfl⟩,
    v.label.z (cls _ _ c), ?_, ?_⟩
  · rw [k.lift j, aug_cls]
  · intro ℓ g hg
    unfold y
    rw [v.gal ℓ g hg]
    congr 1
    exact (funext (v.label.read_cls _ c)).symm

private abbrev Code :=
  Σ s : Shape, Matrix s s ℤ × (∀ ℓ : Nat.Primes, gaussSub → Matrix s s ℚ_[ℓ])

private def code (B : Coeff) : Code :=
  ⟨B.ι, B.conj, fun ℓ g => B.actQ ℓ g⟩


private lemma code_injective : Function.Injective code := by
  rintro ⟨s,m,a,ac,am⟩ ⟨s',m',b,bc,bm⟩ h
  obtain ⟨e,h⟩ := Sigma.mk.inj h
  cases e
  obtain ⟨em,h⟩ := Prod.mk.inj (eq_of_heq h)
  cases em
  have hk (ℓ) (g : GalAbs ℚ) (hg : g ∈ gaussSub) : a ℓ g = b ℓ g :=
    Matrix.map_injective (f := algebraMap ℤ_[ℓ] ℚ_[ℓ]) Subtype.val_injective
      (congrFun (congrFun h ℓ) ⟨g,hg⟩)
  suffices a = b by cases this; rfl
  funext ℓ
  apply MonoidHom.ext
  intro g
  rcases gaussSub_cases g with hg | hg
  · exact hk ℓ g hg
  · rw [show g = qbarConj * (qbarConj * g) by
      rw [← mul_assoc, qbarConj_mul_qbarConj, one_mul]]
    rw [map_mul, map_mul (b ℓ), am, bm, hk _ _ hg]

private def stampCode (A : Coeff) (s q : Shape) (m : Matrix s s ℤ)
    (i : Matrix s A.ι ℤ) (r : Matrix A.ι s ℤ) (p : Matrix q s ℤ)
    (y : q → Traces s) : Code :=
  ⟨s, m, fun ℓ g => i.castInt _ * A.actQ ℓ g * r.castInt _ +
    (Matrix.of fun a j => y j ℓ g a) * p.castInt _⟩


private lemma stampCode_eq {i : A ⟶ B} {p : B ⟶ C}
    (h : Stamp i p) (y : C.ι → Traces B.ι) (x : C.ι → B.ι → ℤ)
    (hx : ∀ j, p.matrix *ᵥ x j = Pi.single j 1)
    (hy : ∀ j ℓ, ∀ g ∈ gaussSub, B.actQ ℓ g *ᵥ (fun i => (x j i : ℚ_[ℓ])) = y j ℓ g) :
    ∃ r, stampCode A B.ι C.ι B.conj i.matrix r p.matrix y = code B := by
  obtain ⟨z⟩ := h.split
  let X : Matrix B.ι C.ι ℤ := Matrix.of fun a j => x j a
  have hx' : p.matrix * X = 1 := by
    ext a b
    change (p.matrix *ᵥ x b) a = _
    rw [hx,Pi.single_apply,Matrix.one_apply]
  let r := z.r * (1 - X * p.matrix)
  have he : i.matrix * r + X * p.matrix = 1 := by
    dsimp [r]
    rw [← Matrix.mul_assoc, (eq_sub_iff_add_eq).mpr z.id, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc p.matrix, hx',
      Matrix.one_mul, sub_self, Matrix.mul_zero, sub_zero, sub_add_cancel]
  refine ⟨r, ?_⟩
  unfold stampCode code
  congr 2
  funext ℓ g
  have gX : Matrix.of (fun a (b : C.ι) => y b ℓ g a) = B.actQ ℓ g * X.castInt _ := by
    ext a b
    exact congrFun (hy b ℓ g g.property).symm a
  rw [← i.actQ, gX, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
      ← Matrix.castInt_mul, ← Matrix.castInt_mul, ← Matrix.castInt_add,
      he, Matrix.castInt_one, Matrix.mul_one]

private lemma stamp_count (A : Coeff) :
    Set.Countable { B | ∃ (C : Coeff) (i : A ⟶ B) (p : B ⟶ C), Stamp i p } := by
  obtain ⟨T,hT,h⟩ := voucher_traces
  have count : Set.Countable (⋃ s, ⋃ q, ⋃ m, ⋃ i, ⋃ r, ⋃ p,
      stampCode A s q m i r p '' {y | ∀ j, y j ∈ T s}) := by
    repeat' apply Set.countable_iUnion; intro
    apply Set.Countable.image
    exact Set.countable_pi (fun _ => hT _)
  refine (count.preimage code_injective).mono ?_
  rintro B ⟨C,i,p,k⟩
  choose y yt w using h _ _ _ i p k.vouch
  choose x hx hy using w
  obtain ⟨r,hr⟩ := stampCode_eq k y x hx hy
  simp only [Set.mem_preimage,Set.mem_iUnion]
  exact ⟨_,_,_,_,r,_,y,yt,hr⟩


/-- Enlarge any countable set by closing under a binary relation
with countably many outputs. -/
private lemma enlarge {α : Type*} (R : α → α → Set α)
    (h : ∀ a b, (R a b).Countable) (S : Set α) (hS : S.Countable) :
    ∃ T : Set α, T.Countable ∧ S ⊆ T ∧
      ∀ a ∈ T, ∀ b ∈ T, R a b ⊆ T := by
  let U : ℕ → Set α := Nat.rec S fun _ V => V ∪ ⋃ a ∈ V, ⋃ b ∈ V, R a b
  have mono : Monotone U := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  refine ⟨⋃ n, U n, Set.countable_iUnion ?_, Set.subset_iUnion U 0, ?_⟩
  · intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      exact ih.union (ih.biUnion fun a _ => ih.biUnion fun b _ => h a b)
  · intro a ha b hb x hx
    obtain ⟨n, ha⟩ := Set.mem_iUnion.mp ha
    obtain ⟨m, hb⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max n m + 1, .inr
      (Set.mem_biUnion (mono (le_max_left n m) ha)
        (Set.mem_biUnion (mono (le_max_right n m) hb) hx))⟩


public lemma count (h : Set.Countable {A : Coeff | A.IsLow})
    (g : ∀ A : Coeff, Set.Countable {B : Coeff | Nonempty (B.KIso A)}) :
    Set.Countable {A | PrimImpl.IsPrimary A} := by
  obtain ⟨T, tc, low, step⟩ := enlarge
    (fun A C : Coeff => {A.sum C} ∪ {B : Coeff | Nonempty (B.KIso A)} ∪
      Set.range A.shift ∪ {B | ∃ (Q : Coeff) (i : A ⟶ B) (p : B ⟶ Q), Stamp i p})
    (fun A C => (((Set.countable_singleton _).union (g A)).union
      (Set.countable_range _)).union (stamp_count A))
    _ h
  have iso {A B} (ha : A ∈ T) (e : A ≅ B) : B ∈ T :=
    step _ ha _ ha (.inl (.inl (.inr ⟨.ofIso e.symm⟩)))
  have sticker {A} (ha : A.Sticker) : A ∈ T := by
    obtain ⟨B,n,hb,-,⟨e⟩⟩ := ha
    exact iso (step _ (low hb) _ (low hb) (.inl (.inr ⟨n,rfl⟩))) e
  apply tc.mono
  intro A hA
  change PrimImpl.IsPrimary A at hA
  induction hA with
  | low h => exact low h
  | sticker h => exact sticker h
  | stamp h _ ha => exact step _ ha _ ha (.inr ⟨_,_,_,h⟩)
  | sum _ _ ha hb => exact step _ ha _ hb (.inl (.inl (.inl rfl)))
  | iso _ e ha => exact iso ha e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Census
