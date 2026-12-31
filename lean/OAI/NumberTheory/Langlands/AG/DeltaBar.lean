module

public import OAI.NumberTheory.Langlands.AG.DeltaDef
import OAI.NumberTheory.Langlands.AG.ExactPair.Abelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Bar resolution and existence of derived functors

Let `F` be left exact. Suppose there's a natural monomorphism `η` from the
identity to an exact endofunctor `T` such that `F ∘ T` is exact. Use the
bar differential (alternating insertions of `η`)

`id → T → T² → …`

to extend `F` to a δ-functor that is acyclic on objects where `η` splits.
Indeed, there is a contraction ending in the given splitting. At all objects,
`η` is a kernel of the next differential simply using injectivity of
`η` on the cokernel.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

/-!
## Long exact sequences from a complex of exact functors
-/

section

open HomologicalComplex CategoryTheory.Category

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Abelian D]

private lemma mono_homologyMap_zero {A B : CochainComplex D ℕ}
    (φ : A ⟶ B) (h : Mono (φ.f 0)) : Mono (homologyMap φ 0) := by
  have : Mono (cyclesMap φ 0) := mono_of_mono_fac (cyclesMap_i φ 0)
  exact mono_of_mono_fac (CochainComplex.isoHomologyπ₀_inv_naturality φ)

/-- Homology functors for a complex-valued functor. -/
abbrev complexH (K : C ⥤ CochainComplex D ℕ) (i : ℕ) : C ⥤ D :=
  K ⋙ homologyFunctor D _ i

theorem LES.of_complex (K : C ⥤ CochainComplex D ℕ) [K.Additive]
    (h : ∀ {A B C₀} {f : A ⟶ B} {g : B ⟶ C₀}, SEPair f g → ∀ i,
      SEPair ((K.map f).f i) ((K.map g).f i)) :
    LES (complexH K) := by
  have H {A B C₀} {f : A ⟶ B} {g : B ⟶ C₀} (s : SEPair f g) :
      (s.sc.map K).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i => (h s i).shortExact
  refine ⟨{
    add n := by unfold complexH; infer_instance
    δ s n := (H s).δ n (n+1) rfl
    naturality := ?_
    mono := fun {_ _ _ f _} s => mono_homologyMap_zero (K.map f) (h s 0).mono_f
    exact₁ s n := ExactPair.of ((H s).homology_exact₁ n (n+1) rfl)
    exact₂ s n := ExactPair.of ((H s).homology_exact₂ n)
    exact₃ s n := ExactPair.of ((H s).homology_exact₃ n (n+1) rfl)
  }⟩
  intro A B C₀ f g A' B' C₀' f' g' s s' n a b c hf hg
  let t : s.sc.map K ⟶ s'.sc.map K := ShortComplex.homMk (K.map a) (K.map b) (K.map c)
    (by
      change K.map a ≫ K.map f' = K.map f ≫ K.map b
      rw [← K.map_comp, hf, K.map_comp])
    (by
      change K.map b ≫ K.map g' = K.map g ≫ K.map c
      rw [← K.map_comp, hg, K.map_comp])
  exact (HomologySequence.δ_naturality t (H s) (H s') n (n+1) rfl).symm

private lemma kernel_iso_cycles {B : CochainComplex D ℕ}
    {A : D} (i : A ⟶ B.X 0) (hi : Mono i) (h : ExactPair i (B.d 0 1)) :
    ∃ e : A ≅ B.cycles 0, e.hom ≫ B.iCycles 0 = i := by
  let a : A ⟶ B.cycles 0 := B.liftCycles i 1 (by simp) h.zero
  have ha : a ≫ B.iCycles 0 = i := B.liftCycles_i ..
  let b : B.cycles 0 ⟶ A := h.lift _ (B.iCycles_d 0 1)
  have hb : b ≫ i = B.iCycles 0 := h.lift_f ..
  exact ⟨{
    hom := a
    inv := b
    hom_inv_id := by rw [← cancel_mono i, assoc, hb, ha, id_comp]
    inv_hom_id := by rw [← cancel_mono (B.iCycles 0), assoc, ha, hb, id_comp]
  }, ha⟩

omit [Preadditive C] in
lemma complexH_zero_iso (K : C ⥤ CochainComplex D ℕ) (F : C ⥤ D)
    (i : ∀ A, F.obj A ⟶ (K.obj A).X 0)
    (nat : ∀ {A B} (f : A ⟶ B), F.map f ≫ i B = i A ≫ (K.map f).f 0)
    (hi : ∀ A, Mono (i A)) (h : ∀ A, ExactPair (i A) ((K.obj A).d 0 1)) :
    Nonempty (F ≅ complexH K 0) := by
  choose e he using fun A => kernel_iso_cycles (i A) (hi A) (h A)
  refine ⟨NatIso.ofComponents (fun A => e A ≪≫ (K.obj A).isoHomologyπ₀) ?_⟩
  intro A B f
  have w : F.map f ≫ (e B).hom = (e A).hom ≫ cyclesMap (K.map f) 0 := by
    rw [← cancel_mono ((K.obj B).iCycles 0), assoc, he, assoc, cyclesMap_i, ← assoc, he, nat]
  change F.map f ≫ (e B).hom ≫ (K.obj B).homologyπ 0 =
    ((e A).hom ≫ (K.obj A).homologyπ 0) ≫ homologyMap (K.map f) 0
  rw [assoc, homologyπ_naturality, ← assoc, w, assoc]

end

/-!
## Obtaining long exact sequences from rows

Start with an augmented complex of functors `J₀ → J₁ → J₂ → …`. Assume all
positive terms are exact functors, and `J₀` is a kernel of `J₁ → J₂`. The
homology *forgetting* the augmentation `J₀` gives a δ-functor `H` with
`J₀ ≅ H⁰`. Of course the higher `H` vanish where the rows are exact.
-/

section

open HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian D]
  (J : ℕ → C ⥤ D)
  (d : ∀ n, J n ⟶ J (n+1))
  (sq : ∀ n A, (d n).app A ≫ (d (n+1)).app A = 0)

private def row (A : C) : CochainComplex D ℕ :=
  CochainComplex.of (fun n => (J (n+1)).obj A) (fun n => (d (n+1)).app A)
    (fun n => sq (n+1) A)

private lemma row_d (A : C) (n : ℕ) :
    (row J d sq A).d n (n+1) = (d (n+1)).app A :=
  CochainComplex.of_d (fun n => (J (n+1)).obj A) (fun n => (d (n+1)).app A) n

private def rows : C ⥤ CochainComplex D ℕ where
  obj := row J d sq
  map f := CochainComplex.ofHom (fun n => (J (n+1)).map f) (fun n => by
    rw [row_d, row_d]
    exact (d _).naturality f)
  map_id A := by ext n; exact (J _).map_id A
  map_comp f g := by ext n; exact (J _).map_comp f g

private lemma row_acyclic (A : C) (n : ℕ)
    (h : ExactPair ((d (n+1)).app A) ((d (n+1+1)).app A)) :
    IsZero ((row J d sq A).homology (n+1)) := by
  let K := row J d sq A
  have e : ExactPair (K.d n (n+1)) (K.d (n+1) (n+1+1)) := by
    dsimp only [K]
    rw [row_d, row_d]
    exact h
  have e' : K.ExactAt (n+1) :=
    (K.exactAt_iff' n _ (n+1+1) (by simp) (by simp)).mpr e.exact
  exact e'.isZero_homology

variable [Preadditive C]

include sq in
public theorem LES.exists_of_rows (ha : ∀ n, (J (n+1)).Additive)
    (he : ∀ n {A B C₀} {f : A ⟶ B} {g : B ⟶ C₀}, SEPair f g →
      SEPair ((J (n+1)).map f) ((J (n+1)).map g))
    (hm : ∀ A, Mono ((d 0).app A))
    (hk : ∀ A, ExactPair ((d 0).app A) ((d 1).app A)) :
    ∃ H, LES H ∧ Nonempty (J 0 ≅ H 0) ∧
      ∀ A n, ExactPair ((d (n+1)).app A) ((d (n+1+1)).app A) →
        IsZero ((H (n+1)).obj A) := by
  have : (rows J d sq).Additive := by
    constructor
    intro A B f g
    ext n
    have := ha n
    change (J (n+1)).map (f+g) = (J (n+1)).map f + (J (n+1)).map g
    exact (J (n+1)).map_add
  refine ⟨complexH (rows J d sq), LES.of_complex _ (fun s n => he n s), ?_,
    row_acyclic J d sq⟩
  apply complexH_zero_iso _ _ (fun A => (d 0).app A)
    (fun f => (d 0).naturality f) hm
  intro A
  change ExactPair _ ((row J d sq A).d 0 (0+1))
  rw [row_d]
  exact hk A

end

/-! ## Bar construction -/

open CategoryTheory.Category

variable {C D : Type*} [Category* C] [Category* D]
  (T : C ⥤ C)

-- Spell out the iteration so successor components reduce easily.
private abbrev W : ℕ → C ⥤ C :=
  Nat.rec (motive := fun _ => C ⥤ C)
    {
      obj := fun A => A
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
    }
    (fun _ V => {
      obj := fun A => T.obj (V.obj A)
      map := fun f => T.map (V.map f)
      map_id := fun _ => by rw [V.map_id, T.map_id]
      map_comp := fun _ _ => by rw [V.map_comp, T.map_comp]
    })

variable [Abelian C] (η : ∀ A, A ⟶ T.obj A)

private def d (A : C) : ∀ n, (W T n).obj A ⟶ (W T (n+1)).obj A
  | 0 => η A
  | n+1 => η _ - T.map (d A n)

variable (nat : ∀ {A B} (f : A ⟶ B), f ≫ η B = η A ≫ T.map f)

include nat in
private lemma d_nat {A B} (f : A ⟶ B) (n : ℕ) :
    (W T n).map f ≫ d T η B n = d T η A n ≫ (W T (n+1)).map f := by
  induction n with
  | zero => exact nat f
  | succ n ih =>
    change T.map ((W T n).map f) ≫ (η _ - T.map (d T η B n)) =
      (η _ - T.map (d T η A n)) ≫ T.map ((W T (n+1)).map f)
    rw [Preadditive.comp_sub, Preadditive.sub_comp, nat,
      ← T.map_comp, ih, T.map_comp]

variable [T.Additive]

include nat in
private lemma d_sq (A : C) (n : ℕ) : d T η A n ≫ d T η A (n+1) = 0 := by
  induction n with
  | zero =>
    change η A ≫ (η _ - T.map (η A)) = 0
    rw [Preadditive.comp_sub, nat, sub_self]
  | succ n ih =>
    change d T η A (n+1) ≫ (η _ - T.map (d T η A (n+1))) = 0
    rw [Preadditive.comp_sub, nat]
    change η _ ≫ T.map (d T η A (n+1)) -
      (η _ - T.map (d T η A n)) ≫ T.map (d T η A (n+1)) = 0
    rw [Preadditive.sub_comp, ← T.map_comp, ih, T.map_zero, sub_zero, sub_self]

include nat in
private lemma d_exact (hm : ∀ A, Mono (η A)) (A : C) :
    ExactPair (η A) (d T η A 1) := by
  apply ExactPair.of_kernel_condition (d_sq T η nat A 0)
  let p := cokernel.π (η A)
  have w : d T η A 1 ≫ T.map p = p ≫ η _ := by
    change (η _ - T.map (η A)) ≫ T.map p = _
    rw [Preadditive.sub_comp, ← T.map_comp, cokernel.condition, T.map_zero, sub_zero, nat]
  change kernel.ι (d T η A 1) ≫ p = 0
  rw [← cancel_mono (η _), assoc, ← w, kernel.condition_assoc, zero_comp, zero_comp]

section

variable {A : C} (s : T.obj A ⟶ A)

private def contra : ∀ n, (W T (n+1)).obj A ⟶ (W T n).obj A
  | 0 => s
  | n+1 => -T.map (contra n)

include nat

omit [T.Additive] in
private lemma contra_step (n : ℕ) :
    d T η A (n+1) ≫ contra T s (n+1) =
      T.map (d T η A n ≫ contra T s n) - contra T s n ≫ η _ := by
  change (η _ - T.map (d T η A n)) ≫ (-T.map (contra T s n)) = _
  rw [Preadditive.comp_neg, Preadditive.sub_comp, neg_sub, nat, T.map_comp]

private lemma contra_id (hs : η A ≫ s = 𝟙 A) (n : ℕ) :
    d T η A (n+1) ≫ contra T s (n+1) + contra T s n ≫ d T η A n = 𝟙 _ := by
  induction n with
  | zero =>
    rw [contra_step T η nat]
    change T.map (η A ≫ s) - s ≫ η A + s ≫ η A = 𝟙 (T.obj A)
    rw [sub_add_cancel, hs, T.map_id]
  | succ n ih =>
    rw [contra_step T η nat]
    have w : contra T s (n+1) ≫ d T η A (n+1) =
        contra T s (n+1) ≫ η _ + T.map (contra T s n ≫ d T η A n) := by
      change (-T.map (contra T s n)) ≫ (η _ - T.map (d T η A n)) = _
      rw [Preadditive.comp_sub, Preadditive.neg_comp _ (T.map _),
        sub_neg_eq_add, T.map_comp]
      rfl
    rw [w, ← add_assoc, sub_add_cancel, ← T.map_add, ih, T.map_id]

end

variable [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

include nat in
/-- Bar construction of a δ-functor. -/
public theorem LES.bar (hm : ∀ A, Mono (η A))
    (te : ∀ {A B C₀} {f : A ⟶ B} {g : B ⟶ C₀}, SEPair f g → SEPair (T.map f) (T.map g))
    (tf : ∀ {A B C₀} {f : A ⟶ B} {g : B ⟶ C₀}, SEPair f g →
      SEPair (F.map (T.map f)) (F.map (T.map g))) :
    ∃ H, LES H ∧ Nonempty (F ≅ H 0) ∧
      ∀ A (s : T.obj A ⟶ A), η A ≫ s = 𝟙 A → ∀ n, IsZero ((H (n+1)).obj A) := by
  let J (n) := W T n ⋙ F
  let diff (n) : J n ⟶ J (n+1) := {
    app A := F.map (d T η A n)
    naturality A B f := by
      change F.map ((W T n).map f) ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp, d_nat T η nat]
  }
  have sq (n) (A) : (diff n).app A ≫ (diff (n+1)).app A = 0 := by
    change F.map _ ≫ F.map _ = 0
    rw [← F.map_comp, d_sq T η nat, F.map_zero]
  have wa (n) : (W T n).Additive := by
    induction n with
    | zero =>
      change (𝟭 C).Additive
      infer_instance
    | succ n ih =>
      change (W T n ⋙ T).Additive
      infer_instance
  have we {A B C₀} {f : A ⟶ B} {g : B ⟶ C₀} (h : SEPair f g) (n) :
      SEPair ((W T n).map f) ((W T n).map g) := by
    induction n with
    | zero => exact h
    | succ n ih => exact te ih
  obtain ⟨H, les, zero, vanish⟩ := LES.exists_of_rows J diff sq
    (fun _ => by unfold J; infer_instance)
    (fun n => fun h => tf (we h n))
    (fun A => by change Mono (F.map (η A)); infer_instance)
    (fun A => (d_exact T η nat hm A).map_left_exact F (hm A))
  refine ⟨H, les, zero, fun A s hs n => vanish A n ?_⟩
  change ExactPair (F.map (d T η A (n+1))) (F.map (d T η A (n+1+1)))
  refine ExactPair.of_contract (sq (n+1) A)
    (F.map (contra T s (n+1))) (F.map (contra T s (n+1+1))) ?_
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, contra_id T η nat s hs, F.map_id]

end OAI.NumberTheory.Langlands.AG
