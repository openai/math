module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Brutal
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Stepping off a column

For the total of a bounded below bicomplex with hull [a,b] horizontally:
dévissage to its shifted columns, functorial on maps. Used for cohomology
finiteness and Euler, and to propagate the comparison range.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D : Type*} [Category* D] [Abelian D]
  {K L : Bichain D} [K.Lower] [L.Lower]
  {a b : ℤ}

def Hull (K : Bichain D) (a b : ℤ) : Prop :=
  ∀ i, i < a ∨ b < i → IsZero (K.X i)

namespace Hull

variable (h : Hull K a b) (k : Hull L a b)

/-- Projection to the first column. -/
def proj : K.tot ⟶ (K.X a)⟦-a⟧ where
  f n := K.π a (n + -a) n (by omega)
  comm' := by
    intro n m hr
    cases hr
    have z := (h (a-1) (.inl (by omega))).eq_of_src (K.d (a-1) a) 0
    change K.π _ _ _ _ ≫ (((-a).negOnePow : ℤ) • ((K.X a).d _ _)) =
      K.tot.d n _ ≫ K.π _ _ _ _
    rw [K.d_π' _ _ _ _ (sub_add_cancel a 1) (show (n + -a) + 1 = n+1 + -a by omega) rfl,
      z, zero_f, comp_zero, zero_add, Int.negOnePow_neg, Preadditive.comp_zsmul]

lemma proj_nat (f : K ⟶ L) :
    Bichain.map f ≫ k.proj = h.proj ≫ (f.f a)⟦-a⟧' :=
  hom_ext _ _ fun n ↦ Bichain.map_π f a (n + -a) n (by omega)

def tail (K : Bichain D) (a : ℤ) : Bichain D := brutalGE K (a+1)

def into : tail K a ⟶ K := ιBrutalGE K (a+1)

section
omit [K.Lower]
lemma tail_zero (i : ℤ) (hi : i < a+1) : IsZero ((tail K a).X i) :=
  isZero_brutal K (a+1 ≤ ·) i (not_le.mpr hi)

lemma iso_into (i : ℤ) (hi : a+1 ≤ i) :
    IsIso ((into (K := K) (a := a)).f i) :=
  isIso_ιBrutalGE_f K _ i hi

include h in
lemma tailHull : Hull (tail K a) (a+1) b := by
  intro i hi
  by_cases g : a+1 ≤ i
  · have := iso_into (K := K) i g
    exact (h i (by omega)).of_iso (asIso (into.f i))
  · exact tail_zero i (by omega)

end

instance : (tail K a).Lower := by
  obtain ⟨c,d,e⟩ := Bichain.Lower.bound (K := K)
  refine ⟨⟨c,d,fun i j g ↦ ?_⟩⟩
  by_cases hi : a+1 ≤ i
  · have := iso_into (K := K) i hi
    exact (e i j g).of_iso ((eval _ _ j).mapIso (asIso (into.f i)))
  · exact (eval _ _ j).map_isZero (tail_zero i (by omega))

/-- The step short exact sequence. -/
lemma ses :
    IsSES (Bichain.map (into (K := K) (a := a))) h.proj := by
  apply IsSES.of_f
  intro n
  have eqn : a + (n + -a) = n := by omega
  let u : tail K a ⟶ K := into
  change IsSES ((Bichain.map u).f n) (K.π _ _ _ eqn)
  have z : (Bichain.map u).f n ≫ K.π _ _ _ eqn = 0 := by
    rw [Bichain.map_π, (tail_zero (K := K) a (by omega)).eq_of_src (u.f a) 0,
      zero_f, comp_zero]
  refine ⟨⟨z, ?_⟩, ?_, epi_of_epi_fac (K.ι_π _ _ _ eqn)⟩
  · rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
    suffices ∀ {X Y} (f : X ⟶ K.tot.X n) (g : K.tot.X n ⟶ Y),
        f ≫ K.π _ _ _ eqn = 0 → (Bichain.map u).f n ≫ g = 0 → f ≫ g = 0 from
      this _ _ (kernel.condition _) (cokernel.condition _)
    intro X Y f g hf hg
    suffices g = K.π _ _ _ eqn ≫ K.ι _ _ _ eqn ≫ g by
      rw [this, ← Category.assoc, hf, zero_comp]
    apply K.ι_ext
    intro i j hij
    by_cases hi : i = a
    · have : j = n + -a := by omega
      subst i j
      simp
    rw [K.ι_π_ne_assoc _ _ _ _ _ hi, zero_comp]
    by_cases gi : a+1 ≤ i
    · have : IsIso (u.f i) := iso_into i gi
      rw [← cancel_epi ((u.f i).f j), ← Bichain.ι_map_assoc, hg, comp_zero, comp_zero]
    · exact ((eval _ _ j).map_isZero (h i (by omega))).eq_of_src ..
  · rw [Bichain.map_eq_diag]
    refine Parts.diag_mono _ _ _ ?_
    rintro ⟨⟨i,j⟩,_⟩
    have : Mono (u.f i) :=
      inferInstanceAs (Mono ((ιBrutalGE K (a+1)).f i))
    exact inferInstanceAs (Mono ((u.f i).f j))

include h in
lemma tiny (hab : b < a) : IsZero K.tot := by
  apply (IsZero.iff_id_eq_zero _).mpr
  ext n
  exact ((K.parts n).isZero_iff.mpr (fun x ↦
    (eval _ _ x.1.2).map_isZero (h _ (by omega)))).eq_of_src ..

end Hull

/-- Conditions on an arrow stable under extensions. -/
structure Extension {C : Type*} [Category* C] [Abelian C]
    (P : ∀ ⦃X X' : C⦄, (X ⟶ X') → Prop) : Prop where
  zero {X X' : C} (f : X ⟶ X') (hx : IsZero X) (hx' : IsZero X') : P f
  step {X Y Z X' Y' Z' : C} {i : X ⟶ Y} {p : Y ⟶ Z} {j : X' ⟶ Y'} {q : Y' ⟶ Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} (s : IsSES i p) (s' : IsSES j q)
    (a : f ≫ j = i ≫ g) (b : g ≫ q = p ≫ h) (hf : P f) (hh : P h) : P g

namespace Extension

open ZeroObject

lemma iso {C : Type*} [Category* C] [Abelian C]
    {P : ∀ ⦃X X' : C⦄, (X ⟶ X') → Prop} (e : Extension P)
    {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (u : Y ⟶ X) (v : Y' ⟶ X') [IsIso u] [IsIso v]
    (w : g ≫ v = u ≫ f) (hf : P f) : P g := by
  have h {A B : C} (a : A ⟶ B) [IsIso a] : IsSES (0 : 0 ⟶ A) a :=
    ⟨⟨zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono a))⟩,
      (isZero_zero _).mono _, inferInstance⟩
  exact e.step (h u) (h v) (by simp) w (e.zero 0 (isZero_zero _) (isZero_zero _)) hf

open Hull

/-- Column dévissage, on arrows. -/
theorem total {P : ∀ ⦃X X' : CochainComplex D ℤ⦄, (X ⟶ X') → Prop} (e : Extension P)
    (h : Hull K a b) (k : Hull L a b) (f : K ⟶ L)
    (col : ∀ i, a ≤ i → i ≤ b → P ((f.f i)⟦-i⟧')) : P (Bichain.map f) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b-a).toNat + 1, by omega⟩
  induction n generalizing K L a with
  | zero => exact e.zero _ (h.tiny (by omega)) (k.tiny (by omega))
  | succ n ih =>
    rcases lt_or_ge b a with hab|hab
    · exact e.zero _ (h.tiny hab) (k.tiny hab)
    let g : tail K a ⟶ tail L a := brutalMap _ f
    have w : g ≫ into = into ≫ f := brutalMap_ιBrutalGE (a+1) f
    refine e.step (f := Bichain.map g) h.ses k.ses
      (by rw [← Bichain.map_comp, ← Bichain.map_comp, w]) (h.proj_nat k f) ?_ (col a le_rfl hab)
    refine ih h.tailHull k.tailHull g ?_ (by omega)
    intro i hi hb
    have := iso_into (K := K) i hi
    have := iso_into (K := L) i hi
    refine e.iso ((into.f i)⟦-i⟧') ((into.f i)⟦-i⟧') ?_ (col i (by omega) hb)
    rw [← Functor.map_comp, ← Functor.map_comp, ← comp_f, ← comp_f, w]

end Extension

/-- Column dévissage, on objects. -/
theorem of_columns {P : CochainComplex D ℤ → Prop}
    (zero : ∀ ⦃X⦄, IsZero X → P X)
    (ext : ∀ ⦃X Y Z⦄ ⦃i : X ⟶ Y⦄ ⦃p : Y ⟶ Z⦄, IsSES i p → P X → P Z → P Y)
    (h : Hull K a b)
    (col : ∀ i, a ≤ i → i ≤ b → P ((K.X i)⟦-i⟧)) : P K.tot := by
  have e : Extension (fun ⦃X _⦄ _ ↦ P X) :=
    ⟨fun _ hh _ ↦ zero hh, fun s _ _ _ ↦ ext s⟩
  exact e.total h h (𝟙 K) col

variable {X Y Z : CochainComplex D ℤ} {r : ℤ}

/-- Cohomology of a column in degree i placed in the total complex. -/
def columnH (X : CochainComplex D ℤ) (i j : ℤ) :
    (X⟦-i⟧).homology j ≅ X.homology (j-i) :=
  (CochainComplex.ShiftSequence.shiftIso D (-i) j _ (show -i+j=j-i by omega)).app X

lemma columnH_nat (f : X ⟶ Y) (i j : ℤ) :
    homologyMap (f⟦-i⟧') j ≫ (columnH Y i j).hom =
      (columnH X i j).hom ≫ homologyMap f (j-i) :=
  (CochainComplex.ShiftSequence.shiftIso D (-i) j _ (show -i+j=j-i by omega)).hom.naturality f

/-- Comparison depth: iso on cohomology below r, mono in degree r. -/
structure Depth (r : ℤ) (f : X ⟶ Y) : Prop where
  mono (j : ℤ) (hj : j ≤ r) : Mono (homologyMap f j)
  epi (j : ℤ) (hj : j < r) : Epi (homologyMap f j)

namespace Depth

variable {f : X ⟶ Y}

lemma iso (h : Depth r f) (j : ℤ) (hj : j < r) : IsIso (homologyMap f j) :=
  have := h.mono j hj.le
  have := h.epi j hj
  isIso_of_mono_of_epi _

lemma quasi (r : ℤ) (f : X ⟶ Y) [QuasiIso f] : Depth r f :=
  ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩

lemma comp {g : Y ⟶ Z} (hf : Depth r f) (hg : Depth r g) : Depth r (f ≫ g) where
  mono j hj := by
    have := hf.mono j hj
    have := hg.mono j hj
    rw [homologyMap_comp]
    infer_instance
  epi j hj := by
    have := hf.epi j hj
    have := hg.epi j hj
    rw [homologyMap_comp]
    infer_instance

lemma shift (h : Depth r f) (i : ℤ) (hi : a ≤ i) : Depth (a+r) (f⟦-i⟧') where
  mono j hj := by
    have := h.mono (j-i) (by omega)
    rw [(columnH Y i j).eq_comp_inv.mpr (columnH_nat f i j)]
    infer_instance
  epi j hj := by
    have := h.epi (j-i) (by omega)
    rw [(columnH Y i j).eq_comp_inv.mpr (columnH_nat f i j)]
    infer_instance

/-- Dévissage for the comparison window. -/
theorem total (h : Hull K a b) (k : Hull L a b) (f : K ⟶ L) (c : ∀ i, Depth r (f.f i)) :
    Depth (a+r) (Bichain.map f) := by
  have e : Extension (fun ⦃X X' : CochainComplex D ℤ⦄ g ↦ Depth (a+r) (g : X ⟶ X')) := by
    refine ⟨fun _ hx hx' ↦ ⟨fun j _ ↦ ((homologyFunctor _ _ j).map_isZero hx).mono _,
      fun j _ ↦ ((homologyFunctor _ _ j).map_isZero hx').epi _⟩, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ s t i p x z
    have w := s.ladder t _ _ _ i p
    exact ⟨fun j hj ↦ w.mono₂ j (z.epi _ (by omega)) (x.mono _ hj) (z.mono _ hj),
      fun j hj ↦ w.epi₂ j (x.epi _ hj) (z.epi _ hj) (x.mono _ (by omega))⟩
  exact e.total h k f (fun i hi _ ↦ (c i).shift i hi)

end Depth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
