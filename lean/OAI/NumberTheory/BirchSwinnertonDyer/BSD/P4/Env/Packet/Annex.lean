module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Packet.Trial


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BSD.SharedCat StdD
open scoped ZeroObject

namespace BSD.P4.Env.Packet

variable {A : Type*} [Category* A] [Abelian A]
  {X J : CochainComplex A ℤ}

lemma accurate_of_terms {f : X ⟶ J} {n : ℤ} (h : ∀ i ≤ n, IsIso (f.f i)) :
    Accurate n (locD.map f) := by
  constructor <;> intro i hi <;> rw [coh_map] <;>
    let φ := (shortComplexFunctor A (.up ℤ) i).map f
  all_goals
    have : IsIso φ.τ₁ := h _ (by simp; omega)
    have : IsIso φ.τ₂ := h _ (by omega)
  · have : IsIso φ.τ₃ := h _ (by simp; omega)
    exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono φ
  · exact ShortComplex.mono_homologyMap_of_mono_opcyclesMap φ

namespace Annex

open mappingFiber Preadditive

variable {n : ℤ} {f : X ⟶ J} {T : A}

-- New degree is n+1.
variable (g : (mappingFiber f).opcycles (n+1) ⟶ T)

/-- Row on Vⁿ⁺¹. -/
def row := (mappingFiber f).pOpcycles (n+1) ≫ g

/-- New comparison component. -/
def left := inl f (n+1) ≫ row g

/-- New differential component. -/
def right := -(inr f (n+1) n rfl ≫ row g)

-- Composing with d on each summand.
@[reassoc]
lemma right_eq : f.f n ≫ right g = X.d n (n+1) ≫ left g := by
  rw [right, left, comp_neg, neg_eq_iff_add_eq_zero]
  rw [← assoc, ← assoc (X.d ..), ← add_comp, add_comm (_ ≫ _), ← inl_d]
  simp [row]

lemma right_sq (i : ℤ) (e : i + 1 = n) : J.d i n ≫ right g = 0 := by
  rw [right, comp_neg, ← assoc, ← neg_comp, ← inr_d f n _ _ rfl e]
  simp [row]

/-- Classifying map for the attachment. -/
def clasp : J ⟶ (single _ _ n).obj T :=
  mkHomToSingle (right g) (right_sq g)

/-- New complex. -/
abbrev patch := mappingFiber (clasp g)

def insert (i j : ℤ) (h : j+1 = i) :
    X.X i ⟶ ((single _ (.up ℤ) n).obj T).X j :=
  if e : j = n then
    eqToHom (congrArg X.X (by omega)) ≫ left g ≫
    (singleObjXSelf (.up ℤ) n T).inv ≫ eqToHom (by rw [e])
  else 0

/-- Comparison with patch. -/
def next : X ⟶ patch g :=
  mappingFiber.lift _ f (insert g) (by
    intro i k j hik hji
    by_cases hi : i = n
    · subst hi
      subst k
      simp [clasp, mkHomToSingle_f, insert, right_eq_assoc]
    exact (isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _)

abbrev proj : patch g ⟶ J := π (clasp g)

lemma square : next g ≫ proj g = f := lift_π ..

lemma proj_iso (i : ℤ) (hi : i ≠ n+1) : IsIso ((proj g).f i) :=
  iso_fst _ i (i-1) (by omega) (isZero_single_obj_X _ _ _ _ (by omega))

/-- Extract the new term. -/
abbrev top : (patch g).X (n+1) ⟶ T :=
  snd (clasp g) (n+1) n rfl ≫ (singleObjXSelf (.up ℤ) n T).hom

lemma top_iso (z : IsZero (J.X (n+1))) : IsIso (top g) := by
  have := iso_snd (clasp g) _ n rfl z
  unfold top
  infer_instance

lemma next_top : (next g).f (n+1) ≫ top g = left g := by
  simp [next, top, insert]

lemma d_top : (patch g).d n (n+1) ≫ top g = (proj g).f n ≫ right g := by
  rw [top, d_snd_assoc _ n _ (n-1) _ (by omega)]
  rw [sub_comp]
  simp [proj, clasp, mkHomToSingle_f]

abbrev move : mappingFiber (next g) ⟶ mappingFiber f :=
  mappingFiber.map _ _ (𝟙 _) (proj g) (by rw [id_comp, square])

lemma move_accurate : Accurate (n+1) (locD.map (move g)) := by
  -- Isomorphism on terms through n+1.
  refine accurate_of_terms fun i hi => ?_
  have := proj_iso g (i-1) (by omega)
  rw [move, map_f_eq _ _ _ _ _ i (i-1) (by omega), id_f]
  have : IsIso (biprod.map (𝟙 (X.X i)) ((proj g).f (i-1))) :=
    inferInstanceAs (IsIso (biprod.mapIso (Iso.refl _) (asIso ((proj g).f _))).hom)
  infer_instance

/-- New component of fiber differential is given by row. -/
lemma component :
    (move g).f (n+1) ≫ row g =
    (mappingFiber (next g)).d (n+1) (n+1+1) ≫
      snd (next g) _ _ rfl ≫ top g := by
  rw [d_snd_assoc _ _ _ n _ rfl, sub_comp, assoc, assoc, next_top, d_top]
  conv_lhs =>
    rhs
    rw [← id_comp (row g), ← total f (n+1) n rfl]
  simp [move, left, right]

lemma move_kills :
    homologyMap (move g) (n+1) ≫ (mappingFiber f).homologyι (n+1) ≫ g = 0 := by
  rw [homologyι_naturality_assoc, ← cancel_epi ((mappingFiber (next g)).homologyπ (n+1)),
    homology_π_ι_assoc, p_opcyclesMap_assoc, ← row, component,
    iCycles_d_assoc, comp_zero, zero_comp]

/-- Attaching improves accuracy of the approximation. -/
lemma accurate (h : Accurate n (locD.map f))
    (hg : Mono ((mappingFiber f).homologyι (n+1) ≫ g)) :
    Accurate (n+1) (locD.map (next g)) := by
  rw [Accurate.iff_blank] at h ⊢
  intro i hi
  -- Cohomology maps mono.
  have := (move_accurate g).mono_map i hi
  obtain hl|rfl := hi.lt_or_eq
  · -- lower: still zero
    exact IsZero.of_mono (homologyMap (move g) i) (h i (by omega))
  · -- at new degree: maps to zero by construction
    exact IsZero.of_mono_eq_zero _ (move_kills g)

end Annex

/-! ## The inductive step -/

variable {n b : ℤ}

section
variable {C : Type*} [Category* C] [HasZeroMorphisms C] {K : CochainComplex C ℤ}

/-- K concentrated in [b,n], with prescribed terms. -/
structure Cut (bal : C → Prop) (b n : ℤ) (K : CochainComplex C ℤ) : Prop where
  terms (i) (l : b ≤ i) (h : i ≤ n) : bal (K.X i)
  lo (i : ℤ) (h : i < b) : IsZero (K.X i)
  hi (i : ℤ) (h : n < i) : IsZero (K.X i)

lemma Cut.out {bal : C → Prop} (h : Cut bal b n K) (i : ℤ) (hi : ¬ (b ≤ i ∧ i ≤ n)) :
    IsZero (K.X i) :=
  (lt_or_ge i b).elim (h.lo i) (fun _ => h.hi i (by omega))

lemma Cut.all {bal : C → Prop} (h : Cut bal b n K) {P : C → Prop}
    (in_range : ∀ ⦃x⦄, bal x → P x)
    (zero : ∀ ⦃x⦄, IsZero x → P x)
    (i : ℤ) : P (K.X i) := by
  by_cases hi : b ≤ i ∧ i ≤ n
  · exact in_range (h.terms i hi.1 hi.2)
  exact zero (h.out i hi)

end

/-- Projection to previous stage (quotient deleting the new term). -/
def Trim (n : ℤ) (p : X ⟶ J) : Prop := ∀ i ≤ n, IsIso (p.f i)

variable (A) (B : Type*) [Category* B] [Abelian B]

/-- Prescribed targets; tests to use; embedding property under these tests.
In the application, built via separation and effacement. -/
structure Supply where
  bal : A → Prop
  iso : ∀ {Y Z}, (Y ≅ Z) → bal Z → bal Y
  useTest : Trial A B → Prop
  goodZero : ∀ {t}, useTest t → ∀ ⦃Y⦄, IsZero Y → t.Good Y
  good : ∀ {t}, useTest t → ∀ ⦃Y⦄, bal Y → t.Good Y
  find : ∀ {D Y} (i : D ⟶ Y) [Mono i],
    (∀ t, useTest t → Mono (t.f.app D)) →
    ∃ T, bal T ∧ ∃ g : Y ⟶ T, Mono (i ≫ g)

variable {A B}

lemma through_of_blank (x : locD.obj X ⟶ locD.obj J)
    (hx : Blank X n) (hj : IsZero J) :
    Through n x := fun i hi =>
  (hx i hi).isIso ((homologyFunctor _ _ i).map_isZero hj) _

namespace Supply

variable (s : Supply A B)

def Pass (X : CochainComplex A ℤ) (n : ℤ) : Prop :=
  ∀ t, s.useTest t → t.Pass X n

lemma cut_zero (h : n < b) : Cut s.bal b n 0 := by
  have z := fun i : ℤ => (eval A (.up ℤ) i).map_isZero (isZero_zero _)
  exact ⟨fun _ _ _ => by omega, fun i _ => z i, fun i _ => z i⟩

/-- Embedding forced at the lowest degree; extend across opcycles. -/
lemma extract (h : s.Pass X n) (hx : Blank X (n-1)) :
    ∃ T, s.bal T ∧ ∃ g : X.opcycles n ⟶ T, Mono (X.homologyι n ≫ g) :=
  s.find _ fun t ht => t.detect (h t ht) hx

open Annex in
lemma cut_patch {f : X ⟶ J} (hj : Cut s.bal b n J) (hb : b ≤ n+1)
    {T : A} (g : (mappingFiber f).opcycles (n+1) ⟶ T) (ht : s.bal T) :
    Cut s.bal b (n+1) (patch g) := by
  constructor
  · intro i hi₁ hi₂
    by_cases hi : i = n+1
    · subst i
      have := top_iso g (hj.hi _ (by omega))
      exact s.iso (asIso (top g)) ht
    have := proj_iso g i hi
    exact s.iso (asIso ((proj g).f i)) (hj.terms i hi₁ (by omega))
  · intro i hi
    have := proj_iso g i (by omega)
    exact (hj.lo i hi).of_iso (asIso ((proj g).f i))
  · intro i hi
    have := proj_iso g i (by omega)
    exact (hj.hi i (by omega)).of_iso (asIso ((proj g).f i))

lemma step (f : X ⟶ J) (hj : Cut s.bal b n J) (hb : b ≤ n+1)
    (hf : Accurate n (locD.map f)) (hx : s.Pass X (n+1)) :
    ∃ J', Cut s.bal b (n+1) J' ∧ ∃ (p : J' ⟶ J), Trim n p ∧
      ∃ f' : X ⟶ J', Accurate (n+1) (locD.map f') ∧ f' ≫ p = f := by
  have hv : s.Pass (mappingFiber f) (n+1) :=
    fun t ht => t.pass_fiber f (hx t ht) (hj.all (P := t.Good) (s.good ht) (s.goodZero ht))
  obtain ⟨T, ht, g, hg⟩ := s.extract hv (by simpa using Accurate.iff_blank.mp hf)
  exact ⟨_, s.cut_patch hj hb g ht, _, fun i hi => Annex.proj_iso g i (by omega),
    _, Annex.accurate g hf hg, Annex.square g⟩

/-- Approximation in the base category. -/
lemma finite (hb : b-1 ≤ n)
    (hx : Blank X (b-1)) (hp : s.Pass X n) :
    ∃ J, Cut s.bal b n J ∧ ∃ f : X ⟶ J, Accurate n (locD.map f) := by
  induction n, hb using Int.leInduction with
  | base =>
    exact ⟨_, s.cut_zero (by omega), 0, (through_of_blank _ hx (isZero_zero _)).accurate⟩
  | succ n hn ih =>
    obtain ⟨J, hj, f, hf⟩ := ih (fun t ht => Blank.weaken (hp t ht) (by omega))
    obtain ⟨J', hj', _, _, f', hf', _⟩ := s.step f hj (by omega) hf hp
    exact ⟨_, hj', f', hf'⟩

end Supply

end BSD.P4.Env.Packet

end OAI.NumberTheory.BirchSwinnertonDyer
