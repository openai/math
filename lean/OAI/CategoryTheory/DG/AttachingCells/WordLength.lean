import OAI.CategoryTheory.FilteredDG.FilteredCells
import OAI.CategoryTheory.FilteredDG.WeakEquivalences

/-!
The number of newly attached arrows filters each hom complex. Its graded pieces control the effect
of a pushout on quasi-isomorphisms.
-/

/-! ## Word-length filtration -/

namespace OAI.CategoryTheory.DG.AttachingCells

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open FilteredDG

set_option backward.isDefEq.respectTransparency false

variable {A : DG.DGCat}

namespace Length

lemma mem_zeroWeight (X : Cochain) (x : X) : x ∈ eigenspace (𝟙 X) 0 := by
  rw [mem_eigenspace, eigenvalue_zero, one_smul]; rfl

abbrev trivialFiltration (X : Cochain) : WeightFiltration X where
  weightOperator := 𝟙 X
  span := top_unique fun x _ => eigenspace_weightSpan 0 (mem_zeroWeight _ x)
  F _ := ⊤
  F_mono := fun _ _ _ => le_rfl
  exhaustive _ := ⟨0, trivial⟩
  stable _ _ _ _ := by trivial
  diff_mem _ := by intros; trivial
  weightOperator_mem _ := by intros; trivial

abbrev trivialFilteredCat (A : DG.DGCat) : FilteredCat GradingBounds.full where
  underlying := A
  filtration _ _ := trivialFiltration _
  weightOperator_comp := by intros; rfl
  weightOperator_unit _ := rfl
  comp_mem := by intros; trivial
  unit_mem _ := by trivial
  fits _ _ := ⟨fun _ h => (h (Set.mem_univ _)).elim, fun _ e => by cases e⟩

end Length

variable (C : AttachingCells A)

abbrev lengthWeight : FilteredCells (Length.trivialFilteredCat A) where
  toAttachingCells := C
  level _ := 1
  weight _ := 0
  boundary_mem _ := by trivial
  boundary_weight _ := Length.mem_zeroWeight ..

abbrev filtration (a b : A.Obj) : WeightFiltration (C.attach.homComplex a b) :=
  C.lengthWeight.filtration a b

abbrev LengthLE (a b : A.Obj) (n : ℕ) : C.attach.homComplex a b → Prop :=
  C.lengthWeight.GeneratedStage a b n

lemma lengthLE_includeHom {a b : A.Obj} (n : ℕ) (y) :
    C.LengthLE a b n (C.includeHom y) :=
  FilteredCells.GeneratedStage.of_base _ (by trivial)

lemma lengthLE_cons {a b : A.Obj} {n} (i) (y) {w}
    (h : C.LengthLE a (C.src i) n w) :
    C.LengthLE a b (n+1) (C.cons i y w) :=
  FilteredCells.GeneratedStage.cons (C := C.lengthWeight) (n := n+1) (y := y) i 0 n (by change 0+(1+n) ≤ n+1; omega) (by trivial) h

lemma lengthLE_step (a b : A.Obj) (n)
    (P : C.attach.homComplex a b → Prop)
    (old : ∀ y, P (C.includeHom y))
    (cons : ∀ m, n = m+1 → ∀ i y w, C.LengthLE a (C.src i) m w → P (C.cons i y w))
    (add : ∀ x y, C.LengthLE a b n x → C.LengthLE a b n y → P x → P y → P (x+y))
    (x) (h : C.LengthLE a b n x) : P x := by
  refine FilteredCells.GeneratedStage.step (C := C.lengthWeight) P (fun y _ => old y) ?_ add h
  intro i p q y w e _ hw
  change p + (1 + q) ≤ n at e
  exact cons (n-1) (by omega) i y w (FilteredCells.GeneratedStage.mono (show q ≤ n-1 by omega) hw)

lemma word_induction (a : A.Obj)
    (motive : ∀ b, C.attach.homComplex a b → Prop)
    (old : ∀ b y, motive b (C.includeHom y))
    (cons : ∀ b i y w, motive _ w → motive b (C.cons i y w))
    (add : ∀ b x y, motive b x → motive b y → motive b (x+y))
    (b x) : motive b x := by
  obtain ⟨n, h⟩ := C.lengthWeight.exhaustive a b x
  exact FilteredCells.GeneratedStage.rec (C := C.lengthWeight) (motive := fun b _ x _ => motive b x)
    (fun y _ => old _ y)
    (fun i _ _ _ _ _ _ _ ih => cons _ i _ _ ih)
    (fun _ _ ih jh => add _ _ _ ih jh) h

/-- Word primitive recursion. -/
lemma word_prim (R : A.Obj → Type)
    [∀ b, AddCommGroup (R b)] [∀ b, Module ℂ (R b)]
    (a : A.Obj)
    (f : ∀ b, A.homComplex a b →ₗ[ℂ] R b)
    (g : ∀ b i, A.homComplex (C.tgt i) b →ₗ[ℂ] C.attach.homComplex a (C.src i) →ₗ[ℂ] R b) :
    ∃ p : ∀ b, C.attach.homComplex a b →ₗ[ℂ] R b,
      (∀ b y, p b (C.includeHom y) = f b y) ∧
      (∀ b i y w, p b (C.cons i y w) = g b i y w) := by
  let S (b) := C.attach.homComplex a b × R b
  let stepper (b i) :
      A.homComplex (C.tgt i) b →ₗ[ℂ] S (C.src i) →ₗ[ℂ] S b := {
    toFun := fun y =>
      ((C.cons i y).prod (g b i y)).comp (LinearMap.fst ℂ _ _)
    map_add' := by intro _ _; rw [map_add,map_add]; rfl
    map_smul' := by intro _ _; rw [map_smul,map_smul]; rfl
  }
  obtain ⟨p, pf, pg⟩ := C.word_rec S a (fun b => C.includeHom.prod (f b)) stepper
  have fst (b x) : (p b x).1 = x := by
    induction b, x using C.word_induction a with
    | old => rw [pf]; rfl
    | cons b i y w ih =>
      rw [pg]; exact congrArg (C.cons i y) ih
    | add b x y ih jh =>
      rw [map_add]; exact congrArg₂ (· + ·) ih jh
  refine ⟨fun b => (LinearMap.snd ℂ _ _).comp (p b),
    fun b y => congrArg Prod.snd (pf b y), ?_⟩
  intro b i y w
  exact (congrArg Prod.snd (pg b i y w)).trans (congrArg (g b i y) (fst _ w))

end

/-! ## Graded pieces of the word-length filtration -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open FilteredDG

set_option backward.isDefEq.respectTransparency false

namespace Length

abbrev seed (k : Degree) : Morita.ShiftedRepresentable.lineComplex k := (1 : ℂ)

def send {k : Degree} {X : Cochain} (x : X) (hx : x ∈ X.G k) (d : X.d x = 0) :
    Morita.ShiftedRepresentable.lineComplex k ⟶ X where
  map := LinearMap.toSpanSingleton ℂ _ x
  preservesDegree := by
    intro i z hz
    by_cases h : i = k
    · subst i
      exact Submodule.smul_mem _ (show ℂ from z) hx
    · rw [Morita.ShiftedRepresentable.eq_zero_of_ne h hz, map_zero]; exact zero_mem _
  comm z := by
    change (LinearMap.toSpanSingleton ℂ _ x) 0 =
      X.d ((show ℂ from z) • x)
    rw [map_zero, map_smul, d, smul_zero]

end Length

variable {A : DG.DGCat} (C : AttachingCells A)

@[implicit_reducible]
def lengthGraded (a b : A.Obj) (n : ℕ) : Cochain :=
  (C.filtration a b).layer n

variable {a b : A.Obj}

def gradedClass (n : ℕ) (x : C.attach.homComplex a b) (hx : C.LengthLE a b n x) :
    C.lengthGraded a b n :=
  (C.filtration a b).quotientMap n ⟨x, hx⟩

lemma gradedClass_add (n) (x y : C.attach.homComplex a b) (hx hy h) :
    C.gradedClass n (x+y) h = C.gradedClass n x hx + C.gradedClass n y hy :=
  map_add ((C.filtration a b).quotientMap n) ⟨x, hx⟩ ⟨y, hy⟩

lemma gradedClass_surj {n} (z : C.lengthGraded a b n) :
    ∃ x hx, C.gradedClass n x hx = z := by
  obtain ⟨⟨x, hx⟩, e⟩ := ((C.filtration a b).lower n).range z
  exact ⟨x, hx, e⟩

lemma gradedClass_succ {n} (x : C.attach.homComplex a b) (hx) :
    C.gradedClass (n+1) x hx = 0 ↔ C.LengthLE a b n x :=
  ((C.filtration a b).lower _).projection_eq_zero

lemma gradedClass_zero (x : C.attach.homComplex a b) (hx) :
    C.gradedClass 0 x hx = 0 ↔ x = 0 :=
  ((C.filtration a b).lower 0).projection_eq_zero

def first (a b) : A.homComplex a b ⟶ C.lengthGraded a b 0 :=
  DGCat.Subcomplexes.into ((C.filtration a b).stage 0) (C.ι.map a b)
    (fun x => C.lengthLE_includeHom 0 x) ≫
  (C.filtration a b).quotientMap 0

lemma first_includeHom (x : A.homComplex a b) :
    C.first a b x = C.gradedClass 0 (C.includeHom x) (C.lengthLE_includeHom ..) := rfl

lemma includeHom_injective :
    Function.Injective (C.includeHom (a := a) (b := b)) := by
  obtain ⟨p, pf, _⟩ := C.word_rec (fun z => A.homComplex a z) a
    (fun _ => LinearMap.id) (fun _ _ => 0)
  exact Function.LeftInverse.injective (pf b)

lemma len_zero {x : C.attach.homComplex a b} (hx : C.LengthLE a b 0 x) :
    ∃ y : A.homComplex a b, C.includeHom y = x :=
  C.lengthLE_step a b 0 (fun x => ∃ y, C.includeHom y = x)
    (fun y => ⟨y, rfl⟩) (fun _ h => by omega)
    (by rintro _ _ _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨_, map_add _ v w⟩) x hx

instance (a b) : IsIso (C.first a b) := by
  refine (Chains.iso_iff _).mpr ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    apply C.includeHom_injective
    rw [map_zero]
    exact (C.gradedClass_zero _ (C.lengthLE_includeHom ..)).mp hx
  · intro z
    obtain ⟨x, hx, rfl⟩ := C.gradedClass_surj z
    obtain ⟨y, rfl⟩ := C.len_zero hx
    exact ⟨y, rfl⟩

def gradedComp (a b d : A.Obj) (m n l : ℕ) :
    Pairing (C.lengthGraded b d m) (C.lengthGraded a b n) (C.lengthGraded a d l) :=
  (((FilteredCat.Grade.comp C.lengthWeight.attachmentCat a b d).arg₁
    (Sigma.ι (C.filtration b d).layer m)).arg₂
    (Sigma.ι (C.filtration a b).layer n)).post
    (Sigma.π (C.filtration a d).layer l)

lemma gradedComp_gradedClass {d m n l} (e : l = m+n)
    (x : C.attach.homComplex b d) (y : C.attach.homComplex a b) (hx hy h) :
    (C.gradedComp a b d m n l).e (C.gradedClass m x hx) (C.gradedClass n y hy) =
      C.gradedClass l ((C.attach.comp _ _ _).e x y) h := by
  subst l
  let u := C.lengthWeight.attachmentCat
  let v := C.gradedClass (m+n) _ h
  change Sigma.π (C.filtration a d).layer (m+n)
    ((FilteredCat.Grade.comp u a b d).e ((u.filtration b d).leadingTerm m x hx) ((u.filtration a b).leadingTerm n y hy)) = v
  rw [FilteredCat.Grade.comp_leadingTerm]
  have r : Sigma.ι (C.filtration a d).layer (m+n) ≫
      Sigma.π (C.filtration a d).layer (m+n) = 𝟙 _ := by
    rw [Sigma.ι_π, dite_eq_left rfl]; rfl
  exact Chains.app_eq v r

open Length

lemma lengthLE_gen (i : C.I) : C.LengthLE _ _ 1 (C.gen i) :=
  C.lengthWeight.gen_mem i

def genClass (i : C.I) : C.lengthGraded (C.src i) (C.tgt i) 1 :=
  C.gradedClass 1 (C.gen i) (C.lengthLE_gen i)

lemma genClass_deg (i) : C.genClass i ∈ (C.lengthGraded _ _ 1).G (C.deg i) :=
  ((C.filtration _ _).quotientMap 1).preservesDegree
    (((C.attach.homComplex _ _).cx.mem_restrict _).mpr (C.gen_gr i))

lemma genClass_d (i) : (C.lengthGraded _ _ 1).d (C.genClass i) = 0 := by
  let x : ((C.filtration (C.src i) (C.tgt i)).stage 1).S :=
    ⟨C.gen i, C.lengthLE_gen i⟩
  refine (((C.filtration _ _).quotientMap 1).comm x).symm.trans ?_
  apply ((C.filtration _ _).lower 1).projection_eq_zero.mpr
  change C.LengthLE _ _ 0 ((C.attach.homComplex _ _).d (C.gen i))
  rw [C.d_gen]
  exact C.lengthLE_includeHom ..

def genClassMap (i : C.I) :
    Morita.ShiftedRepresentable.lineComplex (C.deg i) ⟶ C.lengthGraded (C.src i) (C.tgt i) 1 :=
  send (C.genClass i) (C.genClass_deg i) (C.genClass_d i)

lemma genClassMap_seed (i) :
    C.genClassMap i (seed _) = C.gradedClass 1 (C.gen i) (C.lengthLE_gen i) :=
  one_smul ℂ (C.genClass i)

@[implicit_reducible]
def gradedTerm (a b : A.Obj) (n : ℕ) (i : C.I) :=
  tensor (A.homComplex (C.tgt i) b) (tensor (Morita.ShiftedRepresentable.lineComplex (C.deg i))
      (C.lengthGraded a (C.src i) n))

abbrev gradedTerms (a b : A.Obj) (n : ℕ) := ∐ C.gradedTerm a b n

def gradedTermMap (a b : A.Obj) (n : ℕ) (i : C.I) :
    C.gradedTerm a b n i ⟶ C.lengthGraded a b (n+1) :=
  Tensor.lift <|
    ((C.gradedComp a (C.tgt i) b 0 (1+n) (n+1)).arg₁
      (C.first _ _)).arg₂
    (Tensor.lift <|
      (C.gradedComp a (C.src i) (C.tgt i) 1 n (1+n)).arg₁
        (C.genClassMap i))

def gradedDecomp (a b : A.Obj) (n : ℕ) :
    C.gradedTerms a b n ⟶ C.lengthGraded a b (n+1) :=
  Sigma.desc (C.gradedTermMap a b n)

def gradedCons (a b : A.Obj) (n : ℕ) (i : C.I) :
    A.homComplex (C.tgt i) b →ₗ[ℂ] C.lengthGraded a (C.src i) n →ₗ[ℂ] C.gradedTerms a b n :=
  (((product _ _).post (Sigma.ι (C.gradedTerm a b n) i)).e.flip.comp
    ((product _ _).e (seed _))).flip

lemma gradedCons_apply {n} (i y z) :
    C.gradedCons a b n i y z =
      Sigma.ι (C.gradedTerm a b n) i
        ((product _ _).e y ((product _ _).e (seed _) z)) := rfl

lemma gradedDecomp_gradedCons {n} (i : C.I) (y) (w) (hw) :
    C.gradedDecomp a b n (C.gradedCons a b n i y (C.gradedClass n w hw)) =
      C.gradedClass (n+1) (C.cons i y w) (C.lengthLE_cons _ _ hw) := by
  rw [gradedCons_apply, gradedDecomp, ← Chains.comp_apply, Sigma.ι_comp_desc]
  change (C.gradedComp _ _ _ _ _ _).e (C.first _ _ y)
    ((C.gradedComp _ _ _ _ _ _).e (C.genClassMap i (seed _))
      (C.gradedClass n w hw)) = _
  have h : C.LengthLE _ _ (1+n)
      ((C.attach.comp _ _ _).e (C.gen i) w) :=
    FilteredCells.GeneratedStage.comp (C.lengthLE_gen i) hw
  rw [first_includeHom, genClassMap_seed, C.gradedComp_gradedClass rfl _ _ _ _ h]
  exact C.gradedComp_gradedClass (by omega) ..

lemma gradedTerm_induction (a b : A.Obj) (n : ℕ)
    (motive : C.gradedTerms a b n → Prop)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (bit : ∀ i y w hw, motive (C.gradedCons a b n i y (C.gradedClass n w hw)))
    (x) : motive x := by
  refine DGCat.Subcomplexes.sigma_induction _ (motive := motive) zero add ?_ x
  intro i
  refine Tensor.induction _ _ _ ?_ ?_ ?_
  · rw [map_zero]; exact zero
  · intro y
    refine Tensor.induction _ _ _ ?_ ?_ ?_
    · rw [map_zero, map_zero]; exact zero
    · intro t z
      have h : t = (show ℂ from t) • seed _ :=
        (mul_one (show ℂ from t)).symm
      rw [h, map_smul (product _ _).e, LinearMap.smul_apply, ← map_smul]
      obtain ⟨w, hw, e⟩ := C.gradedClass_surj ((show ℂ from t) • z)
      rw [← e]
      exact bit ..
    · intro _ _ hu hv; rw [map_add, map_add]; exact add _ _ hu hv
  · intro _ _ hu hv; rw [map_add]; exact add _ _ hu hv

lemma gradedDecomp_surj (a b n) : Function.Surjective (C.gradedDecomp a b n) := by
  intro z
  obtain ⟨x, hx, rfl⟩ := C.gradedClass_surj z
  refine C.lengthLE_step a b (n+1)
    (fun x => ∀ h, ∃ v, C.gradedDecomp a b n v = C.gradedClass (n+1) x h)
    ?_ ?_ ?_ x hx hx
  · intro y _
    exact ⟨0, (map_zero _).trans
      ((C.gradedClass_succ ..).mpr (C.lengthLE_includeHom ..)).symm⟩
  · intro m e
    obtain rfl : m = n := by omega
    intro i y w hw _
    exact ⟨_, C.gradedDecomp_gradedCons i y w hw⟩
  · intro u v hu hv iu iv _
    obtain ⟨r, hr⟩ := iu hu
    obtain ⟨s, hs⟩ := iv hv
    exact ⟨r+s, by rw [map_add, hr, hs]; exact (C.gradedClass_add ..).symm⟩

lemma gradedClass_extend (a b n) :
    ∃ p : C.attach.homComplex a b →ₗ[ℂ] C.lengthGraded a b n, ∀ x hx, p x =
      C.gradedClass n x hx := by
  obtain ⟨p, e⟩ := LinearMap.exists_extend ((C.filtration a b).quotientMap n).map
  exact ⟨p, fun x hx => LinearMap.congr_fun e ⟨x, hx⟩⟩

lemma gradedDecomp_inj (a b n) : Function.Injective (C.gradedDecomp a b n) := by
  choose t et using fun r => C.gradedClass_extend a r n
  obtain ⟨p, old, eq⟩ := C.word_prim (fun b => C.gradedTerms a b n) a
    (fun _ => 0) (fun b i => ((C.gradedCons a b n i).flip.comp (t _)).flip)
  have cons (i y w hw) :
      p b (C.cons i y w) = C.gradedCons a b n i y (C.gradedClass n w hw) := by
    rw [eq, ← et]; rfl
  have lower (x : C.attach.homComplex a b) (h : C.LengthLE a b n x) : p b x = 0 := by
    refine C.lengthLE_step a b n (fun x => p b x = 0) (old b) ?_ ?_ x h
    · intro m e i y w hw
      subst n
      rw [cons i y w (FilteredCells.GeneratedStage.mono (Nat.le_succ m) hw),
        (C.gradedClass_succ ..).mpr hw, map_zero]
    · intro u v _ _ hu hv
      rw [map_add, hu, hv, add_zero]
  have lifted (z) : ∃ x hx,
      p b x = z ∧ C.gradedClass (n+1) x hx = C.gradedDecomp a b n z := by
    induction z using C.gradedTerm_induction a b n with
    | zero =>
      refine ⟨0, FilteredCells.GeneratedStage.zero, map_zero _, ?_⟩
      rw [map_zero]; exact (C.gradedClass_succ ..).mpr FilteredCells.GeneratedStage.zero
    | add u v hu hv =>
      obtain ⟨x, hx, px, ex⟩ := hu
      obtain ⟨y, hy, py, ey⟩ := hv
      refine ⟨x+y, FilteredCells.GeneratedStage.add hx hy, by rw [map_add, px, py], ?_⟩
      rw [C.gradedClass_add _ _ _ hx hy, ex, ey, map_add]
    | bit i y w hw =>
      exact ⟨_, C.lengthLE_cons i y hw, cons .., (C.gradedDecomp_gradedCons ..).symm⟩
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨x, hx, px, ex⟩ := lifted z
  exact px.symm.trans (lower x ((C.gradedClass_succ ..).mp (ex.trans hz)))

instance (a b n) : IsIso (C.gradedDecomp a b n) :=
  (Chains.iso_iff _).mpr ⟨C.gradedDecomp_inj .., C.gradedDecomp_surj a b n⟩

end

/-! ## Pushing quasi-fully faithful maps through cell attachments -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open FilteredDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat} (C : AttachingCells A) (f : A ⟶ B) {a b : A.Obj}

/-- Push on a fiber. -/
abbrev mapHom (a b : A.Obj) :
    C.attach.homComplex a b ⟶ (C.over f).attach.homComplex (f.obj a) (f.obj b) :=
  (C.pushMap f).map a b

lemma mapHom_includeHom (x : A.homComplex a b) :
    C.mapHom f a b (C.includeHom x) =
      (C.over f).includeHom (f.map a b x) :=
  C.pushMap_map f a b x

lemma mapHom_cons (i y w) :
    C.mapHom f a b (C.cons i y w) =
      (C.over f).cons i (f.map _ _ y) (C.mapHom f a (C.src i) w) := by
  change (C.pushMap f).map a b (C.cons i y w) = _
  have h : (C.pushMap f).map _ b (C.includeHom y) =
      (C.over f).includeHom (f.map _ b y) := C.mapHom_includeHom ..
  rw [cons_apply, DGCat.DGFunctor.map_comp, DGCat.DGFunctor.map_comp, h, pushMap_gen]
  rfl

lemma map_filtered (a b) :
    PreservesFiltration (C.filtration a b) ((C.over f).filtration _ _) (C.mapHom f a b) := by
  refine C.lengthWeight.filteredMap (B := (C.over f).lengthWeight.attachmentCat) (C.pushMap f)
    ?_ ?_ ?_ a b
  · intro x y
    refine ⟨fun z => ?_, ?_⟩
    · change C.mapHom f x y (C.includeHom z) =
        (C.over f).lengthWeight.weightOperator _ _ (C.mapHom f x y (C.includeHom z))
      rw [mapHom_includeHom]
      exact ((C.over f).lengthWeight.weightOperator_bottom _).symm
    · intro n z _
      change (C.over f).LengthLE _ _ n (C.mapHom f x y (C.includeHom z))
      rw [mapHom_includeHom]
      exact (C.over f).lengthLE_includeHom ..
  · intro i; erw [C.pushMap_gen f i]
    exact (C.over f).lengthWeight.gen_mem i
  · intro i; erw [C.pushMap_gen f i]
    exact (C.over f).lengthWeight.gen_weight i

def mapGraded (a b) (n) :
    C.lengthGraded a b n ⟶ (C.over f).lengthGraded (f.obj a) (f.obj b) n :=
  (C.map_filtered f a b).layer n

lemma mapGraded_gradedClass (n x hx) :
    C.mapGraded f a b n (C.gradedClass n x hx) =
      (C.over f).gradedClass n _ ((C.map_filtered f _ _).mem hx) := rfl

lemma gradedClass_eq {n} {u v : C.attach.homComplex a b} {hu hv} (e : u = v) :
    C.gradedClass n u hu = C.gradedClass n v hv := by cases e; rfl

lemma first_push (a b) :
    C.first a b ≫ C.mapGraded f a b 0 =
      (show _ ⟶ _ from f.map a b) ≫ (C.over f).first (f.obj a) (f.obj b) := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [Chains.comp_apply, first_includeHom, mapGraded_gradedClass, Chains.comp_apply,
      first_includeHom]
  exact gradedClass_eq _ (C.mapHom_includeHom ..)

def pushGradedTerm (a b n) (i : C.I) :
    C.gradedTerm a b n i ⟶ (C.over f).gradedTerm (f.obj a) (f.obj b) n i :=
  Tensor.map (f.map (C.tgt i) b) (Tensor.map (𝟙 (Morita.ShiftedRepresentable.lineComplex (C.deg i)))
    (C.mapGraded f a (C.src i) n))

def pushGradedTerms (a b n) :
    C.gradedTerms a b n ⟶ (C.over f).gradedTerms (f.obj a) (f.obj b) n :=
  Sigma.desc fun i => C.pushGradedTerm f a b n i ≫ Sigma.ι _ i

lemma pushGradedTerms_gradedCons (n i y z) :
    C.pushGradedTerms f a b n (C.gradedCons a b n i y z) =
      (C.over f).gradedCons _ _ n i (f.map _ _ y) (C.mapGraded f a (C.src i) n z) := by
  rw [pushGradedTerms, gradedCons_apply, ← Chains.comp_apply, Sigma.ι_comp_desc]
  rfl

lemma gradedDecomp_push (a b n) :
    C.gradedDecomp a b n ≫ C.mapGraded f a b (n+1) =
      C.pushGradedTerms f a b n ≫ (C.over f).gradedDecomp (f.obj a) (f.obj b) n := by
  apply DFunLike.ext
  refine C.gradedTerm_induction a b n _ ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · intro _ _ hu hv; rw [map_add, map_add, hu, hv]
  · intro i y w hw
    rw [Chains.comp_apply, gradedDecomp_gradedCons, mapGraded_gradedClass, Chains.comp_apply,
        pushGradedTerms_gradedCons,
      mapGraded_gradedClass, gradedDecomp_gradedCons]
    exact gradedClass_eq _ (C.mapHom_cons ..)

lemma weakEq_mapGraded (hf : QuasiFullyFaithful f) (n) (a b) :
    WeakEq (C.mapGraded f a b n) := by
  have h (x y) : WeakEq (show A.homComplex x y ⟶ _ from f.map x y) := hf x y
  induction n generalizing a b with
  | zero =>
    rw [← WeakEq.right (WeakEq.iso (C.first a b)), first_push]
    exact (h _ _).comp (WeakEq.iso _)
  | succ n ih =>
    rw [← WeakEq.right (WeakEq.iso (C.gradedDecomp a b n)), gradedDecomp_push]
    refine WeakEq.comp ?_ (WeakEq.iso _)
    refine (Subcomplexes.weakEq_sigma _ (C.pushGradedTerm f a b n) (fun i => ?_)).mpr (fun i => ?_)
    · exact Sigma.ι_comp_desc ..
    · exact WeakEq.tensor (h (C.tgt i) b) (WeakEq.tensor
          (WeakEq.id (Morita.ShiftedRepresentable.lineComplex (C.deg i))) (ih a (C.src i)))

/-- Attaching cells preserves quasi-fully faithful maps. -/
lemma qff_pushMap (hf : QuasiFullyFaithful f) : QuasiFullyFaithful (C.pushMap f) :=
  fun a b => (C.map_filtered f a b).weakEq_total
    ((C.map_filtered f a b).weakEq_layer.mp (fun n => C.weakEq_mapGraded f hf n a b))

end

end OAI.CategoryTheory.DG.AttachingCells
