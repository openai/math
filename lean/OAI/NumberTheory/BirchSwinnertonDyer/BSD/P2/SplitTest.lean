module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesSplit

/-!
# Tests detecting splitting

A family that detects split monomorphisms (by testing monicity in members)
detects absolute lower bounds on bounded complexes, by successively removing
terms at the lower end. Dually for epimorphisms and upper bounds.

For the peeling argument we give a variant using 2×1 matrices with projectors:
no idempotent completeness is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
universe h
variable {B : Type*} [Category.{h} B] [Preadditive B]
variable {B' : Type*} [Category* B'] [Preadditive B']
variable {C : Type*} [Category* C] [Abelian C]
variable {α : Type*} {D : α → Type*} [∀ a, Category* (D a)] [∀ a, Abelian (D a)]

structure ReflectsSplit (F : B ⥤ B') : Prop where
  splitMono ⦃X Y⦄ (f : X ⟶ Y) : IsSplitMono (F.map f) → IsSplitMono f
  splitEpi ⦃X Y⦄ (f : X ⟶ Y) : IsSplitEpi (F.map f) → IsSplitEpi f

lemma ReflectsSplit.of_gInv
    {B : Type*} [Category.{h} B] [Preadditive B]
    {B' : Type*} [Category* B'] [Preadditive B']
    {F : B ⥤ B'} [F.Faithful] (h : ReflectsGInv F) :
    ReflectsSplit F :=
  ⟨fun _ _ _ => h.isSplitMono,fun _ _ _ => h.isSplitEpi⟩
lemma ReflectsSplit.fully_faithful (F : B ⥤ B') [F.Faithful] [F.Full] :
    ReflectsSplit F :=
  .of_gInv (reflectsGInv_of_fully_faithful F)

def TestsMono (F : ∀ a, B ⥤ D a) : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), (∀ a, Mono ((F a).map f)) → IsSplitMono f

def TestsEpi (F : ∀ a, B ⥤ D a) : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), (∀ a, Epi ((F a).map f)) → IsSplitEpi f

def TestsZero (F : ∀ a, B ⥤ D a) : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), (∀ a, (F a).map f = 0) → f = 0

structure TestsSplit (F : ∀ a, B ⥤ D a) : Prop where
  mono : TestsMono F
  epi : TestsEpi F

lemma TestsZero.single (F : B ⥤ C) [F.PreservesZeroMorphisms] [F.Faithful] :
    TestsZero (fun _ : Unit => F) :=
  fun _ _ _ h => F.map_eq_zero_iff.mp (h ())

lemma ReflectsSplit.tests
    {B : Type*} [Category.{h} B] [Preadditive B]
    {B' : Type*} [Category* B'] [Preadditive B']
    {F : B ⥤ B'} (h : ReflectsSplit F) :
    TestsSplit (fun _ : Unit => F ⋙ reps B') where
  mono _ _ f hf := h.splitMono f ((mono_reps_iff _).mp (hf ()))
  epi _ _ f hf := h.splitEpi f ((epi_reps_iff _).mp (hf ()))


variable (B) in
lemma TestsSplit.all : TestsSplit (fun a : TestAb B => a.obj) where
  mono _ _ f h := (isSplitMono_iff_test f).mpr (fun F _ => h (AdditiveFunctor.of F))
  epi _ _ f h := (isSplitEpi_iff_test f).mpr (fun F _ => h (AdditiveFunctor.of F))

variable (B) in
lemma TestsZero.all : TestsZero (fun a : TestAb B => a.obj) := by
  intro X Y f h
  apply (reps B).map_eq_zero_iff.mp
  ext a : 3
  exact h a

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable [HasFiniteBiproducts B]
variable {F : ∀ a, B ⥤ D a} [∀ a, (F a).Additive]
variable {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}

open Preadditive

lemma TestsMono.absExact (h : TestsMono F) (w : f ≫ g = 0)
    (e : ∀ a, ExactPair ((F a).map f) ((F a).map g))
    (hf : HasGInv f) : AbsExact f g := by
  obtain ⟨s,hs⟩ := hf
  let p := 𝟙 _ - s ≫ f
  have z : f ≫ p = 0 := by simp [p,comp_sub,hs]
  let i := biprod.lift (s ≫ f) g
  have : IsSplitMono i := by
    apply h
    intro a
    apply mono_of_cancel_zero
    intro A k hk
    have t {B'} (b : Y ⊞ Z ⟶ B') : k ≫ (F a).map (i ≫ b) = 0 := by
      rw [Functor.map_comp,← Category.assoc,hk,zero_comp]

    have l := t biprod.fst
    have r := t biprod.snd
    rw [biprod.lift_fst] at l
    rw [biprod.lift_snd] at r
    have := (e a).comp_eq_zero r (b := (F a).map p)
      (by rw [← Functor.map_comp,z,Functor.map_zero])
    rwa [Functor.map_sub, comp_sub, l, sub_zero, (F a).map_id, Category.comp_id] at this
  have e : p ≫ i = g ≫ biprod.inr := by
    ext
    · simp [p,i,sub_comp,hs]
    · simp [p,i,sub_comp,w]
  refine ⟨w,s,biprod.inr ≫ retraction i,?_⟩
  rw [← Category.assoc, ← e]
  simp [p]

lemma TestsEpi.absExact (h : TestsEpi F) (w : f ≫ g = 0)
    (e : ∀ a, ExactPair ((F a).map f) ((F a).map g))
    (hg : HasGInv g) : AbsExact f g := by
  obtain ⟨s,hs⟩ := hg
  let p := 𝟙 _ - g ≫ s
  have z : p ≫ g = 0 := by simp [p,sub_comp,hs]
  let i := biprod.desc f (g ≫ s)
  have : IsSplitEpi i := by
    apply h
    intro a
    apply epi_of_cancel_zero
    intro A k hk
    have t {B'} (b : B' ⟶ X ⊞ Y) : (F a).map (b ≫ i) ≫ k = 0 := by
      rw [Functor.map_comp,Category.assoc,hk,comp_zero]
    have l := t biprod.inl
    have r := t biprod.inr
    rw [biprod.inl_desc] at l
    rw [biprod.inr_desc] at r
    have := (e a).comp_eq_zero (a := (F a).map p)
      (by rw [← Functor.map_comp,z,Functor.map_zero]) l
    rwa [Functor.map_sub, sub_comp, r, sub_zero, (F a).map_id, Category.id_comp] at this
  have e : i ≫ p = biprod.fst ≫ f := by
    ext
    · simp [i,p,comp_sub,reassoc_of% w]
    · rw [← Category.assoc, biprod.inr_desc, comp_sub]
      simp [reassoc_of% hs]
  refine ⟨w,section_ i ≫ biprod.fst,s,?_⟩
  rw [Category.assoc, ← e]
  simp [p]
variable {K : CochainComplex B ℤ} {n : ℤ}

omit [HasFiniteBiproducts B] in
lemma exactPair_map_d (F : B ⥤ C) [F.Additive]
    (h : ((F.mapHomologicalComplex _).obj K).ExactAt n) :
    ExactPair (F.map (K.d (n-1) n)) (F.map (K.d n (n+1))) :=
  ((HomologicalComplex.exactAt_iff' _ (n-1) n (n+1) (by simp) (by simp)).mp h).pair

lemma TestsMono.absoluteExactAt (h : TestsMono F)
    (hb : K.StrictlyBounded)
    (he : ∀ a, ∀ j ≤ n, (((F a).mapHomologicalComplex _).obj K).ExactAt j) :
    AbsoluteExactAt K n := by
  obtain ⟨l,_,hl,_⟩ := hb
  let m := min n (l-1)
  suffices ∀ j ≥ m, j ≤ n → AbsoluteExactAt K j from this n (min_le_left ..) le_rfl
  intro j hj
  induction j, hj using Int.leInduction with
  | base => exact fun _ => .of_isZero (K.isZero_of_isStrictlyGE l m (by dsimp [m]; omega))
  | succ i _ ih =>
    intro hi
    apply h.absExact (K.d_comp_d ..) (fun a => exactPair_map_d _ (he a _ hi))
    rw [add_sub_cancel_right]
    exact (ih (by omega)).hasGInv_right

lemma TestsEpi.absoluteExactAt (h : TestsEpi F)
    (hb : K.StrictlyBounded)
    (he : ∀ a, ∀ j ≥ n, (((F a).mapHomologicalComplex _).obj K).ExactAt j) :
    AbsoluteExactAt K n := by
  obtain ⟨_,l,_,hl⟩ := hb
  let m := max n (l+1)
  suffices ∀ j ≤ m, n ≤ j → AbsoluteExactAt K j from this n (le_max_left ..) le_rfl
  intro j hj
  induction j, hj using Int.leInductionDown with
  | base => exact fun _ => .of_isZero (K.isZero_of_isStrictlyLE l m (by dsimp [m]; omega))
  | pred i _ ih =>
    intro hi
    apply h.absExact (K.d_comp_d ..) (fun a => exactPair_map_d _ (he a _ hi))
    rw [sub_add_cancel]
    exact (ih (by omega)).hasGInv_left

variable (G : B ⥤ C) [G.Additive]

lemma TestsMono.isGE (h : TestsMono F) (hb : K.StrictlyBounded)
    (he : ∀ a, CochainComplex.IsGE (((F a).mapHomologicalComplex _).obj K) n) :
    CochainComplex.IsGE ((G.mapHomologicalComplex _).obj K) n :=
  (CochainComplex.isGE_iff _ _).mpr fun _ hi =>
    ((h.absoluteExactAt hb fun a _ hj =>
      (CochainComplex.isGE_iff _ _).mp (he a) _ (hj.trans_lt hi)).map G).exactAt

lemma TestsEpi.isLE (h : TestsEpi F) (hb : K.StrictlyBounded)
    (he : ∀ a, CochainComplex.IsLE (((F a).mapHomologicalComplex _).obj K) n) :
    CochainComplex.IsLE ((G.mapHomologicalComplex _).obj K) n :=
  (CochainComplex.isLE_iff _ _).mpr fun _ hi =>
    ((h.absoluteExactAt hb fun a _ hj =>
      (CochainComplex.isLE_iff _ _).mp (he a) _ (hi.trans_le hj)).map G).exactAt
lemma TestsMono.absKernel (h : TestsMono F) (w : f ≫ g = 0)
    (e : ∀ a, ExactPair ((F a).map f) ((F a).map g) ∧ Mono ((F a).map f)) :
    AbsKernel f g :=
  have : IsSplitMono f := h f (fun a => (e a).2)
  ⟨h.absExact w (fun a => (e a).1) (.of_isSplitMono f),inferInstance⟩

lemma TestsEpi.absCokernel (h : TestsEpi F) (w : f ≫ g = 0)
    (e : ∀ a, ExactPair ((F a).map f) ((F a).map g) ∧ Epi ((F a).map g)) :
    AbsCokernel f g :=
  have : IsSplitEpi g := h g (fun a => (e a).2)
  ⟨h.absExact w (fun a => (e a).1) (.of_isSplitEpi g),inferInstance⟩
omit [HasFiniteBiproducts B]

lemma absoluteExactAt_reps :
    AbsoluteExactAt K n ↔ (((reps B).mapHomologicalComplex _).obj K).ExactAt n :=
  ⟨fun h => (h.map (reps B)).exactAt,
   fun h => absExact_of_reps (exactPair_map_d _ h)⟩

namespace Obj

/-- Retract of a representative. -/
def summand (B : Type*) [Category* B] [Preadditive B] : ObjectProperty (Obj B) :=
  fun X => ∃ A, Nonempty (Retract X ((reps B).obj A))

instance : (summand B).IsStableUnderRetracts where
  of_retract r h :=
    let ⟨A,⟨s⟩⟩ := h
    ⟨A,⟨r.trans s⟩⟩

lemma repr_summand [IsIdempotentComplete B] {X : Obj B} (h : summand B X) :
    (reps B).essImage X :=
  let ⟨_,⟨r⟩⟩ := h
  ObjectProperty.IsStableUnderRetracts.of_retract r ((reps B).obj_mem_essImage _)

/-- Isolated cohomology of a complex on representatives is a summand. -/
lemma summand_homology (K : CochainComplex B ℤ) (n : ℤ)
    (hl : (((reps B).mapHomologicalComplex _).obj K).ExactAt (n-1))
    (hr : (((reps B).mapHomologicalComplex _).obj K).ExactAt (n+1)) :
    summand B ((((reps B).mapHomologicalComplex _).obj K).homology n) := by
  have l := ((absoluteExactAt_reps.mpr hl).map (reps B)).hasGInv_right
  have r := ((absoluteExactAt_reps.mpr hr).map (reps B)).hasGInv_left
  rw [sub_add_cancel] at l
  rw [add_sub_cancel_right] at r
  obtain ⟨s⟩ := (SplitCohomology.nonempty_iff _ n).mpr ⟨l,r⟩
  exact ⟨K.X n,⟨(Retract.ofIso s.homologyIso.symm).trans ⟨s.i,s.p,s.i_p⟩⟩⟩

end Obj
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
