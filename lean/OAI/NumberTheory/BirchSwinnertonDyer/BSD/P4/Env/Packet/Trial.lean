module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BSD.SharedCat StdD
open scoped ZeroObject

/-! ## Through degree n

`Through`: iso on cohomology through degree n.
`Accurate`: like this, only requiring mono in degree n.
We work in terms of maps in D (not Dᵇ), via `StdD`.
-/

namespace BSD.P4.Env.Packet

variable {A : Type*} [Category* A] [Abelian A]
  {U V W X Y Z : CochainComplex A ℤ}
  {m n : ℤ}

/-- The functor on complexes. -/
abbrev cm {C D : Type*} [Category* C] [HasZeroMorphisms C]
    [Category* D] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :=
  F.mapHomologicalComplex (.up ℤ)

/-- Vanishing through n. -/
def Blank (X : CochainComplex A ℤ) (n : ℤ) : Prop :=
  ∀ i ≤ n, IsZero (X.homology i)

lemma Blank.weaken (h : Blank X n) (le : m ≤ n) : Blank X m :=
  fun i hi => h i (hi.trans le)

def Through (n : ℤ) (x : locD.obj X ⟶ locD.obj Y) : Prop :=
  ∀ i ≤ n, IsIso (coh x i)

structure Accurate (n : ℤ) (x : locD.obj X ⟶ locD.obj Y) : Prop where
  iso (i : ℤ) (hi : i < n) : IsIso (coh x i)
  mono (i : ℤ) (hi : i ≤ n) : Mono (coh x i)

variable {x : locD.obj X ⟶ locD.obj Y} {y : locD.obj Y ⟶ locD.obj Z}
  {f : X ⟶ Y}

namespace Through

lemma of_iso (x : locD.obj X ⟶ locD.obj Y) [IsIso x] : Through n x := by
  intro i _
  infer_instance

lemma comp (hx : Through n x) (hy : Through n y) : Through n (x ≫ y) := by
  intro i hi
  have := hx i hi
  have := hy i hi
  rw [coh_comp]
  infer_instance

lemma weaken (h : Through n x) (le : m ≤ n) : Through m x :=
  fun i hi => h i (hi.trans le)

lemma blank (h : Through n x) : Blank X n ↔ Blank Y n := by
  constructor <;> intro b i hi <;> have := h i hi
  · exact (b i hi).of_iso (asIso (coh x i)).symm
  · exact (b i hi).of_iso (asIso (coh x i))

lemma map_iff : Through n (locD.map f) ↔ ∀ i ≤ n, IsIso (homologyMap f i) := by
  simp [Through]

open mappingFiber in
lemma fiber {f : X ⟶ Y} {g : U ⟶ V} {a : X ⟶ U} {b : Y ⟶ V}
    (ha : Through n (locD.map a)) (hb : Through n (locD.map b))
    (h : a ≫ g = f ≫ b) :
    Through n (locD.map (mappingFiber.map f g a b h)) := by
  rw [map_iff] at ha hb ⊢
  intro j hj
  let i := j - 1
  have e : i + 1 = j := by dsimp [i]; omega
  have hi : i ≤ n := by omega
  have := ha i hi
  have := hb j hj
  -- Five lemma as for ordinary quasi-isos.
  exact (exact₃' f i j e).five (exact₁' f i j e) (exact₂ f j)
    (exact₃' g i j e) (exact₁' g i j e) (exact₂ g j)
    _ _ _ _ _
    (homologyMap_square h i) (δ'_natural ..) (π_natural ..)
    (homologyMap_square h j) inferInstance (hb i hi) (ha j hj) inferInstance

lemma accurate (h : Through n x) : Accurate n x :=
  ⟨fun _ hi => h _ hi.le, fun _ hi => have := h _ hi; inferInstance⟩

end Through

namespace Accurate

lemma iso_map (h : Accurate n (locD.map f)) (i : ℤ) (hi : i < n) :
    IsIso (homologyMap f i) := by rw [← coh_map]; exact h.iso i hi

lemma mono_map (h : Accurate n (locD.map f)) (i : ℤ) (hi : i ≤ n) :
    Mono (homologyMap f i) := by rw [← coh_map]; exact h.mono i hi

/-- Same as vanishing of fiber cohomology through n. -/
lemma iff_blank : Accurate n (locD.map f) ↔ Blank (mappingFiber f) n := by
  simp only [Blank, ← exactAt_iff_isZero_homology]
  constructor
  · intro h i hi
    have := h.iso_map (i-1) (by omega)
    exact (mappingFiber.exactAt_iff f (i-1) i (by omega)).mpr ⟨inferInstance, h.mono_map i hi⟩
  intro h
  have hm (i : ℤ) (hi : i ≤ n) :=
    ((mappingFiber.exactAt_iff f (i-1) i (by omega)).mp (h i hi)).2
  constructor
  · intro i hi
    have := hm i hi.le
    have := ((mappingFiber.exactAt_iff f i (i+1) rfl).mp (h _ (by omega))).1
    rw [coh_map]
    exact isIso_of_mono_of_epi _
  · intro i hi
    rw [coh_map]
    exact hm i hi

lemma comp (hx : Accurate n x) (hy : Accurate n y) : Accurate n (x ≫ y) := by
  constructor <;> intro i hi <;> rw [coh_comp]
  · have := hx.iso i hi; have := hy.iso i hi; infer_instance
  · have := hx.mono i hi; have := hy.mono i hi; infer_instance

lemma cancel (hx : Through n x) (h : Accurate n (x ≫ y)) : Accurate n y := by
  constructor
  · intro i hi
    have := hx i hi.le
    have h := h.iso i hi
    rw [coh_comp] at h
    exact IsIso.of_isIso_comp_left (coh x i) _
  · intro i hi
    have := hx i hi
    rw [← mono_comp_iff_of_isIso (coh x i), ← coh_comp]
    exact h.mono i hi

end Accurate

section Change

variable {B : Type*} [Category* B] [Abelian B] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private lemma coh_push (x : locD.obj X ⟶ locD.obj Y) (i : ℤ) :
    coh (push F x) i =
    (X.mapHomologyIso F i).hom ≫ F.map (coh x i) ≫ (Y.mapHomologyIso F i).inv := by
  rw [push_coh, Iso.hom_inv_id_assoc]

lemma Through.pushed (h : Through n x) : Through n (push F x) := by
  intro i hi
  have := h i hi
  rw [coh_push]
  infer_instance

lemma Through.mapped (h : Through n (locD.map f)) :
    Through n (locD.map ((cm F).map f)) := by
  simpa using h.pushed F

lemma Accurate.pushed (h : Accurate n x) : Accurate n (push F x) := by
  constructor <;> intro i hi <;> rw [coh_push]
  · have := h.iso i hi; infer_instance
  · have := h.mono i hi; infer_instance

variable [F.Full] [F.Faithful]

lemma Accurate.pull (h : Accurate n (push F x)) : Accurate n x := by
  have e (i : ℤ) :
      F.map (coh x i) =
      (X.mapHomologyIso F i).inv ≫ coh (push F x) i ≫ (Y.mapHomologyIso F i).hom := by
    rw [coh_push]
    simp
  constructor
  · intro i hi
    have := h.iso i hi
    have : IsIso (F.map (coh x i)) := by rw [e]; infer_instance
    exact isIso_of_reflects_iso _ F
  · intro i hi
    have := h.mono i hi
    exact F.mono_of_mono_map (by rw [e]; infer_instance)

omit [F.Full] in
lemma Blank.pull (h : Blank ((cm F).obj X) n) : Blank X n := by
  intro i hi
  have hv := (h i hi).of_iso (X.mapHomologyIso F i).symm
  exact (IsZero.iff_id_eq_zero _).mpr (F.map_injective (hv.eq_of_src _ _))

end Change

section Terms
open mappingFiber
variable (f : X ⟶ Y) (i j : ℤ)

lemma iso_fst (e : j + 1 = i) (h : IsZero (Y.X j)) : IsIso (fst f i) := by
  refine ⟨inl f i, ?_, inl_fst ..⟩
  rw [← total f i j e, h.eq_of_tgt (snd f i j e) 0, zero_comp, add_zero]

lemma iso_snd (e : j + 1 = i) (h : IsZero (X.X i)) : IsIso (snd f i j e) := by
  refine ⟨inr f i j e, ?_, inr_snd ..⟩
  rw [← total f i j e, h.eq_of_tgt (fst f i) 0, zero_comp, zero_add]

end Terms

end BSD.P4.Env.Packet

/-! ## Test -/

namespace BSD.P4.Env.Packet

variable (A B : Type*) [Category* A] [Abelian A] [Category* B] [Abelian B]

/-- Test triple (eligibility, i.e., short exactness on E, considered separately). -/
structure Trial where
  F : A ⥤ B
  G : A ⥤ B
  H : A ⥤ B
  f : F ⟶ G
  g : G ⟶ H
  zero : f ≫ g = 0
  [addF : F.Additive]
  [limF : PreservesFiniteLimits F]
  [colimF : PreservesFiniteColimits F]
  [addG : G.Additive]
  [limG : PreservesFiniteLimits G]
  [colimG : PreservesFiniteColimits G]
  [addH : H.Additive]
  [limH : PreservesFiniteLimits H]
  [colimH : PreservesFiniteColimits H]

variable {A B}

namespace Trial
attribute [instance] addF limF colimF addG limG colimG addH limH colimH

variable (t : Trial A B)

def Good (x : A) : Prop := IsSES (t.f.app x) (t.g.app x)

lemma Good.iso {t : Trial A B} {x y : A} (h : t.Good x) (e : x ≅ y) :
    t.Good y :=
  IsSES.of_iso h (t.F.mapIso e) (t.G.mapIso e) (t.H.mapIso e)
    (t.f.naturality _) (t.g.naturality _)

open mappingFiber

abbrev fst : cm t.F ⟶ cm t.G := NatTrans.mapHomologicalComplex t.f _
abbrev snd : cm t.G ⟶ cm t.H := NatTrans.mapHomologicalComplex t.g _

abbrev lift (X : CochainComplex A ℤ) :=
  kernelMap (t.fst.app X) (t.snd.app X) (by
    ext i
    exact NatTrans.congr_app t.zero _)

abbrev total (X : CochainComplex A ℤ) := mappingFiber (t.lift X)

def Pass (X : CochainComplex A ℤ) (n : ℤ) : Prop :=
  Blank (t.total X) n

variable {X Y Z : CochainComplex A ℤ} {n : ℤ}

abbrev totalMap (i : X ⟶ Y) : t.total X ⟶ t.total Y :=
  mappingFiber.map _ _ _ _
    (kernelMap_natural _ _ _ _ _ _ _ _ _ (t.fst.naturality i) (t.snd.naturality i))

lemma ses_total {i : X ⟶ Y} {p : Y ⟶ Z} (h : IsSES i p) :
    IsSES (t.totalMap i) (t.totalMap p) :=
  isSES_map (h.map _) (isSES_map (h.map _) (h.map _))

lemma through_total {i : X ⟶ Y} (h : Through n (locD.map i)) :
    Through n (locD.map (t.totalMap i)) :=
  (h.mapped _).fiber ((h.mapped _).fiber (h.mapped _) _) _

lemma pass_iff {x : locD.obj X ⟶ locD.obj Y} (hx : Through n x) :
    t.Pass X n ↔ t.Pass Y n := by
  obtain ⟨_, s, i, _, hi⟩ := roof x
  have hs : Through n (locD.map s) := .of_iso _
  have hx' := hs.comp hx
  rw [hi] at hx'
  exact (t.through_total hs).blank.symm.trans (t.through_total hx').blank

lemma pass_of_terms (h : ∀ i, t.Good (X.X i)) : t.Pass X n := by
  have e : IsSES (t.fst.app X) (t.snd.app X) := .of_f h
  have hm : (t.total X).Acyclic :=
    (mappingFiber.acyclic_iff _).mpr (quasiIso_kernelMap _ _ e)
  exact fun i _ => (hm i).isZero_homology

lemma pass_fiber (i : X ⟶ Y) (hx : t.Pass X n) (hy : ∀ j, t.Good (Y.X j)) :
    t.Pass (mappingFiber i) n := by
  have hv : t.Pass (loop Y) n := by
    refine t.pass_of_terms (fun j => ?_)
    refine (hy (j-1)).iso ?_
    have := iso_snd (0 : 0 ⟶ Y) j (j-1) (by omega) ((eval _ _ j).map_isZero (isZero_zero _))
    exact (asIso (mappingFiber.snd _ _ _ _)).symm
  exact fun j hj => ((t.ses_total (ses i)).exact₂ j).isZero (hv j hj) (hx j hj)

lemma detect (h : t.Pass X n) (h' : Blank X (n-1)) :
    Mono (t.f.app (X.homology n)) := by
  have z : IsZero (((cm t.H).obj X).homology (n-1)) :=
    (t.H.map_isZero (h' _ le_rfl)).of_iso (X.mapHomologyIso _ _)
  have : Mono (homologyMap (t.fst.app X) n) := by
    have := (Accurate.iff_blank.mpr h).mono_map n le_rfl
    have := (exact₁' (t.snd.app X) (n-1) n (by omega)).mono_iff.mpr (z.eq_of_src _ _)
    rw [← show t.lift X ≫ π (t.snd.app X) = _ from kernelMap_π .., homologyMap_comp]
    infer_instance
  exact mono_of_mono_fac (mapHomologyIso_inv_naturality_natTrans X t.f n)

section Change

variable {A' B' : Type*} [Category* A'] [Abelian A'] [Category* B'] [Abelian B']
  (u : Trial A' B') (M : B ⥤ B') [M.Additive]

private lemma on_lift {Y : CochainComplex A' ℤ}
    (a : (cm M).obj ((cm t.F).obj X) ⟶ (cm u.F).obj Y)
    (b : (cm M).obj ((cm t.G).obj X) ⟶ (cm u.G).obj Y)
    (c : (cm M).obj ((cm t.H).obj X) ⟶ (cm u.H).obj Y)
    (hf : a ≫ u.fst.app Y = (cm M).map (t.fst.app X) ≫ b)
    (hg : b ≫ u.snd.app Y = (cm M).map (t.snd.app X) ≫ c) :
    a ≫ u.lift Y = (cm M).map (t.lift X) ≫ mapOver M _ _ b c hg := by
  ext i
  unfold Trial.lift
  apply mappingFiber.hom_ext _ (i-1) (by omega)
  · rw [comp_f, comp_f, assoc, kernelMap_f_fst, assoc, mapOver_f_fst,
      ← assoc, Functor.mapHomologicalComplex_map_f, ← M.map_comp, kernelMap_f_fst]
    exact congr(($hf).f i)
  · rw [comp_f, comp_f, assoc, kernelMap_f_snd, assoc, mapOver_f_snd,
      ← assoc, Functor.mapHomologicalComplex_map_f, ← M.map_comp, kernelMap_f_snd,
      M.map_zero, zero_comp, comp_zero]

variable (L : A ⥤ A') [L.PreservesZeroMorphisms]

private def column {F : A ⥤ B} {F' : A' ⥤ B'}
    [F.PreservesZeroMorphisms] [F'.PreservesZeroMorphisms]
    (a : F ⋙ M ≅ L ⋙ F') (X : CochainComplex A ℤ) :
    (cm M).obj ((cm F).obj X) ≅ (cm F').obj ((cm L).obj X) :=
  (NatIso.mapHomologicalComplex a _).app X

/-- Descend the test to the base category. -/
lemma descend [M.Faithful] [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (a : t.F ⋙ M ≅ L ⋙ u.F)
    (b : t.G ⋙ M ≅ L ⋙ u.G)
    (c : t.H ⋙ M ≅ L ⋙ u.H)
    (hf : ∀ x, a.hom.app x ≫ u.f.app (L.obj x) = M.map (t.f.app x) ≫ b.hom.app x)
    (hg : ∀ x, b.hom.app x ≫ u.g.app (L.obj x) = M.map (t.g.app x) ≫ c.hom.app x)
    (h : u.Pass ((cm L).obj X) n) :
    t.Pass X n := by
  have lift := on_lift t u M (column M L a X).hom (column M L b X).hom
    (column M L c X).hom (by ext i; exact hf _) (by ext i; exact hg _)
  have r := Through.of_iso (n := n) (locD.map (mapOver M _ _ _ _ lift))
  exact Blank.pull M (r.blank.mpr h)

end Change

end Trial

end BSD.P4.Env.Packet

end OAI.NumberTheory.BirchSwinnertonDyer
