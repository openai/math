module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ObjectProperty.SES

/-!
# Cone determinant identity: cycle and cone presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits HomologicalComplex Filter BSDSpec.Volumes

variable {I : Type} [AddCommGroup I] [One I]
variable {R : Type*} [Category* R] [Abelian R] {P : ObjectProperty R}
variable {C D E : CochainComplex R I} {f : C ⟶ D}

/-! Presentations of cycles and cones transportable along exact functors. -/

structure Locus (P : ObjectProperty R) (C : CochainComplex R I) where
  Z : I → R
  B : I → R
  H : I → R
  z (i) : Z i ⟶ C.X i
  p (i) : C.X i ⟶ B (i+1)
  j (i) : B i ⟶ Z i
  q (i) : Z i ⟶ H i
  outer (i) : P.SES (z i) (p i)
  inner (i) : P.SES (j i) (q i)
  fac (i) : p i ≫ j _ ≫ z _ = C.d i (i+1)

structure Cof (f : C ⟶ D) (E : CochainComplex R I) where
  u (i) : D.X i ⟶ E.X i
  v (i) : E.X i ⟶ C.X (i+1)
  ses (i) : IsSES (u i) (v i)
  t (i) : C.X (i+1) ⟶ E.X i
  tv (i) : t i ≫ v i = 𝟙 _
  ud (i) : u i ≫ E.d i (i+1) = D.d i (i+1) ≫ u _
  dv (i) : E.d i (i+1) ≫ v _ = -v i ≫ C.d _ _
  td (i) : t i ≫ E.d i (i+1) =
    -C.d (i+1) (i+1+1) ≫ t (i+1) + f.f (i+1) ≫ u _

/-- Cycle and cone presentations, and maps on cycles and cohomology.
A user typically takes Frame.ofCone, mapped along some exact functor. -/
structure Frame (P : ObjectProperty R) (f : C ⟶ D) (E : CochainComplex R I)
    extends Cof f E where
  x : Locus P C
  y : Locus P D
  z : Locus P E
  g (i) : x.Z i ⟶ y.Z i
  h (i) : x.H i ⟶ y.H i
  gz (i) : g i ≫ y.z i = x.z i ≫ f.f i
  gq (i) : g i ≫ y.q i = x.q i ≫ h i

attribute [reassoc] Locus.fac Cof.tv Cof.ud Cof.dv Cof.td Frame.gz Frame.gq

namespace Locus

variable (x : Locus P C) (i : I)

instance : Mono (x.z i) := (x.outer i).mono
instance : Epi (x.p i) := (x.outer i).epi
instance : Mono (x.j i) := (x.inner i).mono
instance : Epi (x.q i) := (x.inner i).epi

lemma outer_pair : ExactPair (x.z i) (x.p i) :=
  (x.outer i).exact.pair
lemma inner_pair : ExactPair (x.j i) (x.q i) :=
  (x.inner i).exact.pair

lemma exactPair : ExactPair (x.z i) (C.d i (i+1)) := by
  rw [← x.fac, exactPair_comp_mono_iff]
  exact x.outer_pair i

@[reassoc] lemma zd : x.z i ≫ C.d i (i+1) = 0 := (x.exactPair i).zero

lemma zero_Z (hc : IsZero (C.X i)) : IsZero (x.Z i) :=
  .of_mono (x.z i) hc
lemma zero_B (hc : IsZero (C.X i)) : IsZero (x.B i) :=
  .of_mono (x.j i) (x.zero_Z i hc)
lemma zero_plus (hc : IsZero (C.X i)) : IsZero (x.B (i+1)) :=
  .of_epi (x.p i) hc
lemma zero_H (hc : IsZero (C.X i)) : IsZero (x.H i) :=
  .of_epi (x.q i) (x.zero_Z i hc)

end Locus

instance (t : Cof f E) (i) : Mono (t.u i) := (t.ses i).mono
instance (t : Cof f E) (i) : Epi (t.v i) := (t.ses i).epi

lemma Cof.bounded (t : Cof f E) (hc : Bounded C) (hd : Bounded D) : Bounded E := by
  filter_upwards [hd, (Equiv.addRight 1).injective.tendsto_cofinite.eventually hc] with i hi hj
  exact (t.ses i).isZero hi hj

lemma Frame.side (w : Frame P f E) (i) : P.SES (w.u i) (w.v i) :=
  .of_shortExact (w.ses i).shortExact (w.y.outer i).mid (w.z.outer i).mid
    (w.x.outer _).mid

/-! ### Standard presentations -/

lemma top_ses {X Y Z : R} {a : X ⟶ Y} {b : Y ⟶ Z} (s : IsSES a b) :
    (⊤ : ObjectProperty R).SES a b :=
  .of_shortExact s.shortExact trivial trivial trivial

section
variable (C) (i : I)

lemma ses_inner : IsSES (incl C i) (C.homologyπ i) := .kernel _

lemma proj_fac : proj C i ≫ incl C _ ≫ C.iCycles _ = C.d i (i+1) := by
  simp [proj,incl]

lemma ses_outer : IsSES (C.iCycles i) (proj C i) := by
  refine ⟨(exactPair_comp_mono_iff (incl C _ ≫ C.iCycles _)).mp ?_, inferInstance, ?_⟩
  · rw [proj_fac]
    exact .of_isKernel _ (C.cyclesIsKernel i (i+1) (by simp))
  · exact (ExactPair.of_isCokernel _
      (C.homologyIsCokernel i (i+1) (by simp))).exact.epi_kernelLift

def locus : Locus ⊤ C where
  Z i := C.cycles i
  B i := boundary C i
  H i := C.homology i
  z i := C.iCycles i
  p i := proj C i
  j i := incl C i
  q i := C.homologyπ i
  outer i := top_ses (ses_outer C i)
  inner i := top_ses (ses_inner C i)
  fac := proj_fac C

end

def Frame.ofCof (t : Cof f E) (z : Locus ⊤ E) : Frame ⊤ f E where
  toCof := t
  x := locus C
  y := locus D
  z := z
  g i := cyclesMap f i
  h i := homologyMap f i
  gz i := cyclesMap_i f i
  gq i := (homologyπ_naturality f i).symm

section
open homotopyCofiber
variable [DecidableEq I] (f : C ⟶ D)

lemma ses_cone (i : I) : IsSES (coneIn f i) (coneOut f i) := by
  let e := XIsoBiprod f i (i+1) rfl
  have s := (⊤ : ObjectProperty R).ses_inr' (X := C.X (i+1)) (Y := D.X i)
    trivial trivial trivial
  refine s.shortExact.ses.of_iso (Iso.refl _) e.symm (Iso.refl _) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    exact (inr_XIsoBiprod_inv f (i+1) i rfl).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact e.inv_hom_id_assoc biprod.fst

def Cof.ofCone : Cof f (homotopyCofiber f) where
  u := coneIn f
  v := coneOut f
  ses := ses_cone f
  t i := inlX f (i+1) i rfl
  tv i := inlX_fstX f (i+1) i rfl
  ud i := inrX_d f i (i+1)
  dv i := d_fstX f i (i+1) (i+1+1) rfl rfl
  td i := inlX_d f i (i+1) (i+1+1) rfl rfl

def Frame.ofCone : Frame ⊤ f (homotopyCofiber f) :=
  .ofCof (.ofCone f) (locus _)

end

/-! ### Mapping -/

section
variable {R' : Type*} [Category* R'] [Abelian R'] {P' : ObjectProperty R'}
variable (F : R ⥤ R') [F.Additive]

abbrev complexes := F.mapHomologicalComplex (ComplexShape.up I)

lemma bounded_map (hc : Bounded C) : Bounded ((complexes F).obj C) :=
  hc.mono fun _ hi => F.map_isZero hi

variable [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

def Locus.map (x : Locus P C) (inc : ∀ {X}, P X → P' (F.obj X)) :
    Locus P' ((complexes F).obj C) where
  Z i := F.obj (x.Z i)
  B i := F.obj (x.B i)
  H i := F.obj (x.H i)
  z i := F.map (x.z i)
  p i := F.map (x.p i)
  j i := F.map (x.j i)
  q i := F.map (x.q i)
  outer i := (P.exactInto_of_exact P' F inc).ses (x.outer i)
  inner i := (P.exactInto_of_exact P' F inc).ses (x.inner i)
  fac i := by simpa only [Functor.map_comp] using! congrArg F.map (x.fac i)

def Cof.map (t : Cof f E) : Cof ((complexes F).map f) ((complexes F).obj E) where
  u i := F.map (t.u i)
  v i := F.map (t.v i)
  ses i := (t.ses i).map F
  t i := F.map (t.t i)
  tv i := by simpa only [Functor.map_comp, F.map_id] using! congrArg F.map (t.tv i)
  ud i := by simpa only [Functor.map_comp] using! congrArg F.map (t.ud i)
  dv i := by simpa only [Functor.map_comp, F.map_neg] using! congrArg F.map (t.dv i)
  td i := by
    simpa only [Functor.map_comp, F.map_add, F.map_neg] using! congrArg F.map (t.td i)

def Frame.map (w : Frame P f E) (inc : ∀ {X}, P X → P' (F.obj X)) :
    Frame P' ((complexes F).map f) ((complexes F).obj E) where
  toCof := w.toCof.map F
  x := w.x.map F inc
  y := w.y.map F inc
  z := w.z.map F inc
  g i := F.map (w.g i)
  h i := F.map (w.h i)
  gz i := by simpa only [Functor.map_comp] using! congrArg F.map (w.gz i)
  gq i := by simpa only [Functor.map_comp] using! congrArg F.map (w.gq i)

lemma quasi_map_iff : QuasiIso ((complexes F).map f) ↔
      ∀ j, IsIso (F.map (homologyMap f j)) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]
  refine forall_congr' (fun j => ?_)
  have e := congrArg IsIso (ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor R _ j).map f) F)
  rw [isIso_comp_right_iff, isIso_comp_left_iff] at e
  exact Iff.of_eq e

end

@[reassoc] lemma hom_inv (a : C ≅ D) (i) : a.hom.f i ≫ a.inv.f i = 𝟙 _ :=
  ((eval _ _ i).mapIso a).hom_inv_id

open Preadditive

/-- The same complex still serves as a cone if we vary f up to isomorphism. -/
def Cof.transport {C' D' : CochainComplex R I} {f' : C' ⟶ D'} (s : Cof f E)
    (a : C ≅ C') (b : D ≅ D') (comm : a.hom ≫ f' = f ≫ b.hom) : Cof f' E where
  u i := b.inv.f i ≫ s.u i
  v i := s.v i ≫ a.hom.f (i+1)
  ses i := by
    apply (s.ses i).of_iso ((eval _ _ i).mapIso b) (Iso.refl _) ((eval _ _ _).mapIso a)
    · rw [Iso.refl_hom, Category.comp_id]; exact ((eval _ _ i).mapIso b).hom_inv_id_assoc _
    · rw [Iso.refl_hom, Category.id_comp]; rfl
  t i := a.inv.f (i+1) ≫ s.t i
  tv i := by
    rw [Category.assoc, s.tv_assoc]
    exact ((eval _ _ (i+1)).mapIso a).inv_hom_id
  ud i := by rw [Category.assoc, s.ud, Hom.comm_assoc]
  dv i := by rw [s.dv_assoc]; simp [Hom.comm]
  td i := by
    have e := congrArg (fun k => k.f (i+1)) comm
    simp only [comp_f] at e
    rw [Category.assoc, s.td, comp_add, ← cancel_epi (a.hom.f (i+1))]
    simp [Hom.comm_assoc, comp_add, reassoc_of% e, hom_inv_assoc]

/-! ### Single-degree reductions -/

def Steps (I : Type) [AddCommGroup I] [One I] : Prop :=
  ∀ i : I, i + 1 ≠ i

lemma steps {ε : I → ℝ} (he : Signs ε) : Steps I := by
  intro i hi
  obtain ⟨hn, ha⟩ := he.2 i
  rw [hi] at ha
  exact hn (by linarith)

variable (hs : Steps I) {i : I} (a : Single C i) (b : Single D i)

include hs a

lemma Locus.zero_boundary (x : Locus P C) (j) : IsZero (x.B j) := by
  obtain ⟨j,rfl⟩ := (Equiv.addRight 1).surjective j
  change IsZero (x.B (j+1))
  by_cases hj : j = i
  · exact x.zero_B _ (a _ (by simpa [hj] using hs j))
  · exact x.zero_plus _ (a _ hj)

lemma Locus.good_z (x : Locus P C) (j) : P.GoodIso (x.z j) :=
  (x.outer j).goodIso_f (x.zero_boundary hs a _)

lemma Locus.good_q (x : Locus P C) (j) : P.GoodIso (x.q j) :=
  (x.inner j).goodIso_g (x.zero_boundary hs a _)

omit hs a in
lemma single_map {R' : Type*} [Category* R'] [Abelian R']
    (F : R ⥤ R') [F.Additive] (h : Single C i) : Single ((complexes F).obj C) i :=
  fun j hj => F.map_isZero (h j hj)

namespace Frame
variable (w : Frame P f E)

include b

lemma iso_g_iff (j) : IsIso (w.g j) ↔ IsIso (f.f j) := by
  have := (w.y.good_z hs b j).isIso
  have := (w.x.good_z hs a j).isIso
  rw [← isIso_comp_right_iff _ (w.y.z j), w.gz, isIso_comp_left_iff]

lemma iso_h_iff (j) : IsIso (w.h j) ↔ IsIso (f.f j) := by
  have := (w.x.good_q hs a j).isIso
  have := (w.y.good_q hs b j).isIso
  rw [← isIso_comp_left_iff (w.x.q j), ← w.gq, isIso_comp_right_iff]
  exact w.iso_g_iff hs a b j

lemma single_iff : (∀ j, IsIso (w.h j)) ↔ IsIso (f.f i) := by
  simp only [w.iso_h_iff hs a b]
  refine ⟨fun h => h i, fun h j => ?_⟩
  by_cases hj : j = i
  · rwa [hj]
  · exact ⟨⟨0, (a j hj).eq_of_src _ _, (b j hj).eq_of_src _ _⟩⟩

lemma single_cone (hf : Mono (f.f i)) (j) (hj : j ≠ i) :
    IsZero (w.z.H j) := by
  by_cases hj' : j + 1 = i
  swap
  · exact w.z.zero_H _ ((w.ses j).isZero (b j hj) (a _ hj'))
  subst i
  have hv : IsIso (w.v j) := (w.ses j).isIso_g_iff.mpr (b j hj)
  have ht : IsIso (w.t j) := by
    rw [← isIso_comp_right_iff _ (w.v j), w.tv]
    infer_instance
  have hd : C.d (j+1) (j+1+1) = 0 := (a _ (hs _)).eq_of_tgt _ _
  have htd : Mono (w.t j ≫ E.d j (j+1)) := by
    rw [w.td, hd]
    simpa using (inferInstance : Mono (f.f _ ≫ w.u (j+1)))
  have : Mono (E.d j (j+1)) := by
    have hp := (inferInstance : Mono (inv (w.t j) ≫ w.t j ≫ E.d j (j+1)))
    rwa [IsIso.inv_hom_id_assoc] at hp
  apply IsZero.of_epi (w.z.q j)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (w.z.z j ≫ E.d j (j+1)), w.z.zd]
  simp

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ConeDet
