module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor

/-!
# The strict Selmer complex

General cospan formalism (ordinary and synthetic). In a diagram
`D → P ← F` we call

* C = fiber of the D-leg (compact support),
* K = homotopy pullback.

Thus K fits in a canonical SES with sub C and quotient F;
the connecting map comes from the *negative* of the F-leg.

Conventions: the fiber has positive boundary
(the off-diagonal term in the differential),
and K is the fiber of the difference "D map − F map".
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {A : Type*} [Category* A] [Abelian A]

/-- Localization cospan with local conditions. -/
structure Socket (A : Type*) [Category* A] [Abelian A] where
  D : CochainComplex A ℤ
  P : CochainComplex A ℤ
  F : CochainComplex A ℤ
  d : D ⟶ P
  f : F ⟶ P

namespace Socket
variable (S : Socket A)

abbrev C := mappingFiber S.d
abbrev k : S.D ⊞ S.F ⟶ S.P := biprod.desc S.d (-S.f)
abbrev K := mappingFiber S.k

abbrev ck : S.C ⟶ S.K :=
  mappingFiber.map _ _ biprod.inl (𝟙 _) (by simp [k])

abbrev kd : S.K ⟶ S.D := mappingFiber.π S.k ≫ biprod.fst
abbrev kf : S.K ⟶ S.F := mappingFiber.π S.k ≫ biprod.snd

@[reassoc]
lemma ck_kd : S.ck ≫ S.kd = mappingFiber.π S.d := by simp [ck, kd]

section

variable {X : CochainComplex A ℤ} {a : X ⟶ S.D} {b : X ⟶ S.F}
  (s : CommSq a b S.d S.f)

/-- Compare to K from the corner of a strict square. -/
abbrev link : X ⟶ S.K := mappingFiber.kernelMap (biprod.lift a b) _ s.mayer_zero

lemma quasiIso_link (h : s.HCart) : QuasiIso (S.link s) := s.hCart_iff_mayer.mp h

@[reassoc]
lemma link_kd : S.link s ≫ S.kd = a := by simp [link, kd]

@[reassoc]
lemma link_kf : S.link s ≫ S.kf = b := by simp [link, kf]

end

open scoped ZeroObject in
/-- For a subobject at the source with the target unchanged,
the quotient on fibers is just the quotient at the source. -/
private lemma ses_quot
    {X Y Z R T : CochainComplex A ℤ}
    {f : X ⟶ R} {g : Y ⟶ T} {u : X ⟶ Y} {v : Y ⟶ Z}
    {w : R ⟶ T} {h : u ≫ g = f ≫ w} (H : IsSES u v) (hw : IsIso w) :
    IsSES (mappingFiber.map f g u w h) (mappingFiber.π g ≫ v) := by
  have hw' : IsSES w (0 : T ⟶ 0) :=
    (IsSES.id_zero R).of_iso (Iso.refl _) (asIso w) (Iso.refl _) (by simp) (by simp)
  let q := (0 : Z ⟶ 0)
  have seq : IsSES (mappingFiber.map f g u w h)
      (mappingFiber.map g q v 0 (by simp [q])) := mappingFiber.isSES_map H hw'
  exact seq.of_iso (Iso.refl _) (Iso.refl _) (asIso (mappingFiber.π q)) (by simp) (by simp)

/-- K is an extension of F by compact support. -/
lemma ses : IsSES S.ck S.kf := ses_quot (IsSES.biprod_inl _ _) inferInstance

@[reassoc]
lemma ses_δ' (i j : ℤ) (h : i + 1 = j) :
    S.ses.δ' i j h = -(homologyMap S.f i ≫ mappingFiber.δ' S.d i j h) := by
  let m := mappingFiber.map (-S.f) S.k biprod.inr (𝟙 _) (by simp [k])
  have h₁ : mappingFiber.ι S.d ≫ S.ck = mappingFiber.ι (-S.f) ≫ m := by
    simp only [m, ck, mappingFiber.ι, ← mappingFiber.map_comp, zero_comp]
  have h₂ : m ≫ S.kf = mappingFiber.π (-S.f) ≫ 𝟙 _ := by simp [m, kf]
  have e := (mappingFiber.ses (-S.f)).δ'_natural S.ses _ _ _ h₁ h₂ i j h
  rwa [homologyMap_id, Category.id_comp, ← mappingFiber.homologyMap_loopH,
    homologyMap_neg, Category.assoc, Preadditive.neg_comp] at e

@[reassoc]
lemma kd_d (i : ℤ) :
    homologyMap S.kd i ≫ homologyMap S.d i =
      homologyMap S.kf i ≫ homologyMap S.f i := by
  rw [← sub_eq_zero, kd, kf, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_sub,
    Category.assoc, Category.assoc, ← Preadditive.comp_sub, sub_eq_add_neg, ← Preadditive.comp_neg,
    ← biprod.desc_eq, homologyMap_comp]
  exact (mappingFiber.exact₂ S.k i).zero

/-- The cohomology pullback when the local condition covers the previous degree. -/
lemma isPullback (i j : ℤ) (h : i + 1 = j) (hf : Epi (homologyMap S.f i)) :
    IsPullback (homologyMap S.kd j) (homologyMap S.kf j) (homologyMap S.d j) (homologyMap S.f j) := by
  have hp : Mono (homologyMap (mappingFiber.π S.k) j) := by
    rw [(mappingFiber.exact₁' S.k i j h).mono_iff, ← cancel_epi (homologyMap S.f i),
      comp_zero]
    rw [show S.f = - (biprod.inr ≫ S.k) by simp [k], homologyMap_neg, homologyMap_comp,
      Preadditive.neg_comp, Category.assoc, (mappingFiber.exact₃' S.k i j h).zero,
      comp_zero, neg_zero]
  refine .mk' (S.kd_d j) ?_ ?_
  · have e : homologyMap S.kd j ≫ homologyMap biprod.inl j
          + homologyMap S.kf j ≫ homologyMap biprod.inr j =
        homologyMap (mappingFiber.π S.k) j := by
      rw [kd, kf, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, Category.assoc,
        Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
    intro T x y hd hf
    rw [← cancel_mono (homologyMap (mappingFiber.π S.k) j), ← e, Preadditive.comp_add,
      Preadditive.comp_add]
    simp only [← Category.assoc, hd, hf]
  · intro T x y hxy
    let a : T ⟶ (S.D ⊞ S.F).homology j :=
      x ≫ homologyMap biprod.inl j + y ≫ homologyMap biprod.inr j
    have ha : a ≫ homologyMap S.k j = 0 := by
      simp [a, k, ← homologyMap_comp, hxy]
    refine ⟨(mappingFiber.exact₂ _ _).lift a ha, ?_, ?_⟩
    · rw [kd, homologyMap_comp, ExactPair.lift_f_assoc]
      simp [a, ← homologyMap_comp]
    · rw [kf, homologyMap_comp, ExactPair.lift_f_assoc]
      simp [a, ← homologyMap_comp]

/-- A map of cospans. -/
@[ext]
structure Hom (S T : Socket A) where
  D : S.D ⟶ T.D
  P : S.P ⟶ T.P
  F : S.F ⟶ T.F
  d : D ≫ T.d = S.d ≫ P
  f : F ≫ T.f = S.f ≫ P

attribute [reassoc] Hom.d Hom.f

namespace Hom
variable {S T U : Socket A} (a : Hom S T)

lemma k : biprod.map a.D a.F ≫ T.k = S.k ≫ a.P := by
  apply biprod.hom_ext'
  · simpa [Socket.k] using a.d
  · simp [Socket.k, a.f]

abbrev C : S.C ⟶ T.C := mappingFiber.map _ _ _ _ a.d
abbrev K : S.K ⟶ T.K := mappingFiber.map _ _ _ _ a.k

@[reassoc]
lemma ck : a.C ≫ T.ck = S.ck ≫ a.K := by
  simp [C, K, Socket.ck, ← mappingFiber.map_comp]

@[reassoc]
lemma kd : a.K ≫ T.kd = S.kd ≫ a.D := by simp [K, Socket.kd]

@[reassoc]
lemma kf : a.K ≫ T.kf = S.kf ≫ a.F := by simp [K, Socket.kf]

lemma ses (b : Hom T U) (hd : IsSES a.D b.D) (hp : IsSES a.P b.P) (hf : IsSES a.F b.F) :
    IsSES a.K b.K := mappingFiber.isSES_map (hd.biprod_map hf) hp

open scoped ZeroObject in
/-- Subobject at D with other two complexes unchanged up to isomorphism. -/
lemma ses_kd {V : CochainComplex A ℤ} {q : T.D ⟶ V}
    (hd : IsSES a.D q) (hp : IsIso a.P) (hf : IsIso a.F) :
    IsSES a.K (T.kd ≫ q) := by
  have h : IsSES a.F (0 : T.F ⟶ 0) :=
    (IsSES.id_zero S.F).of_iso (Iso.refl _) (asIso a.F) (Iso.refl _) (by simp) (by simp)
  have : IsIso (biprod.fst : V ⊞ 0 ⟶ V) :=
    (IsSES.biprod_inr ..).isIso_g_iff.mpr (isZero_zero _)
  rw [Socket.kd, Category.assoc]
  exact ses_quot ((hd.biprod_map h).of_iso (Iso.refl _) (Iso.refl _)
    (asIso (biprod.fst : V ⊞ 0 ⟶ V)) (by simp) (by simp)) hp

lemma square : CommSq S.kf a.K a.F T.kf := ⟨a.kf.symm⟩

lemma hCart (hc : QuasiIso a.C) : a.square.HCart :=
  (a.square.hCart_iff_kernel a.C S.ses T.ses a.ck).mpr hc

lemma quasiIso_K (hc : QuasiIso a.C) (hf : QuasiIso a.F) : QuasiIso a.K :=
  (a.hCart hc).vert_iff.mpr hf

lemma K_nsmul_id (x : Hom S S) (n : ℕ)
    (hd : x.D = n • 𝟙 _) (hp : x.P = n • 𝟙 _) (hf : x.F = n • 𝟙 _) :
    x.K = n • 𝟙 _ := by
  have h : biprod.map x.D x.F = n • 𝟙 _ := by
    apply biprod.hom_ext <;> simp [hd, hf]
  simpa only [K, h, hp, mappingFiber.map_id] using
    mappingFiber.map_smul S.k S.k (𝟙 _) (𝟙 _) (by simp) n

end Hom

variable {B : Type*} [Category* B] [Abelian B] (Φ : A ⥤ B) [Φ.Additive]
local notation "Φc" => Φ.mapHomologicalComplex (ComplexShape.up ℤ)

abbrev send : Socket B :=
  ⟨_, _, _, (Φc).map S.d, (Φc).map S.f⟩

abbrev sendC : (Φc).obj S.C ⟶ (S.send Φ).C :=
  mappingFiber.mapOver Φ _ _ (𝟙 _) (𝟙 _) (by simp [send])

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts in
abbrev sendK : (Φc).obj S.K ⟶ (S.send Φ).K :=
  mappingFiber.mapOver Φ _ _ ((Φc).mapBiprod S.D S.F).hom (𝟙 _) (by
    simpa [send, k] using biprod.mapBiprod_hom_desc Φc _ _ S.d (-S.f))

@[reassoc]
lemma sendC_ck : S.sendC Φ ≫ (S.send Φ).ck = (Φc).map S.ck ≫ S.sendK Φ := by
  unfold ck sendC sendK
  rw [mappingFiber.map_mapOver, mappingFiber.mapOver_map]
  congr 1
  · apply biprod.hom_ext
    · rw [Category.assoc, Category.id_comp, biprod.inl_fst, Category.assoc, Functor.mapBiprod_hom,
        biprod.lift_fst, ← Functor.map_comp, biprod.inl_fst, (Φc).map_id]
    · rw [Category.assoc, Category.id_comp, biprod.inl_snd, Category.assoc, Functor.mapBiprod_hom,
        biprod.lift_snd, ← Functor.map_comp, biprod.inl_snd, Functor.map_zero]
  · simp [send]

@[reassoc]
lemma sendK_kd : S.sendK Φ ≫ (S.send Φ).kd = (Φc).map S.kd := by
  rw [sendK, kd, mappingFiber.mapOver_π_assoc, Functor.mapBiprod_hom,
    biprod.lift_fst, kd, Functor.map_comp]

@[reassoc]
lemma sendK_kf : S.sendK Φ ≫ (S.send Φ).kf = (Φc).map S.kf := by
  rw [sendK, kf, mappingFiber.mapOver_π_assoc, Functor.mapBiprod_hom,
    biprod.lift_snd, kf, Functor.map_comp]

end Socket

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
