module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import Mathlib.Algebra.Homology.CommSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import Mathlib.CategoryTheory.Preadditive.Mat

/-! # Absolute squares

In any preadditive category we call a pullback or pushout square absolute if
it remains one after applying the universal additive test. This property
is preserved by additive functors without size restrictions. When biproducts
exist, we give criteria by absolute kernels or cokernels.

This is useful for squares of increases in projective frames, where we
show absoluteness by working in the abelian test category. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {A X Y Z : C} {f : A ⟶ X} {g : A ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}

section
variable (f g p q)

/-- Absolute pullback square. -/
def AbsPullback : Prop :=
  IsPullback ((reps C).map f) ((reps C).map g) ((reps C).map p) ((reps C).map q)

/-- Absolute pushout square. -/
def AbsPushout : Prop :=
  IsPushout ((reps C).map f) ((reps C).map g) ((reps C).map p) ((reps C).map q)

end


lemma AbsPullback.isPullback (h : AbsPullback f g p q) : IsPullback f g p q :=
  .of_map_of_faithful _ h

lemma AbsPushout.isPushout (h : AbsPushout f g p q) : IsPushout f g p q :=
  .of_map_of_faithful _ h

lemma AbsPullback.flip (h : AbsPullback f g p q) : AbsPullback g f q p :=
  IsPullback.flip h

lemma AbsPushout.flip (h : AbsPushout f g p q) : AbsPushout g f q p :=
  IsPushout.flip h

lemma AbsPullback.post {U : C} (h : AbsPullback f g p q) (i : Z ⟶ U) [IsIso i] :
    AbsPullback f g (p ≫ i) (q ≫ i) := by
  unfold AbsPullback
  apply IsPullback.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso ((reps C).map i))
    <;> simp

lemma neg_pb (h : IsPullback f g p q) : IsPullback f (-g) p (-q) := by
  let e : Y ≅ Y := ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩
  apply h.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) <;> simp [e]

end

section
variable {C : Type*} [Category* C] [Abelian C] {A X Y Z : C}
variable {f : A ⟶ X} {g : A ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}

private lemma pb' :
    IsPullback f g p q ↔
      ExactPair (biprod.lift f g) (biprod.desc p (-q)) ∧ Mono (biprod.lift f g) := by
  refine ⟨fun h => ⟨.of_isKernel _ h.isLimitKernelFork,h.mono_shortComplex'_f⟩, ?_⟩
  rintro ⟨h, _⟩
  have w : CommSq f g p q := ⟨by simpa [← sub_eq_add_neg,sub_eq_zero] using h.zero⟩
  exact .of_isLimit (w.isLimitEquivIsLimitKernelFork.symm h.isKernel)

lemma pullback_exact :
    IsPullback f g p q ↔
      ExactPair (biprod.lift f (-g)) (biprod.desc p q) ∧ Mono (biprod.lift f (-g)) := by
  simpa using (show IsPullback f g p q ↔ IsPullback f (-g) p (-q) from
    ⟨neg_pb, fun h => by simpa using neg_pb h⟩).trans pb'

lemma pushout_exact :
    IsPushout f g p q ↔
      ExactPair (biprod.lift f (-g)) (biprod.desc p q) ∧ Epi (biprod.desc p q) := by
  refine ⟨fun h => ⟨.of_isCokernel _ h.isColimitCokernelCofork,h.epi_shortComplex_g⟩, ?_⟩
  rintro ⟨h, _⟩
  have w : CommSq f g p q := ⟨by simpa [← sub_eq_add_neg,sub_eq_zero] using h.zero⟩
  exact .of_isColimit (w.isColimitEquivIsColimitCokernelCofork.symm h.isCokernel)

end

variable {C : Type*} [Category* C] [Preadditive C] {A X Y Z : C}
variable {f : A ⟶ X} {g : A ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}

section
variable [HasBinaryBiproduct X Y]
variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

private local instance : PreservesBinaryBiproduct X Y F :=
  preservesBinaryBiproduct_of_preservesBiproduct ..


private lemma lift_eq :
    F.map (biprod.lift f (-g)) ≫ (F.mapBiprod X Y).hom = biprod.lift (F.map f) (-F.map g) := by
  rw [biprod.map_lift_mapBiprod,F.map_neg]

lemma pullback_map_exact :
    IsPullback (F.map f) (F.map g) (F.map p) (F.map q) ↔
      ExactPair (F.map (biprod.lift f (-g))) (F.map (biprod.desc p q)) ∧
        Mono (F.map (biprod.lift f (-g))) := by
  rw [pullback_exact]
  symm
  refine and_congr (exactPair_iff (𝟙 _) (F.mapBiprod X Y).hom (𝟙 _) ?_ ?_) ?_
  · rw [lift_eq, Category.id_comp]
  · rw [biprod.mapBiprod_hom_desc, Category.comp_id]
  · rw [← lift_eq,mono_comp_iff_of_mono]

lemma pushout_map_exact :
    IsPushout (F.map f) (F.map g) (F.map p) (F.map q) ↔
      ExactPair (F.map (biprod.lift f (-g))) (F.map (biprod.desc p q)) ∧
        Epi (F.map (biprod.desc p q)) := by
  rw [pushout_exact]
  symm
  refine and_congr (exactPair_iff (𝟙 _) (F.mapBiprod X Y).hom (𝟙 _) ?_ ?_) ?_
  · rw [lift_eq, Category.id_comp]
  · rw [biprod.mapBiprod_hom_desc, Category.comp_id]
  · rw [← biprod.mapBiprod_hom_desc, epi_comp_iff_of_epi]


private lemma pb_of_ker (h : AbsKernel (biprod.lift f (-g)) (biprod.desc p q)) :
    IsPullback (F.map f) (F.map g) (F.map p) (F.map q) :=
  (pullback_map_exact _).mpr ⟨.of_isKernel _ (h.map F).isLimit, (h.map F).mono⟩

private lemma po_of_coker (h : AbsCokernel (biprod.lift f (-g)) (biprod.desc p q)) :
    IsPushout (F.map f) (F.map g) (F.map p) (F.map q) :=
  (pushout_map_exact _).mpr ⟨.of_isCokernel _ (h.map F).isColimit, (h.map F).epi⟩

lemma AbsPullback.kernel (h : AbsPullback f g p q) :
    AbsKernel (biprod.lift f (-g)) (biprod.desc p q) :=
  let k := (pullback_map_exact _).mp h
  ⟨absExact_of_reps k.1,(reps C).mono_of_mono_map k.2⟩

lemma AbsPushout.cokernel (h : AbsPushout f g p q) :
    AbsCokernel (biprod.lift f (-g)) (biprod.desc p q) :=
  let k := (pushout_map_exact _).mp h
  ⟨absExact_of_reps k.1,(reps C).epi_of_epi_map k.2⟩

lemma absPullback_iff : AbsPullback f g p q ↔
    AbsKernel (biprod.lift f (-g)) (biprod.desc p q) :=
  ⟨AbsPullback.kernel,pb_of_ker _⟩

lemma absPushout_iff : AbsPushout f g p q ↔
    AbsCokernel (biprod.lift f (-g)) (biprod.desc p q) :=
  ⟨AbsPushout.cokernel,po_of_coker _⟩

end

/-! To change categories in general, first embed the source into its
additive completion (same hom size), then work with biproducts. -/

section
variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

-- As in Mathlib's mapMat_, with different universes.
private def climb : Mat_ C ⥤ Mat_ D where
  obj M := ⟨M.ι,F.obj ∘ M.X⟩
  map u i j := F.map (u i j)
  map_id M := by
    classical
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  map_comp u v := by ext; simp

private local instance : (climb F).Additive where
  map_add := by intros; ext; exact F.map_add

private abbrev up := climb F ⋙ Mat_.lift (𝟭 D)

private def descent : Mat_.embedding C ⋙ up F ≅ F :=
  Functor.isoWhiskerLeft F (Mat_.embeddingLiftIso (𝟭 D))

private lemma pb (h : AbsPullback f g p q) :
    IsPullback (F.map f) (F.map g) (F.map p) (F.map q) :=
  let E := Mat_.embedding C
  let s : AbsPullback (E.map f) (E.map g) (E.map p) (E.map q) :=
    IsPullback.map (Obj.change E) h
  let e := descent F
  (pb_of_ker (up F) s.kernel).of_iso (e.app A) (e.app X) (e.app Y) (e.app Z)
    (e.hom.naturality f) (e.hom.naturality g) (e.hom.naturality p) (e.hom.naturality q)

private lemma po (h : AbsPushout f g p q) :
    IsPushout (F.map f) (F.map g) (F.map p) (F.map q) :=
  let E := Mat_.embedding C
  let s : AbsPushout (E.map f) (E.map g) (E.map p) (E.map q) :=
    IsPushout.map (Obj.change E) h
  let e := descent F
  (po_of_coker (up F) s.cokernel).of_iso (e.app A) (e.app X) (e.app Y) (e.app Z)
    (e.hom.naturality f) (e.hom.naturality g) (e.hom.naturality p) (e.hom.naturality q)

end

section
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma AbsPullback.map (h : AbsPullback f g p q) :
    AbsPullback (F.map f) (F.map g) (F.map p) (F.map q) :=
  pb (F ⋙ reps D) h

lemma AbsPushout.map (h : AbsPushout f g p q) :
    AbsPushout (F.map f) (F.map g) (F.map p) (F.map q) :=
  po (F ⋙ reps D) h

end

end BSD.P2

/-! ## Application to projective frames -/

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {X : WideTwist P S hi ⥤ C}
lemma IsFrame.pushout_apart {D : Type*} [Category* D] [Abelian D]
    {R : ChDiagram _ D} (h : IsFrame lo hi G R)
    {a b c d : Twist I P S} (i : I) {p q : Cut P} (ha : apart p.val q.val)
    (ab : a + (unaryCut i p).val = b) (ac : a + (unaryCut i q).val = c)
    (bd : b + (unaryCut i q).val = d)
    (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d)
    (hz : IsZero ((R.obj a).homology 1)) :
    IsPushout ((H0 R).map f) ((H0 R).map g) ((H0 R).map r) ((H0 R).map s) :=
  SlotAcyclic.isPushout_H0 ab ac bd f g r s (h.cr i ha) hz

namespace IsProjectiveFrame

variable (h : IsProjectiveFrame lo hi G X)
include h

lemma split [Finite I] {a b} (f : a ⟶ b) : IsSplitMono (X.map f) := by
  rw [← mono_reps_iff]
  obtain ⟨R,frame,⟨e⟩⟩ := h
  have : Mono ((H0wide hi R).map f) := frame.mono_H0 _
  change Mono ((X ⋙ reps C).map f)
  rw [← mono_comp_iff_of_mono _ (e.inv.app b),e.inv.naturality]
  infer_instance


variable {a b c d : WideTwist P S hi}

lemma pullback_of (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d)
    (H : ∀ R : ChDiagram _ (Obj C), IsFrame lo hi G R →
      IsPullback ((H0wide hi R).map f) ((H0wide hi R).map g)
        ((H0wide hi R).map r) ((H0wide hi R).map s)) :
    AbsPullback (X.map f) (X.map g) (X.map r) (X.map s) :=
  match h with
  | ⟨_,frame,⟨e⟩⟩ => (H _ frame).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality f) (e.hom.naturality g) (e.hom.naturality r) (e.hom.naturality s)

lemma pushout_of (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d)
    (H : ∀ R : ChDiagram _ (Obj C), IsFrame lo hi G R →
      IsPushout ((H0wide hi R).map f) ((H0wide hi R).map g)
        ((H0wide hi R).map r) ((H0wide hi R).map s)) :
    AbsPushout (X.map f) (X.map g) (X.map r) (X.map s) :=
  match h with
  | ⟨_,frame,⟨e⟩⟩ => (H _ frame).of_iso (e.app _) (e.app _) (e.app _) (e.app _)
    (e.hom.naturality f) (e.hom.naturality g) (e.hom.naturality r) (e.hom.naturality s)


/-- If a pair of cuts give Cartesian squares at sections in every frame,
then the corresponding squares with all corners wide are absolute pullbacks. -/
lemma pullback {p q : Cut (Twist I P S)}
    (H : ∀ R : ChDiagram _ (Obj C), IsFrame lo hi G R → CartSq (H0 R) p q)
    (ab : a.val + p.val = b.val) (ac : a.val + q.val = c.val)
    (bd : b.val + q.val = d.val)
    (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d) :
    AbsPullback (X.map f) (X.map g) (X.map r) (X.map s) :=
  h.pullback_of f g r s (fun R hr =>
    (H R hr).at' ab ac bd ((includePred _).map f) ((includePred _).map g)
      ((includePred _).map r) ((includePred _).map s))

variable (i : I) {p q : Cut P} (ha : apart p.val q.val)
  (ab : a.val + (unaryCut i p).val = b.val) (ac : a.val + (unaryCut i q).val = c.val)
  (bd : b.val + (unaryCut i q).val = d.val)
  (f : a ⟶ b) (g : a ⟶ c) (r : b ⟶ d) (s : c ⟶ d)
include ha ab ac bd

lemma pullback_apart : AbsPullback (X.map f) (X.map g) (X.map r) (X.map s) :=
  h.pullback (fun _ hr => hr.cartSq_H0_cr i ha) ab ac bd ..

lemma pushout_apart : AbsPushout (X.map f) (X.map g) (X.map r) (X.map s) := by
  apply h.pushout_of
  intro R hr
  have : (R.obj a.val).IsLE 0 := by
    simpa using hr.upper (U:=Set.univ) (D:=a.val) a.property
  exact hr.pushout_apart i ha ab ac bd
    ((includePred _).map f) ((includePred _).map g)
    ((includePred _).map r) ((includePred _).map s)
    (CochainComplex.isZero_of_isLE _ 0 _)

end IsProjectiveFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
