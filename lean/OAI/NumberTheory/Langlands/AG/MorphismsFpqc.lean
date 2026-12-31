module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-! # fpqc locality on the target -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}


/-- Each pullback over an affine is an fpqc sheaf. -/
def RelFpqc (f : X ⟶ Y) : Prop :=
  Relative (fun {_ X} _ => FpqcSheaf X) f

/-- Locality on the target for the fpqc topology. -/
class FpqcLocal (P : MorProp k) : Prop where
  mk_local {X Y : Space k} {f : X ⟶ Y} (hz : RelFpqc f)
    (h : ∀ ⦃A⦄ (y : Y A),
      FLocal A fun φ => P (pb.snd f (ofPoint (Y.map φ y)))) : P f

instance : BaseStable (k := k) RelFpqc where
  base h sq := Relative.base h sq


lemma RelFpqc.dom {f : X ⟶ Y} (h : RelFpqc f) [FpqcSheaf Y] :
    FpqcSheaf X := by
  refine FpqcSheaf.mk_glue fun {A S} hS =>
    Gluable.of_base f (FpqcSheaf.gluable _ hS) (fun y => ?_)
  have : FpqcSheaf (pb f (ofPoint y)) := h (pb.isPullback _ _)
  exact FpqcSheaf.gluable _ hS

lemma relFpqc [FpqcSheaf X] [FpqcSheaf Y] (f : X ⟶ Y) :
    RelFpqc f :=
  fun _ _ _ _ _ sq => FpqcSheaf.of_isPullback sq

lemma RelFpqc.base {f : X ⟶ Z} (h : RelFpqc f)
    {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y} (sq : IsPullback a b f g) :
    RelFpqc b :=
  BaseStable.base (P := RelFpqc) h sq

lemma RelFpqc.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : RelFpqc f) (k : RelFpqc g) :
    RelFpqc (f ≫ g) := by
  intro A T a b j sq
  have : FpqcSheaf (pb g j) := k (pb.isPullback g j)
  exact (h.base (sq.of_bot' (pb.isPullback g j))).dom

lemma OpenImm.relFpqc {f : X ⟶ Y} (h : OpenImm f) : RelFpqc f :=
  fun _ _ _ _ _ sq => FpqcSheaf.of_openImm (h.base sq)

instance : CompStable (k := k) RelFpqc where
  id _ := (OpenImm.of_isIso _).relFpqc
  comp := RelFpqc.comp


/-- The property holds locally on the target of any test-pullback. -/
def HoldsFpqc (P : MorProp k) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ (y : Y A), FLocal A fun φ => P (pb.snd f (ofPoint (Y.map φ y)))

lemma HoldsFpqc.test {P : MorProp k} [BaseStable P] {f : X ⟶ Y}
    (h : HoldsFpqc P f) {A : CommAlgCat.{0} k}
    {i : W ⟶ X} {g : W ⟶ Spec A} {j : Spec A ⟶ Y}
    (sq : IsPullback i g f j) :
    FLocal A fun φ => P (pb.snd g (Spec.map φ)) := by
  refine (h (j.app (𝟙 _))).mono fun φ hφ => ?_
  rw [ofPoint_map, ofPoint_app_id] at hφ
  exact BaseStable.factor P (pb.isPullback _ _) hφ
    ((pb.isPullback _ _).paste_horiz sq) (𝟙 _) (Category.id_comp _)

lemma FpqcLocal.of_relative
    (Q : RelProperty k)
    (h : ∀ {A} {T : Space k} [FpqcSheaf T] (g : T ⟶ Spec A),
      (FLocal A fun φ => Relative Q (pb.snd g (Spec.map φ))) → Q g) :
    FpqcLocal (Relative Q) := by
  let : BaseStable (Relative Q) := ⟨fun hf sq => hf.base sq⟩
  constructor
  intro X Y f hz hf A T i g j sq
  have : FpqcSheaf T := hz sq
  exact h g (HoldsFpqc.test (P := Relative Q) hf sq)

namespace FpqcLocal

variable (P : MorProp k) [FpqcLocal P] [BaseStable P] {f : X ⟶ Y}

lemma of_joint {ι : Type*} {Z : ι → Space k} {a : ∀ i, Z i ⟶ Y}
    (hz : RelFpqc f) (ha : FpqcJoint a) (h : ∀ i, P (pb.snd f (a i))) :
    P f := by
  refine mk_local (P := P) hz fun _ y => (ha y).mono ?_
  rintro _ φ ⟨i, z, e⟩
  exact BaseStable.pb_factor P (h i) (ofPoint z) (by rw [ofPoint_comp, e])

lemma of_surj {a : Z ⟶ Y} (hz : RelFpqc f) (ha : FpqcSurj a)
    (h : P (pb.snd f a)) : P f :=
  of_joint P hz ha.joint (fun _ => h)

omit [BaseStable P] in
lemma of_fLocal {A : CommAlgCat.{0} k} {g : X ⟶ Spec A}
    (hz : RelFpqc g)
    (h : FLocal A fun φ => P (pb.snd g (Spec.map φ))) :
    P g :=
  mk_local (P := P) hz fun _ y => h.base y

end FpqcLocal


lemma Representable.relFpqc {f : X ⟶ Y} (h : Representable f) : RelFpqc f := by
  intro A T i g j sq
  have : IsScheme T := h sq
  exact inferInstanceAs (FpqcSheaf T)

lemma RelFpqc.relZariski {f : X ⟶ Y} (h : RelFpqc f) : RelZariski f := by
  intro A T i g j sq
  have : FpqcSheaf T := h sq
  exact inferInstanceAs (Zariski T)

lemma FpqcLocal.targetLocal (P : MorProp k) [FpqcLocal P]
    (rep : ∀ ⦃X Y : Space k⦄ ⦃f : X ⟶ Y⦄, P f → Representable f) :
    TargetLocal P := by
  constructor
  intro X Y f hz h
  have hr : Representable f := TargetLocal.mk_local hz fun _ y =>
    (h y).mono fun _ hp => rep hp
  exact FpqcLocal.mk_local (P := P) hr.relFpqc fun _ y => (h y).fpqc

variable {A : CommAlgCat.{0} k} {f : X ⟶ Y}

lemma RelFpqc.eq (h : RelFpqc f) {x x' : X A} (e : f.app x = f.app x')
    (he : FLocal A fun φ => X.map φ x = X.map φ x') : x = x' := by
  let y := ofPoint (f.app x)
  let t : pb f y A := ⟨(x, 𝟙 _), (Y.map_id _).symm⟩
  let t' : pb f y A := ⟨(x', 𝟙 _), e.symm.trans (Y.map_id _).symm⟩
  have : FpqcSheaf (pb f y) := h.test y
  exact congrArg (·.val.1) (FpqcSheaf.eq (x := t) (y := t')
    (he.mono fun _ he' => Subtype.ext (Prod.ext he' rfl)))

lemma RelFpqc.exists_lift (h : RelFpqc f) [Mono f] (y : Y A)
    (hc : FLocal A fun φ => ∃ x, f.app x = Y.map φ y) :
    ∃ x, f.app x = y := by
  have : FpqcSheaf (pb f (ofPoint y)) := h.test _
  obtain ⟨⟨⟨x, a⟩, e⟩, ht⟩ := FpqcSheaf.exists_point (X := pb f (ofPoint y)) (A := A)
    (fun φ t => t.val.2 = φ) (by
      rintro B C ψ φ t rfl; rfl)
    (by
      rintro B φ ⟨⟨x, a⟩, e⟩ ⟨⟨x', a'⟩, e'⟩ rfl ha
      change a' = a at ha
      subst a'
      exact Subtype.ext (Prod.ext (app_injective f (e.trans e'.symm)) rfl))
    (hc.mono fun φ ⟨x, e⟩ => ⟨⟨(x, φ), e⟩, rfl⟩)
  have : a = 𝟙 A := FpqcSheaf.eq (X := Spec A) (hc.mono fun φ ⟨w, ew⟩ =>
    congrArg (·.val.2) (ht φ ⟨(w, φ), ew⟩ rfl))
  subst a
  exact ⟨x, e.trans (Y.map_id _)⟩

lemma RelFpqc.isIso (h : RelFpqc f) [Mono f] (hf : FpqcSurj f) : IsIso f :=
  (Space.isIso_iff_bijective f).mpr fun _ => ⟨app_injective f, fun y => h.exists_lift y (hf y)⟩

instance : BaseStable (k := k) Mono where
  base h sq := sq.mono_snd_of_mono

instance : BaseStable (k := k) IsIso where
  base h sq := sq.isIso_snd_of_isIso

instance : FpqcLocal (k := k) Mono where
  mk_local {X Y f} hf h := by
    rw [Space.mono_iff_injective]
    intro A x x' e
    refine hf.eq e ((h (f.app x)).mono ?_)
    intro B φ hm
    let y := ofPoint (Y.map φ (f.app x))
    let t : pb f y B := ⟨(X.map φ x, 𝟙 _),
      (f.naturality ..).trans (Y.map_id _).symm⟩
    let t' : pb f y B := ⟨(X.map φ x', 𝟙 _),
      (f.naturality ..).trans ((congrArg (Y.map φ) e.symm).trans (Y.map_id _).symm)⟩
    have : Mono (pb.snd f y) := hm
    exact congrArg (·.val.1) (show t = t' from app_injective (pb.snd f y) rfl)

instance : FpqcLocal (k := k) IsIso where
  mk_local {X Y f} hf h := by
    have : Mono f := FpqcLocal.mk_local hf fun _ y => (h y).mono fun _ _ => by infer_instance
    refine hf.isIso fun _ y => (h y).mono ?_
    intro B φ hi
    obtain ⟨⟨⟨x, a⟩, e⟩, ha⟩ := ((Space.isIso_iff_bijective _).mp hi _).2 (𝟙 B)
    change a = _ at ha
    subst a
    exact ⟨x, e.trans (Y.map_id _)⟩

instance : CompStable (k := k) OpenImm where
  id _ := OpenImm.of_isIso _
  comp := OpenImm.comp

instance : BaseStable (k := k) OpenImm where
  base h sq := h.base sq

lemma HoldsFpqc.isOpen {P : MorProp k} (h : HoldsFpqc P f) {S : Set Y.Pt}
    (ho : ∀ ⦃A⦄ (y : Y A), P (pb.snd f (ofPoint y)) →
      IsOpen (ptMap (ofPoint y) ⁻¹' S)) : IsOpen S := by
  let I := Σ A, {y : Y A // P (pb.snd f (ofPoint y))}
  have hj : FpqcJoint (fun i : I => ofPoint i.2.val) :=
    fun _ y => (h y).mono fun _ e => ⟨⟨_, _, e⟩, 𝟙 _, Y.map_id _⟩
  exact hj.isOpen _ fun i => ho _ i.2.property

instance : FpqcLocal (k := k) OpenImm where
  mk_local {X Y f} hf h := by
    have hm : Mono f := FpqcLocal.mk_local hf fun _ y => (h y).mono fun _ h => h.mono
    refine ⟨hm, HoldsFpqc.isOpen (P := OpenImm) h ?_, ?_⟩
    · intro A y hy
      rw [← (pb.isPullback f (ofPoint y)).flip.range_ptMap]
      exact hy.isOpen
    · intro A y hw
      refine hf.exists_lift y ((h y).mono ?_)
      intro B φ hh
      obtain ⟨⟨⟨x, a⟩, e⟩, ha⟩ := hh.exists_lift_point (𝟙 B) (by
        intro q
        erw [(pb.isPullback ..).flip.range_ptMap, Set.mem_preimage, ptMap_point,
          ofPoint_id, point_map]
        exact hw _)
      change a = _ at ha
      subst a
      exact ⟨x, e.trans (Y.map_id _)⟩

instance : TargetLocal (k := k) OpenImm :=
  FpqcLocal.targetLocal OpenImm (by intros; exact OpenImm.representable ‹_›)

end OAI.NumberTheory.Langlands.AG
