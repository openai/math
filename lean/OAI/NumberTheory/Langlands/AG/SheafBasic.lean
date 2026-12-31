module

public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.QC.FpqcGlue
import OAI.NumberTheory.Langlands.AG.QC.Unit

/-! # Sheaf condition: fpqc, affines, limits -/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space

/-- Sheaf condition for one sieve. -/
def Gluable (S : Subsp (Spec A)) (X : Space k) : Prop :=
  ∀ f : S.space ⟶ X,
    ∃! x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (hφ : S.mem φ), X.map φ x = f.app ⟨φ, hφ⟩

def GlueUnique (S : Subsp (Spec A)) (X : Space k) : Prop :=
  ∀ ⦃x y : X A⦄, (∀ ⦃B⦄ (φ : A ⟶ B), S.mem φ → X.map φ x = X.map φ y) → x = y

namespace Gluable

open Langlands

variable {S : Subsp (Spec A)} {X Y Z P : Space k}

lemma unique (h : Gluable S X) : GlueUnique S X :=
  fun x _ e => (h (S.ι ≫ ofPoint x)).unique
    (fun _ _ _ => rfl) (fun _ _ hp => (e _ hp).symm)

lemma of_mono (f : X ⟶ Y) [hf : Mono f] (hY : Gluable S Y)
    (lift : ∀ y : Y A,
      (∀ ⦃B⦄ (φ : A ⟶ B), S.mem φ → ∃ x, f.app x = Y.map φ y) →
      ∃ x, f.app x = y) :
    Gluable S X := by
  intro g
  obtain ⟨y, hy⟩ := (hY (g ≫ f)).exists
  obtain ⟨x, rfl⟩ := lift y (fun _ _ hp => ⟨_, (hy _ hp).symm⟩)
  refine ⟨x, ?_, fun z hz => ?_⟩
  · exact fun _ _ hp => (mono_iff_injective f).mp hf _
      ((f.naturality _ _).trans (hy _ hp))
  · refine (mono_iff_injective f).mp hf _ (hY.unique fun _ φ hp => ?_)
    rw [← f.naturality, hz φ hp]
    exact (hy _ hp).symm

lemma pt : Gluable S (Space.pt k) :=
  fun _ => ⟨(), fun _ _ _ => rfl, fun _ _ => rfl⟩

lemma of_isPullback {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) (hX : Gluable S X) (hY : Gluable S Y)
    (hZ : GlueUnique S Z) :
    Gluable S P := by
  intro p
  obtain ⟨x, hx, hx'⟩ := hX (p ≫ a)
  obtain ⟨y, hy, hy'⟩ := hY (p ≫ b)
  have e : f.app x = g.app y := by
    refine hZ fun _ φ hp => ?_
    rw [← f.naturality, ← g.naturality, hx φ hp, hy φ hp]
    exact sq.w_app _
  obtain ⟨t, rfl, rfl⟩ := sq.exists_app _ _ e
  refine ⟨t, fun _ _ hp => sq.app_ext ((a.naturality ..).trans (hx _ hp))
    ((b.naturality ..).trans (hy _ hp)), ?_⟩
  intro u hu
  refine sq.app_ext (hx' _ fun _ φ hp => ?_) (hy' _ fun _ φ hp => ?_)
  · rw [← a.naturality, hu φ hp]; rfl
  · rw [← b.naturality, hu φ hp]; rfl

lemma pi {ι : Type} {X : ι → Space k} (h : ∀ i, Gluable S (X i)) :
    Gluable S (Space.pi X) := by
  intro p
  choose x hx using fun i => (h i (p ≫ pi.π X i)).exists
  refine ⟨x, fun _ _ hp => funext fun i => hx i _ hp, ?_⟩
  intro y hy
  exact funext fun i => (h i).unique fun _ _ hp =>
    (congrFun (hy _ hp) i).trans (hx i _ hp).symm

lemma of_base (f : X ⟶ Y)
    (hY : Gluable S Y)
    (h : ∀ y : Y A, Gluable S (pb f (ofPoint y))) : Gluable S X := by
  intro p
  obtain ⟨y, hy, uniq⟩ := hY (p ≫ f)
  let l := pb.lift (g := ofPoint y) (f := f) p S.ι
    (hom_ext fun _ x => (hy _ x.property).symm)
  obtain ⟨t, ht, ht'⟩ := h y l
  refine ⟨t.val.1, fun _ _ hp => congrArg (·.val.1) (ht _ hp), ?_⟩
  intro x hx
  have ex : f.app x = y := uniq _ fun _ φ hp => by
    rw [← f.naturality, hx φ hp]
    rfl
  let t' : (pb f (ofPoint y)) A := ⟨(x, 𝟙 A), ex.trans (ofPoint_id y).symm⟩
  have eq := ht' t' fun _ _ hp => Subtype.ext (Prod.ext (hx _ hp) rfl)
  exact congrArg (·.val.1) eq
end Gluable
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space

/-- The fpqc sheaf condition, stated like the Zariski one. -/
class FpqcSheaf (X : Space k) : Prop where
  existsUnique_glue {A : CommAlgCat.{0} k} (S : Subsp (Spec A))
    (h : FLocal A S.mem) (f : S.space ⟶ X) :
    ∃! x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (hφ : S.mem φ), X.map φ x = f.app ⟨φ, hφ⟩

variable {X : Space k} [FpqcSheaf X]

lemma FpqcSheaf.eq {x y : X A}
    (h : FLocal A (fun φ => X.map φ x = X.map φ y)) : x = y := by
  let S : Subsp (Spec A) :=
    { mem := fun φ => X.map φ x = X.map φ y
      map := by
        intro _ _ ψ φ e
        change X.map φ x = X.map φ y at e
        erw [Spec_map, map_comp, map_comp, e] }
  exact (existsUnique_glue S h (S.ι ≫ ofPoint x)).unique
    (fun _ _ _ => rfl) (fun _ _ h => Eq.symm h)

instance (priority := low) : Zariski X where
  existsUnique_glue S h := FpqcSheaf.existsUnique_glue S h.fpqc

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}

lemma FLocal.ring_eq {a b : A} (h : FLocal A fun φ => φ a = φ b) : a = b :=
  QC.eq_of_fLocal (M := QC.unit (pt k)) (x := ()) h

lemma FLocal.ring_glue (S : Subsp (Spec A)) (h : FLocal A S.mem)
    (f : ∀ ⦃B⦄ (φ : A ⟶ B), S.mem φ → B)
    (hf : ∀ ⦃B C⦄ (φ : A ⟶ B) (ψ : B ⟶ C) (e : S.mem φ),
      ψ (f φ e) = f _ (S.map ψ e)) :
    ∃ a : A, ∀ ⦃B⦄ (φ : A ⟶ B) (e : S.mem φ), φ a = f φ e := by
  refine Exists.imp ?_ (QC.exists_value (M := QC.unit (pt k)) (x := ())
    (fun φ _ _ b => ∃ e : S.mem φ, f φ e = b) ?_ ?_ ?_)
  · exact fun _ H _ φ e => H φ rfl ⟨e, rfl⟩
  · rintro _ _ φ ψ _ _ _ _ _ ⟨e, rfl⟩
    exact ⟨_, (hf φ ψ e).symm⟩
  · rintro _ _ _ _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    rfl
  · exact h.mono fun φ e => ⟨_, e, rfl⟩

instance : FpqcSheaf (Spec B) where
  existsUnique_glue {A} S h f := by
    let g {C} (φ : A ⟶ C) (e : S.mem φ) : B ⟶ C := f.app ⟨φ, e⟩
    choose r hr using fun b : B => FLocal.ring_glue S h (fun _ φ e => (g φ e).hom b)
      (fun _ _ φ ψ e => congrArg (fun p : B ⟶ _ => p.hom b) (f.naturality ψ ⟨φ, e⟩).symm)
    change ∀ b, ∀ ⦃C⦄ (φ : A ⟶ C) (e : _), φ.hom (r b) = _ at hr
    have ext {x y : A}
        (e : ∀ ⦃C⦄ (φ : A ⟶ C), S.mem φ → φ.hom x = φ.hom y) : x = y :=
      FLocal.ring_eq (h.mono (fun φ => e φ))
    let x : B →ₐ[k] A := {
      toFun := r
      map_zero' := ext fun _ φ v => by rw [hr _ φ v, map_zero, map_zero]
      map_one' := ext fun _ φ v => by rw [hr _ φ v, map_one, map_one]
      map_add' := fun _ _ => ext fun _ φ v => by simp only [map_add, hr _ φ v]
      map_mul' := fun _ _ => ext fun _ φ v => by simp only [map_mul, hr _ φ v]
      commutes' := fun _ => ext fun _ φ v => by rw [hr _ φ v, AlgHom.commutes, AlgHom.commutes]
    }
    refine ⟨CommAlgCat.ofHom x, fun _ φ v =>
      CommAlgCat.hom_ext (AlgHom.ext fun b => hr b φ v), ?_⟩
    intro y hy
    refine CommAlgCat.hom_ext (AlgHom.ext fun b => ext ?_)
    intro C φ v
    exact (congrArg (fun p : B ⟶ C => p.hom b) (hy φ v)).trans (hr b φ v).symm

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space

variable {X Y Z P : Space k} {S : Subsp (Spec A)}

instance : FpqcSheaf (pt k) := ⟨fun _ _ => Gluable.pt⟩

lemma OpenImm.lift_fLocal {f : X ⟶ Y} (h : OpenImm f) (y : Y A)
    (hl : FLocal A fun φ => ∃ x, f.app x = Y.map φ y) :
    ∃ x, f.app x = y := by
  refine h.exists_lift_point y fun p => ?_
  obtain ⟨_, φ, q, rfl, _, x, e⟩ := hl.exists_flat p
  exact ⟨point x q, by rw [ptMap_point, e, point_map]⟩

namespace Zariski

lemma gluable (X : Space k) [Zariski X] (hS : ZLocal A S.mem) : Gluable S X :=
  existsUnique_glue S hS

lemma mk_glue (h : ∀ {A} {S : Subsp (Spec A)}, ZLocal A S.mem → Gluable S X) :
    Zariski X :=
  ⟨fun _ => h⟩

lemma of_isPullback {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) [Zariski X] [Zariski Y] [ZariskiSep Z] :
    Zariski P :=
  mk_glue fun h => Gluable.of_isPullback sq (gluable X h) (gluable Y h)
    (fun _ _ e => LocEq.eq (h.mono fun _ => e _))

instance (f : X ⟶ Z) (g : Y ⟶ Z) [Zariski X] [Zariski Y] [ZariskiSep Z] :
    Zariski (pb f g) :=
  of_isPullback (pb.isPullback _ _)

instance [Zariski X] [Zariski Y] : Zariski (X ×ₛ Y) :=
  of_isPullback (prod.isPullback X Y)

instance {ι : Type} (W : ι → Space k) [∀ i, Zariski (W i)] :
    Zariski (pi W) :=
  mk_glue fun h => Gluable.pi fun i => gluable (W i) h

lemma of_mono [Zariski Y] (f : X ⟶ Y) [Mono f]
    (lift : ∀ {A} (y : Y A),
      (ZLocal A fun φ => ∃ x, f.app x = Y.map φ y) →
      ∃ x, f.app x = y) :
    Zariski X :=
  mk_glue fun h => Gluable.of_mono f (gluable Y h)
    (fun y H => lift y (h.mono fun _ => H _))

lemma of_iso [Zariski X] (e : X ≅ Y) : Zariski Y :=
  of_mono e.inv fun y _ => ⟨_, inv_hom_app e y⟩

lemma of_openImm [Zariski Y] {f : X ⟶ Y} (h : OpenImm f) : Zariski X :=
  have := h.mono
  of_mono f fun y hl => h.lift_fLocal y hl.fpqc

end Zariski

namespace FpqcSheaf

lemma gluable (X : Space k) [FpqcSheaf X] (hS : FLocal A S.mem) : Gluable S X :=
  existsUnique_glue S hS

lemma mk_glue (h : ∀ {A} {S : Subsp (Spec A)}, FLocal A S.mem → Gluable S X) :
    FpqcSheaf X :=
  ⟨fun _ => h⟩

lemma of_isPullback {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) [FpqcSheaf X] [FpqcSheaf Y] [FpqcSheaf Z] :
    FpqcSheaf P :=
  mk_glue fun h => Gluable.of_isPullback sq (gluable X h) (gluable Y h)
    (fun _ _ e => eq (h.mono fun _ => e _))

instance (f : X ⟶ Z) (g : Y ⟶ Z) [FpqcSheaf X] [FpqcSheaf Y] [FpqcSheaf Z] :
    FpqcSheaf (pb f g) :=
  of_isPullback (pb.isPullback _ _)

instance [FpqcSheaf X] [FpqcSheaf Y] : FpqcSheaf (X ×ₛ Y) :=
  of_isPullback (prod.isPullback X Y)

instance {ι : Type} (W : ι → Space k) [∀ i, FpqcSheaf (W i)] :
    FpqcSheaf (pi W) :=
  mk_glue fun h => Gluable.pi fun i => gluable (W i) h

lemma of_mono [FpqcSheaf Y] (f : X ⟶ Y) [Mono f]
    (lift : ∀ {A} (y : Y A),
      (FLocal A fun φ => ∃ x, f.app x = Y.map φ y) →
      ∃ x, f.app x = y) :
    FpqcSheaf X :=
  mk_glue fun h => Gluable.of_mono f (gluable Y h)
    (fun y H => lift y (h.mono fun _ => H _))

lemma of_iso [FpqcSheaf X] (e : X ≅ Y) : FpqcSheaf Y :=
  of_mono e.inv fun y _ => ⟨_, inv_hom_app e y⟩

lemma of_openImm [FpqcSheaf Y] {f : X ⟶ Y} (h : OpenImm f) : FpqcSheaf X :=
  have := h.mono
  of_mono f fun y hl => h.lift_fLocal y hl

end FpqcSheaf

end OAI.NumberTheory.Langlands.AG
