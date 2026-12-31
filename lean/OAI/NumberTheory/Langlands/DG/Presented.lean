module

public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.TwHull

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open _root_.CategoryTheory Limits

/-!
Ordinary generators with relations in complexes.
-/

variable (A : Type) [Category.{0} A] [Preadditive A] [Linear ℚ A]
    (C : DGCat.{0}) (D : DGCat)

variable {A}

/-- The ordinary generator functor controls enhanced transformations,
and extensions are characterized by the given relations.
Equality version, suitable for presentations without identifications of objects. -/
structure Presented (j : A ⥤ C.Obj) (neg : (cpx A).Obj → Prop) : Prop
    extends Control C D j where
  iff (f : A ⥤ D.Obj) : (∃ F : Enh C D, j ⋙ F.h = f) ↔
    ∃ P : Enh (cpx A) D, cpx.ι A ⋙ P.h = f ∧ ∀ X, neg X → IsZero (P.ob X)

namespace cpx

variable [MoritaLaw] [Stable D]

theorem control : Control (cpx A) D (ι A) := by
  have h := (lin.control D A).comp _ (tw.pre_ι (lin A) D).2.1
  rw [Strict.enh_h] at h
  exact h

variable {D}

/-- Extend across complexes, given absence of negative Ext. -/
theorem enhance (f : A ⥤ D.Obj) [f.Additive]
    (n : ∀ a b, D.NoNeg (f.obj a) (f.obj b)) :
    ∃ P : Enh (cpx A) D, ι A ⋙ P.h = f := by
  obtain ⟨g,e⟩ := lin.enhance f n
  obtain ⟨P,rfl⟩ := (tw.pre_ι _ _).obj_surjective g
  change lin.ι A ⋙ (P.comp _).h = _ at e
  rw [DGCat.Obj.comp_h,Strict.enh_h] at e
  exact ⟨P,e⟩


end cpx

namespace Presented

variable {C D} {j : A ⥤ C.Obj} {neg : (cpx A).Obj → Prop}

theorem iff_iso (h : Presented C D j neg) (f : A ⥤ D.Obj) :
    (∃ F : Enh C D, Nonempty (j ⋙ F.h ≅ f)) ↔
      ∃ P : Enh (cpx A) D, Nonempty (cpx.ι A ⋙ P.h ≅ f) ∧
        ∀ X, neg X → IsZero (P.ob X) := by
  constructor
  · rintro ⟨F,i⟩
    obtain ⟨P,e,k⟩ := (h.iff _).mp ⟨F,rfl⟩
    exact ⟨P,by rwa [e],k⟩
  · rintro ⟨P,i,k⟩
    obtain ⟨F,e⟩ := (h.iff _).mpr ⟨P,rfl,k⟩
    exact ⟨F,by rwa [e]⟩

variable [MoritaLaw] [Stable D]

theorem of_quotient (neg : (cpx A).Obj → Prop) (q : Enh (cpx A) C)
    (ff : (q.pre D).QFF) (kills : ∀ X, neg X → IsZero (q.ob X))
    (desc : ∀ P : Enh (cpx A) D, (∀ X, neg X → IsZero (P.ob X)) →
      ∃ F : Enh C D, F.comp q = P) :
    Presented C D (cpx.ι A ⋙ q.h) neg where
  toControl := (cpx.control D).comp q ff
  iff f := by
    constructor
    · rintro ⟨F,rfl⟩
      exact ⟨F.comp q, by rw [DGCat.Obj.comp_h,Functor.assoc],
        fun X n => F.h.map_isZero (kills X n)⟩

    · rintro ⟨P,rfl,k⟩
      obtain ⟨F,rfl⟩ := desc P k
      exact ⟨F, by rw [DGCat.Obj.comp_h,Functor.assoc]⟩

variable (h : Presented C D j neg) (f : A ⥤ D.Obj) [f.Additive]
    (n : ∀ a b, D.NoNeg (f.obj a) (f.obj b))

include h n

theorem extend
    (kills : ∀ P : Enh (cpx A) D, cpx.ι A ⋙ P.h = f → ∀ X, neg X → IsZero (P.ob X)) :
    ∃ F : Enh C D, j ⋙ F.h = f := by
  obtain ⟨P,e⟩ := cpx.enhance f n
  exact (h.iff f).mpr ⟨P,e,kills P e⟩

omit [f.Additive] in
theorem kills (F : Enh C D) (i : j ⋙ F.h ≅ f)
    (P : Enh (cpx A) D) (k : cpx.ι A ⋙ P.h ≅ f) :
    ∀ X, neg X → IsZero (P.ob X) := by
  obtain ⟨Q,⟨b⟩,kill⟩ := (h.iff_iso f).mp ⟨F,⟨i⟩⟩
  obtain ⟨e,_⟩ := (cpx.control D).lift_iso
    (fun x y => (n x y).of_iso (k.app _).symm (b.app _).symm)
    (k ≪≫ b.symm)
  exact fun X x => (kill X x).of_iso ((underlyingIso e).app X)


theorem extend_of_iso (F : Enh C D) (i : j ⋙ F.h ≅ f) :
    ∃ G : Enh C D, j ⋙ G.h = f :=
  h.extend f n (fun P e => h.kills f n F i P (eqToIso e))

theorem extend_from (P : Enh (cpx A) D) (i : cpx.ι A ⋙ P.h ≅ f)
    (k : ∀ X, neg X → IsZero (P.ob X)) : ∃ G : Enh C D, j ⋙ G.h = f := by
  obtain ⟨F,⟨e⟩⟩ := (h.iff_iso f).mpr ⟨P,⟨i⟩,k⟩
  exact h.extend_of_iso f n F e

end Presented

end OAI.NumberTheory.Langlands.DG
