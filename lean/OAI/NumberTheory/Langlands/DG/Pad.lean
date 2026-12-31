module

public import OAI.NumberTheory.Langlands.DG.Flash.FlashMC
public import OAI.NumberTheory.Langlands.DG.FullStable
public import OAI.NumberTheory.Langlands.DG.DGCat.PiStable
public import OAI.NumberTheory.Langlands.DG.Diag.PiDiag
public import OAI.NumberTheory.Langlands.StableFF
public import OAI.NumberTheory.Langlands.DG.Diag.Trim
public import OAI.NumberTheory.Langlands.DG.BarMono

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Pad

open _root_.CategoryTheory Limits DGCat

universe u

variable {K : Shape}

structure Tag (K : Shape) (D : DGCat) where
  val : D.Obj
  tag : Option K.Obj

theorem label {D : DGCat.{u}} [Stable D] (f : Diag K D) :
    ∃ (C : DGCat.{u}) (g : Diag K C) (J : Strict C D),
      Stable C ∧ J.QFF ∧ (J.post K).obj g = f ∧ Function.Injective g.ob := by
  let C := D.reindex (Tag.val (K := K))
  let X (i) : C.Obj := ⟨f.ob i, some i⟩
  let F : Strict (D.reindex f.ob) C := C.reindexι X
  let J : Strict C D := D.reindexι _
  refine ⟨C,(F.post K).obj (Diag.shrink f), J, ?_, D.reindex_qff _, ?_, ?_⟩
  · obtain ⟨z,h⟩ := Stable.zero (C := D)
    exact D.stable_reindex _ ⟨⟨z,none⟩,h⟩ (fun _ _ => ⟨⟨_,none⟩,rfl⟩)
      (fun _ _ _ => ⟨⟨_,none⟩,rfl⟩)
  · rw [← Strict.comp_obj,← Strict.comp_post]
    exact Diag.ext rfl (fun a => heq_of_eq ((J.comp F).post_on _ a))
  · exact fun _ _ e => Option.some.inj (congrArg Tag.tag e)

theorem proj (C : Bool → DGCat) [∀ i, Stable (C i)]
    (h : ∀ X : (C false).Obj, IsZero X) : (piProj C true).QFF := by
  intro X Y n
  apply ((piProj C true).shift_test_r ((pi C).shift Y n)).mpr
  generalize ((pi C).shift Y n).obj = Z
  constructor
  · intro f g e
    apply piEval_ext
    rintro (_|_)
    · exact (h (X false)).eq_of_src ..
    · exact e
  · intro f
    let a (i) : X i ⟶ Z i := match i with
    | true => f
    | false => 0
    exact ⟨piHom a,piEval_piHom a true⟩

theorem join {B D : DGCat.{u}} [Stable B] [Stable D] (b : ∀ X : B.Obj, IsZero X)
    (z : Diag K B) (f : Diag K D) :
    ∃ (C : DGCat.{u}) (g : Diag K C) (J : Strict C D) (R : Strict C B),
      Stable C ∧ J.QFF ∧ Function.Injective g.ob ∧ (J.post K).obj g = f ∧
        (R.post K).obj g = z := by
  let C : Bool → DGCat := fun i => match i with
    | false => B
    | true => D
  have : ∀ i, Stable (C i)
    | false => inferInstanceAs (Stable B)
    | true => inferInstanceAs (Stable D)
  let d : ∀ i, Diag K (C i)
    | false => z
    | true => f
  obtain ⟨A,g,I,s,q,e,m⟩ := label (Diag.pi d)
  refine ⟨A,g,(piProj C true).comp I,(piProj C false).comp I,s,
    (proj C b).comp q,m, ?_, ?_⟩
  · rw [Strict.comp_post,Strict.comp_obj,e]
    exact Diag.proj_pi d true
  · rw [Strict.comp_post,Strict.comp_obj,e]
    exact Diag.proj_pi d false

theorem zero_full {D : DGCat} (X : (D.full IsZero).Obj) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr ((IsZero.iff_id_eq_zero X.1).mp X.2)

theorem reflect {C : DGCat.{0}} {g : Diag K C} (o : Function.Injective g.ob)
    (R : Strict C vec) (e : (R.post K).obj g = Flash.test K) : g.barMap.Mono := by
  apply g.mono_of_prim o
  intro i j a h t
  apply Flash.detect K a h.eps
  rw [← e,R.post_on,t,map_zero]

/-- Generated stable cover, injective on the original shape, via padding. -/
theorem small {D : DGCat.{1}} [Stable D] (f : Diag K D) :
    ∃ (H : Hull.Data K) (G : Strict H.cat D),
      H.ι.barMap.Mono ∧ H.cat.Generates H.ι.ob ∧ G.QFF ∧ (G.post K).obj H.ι = f := by
  have := vec.stable_full vec.triCat.stable_zero
  obtain ⟨z,h⟩ := Diag.factor_full IsZero (Flash.test K) (Flash.zero_disk K)
  obtain ⟨C,g,J,R,_,q,m,rfl,e⟩ := join zero_full z f
  obtain ⟨H,I,p,u,rfl⟩ := Diag.trim g
  refine ⟨H,J.comp I,reflect ?_ ((vec.ι IsZero).comp (R.comp I)) ?_,u,q.comp p,?_⟩
  · exact fun _ _ eq => m (congrArg I.obj eq)
  · rw [Strict.comp_post,Strict.comp_post,Strict.comp_obj,Strict.comp_obj,e,h]
  · rw [Strict.comp_post,Strict.comp_obj]

end Pad
end OAI.NumberTheory.Langlands.DG
