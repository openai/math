module

public import OAI.NumberTheory.Langlands.AG.WPerfBasic
public import OAI.NumberTheory.Langlands.AG.BComplex.Basic

/-!
# Isomorphism relation in WK
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}

/-- Zero complex -/
abbrev nil (R : Type) [CommRing R] := single (ModuleCat.of R Unit) 0

lemma perf_nil : (nil R).IsPerf := by
  change FiniteProjective R Unit
  constructor <;> infer_instance

lemma cart_nil : (0 : Map σ (nil R) (nil S)).IsCart := by
  apply isCart_of_isBC
  intro P _ _ g
  refine ⟨0, fun x => ?_, fun h _ => LinearMap.ext fun y => ?_⟩
  · rw [Subsingleton.elim x 0]
    simp
  · rw [Subsingleton.elim y 0]
    simp

lemma nil_triangle {A B : BComplex R} {f : Hom A B} (hf : f.IsEqv) :
    Triangle (0 : Hom (nil R) A) f 0 := by
  have h : Function.Bijective (inCone (0 : Hom (nil R) A)).m :=
    ⟨fun _ _ e => congrArg Prod.fst e, fun x => ⟨x.1,Prod.ext rfl (Subsingleton.elim ..)⟩⟩
  obtain ⟨i,a,b⟩ := isEqv_of_bijective h
  exact ⟨f.comp i,hf.comp ⟨_,b,a⟩,a.post f,rel_ext fun _ => Subsingleton.elim ..⟩

end OAI.NumberTheory.Langlands.AG.BComplex

namespace OAI.NumberTheory.Langlands.AG
open BComplex

variable {k : Type} [CommRing k]
variable {X Y : Space k} {F : Arrows X} {G : Arrows Y}
variable {P Q : WPerf X F} {s t u : Set X.Pt}

namespace WPerf

instance : Zero (WPerf X F) := ⟨{
  obj _ := nil _
  perf _ := perf_nil
  map _ := 0
  cart _ := cart_nil
  comp _ _ := rel_ext fun _ => Subsingleton.elim ..
}⟩

lemma supp_zero : (0 : WPerf X F).Supp s :=
  fun _ _ _ _ _ => show (nil _).IsZero from rel_ext fun _ => Subsingleton.elim ..

set_option backward.isDefEq.respectTransparency.types false in
instance : Zero (Hom P Q) := ⟨{
  app _ := 0
  nat _ := rel_ext fun x => by rw [comp_m,comp_m,zero_m,zero_m]; simp
}⟩

lemma Iso.triangle (e : Iso P Q) : Triangle 0 P Q := by
  obtain ⟨f,h⟩ := e
  exact ⟨0,f,fun _ => 0, fun _ => rel_ext (fun _ =>
    @Subsingleton.elim Unit _ _ _), fun x => nil_triangle (h x)⟩

lemma Iso.refl (P : WPerf X F) : Iso P P :=
  ⟨⟨fun _ => BComplex.id _,fun _ => Rel.refl _⟩, fun _ => isEqv_id _⟩

end WPerf

namespace WK

@[simp] lemma of_zero : of (0 : WPerf X F) (s := s) WPerf.supp_zero = 0 := by
  have h := of_triangle (s := s) WPerf.supp_zero WPerf.supp_zero WPerf.supp_zero
    (WPerf.Iso.refl (0 : WPerf X F)).triangle
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma of_iso (h : P.Iso Q) (hp : P.Supp s) (hq : Q.Supp s) :
    of P hp = of Q hq := by
  rw [of_triangle WPerf.supp_zero hp hq h.triangle, of_zero, zero_add]

end WK
end OAI.NumberTheory.Langlands.AG
