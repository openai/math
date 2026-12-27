module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Compactifiability (= open followed by proper). We do not need a general compactification theorem. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
namespace BSD.Moon

variable {X Y Z S T W : Land}

/-- Fill the top part of a vertical paste. -/
lemma PB.factorVert {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ S} {p : S ⟶ Z} {g : Y ⟶ Z}
    {u : T ⟶ S} {v : T ⟶ Y} (big : PB a b (f ≫ p) g) (small : PB u v p g) :
    ∃ w, PB a w f u ∧ w ≫ v = b := by
  obtain ⟨w,hw,hv⟩ := small.exists_lift (a ≫ f) b big.w
  refine ⟨w, ?_, hv⟩
  subst b
  exact PB.of_bot big hw.symm small

/-- Compactifiable arrow. -/
def Compact (f : X ⟶ Y) : Prop :=
  ∃ (D : Land) (j : X ⟶ D) (p : D ⟶ Y), Op j ∧ Proper p ∧ j ≫ p = f

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Op.compact (hf : Op f) : Compact f :=
  ⟨_, _, _, hf, .id _, rfl⟩

lemma Proper.compact (hf : Proper f) : Compact f :=
  ⟨_, _, _, .id _, hf, rfl⟩

lemma Compact.id (X : Land) : Compact (𝟙 X) := (Op.id X).compact

lemma Compact.ft (h : Compact f) : Ft f := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := h
  exact hj.ft.comp hp.ft

lemma Compact.sepMap (h : Compact f) : SepMap f := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := h
  exact hj.sepMap.comp hp.sepMap

lemma Compact.post_proper (h : Compact f) (hg : Proper g) : Compact (f ≫ g) := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := h
  exact ⟨D,j,p ≫ g,hj,hp.comp hg,rfl⟩

lemma Compact.pre_op (h : Compact g) (hf : Op f) : Compact (f ≫ g) := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := h
  exact ⟨D,f ≫ j,p,hf.comp hj,hp,rfl⟩

lemma Compact.bc {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} (h : Compact f)
    (sq : PB a b f g) : Compact b := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := h
  obtain ⟨D',d,p',sq'⟩ := hp.ft.pb g
  obtain ⟨j',sq'',eq⟩ := sq.factorVert sq'
  exact ⟨D', j', p', hj.bc sq'', hp.bc sq', eq⟩

open Land in
lemma Imm.closure (hf : Imm f) :
    ∃ (D : Land) (j : X ⟶ D) (c : D ⟶ Y),
      Op j ∧ Cl c ∧ j ≫ c = f ∧ IsDominant j.scm := by
  let D := Y.over f.scm.imageι
  refine ⟨D, arrow f.scm.toImage, arrow f.scm.imageι, ?_, ?_, arrow_ext ?_, ?_⟩
  · unfold Op; rw [arrow_scm]; infer_instance
  · unfold Cl; rw [arrow_scm]; infer_instance
  · rw [comp_scm, arrow_scm, arrow_scm, Scheme.Hom.toImage_imageι]
  · rw [arrow_scm]; infer_instance

lemma Imm.compact (hf : Imm f) : Compact f := by
  obtain ⟨D,j,c,hj,hc,e,-⟩ := hf.closure
  exact ⟨D,j,c,hj,hc.proper,e⟩

lemma Compact.pre_imm (h : Compact g) (hf : Imm f) : Compact (f ≫ g) := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := h
  exact ((hf.comp hj.imm).compact.post_proper hp : Compact ((f ≫ j) ≫ p))

lemma Compact.of_comp (h : Compact (f ≫ g)) : Compact f := by
  obtain ⟨D,j,p,hj,hp,e⟩ := h
  obtain ⟨D',d,p',sq⟩ := hp.ft.pb g
  obtain ⟨i,hi,rfl⟩ := sq.exists_lift j f e
  subst j
  exact (hp.bc sq).compact.pre_imm (Imm.of_comp hj.imm)

lemma Compact.prod {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (hf : Compact f) (hg : Compact g) (sq : PB a b f g) : Compact (a ≫ f) := by
  obtain ⟨D,j,p,hj,hp,rfl⟩ := hf
  obtain ⟨D',d,p',sq'⟩ := hp.ft.pb g
  obtain ⟨j',sq'',_⟩ := sq.factorVert sq'
  rw [← Category.assoc, sq''.w, Category.assoc]
  exact (((hg.bc sq'.flip).post_proper hp).pre_op (hj.bc sq''))

/-- Two compactifications admit a common refinement (closure of the graph). -/
lemma common_refinement {j : X ⟶ Y} {k : X ⟶ Z} {p : Y ⟶ W} {q : Z ⟶ W}
    (hj : Op j) (hp : Proper p) (hq : Proper q) (w : j ≫ p = k ≫ q) :
    ∃ (D : Land) (i : X ⟶ D) (u : D ⟶ Y) (v : D ⟶ Z),
      Op i ∧ Proper u ∧ Proper v ∧ i ≫ u = j ∧ i ≫ v = k ∧ u ≫ p = v ≫ q := by
  obtain ⟨P,a,b,sq⟩ := hp.ft.pb q
  obtain ⟨h,e,rfl⟩ := sq.exists_lift j k w
  subst j
  obtain ⟨D,i,c,hi,hc,rfl,-⟩ := hj.imm.of_comp.closure
  exact ⟨D, i, c ≫ a, c ≫ b, hi, hc.proper.comp (hq.bc sq.flip),
    hc.proper.comp (hp.bc sq), rfl, rfl, by rw [Category.assoc, sq.w, Category.assoc]⟩

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
