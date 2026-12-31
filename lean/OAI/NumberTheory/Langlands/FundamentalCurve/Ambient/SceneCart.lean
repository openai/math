module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene

/-!
Cartesian arrows of tests are realized as pullbacks relative to affines.
Affine embedding preserves pullbacks and terminal object.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

lemma Lens.square (L : Lens D C)
    {A B C' T : C} {p : A ⟶ B} {q : A ⟶ C'} {f : B ⟶ T} {g : C' ⟶ T}
    (w : p ≫ f = q ≫ g)
    (un : ∀ {X} (a b : L.obj X ⟶ A), a ≫ p = b ≫ p → a ≫ q = b ≫ q → a = b)
    (ex : ∀ {X} (u : L.obj X ⟶ B) (v : L.obj X ⟶ C'), u ≫ f = v ≫ g →
      Locally X (fun _ i => ∃ a, a ≫ p = L.map i ≫ u ∧ a ≫ q = L.map i ≫ v)) :
    IsPullback p q f g := by
  refine .mk' w (fun _ _ _ h i => L.ext fun t =>
    un _ _ (by simp [h]) (by simp [i])) ?_
  intro Z x y e
  have ex' {X} (t : L.obj X ⟶ Z) :
      Locally X (fun _ i => ∃ a, a ≫ p = (L.map i ≫ t) ≫ x ∧ a ≫ q = (L.map i ≫ t) ≫ y) := by
    simp only [Category.assoc]
    exact ex _ _ (by simp [e])
  obtain ⟨a,h⟩ := L.build (fun t a => a ≫ p = t ≫ x ∧ a ≫ q = t ≫ y) (@ex')
    (by rintro _ _ _ _ _ ⟨h,k⟩; simp [h,k])
    (fun _ _ _ m n => un _ _ (m.1.trans n.1.symm) (m.2.trans n.2.symm))

  refine ⟨a,L.ext (fun t => L.sep ((ex' t).mono ?_)),L.ext (fun t => L.sep ((ex' t).mono ?_))⟩
  · rintro _ _ ⟨b,hb⟩
    have := h _ _ hb
    subst b
    simpa using hb.1
  · rintro _ _ ⟨b,hb⟩
    have := h _ _ hb
    subst b
    simpa using hb.2

namespace Scene

variable (S : Scene D C) [IsSite D]
variable {X Y Z : D.Test} {A B : C} {P Q U V : Aff k}

lemma cart {f : X ⟶ Y} (hf : Cartesian f) :
    IsPullback (S.map f) (S.port X) (S.port Y) (S.aff.map (baseMap f)) := by
  apply S.square (S.port_nat f)
  · intro Z a b ha hb
    apply S.sep
    refine ((S.full a).and (S.full b)).bind ?_
    rintro W i ⟨⟨u,hu⟩,v,hv⟩
    have hbase : baseMap u = baseMap v := S.bij.1 (by
      rw [← S.port_emit,← S.port_emit,← S.port_nat,← S.port_nat,hu,hv]
      simp [hb])
    have eq : S.map (u ≫ f) = S.map (v ≫ f) := by simp [hu,hv,ha]
    refine (S.faithful eq).mono ?_
    intro T p hp
    have : p ≫ u = p ≫ v := hf.ext (by simp [hbase]) (by simpa using hp)
    simpa [hu,hv] using congrArg S.map this

  · intro Z u v h
    refine (S.full u).mono ?_
    rintro W i ⟨a,ha⟩
    obtain ⟨p,hp⟩ := S.bij.2 (S.map i ≫ v)
    have e : baseMap a = p ≫ baseMap f := S.bij.1 (by
      rw [← S.port_emit (baseMap a),← S.port_nat, ← S.post,hp,ha]
      simp [h])
    obtain ⟨b,hb,k⟩ := hf.exists_lift _ _ e
    exact ⟨S.map b, by rw [← S.map_comp,hb,ha],
      by rw [S.port_nat,S.port_emit,k,hp]⟩

lemma aff_sq {p : U ⟶ P} {q : U ⟶ Q} {f : P ⟶ V} {g : Q ⟶ V} (h : IsPullback p q f g) :
    IsPullback (S.aff.map p) (S.aff.map q) (S.aff.map f) (S.aff.map g) := by
  apply S.square (by rw [← S.aff.map_comp,← S.aff.map_comp,h.w])
  · intro X a b
    obtain ⟨a,rfl⟩ := S.bij.2 a
    obtain ⟨b,rfl⟩ := S.bij.2 b
    rw [post,post,post,post]
    intro e d
    rw [h.hom_ext (S.bij.1 e) (S.bij.1 d)]
  · intro X a b e
    obtain ⟨a,rfl⟩ := S.bij.2 a
    obtain ⟨b,rfl⟩ := S.bij.2 b
    rw [post,post] at e
    obtain ⟨u,rfl,rfl⟩ := h.exists_lift a b (S.bij.1 e)
    exact .all (fun _ i => ⟨S.map i ≫ S.emit u,by simp [post]⟩)

def aff_terminal (h : IsTerminal U) : IsTerminal (S.aff.obj U) := by
  choose f hf using fun A => S.desc (fun _ : _ ⟶ A => S.emit (h.from _))
    (fun p _ => by rw [S.pre,h.hom_ext (baseMap p ≫ _) (h.from _)])
  exact .ofUniqueHom f (fun A g => S.ext fun x => by
    rw [hf]
    obtain ⟨a,ha⟩ := S.bij.2 (x ≫ g)
    rw [← ha,h.hom_ext a (h.from _)])

end Scene

abbrev dot (k : Type) [Field k] : Aff k := op (CommAlgCat.of k k)

def dot_terminal : IsTerminal (dot k) :=
  .ofUniqueHom (fun _ => (CommAlgCat.ofHom (Algebra.ofId _ _)).op)
    (fun _ _ => by apply Quiver.Hom.unop_inj; ext)

lemma prod_iso [HasBinaryProducts C] {A B X T : C} {p : X ⟶ A} {q : X ⟶ B}
    {f : A ⟶ T} {g : B ⟶ T} (s : IsPullback p q f g) (h : IsTerminal T) :
    IsIso (prod.lift p q) := by
  obtain ⟨i,hp,hq⟩ := s.exists_lift prod.fst prod.snd (h.hom_ext _ _)
  refine ⟨i,s.hom_ext ?_ ?_,prod.hom_ext ?_ ?_⟩ <;>
    simp only [Category.assoc, hp,hq,prod.lift_fst,prod.lift_snd,Category.id_comp]

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
