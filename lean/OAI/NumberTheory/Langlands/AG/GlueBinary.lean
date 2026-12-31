module

public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.Space.Sheafify

/-!
# Gluing two spaces along an open
-/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y : Space k} (i : W ⟶ X) (j : W ⟶ Y)
variable {A : CommAlgCat.{0} k}

private def relation : (X A ⊕ Y A) → (X A ⊕ Y A) → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ w, i.app w = x ∧ j.app w = y
  | .inr y, .inl x => ∃ w, i.app w = x ∧ j.app w = y

private def rel [Mono i] [Mono j] : Setoid (X A ⊕ Y A) where
  r := relation i j
  iseqv := by
    constructor
    · rintro (_ | _) <;> rfl
    · rintro (_ | _) (_ | _) h <;> first | exact h | exact Eq.symm h
    · rintro (_ | _) (_ | _) (_ | _) <;> simp only [relation]
      all_goals first
        | rintro rfl; exact id
        | rintro h rfl; exact h
        | rintro ⟨x, rfl, rfl⟩ ⟨y, rfl, e⟩; exact congrArg _ (app_injective j e.symm)
        | rintro ⟨x, rfl, rfl⟩ ⟨y, e, rfl⟩; exact congrArg _ (app_injective i e.symm)

section
variable [Mono i] [Mono j]

private def raw : Space k where
  obj A := Quotient (rel i j (A := A))
  map φ := Quotient.map (Sum.map (X.map φ) (Y.map φ)) (by
    rintro (_ | _) (_ | _) h
    · exact congrArg (X.map φ) h
    · obtain ⟨w, rfl, rfl⟩ := h; exact ⟨_, i.naturality φ w, j.naturality φ w⟩
    · obtain ⟨w, rfl, rfl⟩ := h; exact ⟨_, i.naturality φ w, j.naturality φ w⟩
    · exact congrArg (Y.map φ) h)
  map_id x := by
    induction x using Quotient.inductionOn with
    | _ z =>
      cases z
      · exact Quotient.sound (X.map_id _)
      · exact Quotient.sound (Y.map_id _)
  map_comp _ _ x := by
    induction x using Quotient.inductionOn with
    | _ z =>
      cases z
      · exact Quotient.sound (X.map_comp ..)
      · exact Quotient.sound (Y.map_comp ..)

private def left : X ⟶ raw i j where
  app x := Quotient.mk _ (.inl x)
  naturality _ _ := rfl

private def right : Y ⟶ raw i j where
  app x := Quotient.mk _ (.inr x)
  naturality _ _ := rfl

end

variable {i j}

private lemma opens [Zariski X] [Zariski Y] {P : Space k} [Zariski P]
    {u : X ⟶ P} {v : Y ⟶ P} [Mono u] (sq : IsPullback i j u v) (hj : OpenImm j)
    (hc : ∀ ⦃A⦄ (x : P A), ZLocal A fun φ =>
      (∃ a, u.app a = P.map φ x) ∨ ∃ b, v.app b = P.map φ x) :
    OpenImm u := by
  have self : IsPullback (𝟙 X) (𝟙 X) u u :=
    isPullback_of_app rfl (fun _ _ _ h _ => h)
      (fun _ a _ e => ⟨a, rfl, app_injective u e⟩)
  refine TargetLocal.mk_local (P := OpenImm) (relZariski u) fun _ x => (hc x).mono ?_
  rintro _ _ (⟨a, ha⟩ | ⟨b, hb⟩)
  · exact BaseStable.factor OpenImm self (OpenImm.of_isIso _) (pb.isPullback ..)
      (ofPoint a) (by rw [ofPoint_comp, ha])
  · exact BaseStable.factor OpenImm sq hj (pb.isPullback ..)
      (ofPoint b) (by rw [ofPoint_comp, hb])

public lemma OpenImm.glue [Zariski X] [Zariski Y] (hi : OpenImm i) (hj : OpenImm j) :
    ∃ (P : Space k) (u : X ⟶ P) (v : Y ⟶ P), Zariski P ∧
      OpenImm u ∧ OpenImm v ∧ IsPullback i j u v ∧
      ∀ t, t ∈ Set.range (ptMap u) ∨ t ∈ Set.range (ptMap v) := by
  have := hi.mono
  have := hj.mono
  obtain ⟨P, hP, f, hf⟩ := (raw i j).exists_sheafification
  let u := left i j ≫ f
  let v := right i j ≫ f
  have hc : ∀ ⦃A⦄ (x : P A), ZLocal A fun φ =>
      (∃ a, u.app a = P.map φ x) ∨ ∃ b, v.app b = P.map φ x := by
    intro A x
    refine (hf.surj x).mono ?_
    rintro _ _ ⟨a, ha⟩
    obtain ⟨a | b, rfl⟩ := Quotient.mk_surjective a
    · exact .inl ⟨a, ha⟩
    · exact .inr ⟨b, ha⟩
  have : Mono u := by
    rw [Space.mono_iff_injective]
    intro A x y h
    change f.app ((left i j).app x) = f.app ((left i j).app y) at h
    exact LocEq.eq ((hf.inj h).mono fun _ e => Quotient.exact e)
  have : Mono v := by
    rw [Space.mono_iff_injective]
    intro A x y h
    change f.app ((right i j).app x) = f.app ((right i j).app y) at h
    exact LocEq.eq ((hf.inj h).mono fun _ e => Quotient.exact e)
  have comm : i ≫ u = j ≫ v := by
    refine hom_ext fun A w => congrArg f.app (Quotient.sound ?_)
    exact ⟨w, rfl, rfl⟩

  have sq : IsPullback i j u v := by
    refine isPullback_of_app comm (fun _ _ _ h _ => app_injective i h) ?_
    intro A x y e
    have h : ∃ w, i.app w = x := by
      change f.app ((left i j).app x) = f.app ((right i j).app y) at e
      refine hi.relFpqc.exists_lift x (ZLocal.fpqc ((hf.inj e).mono ?_))
      intro B φ h
      have : relation i j (.inl (X.map φ x)) (.inr (Y.map φ y)) :=
        Quotient.exact (s := rel i j) h
      obtain ⟨w, hw, -⟩ := this
      exact ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := h
    exact ⟨w, rfl, app_injective v
      ((congrArg (fun k : W ⟶ P => k.app w) comm.symm).trans e)⟩
  refine ⟨P, u, v, hP, opens sq hj hc,
    opens sq.flip hi (fun _ x => (hc x).mono (fun _ => Or.symm)), sq, ?_⟩
  rintro ⟨A, x, p⟩
  change point x p ∈ Set.range (ptMap u) ∨ point x p ∈ Set.range (ptMap v)
  obtain ⟨B, φ, q, rfl, h⟩ := (hc x p).exists_prime
  rw [← point_map]
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact .inl ⟨point a q, by rw [ptMap_point, ha]⟩
  · exact .inr ⟨point b q, by rw [ptMap_point, hb]⟩

end OAI.NumberTheory.Langlands.AG
