module

public import OAI.NumberTheory.Langlands.AG.Parameter.NearPatch
import OAI.NumberTheory.Langlands.AG.EQC.Atlas
import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-! # Descent of sections through choices -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Parameter
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X U : Space k} {G : GD X}
    {A B : CommAlgCat.{0} k}

open EQC

variable {t : Parameter G} {f : U ⟶ X}
    (L : VLine t) {s : (t.RestrictV f L).Sec}
    (hs : (t.RestrictV f L).Extends s)
    (hi : (t.RestrictV f L).line.sheaf.Inv s)

private def twin (s : (t.RestrictV f L).Sec) :
    ((QC.pull (t.pour f)).obj L.line.sheaf.val).Sec where
  eval
    | .inl u => s.eval u
    | .inr x => (L.frame _ x.2).vec
  naturality := by
    rintro A B (u|x) _ φ rfl
    · exact s.naturality φ rfl
    · exact L.map φ rfl _ _

include hs in
private lemma twin_fresh (x : (t.split f) A) (hx : t.Fresh ((t.pour f).app x)) :
    (twin L s).eval x = (L.frame _ hx).vec := by
  cases x
  · exact hs _ hx
  · rfl

include hs hi

private lemma twin_act {x y : t.split f A} {a} (e : G.Edge a ((t.pour f).app x) ((t.pour f).app y)) :
    L.line.sheaf.act e ((twin L s).eval x) = (twin L s).eval y := by
  by_cases hx : t.Fresh ((t.pour f).app x)
  · rw [twin_fresh L hs x hx,twin_fresh L hs y ((fresh_iff e).mp hx)]
    exact L.act e _ _
  obtain ⟨u, rfl⟩ := choices_fresh.resolve_right hx
  obtain ⟨v, rfl⟩ := choices_fresh.resolve_right ((fresh_iff e).not.mp hx)
  exact hi (choice_edge (x := u) (y := v) (f:=f) e)

private lemma descHom (h : t.ZarNear f) :
    ∃ g : unit G ⟶ L.line.sheaf, L.Extends (.ofHom g.hom) ∧ (QC.Sec.ofHom g.hom).pull f = s := by
  obtain ⟨g,hg⟩ := EQC.exists_hom (T := unit G) (R := L.line.sheaf) h.pour.fpqc
    (twin L s).hom (by
      intro A x y a e v
      change v • _ = L.line.sheaf.act e (v • _)
      erw [map_smul,twin_act L hs hi e])
  have hv {A} (x : t.split f A) :
      g.hom.app ((t.pour f).app x) (1 : A) = (twin L s).eval x :=
    (congrArg (fun t => t.app x (1 : A)) hg).trans (one_smul A _)
  exact ⟨g, fun _ x hx => hv (.inr ⟨x,hx⟩), QC.Sec.ext (fun _ u => hv (.inl u))⟩

lemma ZarNear.desc (h : t.ZarNear f) :
    ∃ r, L.Extends r ∧ r.pull f = s := by
  obtain ⟨_,p,q⟩ := descHom L hs hi h
  exact ⟨_,p,q⟩

private lemma zero_of_basis (h : t.ZarNear f)
    (hb : ∀ {A} (u : U A), Function.Bijective (s.hom.app u)) :
    (0 : VDiv t) = L.div := by
  obtain ⟨g,p,q⟩ := descHom L hs hi h
  have : IsIso g := by
    suffices hr : IsIso (QC.Sec.ofHom g.hom).hom by
      rw [QC.Sec.hom_ofHom] at hr
      have : IsIso ((forget G).map g) := hr
      exact isIso_of_reflects_iso g (forget G)
    apply QC.isIso_of_local
    intro A _ x
    by_cases hx : IsUnit (t.val x)
    · change Function.Bijective (fun a : A => a • (QC.Sec.ofHom g.hom).eval x)
      rw [p _ hx]
      refine Function.bijective_iff_has_inverse.mpr ⟨(L.frame x hx).coeff, ?_, (L.frame x hx).coeff_smul_vec⟩
      intro a
      exact ((L.frame x hx).coeff_smul _ a).trans (by simp)
    · obtain ⟨u,rfl⟩ := h.local_lift hx
      rw [← q] at hb
      exact hb u
  exact ((VLine.one t).div_eq_iff L).mpr ⟨(asIso g : unit G ≅ L.line.sheaf), p⟩

omit hs hi

lemma ZarNear.injective (h : t.ZarNear f) :
    Function.Injective (VDiv.pull (G.restrictMap f) (t.choicesAway f)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro d
  induction d with | div L =>
    intro e
    obtain ⟨i,p⟩ := ((VLine.one _).div_eq_iff (t.RestrictV f L)).mp e.symm
    apply Eq.symm
    apply zero_of_basis L (s := QC.Sec.ofHom i.hom.hom) p _ h
    · erw [QC.Sec.hom_ofHom]
      intro A u
      exact (((EQC.forget _).mapIso i).hom.app_bijective u)
    · intro A x y _ he
      exact (i.hom.app_act he (1 : A)).symm

end OAI.NumberTheory.Langlands.AG.Parameter
