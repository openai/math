module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Deck
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Tame

/-!
# Division torsors
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Modularity.TateModule

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

variable {k K L : Type} [Field k] [Field K] [Field L]
  {G H : AGp (Sp k)} {s : (Sp k).pt K} {t : (Sp k).pt L}
  {n : ℕ}

section

variable [IsSepClosed K] [IsSepClosed L]

public lemma finite_torsion (a : G.Good) (s : (Sp k).pt K) (hn : (n : k) ≠ 0) :
    Finite (torsion (G.pt s) n) := by
  obtain ⟨_,_,_⟩ := a.division hn
  have h := (n : G.End).finite_strict (s := s) (isStrictCenter_field default) 0
  rw [AGp.natCast_pt] at h
  exact h

public lemma surj_smul (a : G.Good) (s : (Sp k).pt K) (hn : (n : k) ≠ 0) :
    Function.Surjective (fun x : G.pt s => n • x) := by
  obtain ⟨_,_,_⟩ := a.division hn
  have h := (n : G.End).surjective_strict (s := s) (isStrictCenter_field default)
  rw [AGp.natCast_pt] at h
  exact h

public lemma bij_torMap (a : G.Good) (i : K →+* L) (e : s.map i = t)
    (hn : (n : k) ≠ 0) : Function.Bijective (torMap n (G.map i e)) := by
  obtain ⟨_,_,_⟩ := a.division hn
  have h := (n : G.End).bijOn_strict (isStrictCenter_field default) (isStrictCenter_field default)
    _ e 0
  rw [map_zero, AGp.natCast_pt, AGp.natCast_pt] at h
  exact h.bijective

end

public lemma tr_comp (f : G ⟶ H) (x : G.ratPt) :
    G.ratTranslation x ≫ f.alg = f.alg ≫ H.ratTranslation (f.pt _ x) := by
  apply G.act_ext H
  intros
  simp

variable [IsAlgClosed k]

private lemma tr_aux (a : G.Good) (hn : (n : k) ≠ 0) [IsSepClosed K]
    (x y : G.pt s) (e : n • x = n • y) :
    ∃! t : torsion G.ratPt n, x.val.hom ≫ (G.ratTranslation t).hom = y.val.hom := by
  have h : Function.Bijective (torMap n (G.ratMap s)) := bij_torMap a _ _ hn
  refine (existsUnique_congr ?_).mp (h.existsUnique ⟨y-x, show n • (y-x) = 0 by rw [smul_sub,e,sub_self]⟩)
  intro t
  rw [Subtype.ext_iff]
  change G.ratMap s t = y-x ↔ _
  rw [eq_sub_iff_add_eq',AGp.pt.ext_iff,← AGp.pt_ratTranslation,Scheme.pt.ext_iff]
  rfl

private lemma tr_aux' (a : G.Good) (hn : (n : k) ≠ 0) [IsSepClosed K]
    (x y : Sp K ⟶ G.alg.X) (e : x ≫ (n : G.End).alg.hom = y ≫ (n : G.End).alg.hom) :
    ∃! t : torsion G.ratPt n, x ≫ (G.ratTranslation t).hom = y := by
  let s : (Sp k).pt K := ⟨x ≫ G.alg.π⟩
  obtain ⟨x',hx⟩ : ∃ x' : G.pt s, x'.val.hom = x :=
    ⟨G.mkPt ⟨x⟩ rfl, rfl⟩

  obtain ⟨y',hy⟩ : ∃ y' : G.pt s, y'.val.hom = y := by
    refine ⟨G.mkPt ⟨y⟩ (Scheme.pt.ext ?_), rfl⟩
    change y ≫ G.alg.π = x ≫ G.alg.π
    rw [← (n : G.End).alg.over,← Category.assoc,← Category.assoc,e]
  rw [← hx, ← hy] at e ⊢
  have h : (n : G.End).pt s x' = (n : G.End).pt s y' := by
    rw [AGp.pt.ext_iff,← AGp.alg_val,← AGp.alg_val]
    exact Scheme.pt.ext e
  rw [AGp.natCast_pt] at h
  exact tr_aux a hn _ _ h

public def division (a : G.Good) (hn : (n : k) ≠ 0) :
    Deck (torsion G.ratPt n) (n : G.End).alg.hom where
  tr t := (G.ratTranslation t).hom
  etale := (a.division hn).2.1
  surj := by
    obtain ⟨_,_,_⟩ := a.division hn
    intro x
    obtain ⟨t⟩ := (x.nonempty_lift_iff (n : G.End).alg.hom).mpr
      ((n : G.End).alg.hom.surjective _)
    exact ⟨t.up,t.push_up⟩
  «over» t := by
    have : (n : G.End).pt _ t.val = 0 := by rw [AGp.natCast_pt]; exact t.2
    rw [← SFT.comp_hom, tr_comp, this, AGp.ratTranslation_zero, Category.comp_id]
  comp g h := congrArg SFT.Hom.hom (G.ratTranslation_add g h).symm
  torsor := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain rfl : i = j := congrArg OverPoint.idx e
    simpa [OverPoint.push] using
      (tr_aux' (K := i.carrier) a hn x y (eq_of_heq (OverPoint.mk.inj e).2))

public lemma division_cl_pull (a : G.Good) (hn : (n : k) ≠ 0)
    (b : H.Good) {m : ℕ} (hm : (m : k) ≠ 0)
    (f : torsion G.ratPt n →+ torsion H.ratPt m)
    (u v : G ⟶ H) (h : (n : G.End) ≫ v = u ≫ (m : H.End))
    (hf : ∀ x, u.pt _ x.val = (f x).val)
    {A : Type} [AddCommGroup A] (χ : torsion H.ratPt m →+ A) :
    (division a hn).cl (χ.comp f) =
      (Et.pull A v.alg.hom).H 1 ((division b hm).cl χ) := by
  refine Deck.cl_pull _ _ _ u.alg.hom _
    (by rw [← SFT.comp_hom,← SFT.comp_hom,← AGp.comp_alg,← AGp.comp_alg,h])
    (fun g => ?_) χ
  change (G.ratTranslation g).hom ≫ _ = _ ≫ (H.ratTranslation (f g)).hom
  rw [← SFT.comp_hom, tr_comp, hf, SFT.comp_hom]

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
