module

public import OAI.NumberTheory.Langlands.AG.GD.Surface
public import OAI.NumberTheory.Langlands.AG.Fluid.Pad
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Hypercovers for groupoids

Flat points are dense for descent in the sense of `Fluid.Mark`, when
the groupoid is flat and has a global affine atlas. Under qcqs
hypotheses we also construct a Pad (hypercover with singleton levels).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover Space

namespace GD
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B C D : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C}

set_option backward.isDefEq.respectTransparency.types false in
private lemma restrict {f : X ⟶ Spec C} {a : C ⟶ A} {b : C ⟶ B}
    {φ : A ⟶ D} {ψ : B ⟶ D}
    (h : f.app x = a) (i : f.app y = b) (e : X.map φ x = X.map ψ y) :
    a ≫ φ = b ≫ ψ := by
  subst a b
  simpa using congrArg f.app e

lemma dense (g : G.CanNet) : G.flatMark.Dense G.select where
  flat i φ h := ⟨⟨_, Pair.flat_map i.property h⟩, G.jump φ rfl, rfl⟩
  seed x := by
    obtain ⟨_, y, fy, sy⟩ := g.atlas
    refine (sy x).mono ?_
    rintro _ φ ⟨ψ, e⟩
    exact ⟨_, G.jump φ rfl, rfl, _, ⟨y, fy⟩, ⟨G.jump ψ e⟩⟩
  span := by
    intro _ _ _ i j _ a b
    have := Pair.scheme (x := i.val) g j.property
    refine (zar_factors_chart (Pair.assign a b)).fpqc.mono ?_
    rintro _ _ ⟨_, p, hp, ψ, r⟩ y f rfl
    have fp := hp.locally RingHom.Flat
    obtain ⟨w, l, u, fw, rfl⟩ := Pair.realize g i.property j.property fp
    obtain ⟨d, -, ld, ud⟩ := Pair.lift l u _ _ ψ (r.trans (Pair.post a b f))
    exact ⟨⟨_, ⟨w, fw⟩, l, u⟩, fp, d, ld, ud⟩
  triangle := by
    intro _ _ _ _ _ _ _ e d t _ hd ht _ a b c l m r
    obtain ⟨s⟩ := exists_surface e d t g hd ht
    obtain ⟨q, L, M, R⟩ := s.classify a b c l m r
    have := s.scheme
    refine (zar_factors_chart q).fpqc.mono ?_
    rintro _ φ ⟨_, p, hp, ψ, eq⟩
    obtain ⟨w, u, v, z, fw, pl, pm, pr, h⟩ := s.realize p (hp.locally _)
    exact ⟨_, ⟨w, fw⟩, ψ, u, v, z, restrict pl L eq, restrict pm M eq, restrict pr R eq, h⟩

lemma hasAtlas (X : Space k) [QcqsScheme X] :
    ∃ A, ∃ x : X A, Flat (ofPoint x) ∧ FpqcSurj (ofPoint x) := by
  obtain ⟨U, j, ⟨A, ⟨e⟩⟩, fj, sj⟩ := affine_flat_atlas X
  have h : FpqcSurj e.hom := fun _ x =>
    .of_forall fun φ => ⟨e.inv.app (U.map φ x), congrArg (·.app (U.map φ x)) e.inv_hom_id⟩
  refine ⟨A, (e.hom ≫ j).app (𝟙 A), ?_⟩
  rw [ofPoint_app_id]
  exact ⟨((OpenImm.of_isIso _).locally _).comp fj, h.comp sj⟩

lemma exists_pad (g : G.GoodNet) :
    ∃ p : Pad G.token, p.Covers ∧ FpqcSurj (ofPoint (X := X) p.x) := by
  obtain ⟨R, x, fx, sx⟩ := g.atlas
  have := Pair.qcqs (x := x) g fx
  obtain ⟨S, p, fp, sp⟩ := hasAtlas (G.pairSpace x x)
  obtain ⟨y, l, r, fy, rfl⟩ := Pair.realize g.toCanNet fx fx fp
  let i : G.flatMark.obj R := ⟨x, fx⟩
  let k : Mark.Edge i i := ⟨_, ⟨y, fy⟩, l, r⟩
  obtain ⟨s⟩ := exists_surface k k k g.toCanNet fp fp
  have := s.qcqs g
  obtain ⟨T, h, fh, sh⟩ := hasAtlas s.space
  obtain ⟨z, e, d, t, -, hl, hm, hr, L, M, H⟩ := s.realize h fh
  refine ⟨⟨R, S, T, x, y, z, l, r, e, d, t, L, M, H⟩, ⟨?_, ?_, ?_⟩, sx⟩
  · intro _ w
    refine (sx w).mono ?_
    rintro _ _ ⟨ψ, eq⟩ _ f rfl
    exact ⟨⟨ψ, ⟨label f, by
      change G.Edge _ (X.map ψ x) _
      rw [show X.map ψ x = _ from eq]
      exact label_edge f⟩⟩⟩
  · intro _ _ a b
    refine (sp (Pair.assign a b)).mono ?_
    rintro _ _ ⟨ψ, eq⟩ _ f rfl
    obtain ⟨u, -, hu⟩ := Pair.lift l r _ _ ψ (eq.trans (Pair.post a b f))
    exact ⟨u, hu⟩
  · intro _ w a b c left mid right
    obtain ⟨q, ql, qm, qr⟩ := s.classify a b c left mid right
    refine (sh q).mono ?_
    rintro _ _ ⟨ψ, eq⟩ _ f rfl
    obtain ⟨u, rfl, eu⟩ := (all_cart e).lift ψ (a ≫ₐ f) (restrict hl ql eq)
    refine ⟨u, eu, (all_cart k.l).ext (restrict hm qm eq) ?_,
      (all_cart k.l).ext (restrict hr qr eq) ?_⟩
    · change k.l ≫ₐ d ≫ₐ u = k.l ≫ₐ b ≫ₐ f
      erw [← Fluid.assoc, ← M, Fluid.assoc, eu, ← Fluid.assoc, mid, Fluid.assoc]
    · change k.l ≫ₐ t ≫ₐ u = k.l ≫ₐ c ≫ₐ f
      erw [← Fluid.assoc, ← L, Fluid.assoc, eu, ← Fluid.assoc, left, Fluid.assoc]

end GD
end OAI.NumberTheory.Langlands.AG
