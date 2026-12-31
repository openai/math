module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Basis
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Flow.Kill

/-! # Vanishing criterion on a fixed space -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG Space CategoryTheory

variable (S : Site) {ι : Type*} [Preorder ι] {X : Spc}

private lemma near_germ {U} (u : U ⟶ X) (hu : S.Chart u)
    (A : Psh X) (p : S.Pt U) (x : A.val u)
    (h : A.germ (⟨_, u, hu, p.x, rfl⟩ : S.Nhd (p.map u).x) x = 0) :
    p.Near (fun g => A.r u g x = 0) := by
  obtain ⟨⟨V, v, hv, q, hq⟩, ⟨g, e, d⟩, z⟩ := (A.germ_eq_zero _ _).mp h
  change V ⟶ U at g
  change g ≫ u = v at e
  subst v
  refine ⟨V, g, S.cancel hu hv, z, ⟨_, q⟩, ?_⟩
  exact congrArg (Site.Pt.mk _) d

variable [S.Spatial] [IsDirectedOrder ι]

private lemma fixed_cover
    (A : ι → Psh X)
    (t : ∀ {i j}, i ≤ j → (A i).Hom (A j))
    (comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), (t b).comp (t a) = t (a.trans b))
    (loc : ∀ (p : S.Pt X) (i : ι) (x : (A i).stalk S p.x),
      ∃ j, ∃ a : i ≤ j, (t a).stalk S p.x x = 0)
    (i : ι) {U} [QcqsScheme U] (u : U ⟶ X) (hu : S.Chart u)
    (x : (A i).val u) :
    ∃ (j : ι) (a : i ≤ j) (Q : Family U),
      Coeff.Flow.Good S S.QMap Q ∧ ∀ v, (A j).r u (Q.u v) ((t a).app u x) = 0 := by
  let P {V} (g : V ⟶ U) :=
    ∃ (j : ι) (a : i ≤ j), (A j).r u g ((t a).app u x) = 0
  have hn (p : S.Pt U) : p.Near (@P) := by
    obtain ⟨j, a, h⟩ := loc (p.map u) i
      ((A i).germ (⟨U, u, hu, p.x, rfl⟩ : S.Nhd (p.map u).x) x)
    rw [Psh.Hom.stalk_germ] at h
    obtain ⟨V, g, hg, z, hp⟩ := near_germ S u hu _ p _ h
    exact ⟨V, g, hg, ⟨j, a, z⟩, hp⟩
  have hm {V W} {g : V ⟶ U} (hg : P g) (f : W ⟶ V) : P (f ≫ g) := by
    obtain ⟨j, a, z⟩ := hg
    exact ⟨j, a, by rw [← Psh.r_r, z, map_zero]⟩
  obtain ⟨Q, fin, cov, test, hx⟩ := S.finite_qCover hm hn
  choose j a z using hx
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_le j
  obtain ⟨n, b, c⟩ := exists_ge_ge i k
  refine ⟨n, b, Q, ⟨cov, fin, test⟩, fun v => ?_⟩
  rw [← comp (a v) ((hk v).trans c), Psh.Hom.comp_app, AddMonoidHom.comp_apply,
    Psh.Hom.natural, z, map_zero]

namespace Coeff

section Step

private def transition {A B : Coeff X} (f : A.Hom B) : A.Step B := ⟨𝟙 _, f⟩

private lemma cross_transition {A B : Coeff X} (f : A.Hom B) {U} (u : U ⟶ X) :
    (transition f).cross (𝟙 _) (u := u) (v := u) rfl = f.app u := by
  ext i x
  exact congrArg ((f.app u).f i) (A.res_id i x)

private lemma app_H {A B : Coeff X} (f : A.Hom B) (n : ℕ)
    {V : Spc} (v : V ⟶ X) :
    (f.H n).app v = (f.app v).H n := rfl

end Step

public theorem fixed_kill [QcqsScheme X] (A : ι → Coeff X)
    (t : ∀ {i j}, i ≤ j → (A i).Hom (A j))
    (comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), (t b).comp (t a) = t (a.trans b))
    (desc : ∀ i, (A i).Descent S)
    (loc : ∀ (p : S.Pt X) (n : ℕ) (i : ι) (x : ((A i).H n).stalk S p.x),
      ∃ j, ∃ a : i ≤ j, ((t a).H n).stalk S p.x x = 0)
    (n : ℕ) (i : ι) (x : (A i).Ob.H n) :
    ∃ j, ∃ a : i ≤ j, (t a).atX.H n x = 0 := by
  let F : Flow (X := fun _ => X) A := {
    ok := fun {i j} e => ∃ a : i ≤ j, transition (t a) = e
    next := by
      rintro i j k _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a.trans b, by rw [← comp a b]; rfl⟩ }
  have hl (m) : F.LocalKill S S.QMap m := by
    intro l U u hu y
    have := hu.qcqs.scheme
    have hc {i j k} (a : i ≤ j) (b : j ≤ k) :
        ((t b).H m).comp ((t a).H m) = (t (a.trans b)).H m := by
      rw [← comp a b]
      apply Psh.Hom.ext
      funext V v
      rw [Psh.Hom.comp_app, app_H, app_H, app_H, Hom.comp_app, Cx.Hom.comp_H]
    obtain ⟨j, a, Q, good, z⟩ := fixed_cover S _ _ hc (fun p => loc p m) l u hu.chart y
    refine ⟨j, transition (t a), ⟨a, rfl⟩, U, 𝟙 _, u, ?sq, Q, good, ?_⟩
    case sq =>
      change IsPullback _ _ _ (𝟙 _)
      exact IsPullback.of_horiz_isIso
        (show CommSq (𝟙 U) u u (𝟙 X) from ⟨rfl⟩)
    rw [cross_transition]
    exact z
  have hk : F.Kill S.QMap n := F.kill
    (fun i _ u _ _ h => desc i u h.cover) n (fun m _ => hl m)
  obtain ⟨j, _, ⟨a, rfl⟩, z⟩ := hk.global i x
  exact ⟨j, a, by rw [Hom.atX, ← cross_transition]; exact z⟩

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
