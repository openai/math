module

public import OAI.NumberTheory.Langlands.AG.SecFamily
public import OAI.NumberTheory.Langlands.AG.QC.PushSpec
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.QC.ChartData
import OAI.NumberTheory.Langlands.AG.RingProperty
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Pushforward on charts
-/

open CategoryTheory Function
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC
open Space

variable {k : Type} [CommRing k] {X Y : Space k}
variable {A B C : CommAlgCat.{0} k}
variable {f : X ⟶ Y} {M : QC X} {L N : QC Y}
variable {y : Y A} {z : Y B}
variable (g : (pull f).obj N ⟶ M)

@[expose] public section

/-- The map to sections over an affine base change. -/
def pushSections (y : Y A) (n : N.obj y) :
    ((pull (pb.fst f (ofPoint y))).obj M).Sec where
  eval t := g.app t.val.1 (N.map t.val.2 t.property.symm n)
  naturality := by
    intro B C t u φ h
    subst u
    change M.map φ rfl (g.app _ _) = g.app _ _
    erw [← g.naturality φ rfl]
    exact congrArg _ (N.map_map ..)

set_option backward.isDefEq.respectTransparency.types false in
lemma pushSections_add (n n' : N.obj y) :
    pushSections g y (n+n') = pushSections g y n + pushSections g y n' :=
  Sec.ext fun _ t => by simp [pushSections]; exact g.app_add ..

set_option backward.isDefEq.respectTransparency.types false in
lemma pushSections_smul (a : A) (n : N.obj y) :
    pushSections g y (a • n) = Sec.scale (pb.snd f (ofPoint y)) a (pushSections g y n) :=
  Sec.ext fun _ t => by simp [pushSections]; exact g.app_smul ..

lemma pushSections_comp (a : L ⟶ N) (v : L.obj y) :
    pushSections ((pull f).map a ≫ g) y v = pushSections g y (a.app y v) :=
  Sec.ext fun _ t => congrArg (g.app t.val.1) (a.naturality ..)

/-- Pushforward property at a point. -/
def IsPushAt (y : Y A) : Prop :=
  Bijective (pushSections g y)

def IsPushAt.model {g : (pull f).obj N ⟶ M} (h : IsPushAt g y) :
    SecModel (pb.snd f (ofPoint y)) ((pull (pb.fst f (ofPoint y))).obj M) where
  P := N.obj y
  sec := { Equiv.ofBijective _ h with map_add' := pushSections_add g }
  smul a n _ t := congrArg (fun s => s.eval t) (pushSections_smul g a n)

namespace SecFamily
variable (S : SecFamily f M)

def compare (S : SecFamily f M) (g : (pull f).obj N ⟶ M) (y : Y A) :
    N.obj y →ₗ[A] S.P y :=
  (S.model y).mkMap _ (pushSections g y) (pushSections_add _) (pushSections_smul _)

lemma eval_compare (φ : A ⟶ B) (x : X B) (e : f.app x = Y.map φ y) (v : N.obj y) :
    S.eval φ x e (S.compare g y v) = g.app x (N.map φ e.symm v) :=
  (S.model y).eval_of_sec ⟨(x, φ), e⟩ (pushSections g y v)

lemma map_compare (φ : A ⟶ B) (e : Y.map φ y = z) (v : N.obj y) :
    S.map φ e (S.compare g y v) = S.compare g z (N.map φ e v) := by
  apply S.ext
  intro C ψ x h
  rw [eval_map, eval_compare, eval_compare, QC.map_map]

lemma compare_comp (a : L ⟶ N) (v : L.obj y) :
    S.compare ((pull f).map a ≫ g) y v = S.compare g y (a.app y v) :=
  congrArg (S.model y).sec.symm (pushSections_comp g a v)

lemma bijective_iff (S : SecFamily f M) (g : (pull f).obj N ⟶ M) (y : Y A) :
    Bijective (S.compare g y) ↔ IsPushAt g y :=
  (S.model y).sec.symm.bijective.of_comp_iff' (pushSections g y)

end SecFamily
end

namespace SecFamily
variable (S : SecFamily f M) [IsScheme Y]

lemma ext_compare {g g' : (pull f).obj N ⟶ M}
    (h : ∀ ⦃A⦄ (y : Y A), IsChart y → ∀ n, S.compare g y n = S.compare g' y n) :
    g = g' :=
  pull_hom_ext f fun _ _ y hy x φ e v => by
    rw [← S.eval_compare _ _ x e.symm, ← S.eval_compare _ _ x e.symm, h y hy]

lemma isPush (h : ∀ ⦃A⦄ (y : Y A), IsChart y → Bijective (S.compare g y)) :
    IsPush g := by
  intro L
  constructor
  · intro a b e
    dsimp only at e
    exact chart_hom_ext fun _ y hy v => (h y hy).1 (by
      rw [← S.compare_comp, ← S.compare_comp, e])
  · intro j
    let a {A} (y : Y A) (hy : IsChart y) : L.obj y →ₗ[A] N.obj y :=
      (LinearEquiv.ofBijective _ (h y hy)).symm.toLinearMap ∘ₗ S.compare j y
    have ha {A} (y : Y A) (hy : IsChart y) (v) :
        S.compare g y (a y hy v) = S.compare j y v :=
      (LinearEquiv.ofBijective _ (h y hy)).apply_symm_apply _
    obtain ⟨b, hb⟩ := exists_chart_hom (@a) (by
      intro A B y z hy hz φ e v
      apply (h z hz).1
      rw [ha z hz, ← S.map_compare g, ha y hy, S.map_compare])
    exact ⟨b, S.ext_compare (by
      intro A y hy v; rw [S.compare_comp, hb y hy, ha y hy])⟩

def chartData (hs : ShortOver f) (S : SecFamily f M) : ChartData Y where
  obj y _ := S.P y
  map _ _ := S.map
  map_map _ _ _ := S.map_map
  isBC hy hz φ e := S.isBC_flat hs φ e (hy.ring_flat hz e)

lemma construct (hs : ShortOver f) :
    ∃ (N : QC Y) (g : (pull f).obj N ⟶ M),
      ∀ ⦃A⦄ (y : Y A), IsChart y → Bijective (S.compare g y) := by
  obtain ⟨N, e, he⟩ := (chartData hs S).exists_qc
  change ∀ _ _ y z hy hz φ h n, e z hz (N.map φ h n) = S.map φ h (e y hy n) at he
  obtain ⟨g, hg⟩ := exists_pull_hom (M := N) (N := M) f
    (fun _ _ y hy x φ h => (S.eval φ x h.symm).comp (e y hy).toLinearMap)
    (by
      intro A B C y hy x z φ ψ h h' n
      exact S.map_eval φ x h.symm ψ h' (e y hy n))
    (by
      intro A B C y z hy hz x φ ψ h h' n
      change S.eval ψ x _ (e z hz _) = _
      erw [he A B y z hy hz, S.eval_map]
      rfl)
  refine ⟨N, g, fun A y hy => ?_⟩
  have : (S.compare g y : N.obj y → S.P y) = e y hy := by
    funext n
    apply S.ext
    intro B φ x h
    rw [S.eval_compare]
    exact hg y hy x φ h.symm n
  rw [this]
  exact (e y hy).bijective

end SecFamily

public section

lemma IsPush.exists_iso {g : (pull f).obj N ⟶ M} {j : (pull f).obj L ⟶ M}
    (hg : IsPush g) (hj : IsPush j) :
    ∃ e : N ≅ L, (pull f).map e.hom ≫ j = g := by
  obtain ⟨a, ha⟩ := (hj _).2 g
  obtain ⟨b, hb⟩ := (hg _).2 j
  dsimp only at ha hb
  refine ⟨⟨a, b, (hg _).1 ?_, (hj _).1 ?_⟩, ha⟩ <;> dsimp only <;>
    rw [Functor.map_comp, Category.assoc]
  · rw [hb, ha, (pull f).map_id, Category.id_comp]
  · rw [ha, hb, (pull f).map_id, Category.id_comp]

variable [IsScheme Y]

lemma isPush_iff_chart (hs : ShortOver f) :
    IsPush g ↔ ∀ ⦃A⦄ (y : Y A), IsChart y → IsPushAt g y := by
  obtain ⟨S⟩ := SecFamily.nonempty hs M
  constructor
  · intro hg A y hy
    obtain ⟨L, j, h⟩ := S.construct hs
    obtain ⟨e, rfl⟩ := hg.exists_iso (S.isPush j h)
    rw [← S.bijective_iff]
    exact (show ⇑(S.compare ((pull f).map e.hom ≫ j) y) =
      (S.compare j y) ∘ (e.hom.app y) from funext (S.compare_comp j e.hom)) ▸
      (h y hy).comp (e.hom.app_bijective y)
  · exact fun h => S.isPush g fun _ y hy => (S.bijective_iff ..).mpr (h y hy)

lemma hasPush_of_short (hs : ShortOver f) : HasPush f := by
  apply hasPush_of_exists
  intro M
  obtain ⟨S⟩ := SecFamily.nonempty hs M
  obtain ⟨N, g, h⟩ := S.construct hs
  exact ⟨N, g, S.isPush g h⟩

end
end OAI.NumberTheory.Langlands.AG.QC
