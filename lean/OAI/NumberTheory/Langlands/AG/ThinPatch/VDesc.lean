module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.Patch
public import OAI.NumberTheory.Langlands.AG.ThinPatch.CompareTrace
public import OAI.NumberTheory.Langlands.AG.Cocycle
public import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Descending vertical lines
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

namespace ThinPatch

open QC
variable {t : Param X} {f : U ⟶ X} (L : VLine (t.over f)) {i j : Bool}

def localLine : ∀ i, VLine (t.over (side t f i))
  | true => L
  | false => VLine.one _

abbrev M (i) := sheaf (localLine L i)
abbrev W (x : Patch t f i A) := (M L i).obj x
abbrev F (x : Patch t f i A) (hx : UnitAt t f x) :=
  (localLine L i).frame x hx

def framed {x : Patch t f i A} {y : Patch t f j A}
    (hx : UnitAt t f x) (hy : UnitAt t f y) : W L x →ₗ[A] W L y :=
  ((F L x hx).coeffL.trans (F L y hy).coeffL.symm).toLinearMap

lemma framed_vec {x : Patch t f i A} {y : Patch t f j A} (hx hy) :
    framed L hx hy (F L x hx).vec = (F L y hy).vec := by
  apply (F L y hy).coeffL.injective
  rw [framed, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  simp

namespace Twist

variable {L} (g : Twist L)

def tr : ∀ {i j} (x : Patch t f i A) (y : Patch t f j A)
    (_ : (side t f i).app x = (side t f j).app y), W L x →ₗ[A] W L y
  | true, true, x, y, e => g.map.appL ⟨⟨x,y⟩,e⟩
  | false, _, x, _, e => framed L (unit_left x) ((unit_left x).tr e)
  | true, false, _, y, e => framed L ((unit_left y).tr e.symm) (unit_left y)

lemma tr_vec (x : Patch t f i A) (y : Patch t f j A) (e hx hy) :
    g.tr x y e (F L x hx).vec = (F L y hy).vec := by
  cases i <;> cases j <;> try exact framed_vec L hx hy
  exact g.frame e hx hy

def cocycle (u : Reduced U) (r : Reduced (Triple f)) :
    Cocycle (side t f) (M L) where
  tr := g.tr
  refl := by
    intro i A x m
    cases i
    · rw [← (F L x (unit_left x)).coeff_smul_vec m, map_smul, tr_vec]
    exact g.diag u x m
  trans := by
    intro i j l A x y z e d m
    by_cases h : UnitAt t f x
    · rw [← (F L x h).coeff_smul_vec m, map_smul, map_smul, map_smul,
        tr_vec _ _ _ _ _ (h.tr e),
        tr_vec _ _ _ _ _ (h.tr (e.trans d)), tr_vec]
    have hy : ¬ UnitAt t f y := fun k => h (k.tr e.symm)
    have hz : ¬ UnitAt t f z := fun k => hy (k.tr d.symm)
    obtain rfl := true_of h
    obtain rfl := true_of hy
    obtain rfl := true_of hz
    exact g.comp r e d m
  naturality := by
    intro i j A B x y φ e m
    by_cases h : UnitAt t f x
    · rw [← (F L x h).coeff_smul_vec m, map_smul, QC.map_smul', QC.map_smul',
        map_smul, tr_vec _ _ _ _ _ (h.tr e)]
      erw [(localLine L i).map φ rfl h (h.map φ),
        (localLine L j).map φ rfl _ ((h.tr e).map φ), tr_vec]
    have hy : ¬ UnitAt t f y := fun k => h (k.tr e.symm)
    obtain rfl := true_of h
    obtain rfl := true_of hy
    exact (g.map.naturality (x := ⟨⟨x,y⟩,e⟩) φ rfl m).symm

end Twist

def stillLine (L : QC.Line X) : ELine (GD.discrete X) where
  sheaf := {
    val := L.sheaf
    act := fun {A x y _} h => (show x = y from h.src.symm.trans h.tgt) ▸ LinearMap.id
    act_bij := by
      rintro _ _ _ _ ⟨rfl,rfl⟩
      exact Function.bijective_id
    act_act := by
      rintro _ _ _ _ _ _ _ ⟨rfl,rfl⟩ h
      cases h.src.symm.trans h.tgt
      intros; rfl
    map_act := by
      rintro _ _ _ _ _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      intros; rfl }
  isLine := L.isLine


def discIso {E N : EQC (GD.discrete X)} (e : E.val ≅ N.val) : E ≅ N :=
  EQC.mkIso e (by
    rintro _ _ _ _ ⟨rfl,rfl⟩ v
    exact (congrArg _ (E.act_id v)).trans (N.act_id _).symm)

abbrev over (f : U ⟶ X) (L : VLine t) : VLine (t.over f) :=
  L.pull (GD.fromDiscrete _ f) (fun _ _ h => h)

lemma Twist.desc {L : VLine (t.over f)} (g : Twist L)
    (h : Both t f) (u : Reduced U) (r : Reduced (Triple f)) :
    ∃ D : VLine t, (over f D).Rel L := by
  obtain ⟨N,a,c⟩ := (g.cocycle u r).exists_glue h
  have n : N.IsLine := by
    apply FpqcJoint.hasRank h
    intro i A x
    exact ((localLine L i).line.isLine x).equiv (appEquiv (a i).symm x)
  let D : Line X := ⟨N,n⟩
  let fr {A} (x : X A) (hx : IsUnit (t.val x)) : D.Frame x :=
    ⟨((F L (leftPoint t f x hx) hx).transport
      (L' := D.pull (side t f false)) (a false).symm).coeffL⟩
  have mp : ∀ ⦃A B⦄ ⦃x : X A⦄ ⦃y : X B⦄ (φ : A ⟶ B) (e : X.map φ x = y) (hx hy),
      N.map φ e (fr x hx).vec = (fr y hy).vec := by
    intro A B x y φ e hx hy
    have d : (Patch t f false).map φ (leftPoint t f x hx) = leftPoint t f y hy :=
      Subtype.ext e
    exact ((a false).inv.naturality φ d _).symm.trans
      (congrArg _ ((localLine L false).map φ d hx hy))
  refine ⟨⟨stillLine D,fr,@mp,?_⟩,discIso (a true),?_⟩
  · rintro _ _ _ _ ⟨rfl,rfl⟩ _ _; rfl
  intro A y hy
  let x := leftPoint t f (f.app y) hy
  have d := c false true x y rfl ((a false).inv.app x (F L x hy).vec)
  rw [QC.hom_inv_app] at d
  erw [QC.move_rfl] at d
  exact d.symm.trans (g.tr_vec (j := true) x y rfl hy hy)

end ThinPatch
end OAI.NumberTheory.Langlands.AG
