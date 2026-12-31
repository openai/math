module
import OAI.NumberTheory.Langlands.AG.Affine

public import OAI.NumberTheory.Langlands.AG.Gr.Rep
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.Invert
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import Mathlib.Algebra.Module.LinearMap.End

/-! # Installing scalar controls -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}
    {G H : Space k} [Gr G] [Gr H] {X Y Z : Space k}


/-- The scalar group. -/
def knob (k : Type) [Field k] : Space k where
  obj A := Aˣ
  map φ := Units.map φ.hom.toMonoidHom
  map_id _ := Units.ext rfl
  map_comp _ _ _ := Units.ext rfl

instance : Gr (knob k) where
  group A := inferInstanceAs (Group Aˣ)
  base_mul φ _ _ := map_mul (Units.map φ.hom.toMonoidHom) _ _

lemma knob_map_val (φ : A ⟶ B) (u : knob k A) :
    ((knob k).map φ u).val = φ u.val := rfl

instance : Zariski (knob k) := by
  let f : knob k ⟶ AffSpace (pt k) Unit := {
    app u := ((), fun _ => u.val)
    naturality _ _ := rfl }
  have : Mono f := Space.mono_iff_injective f |>.mpr (fun A u v e =>
    Units.ext (congrArg (fun x => x.2 ()) e))
  have h : OpenImm f := by
    apply OpenImm.of_range_units_affine f (fun x => x.2) (fun _ _ _ => rfl)
    · intro A x
      exact ⟨by rintro ⟨u,rfl⟩ i; exact Units.isUnit u,fun h =>
        ⟨(h ()).unit, Prod.ext rfl (funext (fun _ => rfl))⟩⟩
    · exact (AffSpace.affine_π ..).isAffine .pt
  have := h.scheme
  infer_instance


def Rep.withScalar {ι : Type} (r : Rep G ι) : Rep (G ×ₛ knob k) ι where
  act g := g.2.val • r.act g.1
  one {A} x := by change (1 : A) • r.act 1 x = _; rw [r.one,one_smul]
  mul g h x := by
    change (g.2.val * h.2.val) • r.act (g.1*h.1) x =
      g.2.val • r.act g.1 (h.2.val • r.act h.1 x)
    rw [r.mul,map_smul,mul_smul]
  map φ g x := by
    change φ g.2.val • r.act (G.map φ g.1) (φ ∘ x) = _
    rw [r.map]
    exact funext (fun _ => (map_mul φ.hom _ _).symm)

namespace Pilot

variable (D : Pilot G)

/-- Add a unit coordinate with trivial action. -/
def demount : Rep G (D.ι ⊕ Unit) :=
  D.rep.sum (.triv _ _)


end OAI.NumberTheory.Langlands.AG.Gr.Pilot
end
end

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}
    {G H : Space k} [Gr G] [Gr H] {X Y Z : Space k}

namespace Pilot
variable (D : Pilot G) {x : D.ι ⊕ Unit → A}

private def pol (x : D.ι ⊕ Unit → A) := D.P (x ∘ Sum.inl) * x (.inr ())

private def unit (h : IsUnit (pol D x)) : Aˣ := (IsUnit.mul_iff.mp h).2.unit

private def new (h : IsUnit (pol D x)) : D.ι → A :=
  ((unit D h)⁻¹).val • (x ∘ Sum.inl)

private lemma new_good (h : IsUnit (pol D x)) : IsUnit (D.P (new D h)) := by
  rw [new,D.smul_P]
  exact (Units.isUnit _ |>.pow _).mul (IsUnit.mul_iff.mp h).1

private def calibrate (x : D.ι ⊕ Unit → A) (h : IsUnit (pol D x)) :
    (G ×ₛ knob k) A :=
  (D.gauge _ (new_good D h),unit D h)

private lemma calibrate_map (φ : A ⟶ B) (x : D.ι ⊕ Unit → A) (h h') :
    (G ×ₛ knob k).map φ (calibrate D x h) =
      calibrate D (φ ∘ x) h' := by
  have u : Units.map φ.hom.toMonoidHom (unit D h) = unit D h' := Units.ext rfl
  have v : φ ∘ new D h = new D h' := by
    funext i
    rw [new,new,← u,← map_inv]
    exact map_mul φ.hom _ _
  refine Prod.ext ?_ u
  simpa only [v] using! D.map_gauge φ _ (new_good D h) (D.map_unit φ (new_good D h))


private lemma calibrate_equiv (g : (G ×ₛ knob k) A) (x : D.ι ⊕ Unit → A) (h h') :
    calibrate D (D.demount.withScalar.act g x) h' = g * calibrate D x h := by
  let s : Aˣ := g.2
  have u : unit D h' = s * unit D h := Units.ext rfl
  have v : D.rep.act g.1 (new D h) = new D h' := by
    rw [new,new,u,map_smul]
    symm
    change _ • (s.val • D.rep.act g.1 _) = _
    rw [← mul_smul,← Units.val_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  refine Prod.ext ?_ u
  simpa only [v] using! D.equiv g.1 _ (new_good D h) (D.act_unit _ (new_good D h))

private def mounted : Pilot (G ×ₛ knob k) where
  ι := D.ι ⊕ Unit
  rep := D.demount.withScalar
  P := pol D
  deg := D.deg+1
  χ g := g.2.val^(D.deg+1) * D.χ g.1
  χ_unit g := (Units.isUnit _ |>.pow _).mul (D.χ_unit _)
  map_P φ x := by rw [pol,pol,map_mul, ← D.map_P]; rfl
  smul_P a x := by
    change D.P (a • (x ∘ Sum.inl)) * (a * x _) = _
    rw [D.smul_P,pow_succ,pol]
    ac_rfl
  semi g x := by
    change D.P (g.2.val • D.rep.act g.1 (x ∘ Sum.inl)) * (g.2.val * x _) = _
    rw [D.smul_P,D.semi,pow_succ,pol]
    ac_rfl

  base := Sum.elim D.base (fun _ => 1)
  good := D.good.mul (isUnit_one)
  gauge := calibrate D
  map_gauge := calibrate_map D
  equiv := calibrate_equiv D

end Pilot

public theorem LinearGroup.scalar (h : LinearGroup G) :
    ∃ D : Pilot (G ×ₛ knob k), ∃ r : Rep G D.ι, D.rep = r.withScalar := by
  obtain ⟨D⟩ := h
  exact ⟨D.mounted,D.demount,rfl⟩

end OAI.NumberTheory.Langlands.AG.Gr
