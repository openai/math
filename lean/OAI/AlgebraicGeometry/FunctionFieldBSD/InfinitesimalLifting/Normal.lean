module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Conormal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.ECoord
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.BKer

import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-! # Two-extension of the unit by the tangent bundle -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Emb

open Bundle

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)

abbrev T := Tan d.Z.π

abbrev P := (Tan d.Y.π).pull d.j

abbrev E := (D d.i.ker).pull d.j

def deriv : d.T.Hom d.P := diff d.j _ d.jsq

def aug : d.E.Hom (unit d.Z.X) where
  app x := D.raw d.eps (d.eps_mem _)
  natural φ h m := D.raw_map φ (by rw [← pt.pt_map, h]) m d.eps (d.eps_reg _) _ _

abbrev N := d.aug.kernel

variable {R : Type} [CommRing R] [IsLocalRing R]

omit [IsLocalRing R] in
lemma vanishes (x : d.Z.X.pt R) : d.i.ker.eval (d.j.pt x) = ⊥ :=
  (IdealSheafData.eval_ker_eq_bot_iff ..).mpr ⟨d.red.hom.pt x, (pt.pt_comp ..).symm⟩

def Jacob : d.P.Hom d.E where
  app x := D.tan d.Y.π (d.vanishes x)
  natural φ h m := D.tanMap _ _ _ φ (by rw [← pt.pt_map, h]) m

def normal : d.P.Hom d.N :=
  d.aug.lift d.Jacob (fun x (v : d.Y.π.Tangent (d.j.pt x)) => v.base _)

/-- Vanishing of the functional on equations is equivalent to the
tangent path landing on X. -/
lemma eval_dual {Y S : Scheme.{0}} {f : Y ⟶ S} (I : Y.IdealSheafData)
    {y : Y.pt R} (hy : I.eval y = ⊥) (v : f.Tangent y) :
    D.tan f hy v = 0 ↔ I.eval v.dualPt = ⊥ := by
  let g := v.dualPt.evalOs' _ v.support_dualPt
  have key (a : I.stalk y.support) : g a = (0, D.tan f hy v a) := by
    obtain ⟨r, _, hr⟩ := Y.exists_regAt a.val
    unfold g
    rw [← hr, ← pt.eval_def', v.eval_dualPt, pt.eval_def, Tangent.raw_apply, hr, D.kill hy a]
    rfl
  rw [I.eval_eq' _ _ v.support_dualPt, ← le_bot_iff, Ideal.map_le_iff_le_comap]
  constructor
  · intro h a ha
    change g a = 0
    exact (key ⟨a,ha⟩).trans (by rw [h]; rfl)
  · intro h
    apply LinearMap.ext
    intro a
    exact congrArg TrivSqZeroExt.snd ((key a).symm.trans (h a.2))

lemma deriv_inj (x : d.Z.X.pt R) : Injective (d.deriv.app x) := by
  intro v w e
  exact Tangent.dualPt_injective (d.j.pt_injective
    ((dPt_dualPt _ _ d.jsq rfl v).symm.trans ((congrArg Tangent.dualPt e).trans
      (dPt_dualPt _ _ d.jsq rfl w))))

lemma exact_deriv (x : d.Z.X.pt R) :
    Exact (d.deriv.app x) (d.normal.app x) := by
  intro (v : d.Y.π.Tangent (d.j.pt x))
  rw [show d.normal.app x v = 0 ↔ D.tan _ (d.vanishes x) v = 0 from
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩]
  rw [eval_dual, IdealSheafData.eval_ker_eq_bot_iff]
  constructor
  · rintro ⟨p,hp⟩
    let a := (d.Z.π.pt x).map (algebraMap R (DualNumber R))
    have e : d.X.π.pt p = (Sp.map s.r).pt a := by
      apply (Sp.map s.q).pt_injective
      rw [← pt.pt_comp, ← d.sq, pt.pt_comp, hp, v.pt_dualPt, ← pt.pt_comp, d.jsq,
        Step.ρ, Sp.map_comp]
      dsimp only [a]
      rw [pt.pt_map, pt.pt_map, pt.pt_comp, pt.pt_comp]
    let w := d.red.pb.ptLift p a e
    have hw : d.j.pt w = v.dualPt := by
      conv_lhs => rw [j, pt.pt_comp, show d.red.hom.pt w = p from d.red.pb.ptLift_fst ..]
      exact hp
    obtain ⟨u, hu⟩ := Tangent.exists_dualPt (x := x) w
      (d.j.pt_injective (by rw [pt.pt_map, hw, v.map_red_dualPt]))
      (d.red.pb.ptLift_snd p a e)
    exact ⟨u, Tangent.dualPt_injective ((dPt_dualPt _ _ d.jsq rfl u).trans (hu ▸ hw))⟩
  · rintro ⟨u, rfl⟩
    exact ⟨d.red.hom.pt (Tangent.dualPt u),
      ((dPt_dualPt _ _ d.jsq rfl u).trans (pt.pt_comp ..)).symm⟩

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
