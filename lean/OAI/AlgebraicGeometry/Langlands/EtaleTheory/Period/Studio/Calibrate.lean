module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Tint
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Flares
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
public import OAI.NumberTheory.Langlands.AG.ChowLemma

/-! Calibration on P¹. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Inf HTheory
open scoped TensorProduct

variable [PeriodRings] [PeriodRingModel] [Concrete] {p : ℕ} [Fact p.Prime]

namespace Studio

variable (s : Studio p)

private lemma model_pic (rz : RZAPI) {X : PageBase p} (hx : SP X)
    {Y : Spc} (v : Y ⟶ center p) (hv : Proper v) (f : X.left ⟶ Y)
    (w : f ≫ v = rests X) (L : Pic Y) :
    ∃ z, s.paint hx 2 2 z =
      J.mk p 2 (s.r.ι s.r.μ) ⊗ₜ RAdic.chern (wheel p) X (Pic.pull f L) := by
  have := hx.proper.finiteType.locallyFiniteType.representable.scheme
  have := hv.finiteType.locallyFiniteType.representable.scheme
  have hv := properChart hv
  have o := Wick.safePort (v ≫ hub p)
  let z := Gm.c zariski L
  let a : Vat (Pot p 2) v 2 := Wick.beacon o 0 z
  let k := (wheel p).pull X.hom
  have h := s.prepared hx 2
  refine ⟨_, (s.spine 2).model h hv f w 2 a (k.int (Pic.pull f L)) s.r.μ (fun n => ?_)⟩
  obtain ⟨x,light⟩ := lit p rz n hv z
  let b := s.r.dyeMap 2 n s.r.μ
  let y := (stash Y b).HH properSite 2 x
  refine ⟨y,?_,?_⟩
  · have q := Wick.beacon_matches (by rw [Nat.cast_pow]) _ _ _
      (touch s.r n) v o light
    have t : Matches ((s.r.nib 2 n).pull v) y (Wick.beacon o (level p n) z) :=
      (Matches.pre (stash Y b)).mp q
    rw [← Wick.beacon_lower o (dvd_zero (level p n))] at t
    exact t
  · have d : Stop X.left (.residue (p^(n+1))) :=
      h.land (n:=n+1) (fun x => ULift.ext _ _ (by
        change _ • (x.down : ZMod _) = 0
        rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]))
    have l := light.pull f
    have ep :
        ((flare p n).pull v).pull f = (flare p n).pull (X.hom ≫ sp (generic p)) :=
      congrArg (flare p n).pull w
    dsimp only [z] at l
    rw [ep,(Gm.framedZar Y).pull_c (Gm.framedZar _)] at l
    dsimp only [y]
    erw [Coeff.Hom.pullH, ride_stash d, l.ride _ (aligned p n X.hom)]
    rfl

lemma calibrate [DR.API] [ChowLemma] (rz : RZAPI) :
    s.miniature.Lit (RAdic.chern (wheel p)) := by
  intro hx
  let v := Lyn.π (center p)
  have hv : Proper v := ChowLemma.properCube 1 _
  obtain ⟨z,e⟩ := s.model_pic rz hx v hv (Lyn.map (sp (generic p))) rfl (Lyn.O1 _).cls
  obtain ⟨x,hx'⟩ := (DR.API.line (QpBar p) 2).2 (s.cmp.cmp _ _ _ z)
  exact ⟨x, _, s.r.associate, (s.render_eq hx _ _ _ z hx'.symm).trans e⟩

end Studio
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
