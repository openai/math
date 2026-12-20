module

public import OAI.NumberTheory.BSD.C03.ExtD.Envelope
public import OAI.NumberTheory.BSD.Cat.Env.Build
import OAI.NumberTheory.BSD.Cat.SeedDist
import OAI.NumberTheory.BSD.Cat.SeedWhisker
import OAI.NumberTheory.BSD.C03.Realize.Dist
import OAI.NumberTheory.BSD.C03.Slope.Generate
import OAI.NumberTheory.BSD.C03.Strong.Pressure

/-!
# Proof of the monoidal-seed realization theorem
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C03.ExtD

open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed

variable {S : AddSeed.{2,1}} {G : Stage} [G.Full] {m : S.Model G}

namespace Costs

variable (c : Costs m)

/-- Since any seed arrow is integral, each seed iso is a chart isomorphism. -/
theorem chart_isom {x y : S.Obj} (e : x ≅ₚ y) :
    c.chart.Isom x y (m.mapIso e) where
  hom := c.integral x y e.hom
  symm_hom := by
    have h : (m.mapIso e).symm.hom = m.map e.inv :=
      Hom.ext (m.mapIso_symm_apply e)
    rw [h]
    exact c.integral y x e.inv

theorem chart_essSmall (h : S.EssSmall) : c.chart.EssSmall := by
  obtain ⟨I,x,h⟩ := h
  refine ⟨I,x,fun y => ?_⟩
  obtain ⟨i,⟨e⟩⟩ := h y
  exact ⟨i,_,c.chart_isom e.symm⟩

variable [S.Tensor] [G.Tensor] [m.Monoidal]

/-- The unitors, associator and symmetry come from seed isos. -/
theorem coherent : m.paletteTensor.Coherent c.chart where
  assoc x y z := by
    have h := c.chart_isom (S.associator x y z)
    rw [m.mapIso_associator] at h
    exact h
  braid x y := by
    have h := c.chart_isom (S.braid x y)
    rw [m.mapIso_braid] at h
    exact h
  unitLeft x := by
    have h := c.chart_isom (S.unitLeft x)
    rw [m.mapIso_unitLeft] at h
    exact h
  unitRight x := by
    have h := c.chart_isom (S.unitRight x)
    rw [m.mapIso_unitRight] at h
    exact h

variable [G.TensorFlat] [G.TensorVol]

/-- Distributivity also comes from seed isos. -/
theorem warp (grid : c.Grid) : m.paletteTensor.mul.Valid c.chart c.chart c.chart where
  grid := grid
  distL x x' y U := by
    have h : m.paletteTensor.mul.distL x x' y = m.mapIso (S.distR x x' y) :=
      (m.mapIso_distR ..).symm
    rw [h, Iso.cut_eq_map]
    exact c.iso _ U
  distR x y y' U := by
    have h : m.paletteTensor.mul.distR x y y' = m.mapIso (S.distL x y y') := by
      rw [Palette.Warp.distR_eq, m.mapIso_distL]
      rfl
    rw [h, Iso.cut_eq_map]
    exact c.iso _ U

end Costs

/-! ## Tilted convolution on generators -/

open AC

section

variable {A : AC}

/-- Change of output representative. -/
theorem penalty_iso {B D : A.Bundle} (e : B ≅ᵦ D) (p : Penalty B.Cut) :
    (B.D.penalize p).law = (D.D.penalize (p.push e.fiber.hom.map)).law := by
  let l := (Map.Link.id B).relink e
  have eq : l.fiber.cut = e.fiber.hom.map := by
    funext U
    rw [Map.Link.relink_cut, Map.Link.id_cut]
  rw [← eq]
  exact BSD.Degree.law_congr _ (l.penalize_call p).symm

variable [A.Tensor] [S.Tensor] {m : S.Model A.G} [m.Monoidal]
  {c : Costs m} (R : Envelope.Realization A c.chart)

/-- The realization version of tilted convolution. -/
theorem tilted_realization (t : R.Tensor m.paletteTensor) (tilted : c.Tilted) (x y : S.Obj) :
    ((R.bundle x).fiber.rect (R.bundle y).fiber).Tilted (R.bundle x).D (R.bundle y).D
      (R.bundle x ⊗ᵦ R.bundle y).D := by
  have d (z : S.Obj) : (R.bundle z).D = c.d z :=
    Degree.extd_ext _ _ (R.deg z)
  intro p q
  rw [penalty_iso (t.tensIso x y).symm]
  change ((R.bundle (x ⊗ₚ y)).D.penalize (_root_.OAI.NumberTheory.BSD.Penalty.push _ _)).law = _
  rw [d, d, d, Rect.penalty, Penalty.add_push, Penalty.push_push, Penalty.push_push]
  exact tilted x y p q

end

public theorem envelope_theorem [Envelope.BuildGap] : EnvelopeTheorem where
  realize {_} _ {_} _ _ _ _ _ {m} _ c ess char grid tilted := by
    have valid : m.paletteTensor.Valid c.chart := ⟨c.coherent, c.warp grid⟩
    obtain ⟨A,R,g,u,t⟩ := c.chart.realize_tensor (c.chart_essSmall ess) c.chart_closed char valid
    let := u.toTensor
    exact ⟨A, R, g, u, t, Generates.tilted g (tilted_realization R t tilted)⟩

end OAI.NumberTheory.BSD.C03.ExtD
