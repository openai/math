module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation.FoundationSky
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Optics for a ray in a studio

Use richness to get a pencil tracing the desired ray of packets.
We can start as far left as needed, one pencil for each basepoint L:
even though this changes the choice of packets, matching their rank
and label gives isomorphisms of evaluation functors.
-/

public section

noncomputable section

-- To reduce cost unifying nested categories.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation

open _root_.CategoryTheory UpperHalfPlane DG LatticeModifications Lab Probe

variable {ι : Type}

/-- Read a probe test by a rank-one packet. -/
private theorem sample [RoofLaw] {S : Test ι} (s : S.Ranked) (A : DGCat.{0}) [Stable A]
    {d : Unit → ℕ} {r : Stencil Unit ι} (a : S.Pencil d r) {x p}
    (label : S.label p = r.label x) (rank : S.rank p = 1) :
    Nonempty ((S.atPacket A p).h ≅ (a.arm.pre A).h ⋙ tests ℚ d A x) := by
  have ne : Nonempty (S.gen.obj p ≅ a.arm.ob (corner d x)) := by
    rw [a.arm_ob]
    exact s.iso (label.trans (a.label x).symm) (rank.trans (a.rank x).symm)
  obtain ⟨i⟩ := ne
  refine ⟨NatIso.ofComponents (fun X => X.h.mapIso i) (fun {X Y} f => ?_)⟩
  change _ = X.h.map i.hom ≫ atV ((a.arm.pre A).h.map f) (corner d x)
  rw [atV_pre]
  exact (atV_nat f i.hom).symm

private def ray (H : ι → ℚ) (L : ℚ) : Stencil Unit ι where
  origin := L • H
  dir _ := H

private theorem label_ray (H : ι → ℚ) (L : ℚ) (x) :
    (ray H L).label x = (L + x ()) • H := by
  rw [Stencil.label, ← Euler.map_axis_expansion, add_smul]
  simp [ray]

private theorem route_ray (H : ι → ℚ) (L : ℚ) (z : ℂ) :
    (ray H L).route (fun _ => z) = z • rc (qr H) - rc (qr (L • H)) := by
  rw [Stencil.route_apply, ← Euler.map_axis_expansion,
    Fintype.sum_unique, ← rc_axis, cx_rc, rx_axis, Stencil.mat_axis]
  rfl

theorem optics [CanvasLaw] {U : Studio ι} {E : Lab ι} {b : ℕ} (v : U.Valid E b)
    {H : ι → ℚ} (pos : E.Pos (qr H)) {Y : Mint U.heart} (h : Y.Good 1)
    (p : ℚ → U.test.Packet)
    (label : ∀ k, U.test.label (p k) = k • H)
    (rank : ∀ k, U.test.rank (p k) = 1) :
    Optics (fun z => ((U.stage E).sec .direct).P.price ((z : ℂ) • rc (qr H)))
      _ h.metal.complete
      (fun k => (U.look Y E .direct).h ⋙ (U.test.atPacket _ (p k)).h) := by
  intro L
  have good : U.test.cone.Pos (qr H) := by
    have : ic (qr H) ∈ E.tube := by simpa [mem_tube]
    simpa [mem_tube] using v.inside this
  obtain ⟨d, -, ⟨a⟩⟩ := v.rich.pencil (ray H L) (fun _ => good)
  refine ⟨d, (U.look Y E .direct).h ⋙ (a.arm.pre _).h, ?_, fun z => ?_⟩
  · intro x
    obtain ⟨i⟩ := sample v.rich.toRanked Y.metal.C a
      ((label _).trans (label_ray H L x).symm) (rank _)
    exact ⟨Functor.isoWhiskerLeft _ i⟩
  · have mem : (ray H L).route (fun _ => z) ∈ E.tube := by
      simpa [mem_tube, route_ray, im_smul] using pos.smul z.2
    refine ⟨_, (v.ready.complete .direct mem).direct trivial, ?_, ?_⟩
    · intro e
      simp [route_ray, e]
    · exact (DMap.shows_one.mp ((v.look .direct h).shows mem)).trans
        (a.display (h := (v.priced h).feasible) v.rich ⟨_, h.metal.complete⟩
          (fun _ => z.2) (v.inside mem))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
