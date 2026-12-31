module

public import OAI.NumberTheory.Langlands.BlochKato.EyeBuild
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid.GaugeWindow
import OAI.NumberTheory.Langlands.NeutralRegular
import OAI.NumberTheory.Langlands.BlochKato.Weighs

/-!
# Sights closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


open TimeGroup

namespace Kit

variable [Fam.SweepAPI] [Scope.RoomAPI] [Scope.ActionAPI] [Scope.SunAPI]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.UnfoldAPI] [Scope.MeasAPI] [StabilizeAPI]
  [Fam.AxisAPI] [Degree.EnergyAPI.{0}]

theorem Valid.views {K : Kit F} (h : K.Valid) (hr : ∀ x, F.Regular (K.hom x)) :
    K.Sights := by
  have := h.cart.sound
  have := h.cart.cone
  have r z := h.gauge h.radar.rel_laws z
  have a i {p} hp z := h.gauge (h.radar.axis_laws i (p := p) hp) z
  have e {p} hp {s} hs z := h.ray_beam (p := p) (s := s) hp hs z hr
  have ax i p : (K.axis i p).Law (phaseMeasure G p) ∧ (K.axis i p).Prismatic := by
    unfold axis
    split
    · rename_i hp
      exact ⟨Cart.eye_law h.cart (fun z => (a i hp z).toBeam) (h.radar.axis_laws i hp).recorded,
        Cart.eye_prismatic h.cart (a i hp)⟩
    · exact Eye.of_dist ..
  refine ⟨?_, r, a, e⟩
  exact {
    rel := Cart.eye_law h.cart (fun z => (r z).toBeam) h.radar.rel_laws.recorded
    axis i p := (ax i p).1
    ray hp _ hs := Cart.eye_law h.cart (e hp hs) (h.radar.recorded_ray hp hs)
    prism_rel := Cart.eye_prismatic h.cart r
    prism_axis i p := (ax i p).2
    sees_rel := Cart.sees h.cart (fun z => (r z).toBeam)
    sees_axis i _ hp := by
      rw [axis, ite_eq_left hp]
      exact Cart.sees h.cart (fun z => (a i hp z).toBeam)
    sees_ray hp _ hs := Cart.sees h.cart (e hp hs)
  }

theorem viewsAPI : ViewsAPI where
  ok := by
    intros G _ _ _ _ _ _ B F _ _ K h
    have := h.cart.sound
    exact h.views fun x => K.ext.regular K.exact (h.cart.bare.supported x)

end Kit

end OAI.NumberTheory.Langlands.BlochKato
