module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.ViewsAPI
public import OAI.NumberTheory.Langlands.BlochKato.Cart.WindowBuild
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.RailSymm
import OAI.NumberTheory.Langlands.BlochKato.Section.External.RayExternal
import OAI.NumberTheory.Langlands.BlochKato.Section.FamSym.AxisSymmetry

/-!
# Ordinary gauge windows and exceptional ray beams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Kit.Valid

variable {K : Kit F} (h : K.Valid)

section

variable [Fam.SweepAPI] [Scope.RoomAPI] [Scope.ActionAPI] [Scope.SunAPI]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.UnfoldAPI]

include h

theorem gauge {Ω : Type} [MeasurableSpace Ω] {g : Ω → Gauge F} {μ i}
    (l : K.radar.GaugeLaws i μ g) (z) : K.Window (g z).scope := by
  have := h.cart.sound
  exact Cart.total_window h.cart (l.reads z).nonneg (l.reads z).toIsGlobalHeight.valid i
    (fun t => l.dominates z t)
    (fun s => l.invariant z (h.ren s))
    (fun s => l.invariant z (h.gate s))

end

variable [Fam.AxisAPI] [Degree.EnergyAPI.{0}]
  {p} (hp : p ∈ B.good) {s : ℝ} (hs : 0 < s) (z : PhasePair G p)

include h hp hs

theorem shift (σ : F.Aut) (hσ : K.radar.symm σ) :
    (K.radar.ray p s z).ShiftLaw σ.generic (fun a => σ ∘ a) := by
  have := h.cart.sound
  exact {
    good := (σ.regular_generic _).mpr
    sees := fun e => e.aut σ
    height := fun e => h.radar.ray_invariant hp hs e hσ z
    base a := funext fun _ => σ.rail ..
    slide _ _ := rfl
    strip a b x := by
      funext t
      simp only [Radar.ray, Fam.rider, Function.comp_apply, OrderIso.map_sup,
        OrderIso.map_inf, σ.rail, FamSym.rep]
    inf u v := funext fun t => map_inf σ.iso (u t) (v t)
  }

variable [Scope.RoomAPI] [Scope.ActionAPI] [Scope.SunAPI] [Fam.BasicAPI]

theorem ray_beam (hr : ∀ x, F.Regular (K.hom x)) :
    K.Beam (K.radar.ray p s z) := by
  have := h.cart.sound
  have v := h.radar.ray_valid hp hs z
  exact Cart.beam v
    (fun g => h.shift hp hs z _ (h.ren g))
    (fun g => h.shift hp hs z _ (h.gate g))
    (fun x y w => K.ext.ray_color_inf K.exact h.cart.localized hr v w x y)

end Kit.Valid

end OAI.NumberTheory.Langlands.BlochKato
