module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Proscenium

/-!
# Reading the launch

We use a common launch map under all programs. It intertwines
sky actions and conjugations, depends linearly on the sparks, and preserves lifted sums.

The debut tells how a leg appears *exactly* on a seat: when speaking
it plays in its launch frame with its own leg phase. This is to be
compared with slot demodulation, for which the phase is set by
the label to allow all crossings and collisions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

open scoped ComplexConjugate ZoomCalc.Tablet

def Widths.cool (b : Book) : Widths :=
  ⟨b.blank, 0.76*b.yr.nextDialPrices.W, b.yr.x*c 170, True⟩

variable [Size] [Socket]

abbrev Rollout (j : Jar b) := Kick j.a → Air → MP (Loft b)

namespace Rollout

variable (seed : Rollout j) (s : Show j)

structure Assembles : Prop where
  pair ⦃F G⦄ : s.Contract F → s.Contract G → Kick.Pair F G →
    ∀ a x i k, conj (seed F a x i k) = seed G a x i k
  lifts {T R : Type} [Reps T R] (F : T → Kick j.a) :
    (∀ t, s.Contract (F t)) →
    LiftsOn (fun p : T × Stem j.a × KV 4 => F p.1 p.2.1 p.2.2)
      {p | ∀ i, IntK (p.2.1.x i)} →
      Lifts (fun p : T × Site (Loft b) => seed (F p.1) p.2.1 p.2.2)
  tab (T : Tablet) (F : T → Kick j.a) :
    (∀ t, s.Contract (F t)) →
    LiftsOn (fun p : T × Stem j.a × KV 4 => F p.1 p.2.1 p.2.2)
      {p | ∀ i, IntK (p.2.1.x i)} →
      seed (fun k z => ∫ᶻ t, F t k z ∂tabZ T) =
        fun a x => ∫ᶻ t, seed (F t) a x ∂tabZ T

end Rollout

namespace ReelBox

variable (w : ReelBox j) (v : Vignette j)
variable (d : Dock (Loft b)) (s : Show j) (F : Kick j.a)
variable (y : Air → MP (Loft b))

open Function

/-- Paid launch. The emission formula applies to every speaking stem,
whether it itself pushes a launch or not. -/
structure Debut : Prop extends w.Performance s F (uncurry y) where
  emit ⦃u k⦄ : s.Speaks u k →
    seat (uncurry y) u k.word = (w.lid (b.ann.level u.2.2) : KC) •
      KC.phase (j.a.note k.c k.r k.x (j.beat u) (j.here k.c u)) •
      (v.view u.2.2 k.code).emit (F k (mark j.a k.c k.r (j.beat u) (j.here k.c u) (u.1 2)))
  shift (u l ζ) : CartInt l →
    seat (uncurry y) (PixelSite.shift u ζ) l = KC.phase (v.coin u.2.2 l.1 * ζ) •
      seat (uncurry y) u l
  moving : b.Moving y
  symm (a x) : (y a x).IsSymm
  mean (a) : Clock.mean (y a) = 0
  price {p} : Price p F → Price (p - 2 * priceTag b) y
  fine (a) : d.plan.FineM (y a)
  sliced (a) : d.plan.Sliced (y a)
  clear (a) : ClearSky d (y a)
  idle : s.program.stage = .idle → ∀ ⦃u l⦄, CartInt l → seat (uncurry y) u l ≠ 0 → l.2 = 0
  cool : s.program.stage = .idle → s.Offers (.cool b) F →
    ∀ ⦃sc⦄, sc ∈ G.Wx.warm b.yr → ∀ ⦃u⦄, s.ZoomPose sc u → ∀ ⦃l⦄, CartInt l →
      Arc (fun t => s.dye (u t) l • seat (uncurry y) (u t) l)

end ReelBox

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
