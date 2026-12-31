module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SwellSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Encore

/-!
# Steepening generic flags and their measurements
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements _root_.Filter Lantern Arith
open scoped _root_.Topology

variable [VerticalSystem] [TestAPI] [Pricing]

variable [ReadingGlow] {u : BX.Basis}
variable {T : PlaceTower} {E : Finset Nat.Primes}

open Physical
variable (d : DialWeight u.single) (t w : PosReal) (x : Reading)

open Reel
namespace Gala
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable [Full B.R] [HaveSun]
variable {g : Gala B E} {s : Story.Schedule} {a : Archive B}

variable (hg : g.Valid s T a) (full : g.FullHouse) (h : g.d.U = u.U)

omit [TestAPI] [Pricing] [ReadingGlow] in
def Bud (g : Gala B E) (c : Crest)
    (y : g.A.R.generic (g.dial.rig.row
      (Rack.slot (U := u.U) u.single.loom (crown d) t (u.atlas w x.lab)))) : Prop :=
  ∀ (p : E) (r : NNReal), g.Recall p ((award d t w x c).glimpse p r)
    ((g.A.prime p).canSun (dilate r.val y))

variable {d t w x}

include full

omit [Pricing] in
lemma Bud.record {c y} (hy : g.Bud d t w x c y) (p : E) (r : NNReal) :
    (g.sky h).Recorded ((award d t w x c).glimpse p r)
      ((g.A.prime p).canSun (dilate r.val y)) := by
  have k := (award_sailed d t w x c).affordable (award_listed d t w x c) p.2 r.prop
  suffices ∀ {U : UFrame ℕ} (e : g.d.U = U) (A : Stock U) (x : Gleam p A),
      Affordable U x → ∀ b, g.Recall p x b → (g.sky e).Recorded x b from
    this h _ _ k _ (hy p r)
  rintro U rfl _ _ hx b hb
  exact (full.owns p _ _ hx _).mpr hb.2

variable {σ : Rise} {y z : g.A.R.generic (g.dial.rig.row
      (Rack.slot (U := u.U) u.single.loom (crown d) t (u.atlas w x.lab)))}
variable (hy : g.Bud d t w x .sharp y) (hz : g.Bud d t w x (.tent σ) z)
include hg h hy hz

theorem swell_measure (p : E) (r : NNReal) :
    dist ((g.A.prime p).canSun (dilate r.val y)) ((g.A.prime p).canSun (dilate r.val z)) ^ 2 =
      r.val^2 * swell x t w σ :=
  ((hg.air h).live p.2).square (hy.record full h p r) (hz.record full h p r)
    (award_swell d t w x p r σ)

theorem swell_eval (p : E) (e : (g.A.prime p).Eval) (r : NNReal) :
    dist ((g.A.prime p).sections.rep ((g.A.prime p).canSun (dilate r.val y)) e)
      ((g.A.prime p).sections.rep ((g.A.prime p).canSun (dilate r.val z)) e) ^ 2 =
      r.val^2 * swell x t w σ := by
  have k := (hg.air h).channel p.2 e
  exact k.square ((hy.record full h p r).seen e) ((hz.record full h p r).seen e)
    ((award_swell d t w x p r σ).mono_left k.sky)

theorem swell_flag :
    dist y z ^ 2 = 1 * swell x t w σ := by
  obtain ⟨p,hp⟩ := hg.broadcasts.nonempty
  rw [one_mul]
  exact (hg.broadcasts.reflect p).square (g.dial.rig.neutral _) _ _
    (fun _ h₀ => swell_measure hg full h hy hz ⟨p,hp⟩ ⟨_,h₀⟩)

end Gala
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
