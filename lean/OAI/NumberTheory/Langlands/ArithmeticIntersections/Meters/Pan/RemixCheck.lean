module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixListen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.RemixAim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.LeafReady

/-!
# The socket passes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Pan

open ArithmeticGeometry.Langlands
open Ordinary First _root_.NumberField Module

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}
variable {K : Type} [Fintype K]
variable (r : Pan o p) (c : Basis K ℤ (𝓞 r.c.F))

variable [VerticalSystem]

lemma stream_wet (t) :
    gleam (crown o) t (r.stream c) =
      (Remix.remix (drum o t) r.c c false).glimpse p r.height := by
  funext j; unfold gleam portrait Lantern.whirl Rollup; simp only [Wheel.mono_spin]; rfl

variable [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] [Pricing] [BoxBranchAPI]
variable {l : Look T o.U p} {t : PosReal} (w : Preview (album o T sch E).tailor l t)

theorem socket_checked (hp : p ∈ E) (hc : Boxable E r.c)
    (hi : ∀ᶠ j in l.f, ∀ᶠ s in haze.f, (j.ear.e s).ang r.c.F = r.ι) :
    let x := w.P.tens (w.P.shot ⟨r.c,hc⟩ r.height) (w.P.sample r.name)
    w.dist _ (w.P.push (r.socket c) x) x ^ 2 = t.val * 0 := by
  have str : w.Printed (w.P.shot ⟨r.c,hc⟩ r.height) (r.stream c) := by
    refine (funded.camera hp w ⟨r.c,hc⟩ _).like ?_ ?_
    · refine .of_forall fun j d => ?_
      have g := (Remix.drawn j.ear.listener (r.cube j.n) c .sharp
        (CaseData.valid _ hc _) hp _).glow d
      exact (g.tame (by positivity : (0:ℝ) ≤ j.m) r.height.prop).echo _
    · intro t'
      erw [wet,r.stream_wet,mul_zero]
      exact (Remix.hush (drum o t') r.c c false hc hp r.height.prop).mono_left l.sky
  have : ∀ n, PPower p (r.label.seq n) := r.power
  apply shear r.label _ (r.keys c) (fun _ => rfl) str
    (print hp r.lattice_valid r.surface_valid r.leaf r.soft r.eq)
  filter_upwards [((sky_n _ p).mono_left l.sky).eventually r.exposed,hi] with j hj kj
  exact kj.mono fun _ ks _ => r.socket_aim c _ _ _ hj ks

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
