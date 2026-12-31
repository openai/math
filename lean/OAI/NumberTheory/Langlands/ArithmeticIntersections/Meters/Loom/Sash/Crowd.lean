module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.SachetLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeSide

/-!
# Sash with spectator atom, if included
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom.Sash

open ArithmeticGeometry.Langlands

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory Story
open scoped Ac PF.PrimeCentral _root_.Topology
open Beam Air PF.Charts

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable (c : Conservatory B) {p : Nat.Primes} {D : Type} [Finite D]
variable (x : Reading) (z : ℕ → D → unitBall (Cp p))

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable [VerticalSystem] (σ : Rise) {v : Mode}

/-- Sky-independent spectator offsets, allowed to depend on scale. -/
def aisle (v : Mode) : c.Mist p (fun _ => x.lab × D) where
  pose s u := Amplitude.two (cell c s u) x (fun _ => angle c p x.F s u) z σ v s

omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
lemma aisle_clip (i) :
    (aisle c x z σ v).clip i =
      Amplitude.two (c.harp i).r x (fun s => angle c p x.F s (i.rep s)) z σ v := by
  funext s
  let scene := ((c.S s).fixed p (i.rep s)).toLocalScene
  let r : Measurements.Reading p (x.lab × D) := .physical
    (fun a => z s a.2 + integerMap (angle c p x.F s (i.rep s)) (x.y a.1))
  exact Eq.trans (b := putRead scene c.ap r σ x.a x.b 0 v.m v.h ⊔
    scene.D.record (c.ap.atTime 0 v.n) Prod.snd) rfl rfl

variable [TestAPI]

@[implicit_reducible] def crimson : Dye c p (x.lab × D) where
  y s u := .physical (fun i =>
    i.elim 0 (fun a => z s a.2 + integerMap (angle c p x.F s u) (x.y a.1)))
  ok _ _ := Measurements.Reading.valid_physical _
  lc s u := (angle_lc x.F u).mono fun _ h => by rw [h]

variable (hv : v.Ok)
abbrev band : Air.Range := ⟨x.a,x.b,v.m,x.a_pos,x.lt,hv.1⟩


@[implicit_reducible] def crowd : Sash c p (fun _ => x.lab × D) :=
  fun s => .pile (sachet (crimson c x z) (band x hv) σ hv.2.1 s)
    (.pull Prod.snd (.mark _ _ (rail c v.n)))

variable [Pricing] [Nonempty D]

include hv
omit [B.Regular] [B.R.Grouping] [B.R.GroupingEval] in
lemma aisle_wet : (aisle c x z σ v).Wet (fun _ => 1) := by
  intro i
  rw [aisle_clip]
  exact (Amplitude.act _ x (fun s => angle c p x.F s (i.rep s)) z σ σ hv hv).left.tame

include rawFog
lemma crowd_covers [TestNet] :
    (crowd c x z σ hv).Covers (aisle c x z σ v)
      (fun _ => Amplitude.cost x.a x.b (Real.log (Nat.card (x.lab × D))) (Real.log (Nat.card D)) 1 σ v) where
  price s u := by
    have t := (Amplitude.act (cell c s u) x (fun _ => angle c p x.F s u) z σ σ hv hv).left
    exact (t.tame.clear s).real.symm.trans (congrArg _ (t.price s))
  tight := by
    filter_upwards [kiln_tight c p (fun _ => x.lab × D) v.m,
      (crimson c x z).strand_tight (tentWave (band x hv) σ hv.2.1),
      reach_top.eventually (eventually_ge_atTop |v.n|)]
      with s hs ht hu
    exact (hs.pile ht).pile ((Fabric.mark_tight (rail_stitchable c p s hu)).pull _)
  wash s := ((kiln_wash c p (fun _ => x.lab × D) v.m s).pile
    ((crimson c x z).strand_wash _ _)).pile ((Fabric.wash_mark _).pull _)

  raw s u := by
    apply congrArg₂ (· ⊔ ·)
    · have t := truncated (band x hv) σ hv.2.1 ((cell c s u).c s) c.ap
        ((crimson c x z).valid s u) 0
      have k : (crimson c x z).read s u =
          Amplitude.sing x (fun _ => angle c p x.F s u) z s :=
        Measurements.Reading.pull_physical _ _
      exact t.trans (congrArg (fun y => putRead _ _ y σ x.a x.b 0 v.m v.h) k)
    · exact Scene.pull_record ..

end Loom.Sash
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
