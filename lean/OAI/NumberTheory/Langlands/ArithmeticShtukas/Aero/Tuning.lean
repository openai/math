module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Radio

/-!
# A deck for a receiver

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Anchor Emission UV Cuisine Tide PIT Telemetry

set_option backward.isDefEq.lazyProjDelta false

open Lite
variable {α : Preamble W} {n : ℕ} {x : α.Glow I}

lemma lit_heard {i : W.Rgov.Pad U}
    (h : Heard W.street n α.b x i) :
    α.Lit n x (α.seat i) :=
  Preamble.lit ⟨h.good,h.late,h.apt⟩

lemma lit_gallery (l : Lite.Live U n α.b x) {p : α.RPack U}
    (g : Gallery (stage W.street α.b x) α.b.union p.deck p.m) :
    α.Lit n x p :=
  ⟨l.good,l.late,
    ⟨g.under.valid,g.under.valid.tempo,
      fun _ ha => le_antisymm (g.under.sub _ ha) (g.full _ ha),g.under.nonempty⟩,
    g.ok⟩

lemma inc_gallery {p : α.RPack U} (l : α.Lit n x p) {i : W.Rgov.Pad U}
    (h : Heard W.street n α.b x i)
    (mem : i.card ∈ p.deck)
    (agree : Theme.Agree ({i.card} : Deck U) i.data p.m) :
    α.Inc x (α.seat i) p := by
  have k : (α.seat i).deck = {i.card} :=
    congrArg (fun c => ({c} : Deck U)) (spur_card (apt_palette h.apt))
  refine ⟨(lit_heard h).ok,l.ok,?_,?_⟩
  · rw [k]; exact Finset.singleton_subset_iff.mpr mem
  · rw [k]; exact agree

abbrev scan (x : α.Glow (Σ _ : I, J)) (i : W.Rgov.Pad (spool U V))
    (y : I → α.Glow J) (t : Tempo V) : Sweep α U V :=
  ⟨x,α.seat i,y,fun k => (α.seat (row W.street i t k)).deck⟩

lemma scan_ok {x : α.Glow (Σ _ : I, J)} {i : W.Rgov.Pad (spool U V)} {y t}
    (h : Feed W.street n α.b x i y t) :
    (scan (α := α) x i y t).OK n :=
  ⟨h.ci,lit_heard h.sees,h.hears.mono fun _ => lit_heard,
    fun k => Deck.sync_singleton ⟨h.sync k,rfl,rfl⟩,h.reads⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
