module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Warp
import Mathlib.Tactic.Ring

/-!
# Recover edited degrees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Filter UltraRealization
open scoped Topology

variable {I : Type} {U : UFrame I} {X : Type} [MetricSpace X]
    {Y : I → Type} [∀ i, MetricSpace (Y i)]
    {r : X → ∀ i, Y i} (T : Tracks U r) (o : X)

/-- Changes to both objectives. -/
structure SwitchPair (D E : DegreePair X) (ψ η : X → ℝ) : Prop where
  h : Switch D.h E.h ψ
  v : Switch D.v E.v η

lemma SwitchPair.mix {D E : DegreePair X} {ψ η} (h : SwitchPair D E ψ η)
    {a b} (ha : 0 < a) (hb : 0 < b) :
    Switch (D.mix a b) (E.mix a b) (fun x => a * ψ x + b * η x) where
  dom := by
    change E.h.dom ∩ E.v.dom = _
    rw [h.h.dom,h.v.dom]
    rfl
  val x := by
    rw [E.mix_apply ha hb,D.mix_apply ha hb,h.h.val,h.v.val]; ring


variable {T o} {φ σ : ∀ i, Y i → ℝ} {ψ η : X → ℝ}
  {F G : ∀ i, DegreePair (Y i)} {D E : DegreePair X} {ch cv : I → ℝ}
  (hh : Warp T o φ ψ) (hv : Warp T o σ η)
  (sh : ∀ᶠ i in U.f, SwitchPair (F i) (G i) (φ i) (σ i))
  (he : SwitchPair D E ψ η)

include hh hv sh he

lemma Warp.liftsPair {u x} (h : T.ur.LiftsPair D F ch cv u x) :
    T.ur.LiftsPair E G (offset r o φ ch) (offset r o σ cv) u x :=
  ⟨hh.lifts (sh.mono fun _ s => s.h) he.h h.h, hv.lifts (sh.mono fun _ s => s.v) he.v h.v⟩

variable [CAT0 X] [CompleteSpace X] [∀ i, CAT0 (Y i)] [∀ i, CompleteSpace (Y i)] [U.CI]

lemma Warp.recoversPair (full : T.ur.Full) (h : T.ur.RecoversPair D F ch cv) :
    T.ur.RecoversPair E G (offset r o φ ch) (offset r o σ cv) where
  h := hh.recover (sh.mono fun _ s => s.h) h.h he.h full
  v := hv.recover (sh.mono fun _ s => s.v) h.v he.v full
  mix {a b} ha hb := by
    have e :
        (fun i => a * offset r o φ ch i + b * offset r o σ cv i) =
        offset r o (fun i y => a * φ i y + b * σ i y) (fun i => a * ch i + b * cv i) := by
      ext; unfold offset; ring
    rw [e]
    exact ((hh.mul a).add (hv.mul b)).recover (sh.mono fun _ s => s.mix ha hb)
      (h.mix ha hb) (he.mix ha hb) full

end OAI.NumberTheory.Langlands.BlochKato.SR
