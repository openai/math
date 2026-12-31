module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Slice.SlotShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Tight.Clips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Reflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Sound.Stickers

/-!
# Split-slot interpretation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open PF.Rail Clips OC
open Literal (Entries Valid Pattern)

variable {s : Scale} {r : Oscillator.Frame s} {p : ℕ} [Fact p.Prime] {N L : Type}
  [Nontrivial N] [Literal.BridgeTheorem] [Finite L]
  {d : FixedScene r p N} {D : FullSub d.C} [D.MulClosed] [D.UnitClosed]

theorem price_shift (S : Input d D) (hc : d.D.toPrice.Colorless d.good)
    (A B : Slice s) (x : Pattern A.scored) (y : Pattern B.scored)
    {T : Literal.Tag N} {f : Entries (QpBar p) L A.scored B.scored T}
    (hf : Valid (localBudget r p) A.scored B.scored T f)
    {ε : ℝ} (hx : x.Fine ε) (hy : y.Fine ε)
    {P : Piles (A.leaves x).bank ((A.leaves x).cells S.I)}
    {Q : Piles (B.leaves y).bank ((B.leaves y).cells S.I)}
    (hp : P.Fitting d.D.toPrice d.good (A.fee x))
    (hq : Q.Fitting d.D.toPrice d.good (-B.fee y)) :
    let hk := S.compat
    let read := S.fixed.reader.read A.scored B.scored T f
    let g := fun l =>
      switch (A.piles x hk) (B.piles y hk) P Q (A.incarnate B S.I T f l)
    let ha : (P.ports A.time).Good D.mem := fun j => (S.mem _).mpr (hp j).obj
    let hb : (Q.ports B.time).Good D.mem := fun j => (S.mem _).mpr (hq j).obj
    let tk := token S ha hb T.fmt T.score g
    let δ := (Nat.card A.wire.pos + (Nat.card B.wire.pos : ℝ)) * ε
    T.fmt.LocalSum T.score ∧
    (∀ l j, Tight D (P.ports A.time) (Q.ports B.time) (g l j)) ∧
      tk ≤ read.shift δ ∧ read ≤ tk.shift δ := by
  intro hk read g ha hb tk δ
  obtain ⟨h, h₁, h₂⟩ := A.price_shift B x y hk hc S.bridge hf hx hy hp hq
  have ht (l j) : Tight D (P.ports A.time) (Q.ports B.time) (g l j) :=
    Tight.shifted ha hb
      ((tight_slots S _ _ (A.bleach B hf) l j).recolor ..)
  have hm := match_token S ha hb _ _ _ h.scores ht
  have hr := S.sound.read hf
  exact ⟨h.scores, ht, reflect_le hm (hr.shift _) h₁, reflect_le hr (hm.shift _) h₂⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
