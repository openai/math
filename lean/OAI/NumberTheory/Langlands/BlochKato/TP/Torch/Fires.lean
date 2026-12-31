module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.OfferAPI.OfferAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Load
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Casting
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.FlameAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.API
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.Base.PalettesBase
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Display.Seal
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.TellBase
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Light the pin flame
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticGeometry.Langlands

open ArithmeticIntersections First Toric.Axis Toric.Deck Arith Mixed Ramp

open Filter in
private lemma patch [RampAPI] [SceneAPI] {μ : Type} [Finite μ] [Nonempty μ] {g : ℕ}
    {T : PlaceTower} {M : Machine (frame g) T}
    {e : μ ≃ Fin g} {a : Vec g} {W : (frame g).Width}
    (D : ∀ n, Display M e (T.K n) a W)
    (ha : ∀ i, 0 < (a ∘ e) i) (rat : ∀ i, ∃ q : ℚ, (q:ℝ) = (a ∘ e) i) :
    ∃ p, RepairFast T.K (fun n => (D n).reel) p := by
  have u := UFrame.omega_le_atTop
  have bound (n) {d : Dial μ} (hd : d.Over (T.K n)) :
      ((D n).reel.eval d).InRange d.ebb (d.flood W.w (a ∘ e)) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [Score.ge_constant]
      split
      · exact (Cartridge.TellsFor.low (D n).tells u hd ‹_›).ge
      · exact bot_le
    · rw [Score.ge_constant]
      split
      · exact le_top
      · exact (Cartridge.TellsFor.high (D n).tells u hd (lt_of_not_ge ‹_›)).le
  have int (n) {d : Dial μ} (hd : d.Over (T.K n)) : ((D n).reel.eval d).L1 :=
    (Score.Bounded.l2 ⟨_, _, bound n hd⟩).l1
  refine repair _ _ (climb T) int fun x ε he => ?_
  let d : Dial μ := .pin x
  by_cases pos : 0 < x
  · obtain ⟨b, hb, adv⟩ := exists_ramp (a ∘ e) ha rat x pos W.w ε he
    filter_upwards [(climb T).eventually adv, (climb T).eventually hb.eventually_ready]
      with n hn ready
    obtain ⟨hd, ho, h⟩ := hn
    obtain ⟨_, le, error⟩ := h u (by positivity) (D n).tells
    refine ⟨b, ready, ?_⟩
    change Debt ((D n).reel.eval d) _ _
    exact Debt.via_d1 le (int n (d := d) hd) (int n ho) (error le_rfl)
  · filter_upwards [(climb T).eventually d.eventually_over] with n hn
    obtain ⟨lo, hi⟩ := bound n hn
    rw [show d.flood W.w (a ∘ e) = 0 by simp [d, Dial.flood, pos]] at hi
    have eq : (D n).reel.eval (.const 0) = (D n).reel.pin x := le_antisymm lo hi
    refine ⟨.const 0, trivial, ?_⟩
    rw [eq]
    change Debt ((D n).reel.eval d) ((D n).reel.eval d) _
    exact Debt.self (int n hn) (by positivity)

theorem fires
    [HaveCanSpec] [HaveGroupingKit] [Avg.HubAPI] [Agg.API] [HubTransferAPI] [Base.HaveHome]
    [WidthTheory] [ResonanceTheory] [OfferAPI] [BidAPI]
    [RampAPI] [SceneAPI] [ScreenAPI] [BoxBranchAPI] [LimitSpecAPI] [HaveSpecWin] [WindowAPI] :
    FlameAPI := by
  constructor
  intro B val μ fin ne w x hw hx rat
  obtain ⟨g, ⟨e⟩⟩ := Finite.exists_equiv_fin μ
  obtain ⟨a, rfl⟩ : ∃ a : Vec g, x = a ∘ e :=
    ⟨x ∘ e.symm, by ext; simp⟩
  have ha : Pos a := fun i => by simpa using hx (e.symm i)
  have rat' (i) : ∃ q : ℚ, (q:ℝ) = a i := by simpa using rat (e.symm i)
  obtain ⟨T⟩ := (inferInstance : Nonempty PlaceTower)
  obtain ⟨M, h⟩ := OfferAPI.plan (frame g) T B
  have supply : M.Supplied B := by
    intro n m W hm hw
    obtain ⟨X, P, hp⟩ := h.scalar n m W hm hw 1 one_pos
    exact ⟨X, P, hp.neutral, hp.admits, hp.resonant _⟩
  obtain ⟨full, invoice⟩ := WidthTheory.upgrade h.medium h.primed supply
  have H : Hearth B M e a :=
    loadHearth h invoice ha rat' fun F W pos D =>
      D.bearing (full.toSlots.valid (m := axes a) (area_pos ha) pos)
  obtain ⟨W, rfl⟩ : ∃ W : (frame g).Width, W.w = w := ⟨_, OrdFrame.width_w hw.le⟩
  let D (n) := (exists_display M full e (T.K n) ha rat' W).some
  obtain ⟨p, fast⟩ : ∃ p, RepairFast T.K (fun n => (D n).reel) p := patch D hx rat
  obtain ⟨A, s, valid, y, forge⟩ := casting H ha hw B.palGood D p fast
  obtain ⟨c, ranks, bars, clean, ign⟩ := forge.melt
  refine ⟨A.spindle s, c, valid, ⟨?_, ?_⟩, ranks, bars, ign⟩
  · exact fun i x t => clean (.site i x) t
  · exact fun p t => clean (.pin p) t

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
