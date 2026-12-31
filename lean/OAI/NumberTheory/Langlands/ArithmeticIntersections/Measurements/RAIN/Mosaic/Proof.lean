module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Fares
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.Feed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic.BaseGrid

/-!
# Mosaic — conclude the multisite wire lemma

This proof calls the cap quotation in endpoint coordinates. `kernel_eval`
guarantees the specialized result upon evaluation, and the stamp fee
estimate raises the benchmark price by only a fixed amount.
The fare interface then allows transportation back to literal chair ports.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open OC Oscillator Literal

set_option autoImplicit false

open Vertical Salon Filter

section
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
  {c : LocalScene p N} [Process] [Helpers]

/-- Invoke a quotation in indicated endpoint coordinates. -/
private lemma fare_cap {K : Kit c.s p N L} (hK : K.Good)
    (T : Stamp c.s p N L) (ht : T.Legal K.osc)
    {P : Probe c.D.data L} {fee : ℝ} (hb : bill c K T ≤ P.shift fee)
    (cap : Caps) {A B : Bundle c.s}
    (u : Iso A (c.frame.src K.osc noPenalty cap T))
    (v : Iso B (c.frame.dst K.osc noPenalty cap T)) :
    Fare c P ((fun l w i y x =>
      c.frame.entries K.osc cap T l w i (v.row i y) (u.row i x)) :
      Entries (QpBar p) L A B T.tag) fee := by
  have hv := Process.valid c.frame noPenalty cap hK.toValid ht
  have le : c.frame.cap c.reader K.osc noPenalty cap T ≤
      c.frame.quote c.reader K.osc T :=
    le_iSup (fun d => c.frame.cap c.reader K.osc noPenalty d T) cap
  exact (Helpers.iso c.readerLaw hv u v (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl)
    (fun _ _ => .of_forall fun _ _ _ => rfl)).imp id fun eq =>
      eq.trans_le (le.trans (quote_le_bill.trans hb))

end

private def carry {s : Scale} {A X B : Bundle s}
    (u : Iso (A ⊗ᵦ X) B) (R : Bundle s) : Iso ((A ⊗ᵦ R) ⊗ᵦ X) (B ⊗ᵦ R) :=
  (.trans (.assoc ..) <| .trans (.pair (.refl _) (.comm ..)) <|
    .trans (Iso.assoc ..).symm (u.pair (.refl _)))

public theorem proof [Process] [Helpers] [GateAPI] : API where
  replace {p} _ {N} _ c {s t} h rent J _ := by
    obtain ⟨g⟩ := exists_grid p
    let r := cablePort s t
    let m := c.frame.m
    let n := (Fintype.card J + 1) * m
    -- Choose endpoint cable fees now; no dependence on kit or leg data!
    obtain ⟨α, inlet⟩ := lag_cable c g r (lo h)
    obtain ⟨β, outlet⟩ := eval_cable c g r n (hi h)
    let start := setup g c s t rent J
    refine ⟨start + β + α + 2, ?_⟩
    intro L _ K hK q cap T ht ok launch land a b h₁ h₂
    obtain ⟨o, ho⟩ := Infinite.exists_notMem_finset K.osc.dom
    let H := pad K s t o
    let R := panelStamp g o q T
    obtain ⟨hl, hb⟩ := stamp_bill g h hK ho ht ok
    obtain ⟨cap', u, v, eval⟩ :=
      kernel_eval c.frame o r m n K.osc hK.toValid ho (good h) (rowFirst h) cap
    have hf := fare_cap (K := H) (pad_good h hK ho) R hl hb cap'
      (carry u T.rack.src) (carry v T.rack.dst)
    refine hf.send inlet outlet h₁ h₂ (fun l w i y x k =>
      c.frame.ticket K.osc cap T l w.1 i y x (∏ j, (q j).val l (w.2 j) i k)) ?_
    intro l w
    -- No truncation interferes with specialization: degree ≤ (#J)(m⋅k) and
    -- inlet power ≤ m⋅k, output cap chosen that large.
    filter_upwards [c.frame.mul_k] with i hi y x d k
    refine eval l i y.1 x.1 d _ _ _ _ ?_ (stamp_pipe g hK ht ok l w i k y.2 x.2)
    unfold n
    rw [mul_assoc, add_mul, one_mul, ← hi]
    exact Nat.add_le_add_left (Nat.lt_succ_iff.mp d.isLt) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
