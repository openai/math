module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.LowFlag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Drop
public import OAI.NumberTheory.Langlands.WireSys.Junction.Matched

/-!
# Transfer on placements

Pass a predicate on angles and flags from three reach tests to
every placed mission. Need the whole flag to go across as a matched
representative (including exact profile eventually), not just
closeness of counts in the generators.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed
open FundamentalCurve WireSys Filter Pulse

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {D W : WireSys B.R.N} [D.Complete] [W.Complete] {p : ℕ} [Fact p.Prime]
  {r : Recording L D p}
  {J I : Type} [Fintype J] [DecidableEq J]
  {μ : (L.prod (Option J)).Spec W} {a : J → T.Z}
  {U : UFrame I} {c : W.Junction (fun _ : I => D)} {θ : I → J → Cyc.K p}
  (h : r.Placed μ a U c θ) (hc : c.Valid U)
  {X : B.R.N}

include h hc

theorem transfer
    (x : (L.prod (Option J)).Flag X)
    (P : (J → Cyc.K p) → D.Flag X → Prop)
    (lag : ∀ {k}, Lags.Escapes U k →
      ∀ᶠ i in U.f, ∀ g, r.Lags a (k i) g →
        P (fun j => Cyc.base p (k i j)) (g.flag x))
    (stem : ∀ {k y}, PartialEscape U k y →
      ∀ᶠ i in U.f, ∀ g, r.Solo a y (k i) g →
        ∀ f, r.Drop (k i y) f → P (fun j => Cyc.base p (k i j)) (f.flag (g.flag x)))
    (disk : ∀ {k y}, PartialEscape U k y →
      ∀ᶠ i in U.f, ∀ g, r.Solo a y (k i) g → ∀ᶠ z in residual (Cyc.Pt p),
        P (Function.update (fun j => Cyc.base p (k i j)) y z.val) (r.duo.flag (g.flag x) z)) :
    ∃ v, c.Matched U (μ.flag x) v ∧ ∀ᶠ i in U.f, P (θ i) (v i) := by
  cases h with
  | lag k g esc lags rel =>
    refine ⟨fun i => (g i).flag x, ⟨fun t => ?_, .of_forall fun i => ?_⟩, ?_⟩
    · simp only [Spec.ge_flag]; exact rel _
    · rw [Spec.law_flag, Spec.law_flag]
    filter_upwards [lag esc, lags] with i h₁ h₂ using h₁ _ h₂
  | stem k y g f esc solo drop rel =>
    refine ⟨fun i => (f i).flag ((g i).flag x), ⟨fun t => ?_, .of_forall fun i => ?_⟩, ?_⟩
    · simp only [Spec.ge_flag]; exact rel _
    · rw [Spec.law_flag, Spec.law_flag, Spec.law_flag]
    filter_upwards [stem esc, solo, drop] with i h₁ h₂ h₃ using h₁ _ h₂ _ h₃
  | disk k y g ξ esc survives rel =>
    refine ⟨fun i => r.duo.flag ((g i).flag x) (ξ i), ⟨fun t => ?_, ?_⟩,
      survives (fun k' g' z => P (Function.update (fun j => Cyc.base p (k' j)) y z.val)
        (r.duo.flag (g'.flag x) z)) (disk esc)⟩
    · rw [Spec.ge_flag]
      refine hc.congr (rel _) (survives
        (fun _ g' z => r.duo.rep (g'.sp (x.ge t)) z = (r.duo.flag (g'.flag x) z).ge t)
        (.of_forall fun _ g' _ => ?_))
      rw [← Spec.ge_flag]
      exact ((r.duo.cut X).score2_ge (g'.flag x) t).mono fun _ eq => eq.symm
    · refine survives (fun _ g' z => (r.duo.flag (g'.flag x) z).law = (μ.flag x).law)
        (.of_forall fun _ g' _ => ?_)
      rw [Spec.law_flag, ← g'.law_flag x]
      exact (r.duo.cut X).score2_law (g'.flag x)

theorem low (x : L.unary.Flag X) :
    c.Matched U (μ.flag ((L.axis none).flag x)) (fun _ => r.still.flag x) := by
  have t := transfer h hc ((L.axis none).flag x) (fun _ u => u = r.still.flag x)
  obtain ⟨v, hv, eq⟩ := t
    (fun _ => .of_forall fun _ _ hg => hg.low_flag x)
    (fun _ => .of_forall fun _ _ hg _ hf => by
      rw [← Spec.comp_flag]
      exact (r.drop_solo a hg hf).low_flag x)
    (fun _ => .of_forall fun _ _ hg => hg.low_flag x)
  constructor
  · intro s
    apply hc.congr (hv.ge s)
    filter_upwards [eq] with i e
    rw [e]
  · filter_upwards [eq, hv.law] with i e he using e ▸ he

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed
