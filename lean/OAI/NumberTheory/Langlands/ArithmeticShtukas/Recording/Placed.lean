module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Listen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Restore
public import OAI.NumberTheory.Langlands.Junction

/-!
# Placement for arithmetic pulses

The crossing is tested only on images from the root system under a given
specialization μ. The representing cut at an individual angle need not be
factored through μ at that angle; it just needs to give the same crossing on
every fixed root predicate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys Filter Pulse

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {D W : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
  (r : Recording L D p)

/-- Equations for a drop at lag n. -/
abbrev StemAt (n : ℤ) (f : (L.prod Bool).Spec D) : Prop :=
  (∀ {X} (x : L.unary.pred X), f.sp (L.axis false x) = r.still x) ∧
  (∀ {X} (x : L.unary.pred X), f.sp (L.axis true x) = r.still (L.shift (r.F ^ n) x))

inductive Placed {J I : Type} [Fintype J] [DecidableEq J]
    (μ : (L.prod (Option J)).Spec W) (a : J → T.Z)
    (U : UFrame I) (cross : W.Junction (fun _ : I => D)) :
    (I → J → Cyc.K p) → Prop
  | lag (k : I → J → ℤ) (g : I → (L.prod (Option J)).Spec D)
    (esc : Lags.Escapes U k)
    (lags : ∀ᶠ i in U.f, r.Lags a (k i) (g i))
    (rel : ∀ {X} (x : (L.prod (Option J)).pred X), cross.rel (μ.sp x) (fun i => (g i).sp x)) :
    Placed μ a U cross (fun i j => Cyc.base p (k i j))
  | stem (k : I → J → ℤ) (y : J)
    (g : I → (L.prod (Option J)).Spec (L.prod Bool))
    (f : I → (L.prod Bool).Spec D)
    (esc : PartialEscape U k y)
    (solo : ∀ᶠ i in U.f, r.Solo a y (k i) (g i))
    (drop : ∀ᶠ i in U.f, r.StemAt (k i y) (f i))
    (rel : ∀ {X} (x : (L.prod (Option J)).pred X),
      cross.rel (μ.sp x) (fun i => (f i).sp ((g i).sp x))) :
    Placed μ a U cross (fun i j => Cyc.base p (k i j))
  | disk (k : I → J → ℤ) (y : J)
    (g : I → (L.prod (Option J)).Spec (L.prod Bool))
    (ξ : I → Cyc.Pt p)
    (esc : PartialEscape U k y)
    (survives : ∀ Q : (J → ℤ) → _ → Cyc.Pt p → Prop,
      (∀ᶠ i in U.f, ∀ h, r.Solo a y (k i) h → ∀ᶠ z in residual _, Q (k i) h z) →
      ∀ᶠ i in U.f, Q (k i) (g i) (ξ i))
    (rel : ∀ {X} (x : (L.prod (Option J)).pred X),
      cross.rel (μ.sp x) (fun i => r.duo.rep ((g i).sp x) (ξ i))) :
    Placed μ a U cross (fun i => Function.update (fun j => Cyc.base p (k i j)) y (ξ i).val)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
