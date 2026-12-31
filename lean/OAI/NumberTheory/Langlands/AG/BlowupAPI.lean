module

public import OAI.NumberTheory.Langlands.AG.BlowupBasic
public import OAI.NumberTheory.Langlands.AG.Blowup.Route
public import OAI.NumberTheory.Langlands.AG.Space.Lift

/-! # Existence and properties of perfected blowup (API) -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}


open QIdeal QC

/-- Existence of a regular stamp on test spaces. -/
class StampAPI : Prop where
  exists_stamp {k : Type} [Field k] {X : Space k} (hx : BlowTest X)
      {I : QIdeal X} (hfg : I.FG) (hp : I.Principal) (hd : Dense I.good) :
      ∃ t : Stamp X, t.ideal = I ∧ t.Regular

/-- Existence and properties of perfected blowup. -/
class BlowupAPI : Prop extends StampAPI where
  exists_blowup {k : Type} [Field k] {X : Space k} (hx : Charted X) {I : QIdeal X}
      (hfg : I.FG) : ∃ (Y : Space k) (f : Y ⟶ X), IsBlowup I f
  proper {k : Type} [Field k] {X Y : Space k} {I : QIdeal X} {f : Y ⟶ X} :
      IsBlowup I f → PQPProper f
  ample {k : Type} [Field k] {X Y : Space k} {I : QIdeal X} {f : Y ⟶ X}
      (h : IsBlowup I f) (t : Stamp Y) (ht : t.ideal = I.pull f) : RelAmple f t.L
  closedImm {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
      {X Y : Space k} [IsPerfect p Y] {M : QC X} (hm : M.IsFinite)
      {c : M ⟶ unit X} {f : Y ⟶ X} (h : IsBlowup (imageIdeal c) f) (r : Blowup.Route c f) :
      ClosedImm (perfection.homLift p r.map)

section
variable [StampAPI]

lemma QIdeal.Stamp.regular (t : Stamp X) (hx : BlowTest X) (hd : Dense t.ideal.good) :
    t.Regular := by
  obtain ⟨s,hs,hrs⟩ := StampAPI.exists_stamp hx t.fg t.principal hd
  exact hrs.transfer hs.symm

lemma IsBlowup.exists_stamp {I : QIdeal X} {f : Y ⟶ X} (h : IsBlowup I f) :
    ∃ t : Stamp Y, t.ideal = I.pull f ∧ t.Regular :=
  StampAPI.exists_stamp h.domain.blowTest (h.fg.pull f) h.principal h.dense

lemma IsBlowup.exists_route {M : QC X} {c : M ⟶ unit X} {f : Y ⟶ X}
    (h : IsBlowup (imageIdeal c) f) : Nonempty (Blowup.Route c f) := by
  obtain ⟨s,hs,hrs⟩ := h.exists_stamp
  exact ⟨.ofRegular s hrs hs.symm⟩

end

alias Charted.exists_blowup := BlowupAPI.exists_blowup
alias IsBlowup.proper := BlowupAPI.proper
alias IsBlowup.ample := BlowupAPI.ample
alias IsBlowup.closedImm := BlowupAPI.closedImm

end OAI.NumberTheory.Langlands.AG
