module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-!
# Salon witness for a booth

Take a roll in the salon. View it under a single AF reading.
Assume it becomes the roll of the paid playbill (login precomposed),
up to match; with tail guarantee. Assuming the booth script charge is
tied in the Peak sense, this exhibits the booth bare badge on a pane.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

open Wedge Peak

/-- Pattern of pane, no obligations. -/
structure Pattern (G : Graph) (A : Ac.{0}) (σ : Type) [Finite σ] where
  {ι : Type}
  tester : Test ι
  b : Branch tester (orthant σ)
  roll : Roll G tester.Packet A

namespace Pattern

variable {G : Graph} {A : Ac.{0}} (p : Pattern G A σ) (z : σ → ℂ) (k : ℝ)

structure Good : Prop where
  resolves : p.tester.Resolves
  tail (i) : p.tester.Tail (p.roll.live i)
  nn : 0 ≤ k
  tied : p.b.Tied z k
  feasible (M : Metal) : M.Good → p.tester.Feasible M.C

variable {p z k}

@[instance_reducible] def pane (g : p.Good z k) : Pane G A (orthant σ) z k where
  tester := p.tester
  b := p.b
  roll := p.roll
  resolves := g.resolves
  tail := g.tail
  nn := g.nn
  tied := g.tied
  feasible := g.feasible

def Seen (p : Pattern G A σ) (z : σ → ℂ) (k : ℝ) (v : Sight A) (b : Badge G) : Prop :=
  ∃ g : p.Good z k, (pane g).Reads v b

lemma exhibit [StripeLaw] [RoofLaw] [MarkerLaw]
    {ι : Type*} [Nonempty ι] {v : ι → Sight A} {b : ι → Badge G}
    (h : ∀ i, p.Seen z k (v i) (b i)) :
    Exhibit k v b := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨g,_⟩ := h i
  refine (pane g).exhibit ?_
  intro j
  obtain ⟨_,r⟩ := h j
  exact r

end Pattern
namespace Booth

variable (X : Booth Q)

abbrev tester := X.desk.B.test

@[instance_reducible] def cash (M : Metal) (a : X.tester.Feasible M.C) : Till Q.dir :=
  Counter.Covenant.cash Q X.tester X.desk.relief M.price a

variable (s : Q.dir.desk.Script)

@[instance_reducible] def branch : Branch X.tester (orthant σ) where
  route := Q.dir.old
  pay M e := (X.cash M e).register.pay s

variable {A : Ac.{0}}

structure Print (X : Booth Q) (A : Ac.{0}) where
  roll : Roll X.scene.seed X.tester.Packet A
  read : AF A X.desk.B.reader.heart.C

namespace Print

variable {X} (t : X.Print A)

abbrev sight : Sight A := ⟨_, t.read⟩
abbrev view := t.roll.post (Sheet.showAF t.read)
abbrev pattern : Pattern X.scene.seed A σ :=
  ⟨X.tester,X.branch s,t.roll⟩

structure Sharp : Prop where
  live (i) : t.roll.live i = ((X.desk.B.studio.roll).pre X.login).live i
  matchRoll : Nonempty ((X.desk.B.studio.roll.pre X.login).Match t.view)


end Print

variable {s X} {n : ℕ} {z : σ → ℂ} {k : ℝ} {t : X.Print A}

private lemma sale [OfficeLaw] (u : X.Valid n) (e : X.desk.feasible) :
    let V := X.tester.venue X.desk.mint.metal.price e
    let y := X.desk.seed.pre X.login
    X.scene.SoldAt .direct V Q.dir.old y 1 ∧ V.License (orthant σ) Q.dir.old ∧
      X.scene.Tender .direct V Q.dir.old y
        ((X.branch s).pay X.desk.mint.metal e) (X.fee s) := by
  let b := X.desk.logbook X.scene X.login e
  let v (L : Lab Q.ι) : Venue L :=
    { C := b.till.home.C
      P := ⟨b.till.home.P.price,b.till.home.P.χ⟩ }
  have h : X.passbook = b := X.desk.passbook_eq _ _ e
  have c : X.tester.cone = Q.cone := u.on_.bond.accord.cone
  obtain ⟨_,o⟩ := u.office
  have i : b.Valid .direct n := h ▸ o.valid
  change X.scene.SoldAt _ (v X.tester.cone) Q.dir.old b.seed 1 ∧
    (v X.tester.cone).License _ Q.dir.old ∧
    X.scene.Tender .direct (v X.tester.cone) Q.dir.old b.seed _ (X.passbook.issue .direct s)
  rw [c,h]
  refine ⟨?_,i.license,i.tender s⟩
  change X.scene.SoldAt _ b.till.home _ b.seed _
  rw [← h]
  exact o.ticket

abbrev plate (X : Booth Q) (s : Q.dir.desk.Script) (z : σ → ℂ) :=
  badge X.scene .direct z (X.fee s)

lemma Print.Sharp.seen [OfficeLaw] [BookLaw] [SealLaw] [CastLaw] [RoofLaw] [CoinLaw]
    [MintLaw]
    (h : t.Sharp) (u : X.Valid n) (spot : z ∈ (orthant σ).tube) (nn : 0 ≤ k)
    (tied : (X.branch s).Tied z k)
    (f : ∀ M : Metal, M.Good → X.tester.Feasible M.C) :
    (t.pattern s).Seen z k t.sight (X.plate s z) := by
  have v := u.on_.polished.valid
  have y := (Heart.master X.desk.B.reader.heart).toGood
  have g : (t.pattern s).Good z k := by
    refine ⟨v.rich.resolves, ?_, nn, tied, f⟩
    intro i
    change X.tester.Tail (t.roll.live i)
    rw [h.live i]
    exact v.tail _
  obtain ⟨_,o⟩ := u.office
  obtain ⟨a,b,c⟩ := sale (s := s) u (f _ y.metal)
  let p := Pattern.pane g
  refine ⟨g, p.reads X.desk.mint y ?_ _ spot o.bareReady a b c⟩
  unfold Pane.Witness
  rw [Test.curtain_view]
  obtain ⟨r⟩ := v.toCorrect.shadow y
  exact ⟨(r.pre X.login).restrict (h.matchRoll.some.post X.desk.mint.up)⟩

end Booth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
