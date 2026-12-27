module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Attune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Harmony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Compose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel.Carry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep

/-!
# Step criterion for players

On retuning along a step (`Attune`), assume the Step restoration
transaction and that phase is related. The play wire is then
related to an echo at the retuned player, paying exactly the
translated step, even if the actual caps were readjusted.
Any two echoes at a common player agree. Special case:
when caps also match, get the relation of the two plays.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


set_option maxHeartbeats 30000

namespace Perf.Attune
variable {I' J' : Type} {v' : I' → ℝ} {u' : J' → ℝ}
variable {X : Perf C T v u} {Y : Perf C T v' u'} {ρ : J' → J}

variable (q : X.Attune Y ρ)
variable {σ τ : State T (o.axes T)} {F : List (Edge ℝ)}

section
variable (E : Y.Player o)

/-- Echo: fee is the step from X. -/
def echo (r : Run e σ τ) :
    Sat (E.stave σ [e]) (E.stave τ [e]) (q.slide o r.live) :=
  (E.lead r).advance _

lemma credit (τ) (l : Live (o.axes T) e) :
    Sat.Credit (E.stave τ [e]) (q.slide o l - Y.charge o l) := by
  have t := (E.floor τ).credit Y o (by simp) l .refl (q.pays_base l.active)
  rw [Perf.stride,map_sub] at t
  rw [q.slide_stride,Perf.stride,Perf.charge,Perf.fuel,add_comm (Y.price ..),← sub_sub,
    sub_right_comm _ ((Y.W o).pole l.src _)]
  exact t

lemma echo_agrees_play (r : Run e σ τ) : (q.echo E r).Agrees (E.play r) :=
  (q.credit E ..).agrees₂ (E.credit ..) _

lemma echo_agrees {I₁ J₁ : Type} {v₁ : I₁ → ℝ} {u₁ : J₁ → ℝ}
    {X₁ : Perf C T v₁ u₁} {ρ₁ : J' → J₁} (q₁ : X₁.Attune Y ρ₁)
    (r : Run e σ τ) : (q.echo E r).Agrees (q₁.echo E r) :=
  (q.credit E ..).agrees₂ (q₁.credit E ..) _

end

variable (o) in
lemma match_tray (σ) (F) :
    (q.row o).MatchTray (X.tray o σ F) (Y.tray o σ F) :=
  ⟨q.row_word o _,.of_eq (q.cuts o F)⟩

variable (D : X.Player o) (E : Y.Player o)
variable {O : D.P ⥤ E.P} [O.Additive]
variable (a : D.paint.Along E.paint (q.row o) O)

/-- Comparison of ambient models. -/
abbrev model (σ) :
    Txn (Obj.change O) (q.tm o) (D.model σ) (E.model σ) :=
  a.model (X.valid_word o σ) (q.row_word o σ)

/-- Comparison on forest restrictions. -/
abbrev txn (σ) (f : Forest F) :
    Txn (Obj.change O) (q.tm o) (D.stave σ F) (E.stave σ F) :=
  a.txn (X.blank_tray o σ f) (Y.blank_tray o σ f) (q.match_tray o σ _)

lemma natRel_π (σ) (f : Forest F) :
    (q.model D E a σ).NatRel (q.txn D E a σ f) (D.π σ F) (E.π σ F) :=
  a.natRel_π (X.blank_tray o σ f) (Y.blank_tray o σ f) (q.match_tray o σ F)

abbrev edge (σ) (e) := q.txn D E a σ (F := [e]) (by simp)

include q in
private lemma profile_step (p : Nat.Primes) (g : ↥(o.axes T) → GQ) :
    Y.coeff.profile p g σ τ ≍ X.coeff.profile p g σ τ := by
  rw [q.coeff]

lemma rel_strike (r : Run e σ τ) :
    (q.edge D E a σ e).Rel (q.edge D E a τ e)
      (D.push (X.strike o r)) (E.push (Y.strike o r)) := by
    have x := X.stroke_rod o r
    have y := Y.stroke_rod o r
    have m := WX.Step.Matches.of_works x.works y.works
      (s := q.row o) (q.key o _) (fun _ _ g _ => by
        rw [y.mat, x.mat]
        exact q.profile_step _ g)
    erw [X.gate_cuts,Y.gate_cuts] at m
    exact a.rel (m.rel x.has y.has
      (q.match_tray o σ _) (q.match_tray o τ _) (q.price o _).ge)

/-- Matching phases on all edges. -/
def Harmonious : Prop :=
  ∀ (σ) {e : Edge ℝ} (l : Live (o.axes T) e),
  (q.edge D E a σ e).Rel (q.edge D E a σ e) (D.phase σ l) (E.phase σ l)

namespace Harmonious
variable {q D E a} (h : q.Harmonious D E a)
include h

lemma rel_lead (r : Run e σ τ) :
    (q.edge D E a σ e).Rel (q.edge D E a τ e) (D.lead r) (E.lead r) :=
  (q.rel_strike D E a r).comp (h τ r.live)

lemma rel_echo (r : Run e σ τ) :
    (q.edge D E a σ e).Rel (q.edge D E a τ e) (D.play r) (q.echo E r) :=
  (h.rel_lead r).advance (D.credit ..) (q.credit ..) (.eq ..)

lemma rel (eql : q.Equal) (r : Run e σ τ) :
    (q.edge D E a σ e).Rel (q.edge D E a τ e) (D.play r) (E.play r) :=
  (h.rel_lead r).advance (D.credit ..) (E.credit ..)
    (Txn.fee_iff.mpr (eql.slide o _).ge)

end Harmonious
end Perf.Attune
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
