module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Law.License

/-!
# Funding grafting & reward collection

Apply the Strip results to prove the remaining pricing facts, and conclude
`measurements:K:splitbudget`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

/-!
## Aligning independent packets to collect a reward
-/

section

open Posts
namespace Law

variable {l : Law special}

/-- Independent qualifying packets. -/
structure Gift (l : Law special) where
  r : Rule V
  mem : r ∈ l.rules
  a : r.J → Bundle V
  gen j : Generated special (a j).file
  ready j : (a j).Ready l.rigid (r.pole j) (r.entropy j)
  qualifies j : r.accepts j (a j)

namespace Gift

variable (g : Gift l)

def distance (j : g.r.J) : Dial (Fin 1) :=
  (g.r.pole j).sign • Dial.tick 0

def code (j : g.r.J) : Code (∀ i, (g.a i).file.L) :=
  (g.a j).port.code.pull (fun b => b j)

/-- Copy to a common site, with intermediate copy to give the witness. -/
abbrev step : Step g.a where
  L := ∀ i, (g.a i).file.L
  proj := Equiv.refl _
  tail := Frame.seq 1
  total := Frame.total_seq _
  pos j := -g.distance j - g.distance j
  added := row (fun j => -g.distance j) g.code + row 0 g.code
  reads := reads_both (reads _ _ _ (le_iSup g.code)) (reads _ _ _ (le_iSup g.code))

def mid (j) := Dial.wire g.step.extra (-g.distance j)

lemma outputs :
    g.step.outputs = row g.mid g.code + row 0 g.code := by
  rw [Step.outputs_route]
  change (Route.mk g.step.extra id 0).route
    (row (fun j => -g.distance j) g.code + row 0 g.code) = _
  rw [map_add, sent, sent]
  rfl

lemma q : g.step.file.q = g.step.dry.file.q + (row g.mid g.code + row 0 g.code) := by
  rw [Step.dry_q, Step.file_q, outputs]

lemma cost : g.step.added.cost = 0 := by
  show (row _ _ + row _ _).cost = 0
  rw [Quiver.cost_add, Posts.cost, Posts.cost, add_zero]

lemma ahead_mid (j) (ρ) : Ahead ρ (g.r.pole j) (g.mid j)
    ((g.step.pass j (g.a j).port).y) := by
  rw [Step.y_port]
  unfold mid
  apply Ahead.wire
  exact Ahead.tick _ _ 0 _ _ (sub_add_cancel _ _).symm

lemma ahead_top (j) (ρ) : Ahead ρ (g.r.pole j) 0 (g.mid j) := by
  exact Ahead.wire g.step.extra ρ _ 0 _ (Ahead.tick _ _ (0 : Fin 1) _ _ (neg_add_cancel _).symm)

lemma delta_late (j) (σ τ : g.step.frame.C → ℝ)
    (h : ∀ c, σ (g.step.extra c) = τ (g.step.extra c)) :
    (0 - (g.step.pass j (g.a j).port).y) σ = (0 - (g.step.pass j (g.a j).port).y) τ := by
  simp only [Step.y_port, zero_sub, LinearMap.neg_apply, Dial.wire_apply]
  rw [show σ ∘ g.step.extra = τ ∘ g.step.extra from funext h]

def wing (j : g.r.J) : g.step.file.Point where
  rod := Rod.post 0 (g.code j)
  mem := by
    rw [q]
    exact Multiset.singleton_le.mp
      (((contains 0 g.code j).trans le_add_self).trans le_add_self)
  axial := rfl

lemma accepts (j) : g.r.accepts j (g.wing j).bundle := by
  refine g.r.stable (g.qualifies j) (g.step.pr j) ?_ ?_ rfl
  · exact g.step.pr_surjective j
  · refine Bundle.shadow_send (g.a j) (g.wing j).bundle
      (g.step.leg j).slot (g.step.leg j).peek (g.step.leg j).lift
      (g.step.strict_leg j) ((g.step.leg j).inc (g.step.leg_le j)) le_rfl ?_
    exact fun σ τ h => g.delta_late _ σ τ fun c => h _ (fun _ => trivial)

/-- The analytic conditions suffice to earn the reward. -/
lemma earn (sl : StripLaw V special) (deficit : g.step.file.deficit = g.step.dry.file.deficit)
    (resp : ∀ j, g.step.file.Response (g.wing j).rod (g.r.pole j) (g.r.entropy j))
    {h} (hh : l.Feasible h) :
    g.r.reward ≤ ∑ᶠ j, h (g.a j) := by
  let offer : Offer g.step.file g.r := ⟨0, g.wing, fun _ => rfl, g.accepts, resp⟩
  let b : l.Batch g.step.file := ⟨Unit, fun _ => g.r, fun _ => g.mem, fun _ => offer⟩
  have rew : b.reward = g.r.reward := by
    change (∑ᶠ _ : Unit, g.r.reward) = _
    simp [finsum_eq_sum_of_fintype]
  have rod : b.rods = row 0 g.code := by
    change (∑ᶠ _ : Unit, row 0 g.code) = _
    simp [finsum_eq_sum_of_fintype]
  have left : row g.mid g.code + b.rods ≤ g.step.stage := by
    rw [rod, ← outputs]
    exact le_self_add
  have ok : Designates g.step b := by
    constructor
    · rw [rod, outputs]; exact le_add_self
    · intro _ j
      exact Posts.back (top := 0) (le_tsub_of_add_le_right left) j _ (g.ahead_top j)
  have pay : 0 ≤ (∑ᶠ j, h (g.a j)) + g.step.expense - b.reward :=
    hh.budget_nonneg ⟨_, g.a, g.gen, g.step, b, ok⟩
  rwa [rew, Step.expense_eq g.step sl g.gen, cost, deficit, sub_add_cancel, add_zero,
       sub_nonneg] at pay

end Gift
end Law

end

/-!
## Applying strip pricing
-/

section

open Filter Posts

lemma File.same_q (F : File V) (q : Quiver V F.A.C F.L) (h : q = F.q) :
    (∀ r o e, ({ F with q := q }).Response r o e → F.Response r o e) ∧
    (∀ y X o e, ({ F with q := q }).Sends y X o e → F.Sends y X o e) ∧
    F.deficit = ({ F with q := q }).deficit := by
  subst q; exact ⟨fun _ _ _ => id, fun _ _ _ _ => id, rfl⟩

lemma Pod.rows {I J : Type} [Finite I] [Finite J] {u : I → Bundle V}
    {s : Step u} {A : Frame} {K : J → Type} (P : Pod s A K) :
    P.extra = row P.mid P.tupleCode + row P.top P.tupleCode := by
  rw [extra, fin_both, add_comm]
  rfl

lemma Bundle.Ready.soft {a : Bundle V} {rigid o e} (h : a.Ready rigid o e) :
    a.file.Back false (a.file.q - {a.port}) a.port o :=
  ⟨h.back.1, nofun⟩

namespace Law

variable {l : Law special}

namespace Gift

variable (g : Gift l)

def pod : Pod g.step.dry g.step.frame (fun _ : g.r.J => Unit) where
  f := id
  src j _ := j
  rod j _ := (g.a j).port
  pole := g.r.pole
  e j _ := g.r.entropy j
  mid := g.mid
  top := 0

lemma tuple : g.pod.tupleCode = g.code :=
  funext fun j => (show (⨆ _ : Unit, g.code j) = _ from iSup_const)

lemma rows :
    (g.pod.file g.step.file.cap).q = g.step.file.q := by
  change g.step.dry.file.q.send id id 0 + g.pod.extra = _
  rw [Quiver.send_id, Pod.rows, tuple, q]
  rfl

lemma valid : g.pod.Valid where
  realizes h := h
  response j _ := (g.ready j).resp
  back j _ := (g.ready j).soft
  free _ _ := Or.inl rfl
  disjoint := by
    have e : g.pod.group = g.step.dry.ports :=
      finsum_congr fun j => by
        simp only [finsum_eq_sum_of_fintype, Fintype.sum_unique]; rfl
    rw [e]
    exact g.step.dry.ports_le.trans g.step.dry.incoming_le
  front j _ {ρ} _ := (g.ahead_mid j ρ).eventually (eventually_ge_atTop 0)
  far j {_} _ := g.ahead_top j _
  fresh j _ {_} h σ τ k :=
    congrArg (· * _) (g.delta_late j _ _ fun _ => k _ fun _ _ => h _ _ trivial)

lemma paid (sl : StripLaw V special) {h} (hh : l.Feasible h) :
    g.r.reward ≤ ∑ᶠ j, h (g.a j) := by
  have sett := (StripLaw.settled (self := sl) g.step.dry g.gen).pod _ g.valid g.step.file.cap
  obtain ⟨resp, _, df⟩ := g.step.file.same_q _ g.rows
  refine g.earn sl (df.trans (funext sett.deficit)) (fun j => resp _ _ _ ?_) hh
  have r := sett.response j
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Pod.wing, tuple] at r
  exact r

end Gift

namespace Petals

open Splice

variable {x : Splice l} (y : Petals x)

def pod : Pod x.b x.frame (fun _ : y.J => x.K) where
  f := x.wire
  src _ k := .inl k
  rod j _ := (y.p j).rod
  pole := y.o
  e j _ := y.e j
  mid := y.mid
  top := y.top

lemma rows :
    (y.pod.file y.step.file.cap).q = y.step.file.q := by
  change _ + y.pod.extra = _
  rw [Pod.rows, q]
  rfl

lemma y_eq (j k) : y.pod.y j k = ((x.sendA k).pass (y.p j).rod).y := by
  rw [← x.send_pass]
  exact (add_zero _).symm

lemma group : y.pod.group = y.lifts := by
  unfold Pod.group lifts File.rods
  let := Fintype.ofFinite y.J
  simp_rw [Route.finsum]
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  rfl

lemma valid : y.pod.Valid where
  realizes h := fun a b e => h _ _ (x.strict_wire a b e)
  response j _ := (y.ready j).resp
  back j _ := (y.ready j).soft
  free j _ := Or.inr (y.separate_in j)
  disjoint := by
    rw [group]
    exact (le_add_self.trans y.fits).trans x.b.incoming_le
  front j k {ρ} _ := by
    rw [y_eq]
    exact (y.ahead_mid j k ρ).eventually (eventually_ge_atTop 0)
  far j {_} _ := y.ahead_top j _
  fresh j k {_} h σ τ eq := by
    rw [Pod.delta, Pod.delta, y_eq]
    exact congrArg (· * _) (y.delta_late j _ k _ _ fun c =>
      eq _ fun i d => h _ _ (x.late i d c))

end Petals

theorem graft (l : Law special) (sl : StripLaw V special) : l.Graft := by
  intro x y
  have settled := StripLaw.settled (self := sl) x.b x.outer.generated
  have pod := settled.pod _ y.valid y.step.file.cap
  obtain ⟨resp, sends, df⟩ := y.step.file.same_q _ y.rows
  have deficit : y.step.file.deficit = x.b.file.deficit := df.trans (funext pod.deficit)

  have success : x.Success y.pair := by
    constructor
    · rw [File.phi, File.phi, y.cap, deficit]
    · intro k r hr o e h
      rw [← x.send_pass]
      refine resp _ _ _ (pod.retains
        (settled.pass_response (.inl k) h (Or.inr (Petals.separate_cut r hr))) ?_)
      rw [y.group, add_comm]
      exact y.separateA r hr k
    · intro r hr o e h
      refine resp _ _ _ (pod.retains h ?_)
      rw [y.group, add_comm]
      exact y.separateB r hr

  refine x.complete _ success y y.wing y.wing_rods (fun j => y.descendant j ?_ ?_)
  · rw [← fin_rep]
    exact resp _ _ _ (pod.response j)
  · intro k X e le h
    exact sends _ _ _ _ (pod.sends j k le h)

end Law

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
