module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.SheetLaw

/-!
# The fixed-width station after realization

Pick cuts to represent predicates; we have matching for the ones
we need (effective priors; jets) and the realization respects
finite meets and rank.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}

namespace Lab
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

variable (l : Lab p r)

abbrev Locations := (fun n => (l.reg n).loc)

variable {A : Arith.{0}} [Shifts A] {T : A.C}
    (R : l.tr.Realized l.Locations T)
    {B C Q : Pole}

def board : Table p.P (Cut T) := l.sheet.map R.pick

variable [∀ i, (p.P i).IsArith]

lemma paid (h : 0 ≤ B) : l.tr.Priced l.Locations (fun n => (l.reg n).cut B) (l.sheet.cut B) :=
  ⟨l.cut_pair h, l.fee h⟩

lemma rec_cut (h : 0 ≤ B) : R.R (l.sheet.cut B) ((l.board R).cut B) :=
  R.picked (l.paid h)

lemma rec_jet (i x a) : R.R (l.sheet.jet i x a) ((l.board R).jet i x a) :=
  R.picked ⟨l.jet_pair i x a, _, .of_forall (fun n => l.cost_jet n i x a)⟩

lemma jet_free (hq : 0 ≤ Q) (hp : Q.IsPin) (i x a) :
    (cutTests T).costLe (((l.board R).prior Q).jet i x a) 0 := by
  have pair := (l.jet_pair i x a).inf (l.cut_pair hq)
  have c (n) := (l.tests n).costLe_inf (l.cost_jet n i x a) (l.cost_pin n hp)
  simp only [add_zero] at c
  have rec' := R.rank.inf (l.rec_jet R i x a) (l.rec_cut R hq)
  have eq := (R.rank.eq_iff (R.picked ⟨pair,_,.of_forall c⟩) rec').mp rfl
  dsimp [Table.prior]
  rw [← eq]
  exact R.cost pair (.of_forall c)

lemma see (hq : 0 ≤ Q) (hp : Q.IsPin)
    {v d} (h : Direct (p.W-Q.width) v d B C) :
    (cutTests T).le v d ((l.board R).cut (Q+B)) ((l.board R).cut (Q+C)) := by
  obtain ⟨hd,z,hz,eq,hz'⟩ := l.sweep hq hp h
  have hr := R.le v (l.paid (add_nonneg hq h.nn.1)) (l.paid hq) hz hz' hd
    (eq.symm ▸ l.paid (add_nonneg hq h.nn.2))
  rw [eq] at hr
  exact hr

lemma honors (hq : 0 ≤ Q) (hp : Q.IsPin) :
    Deal (reference p.u p.P p.a) (tariff r) (p.W-Q.width)
      (cutTests T) ((l.board R).prior Q) where
  models := (R.rank.models (fun ha => l.rec_cut R ha) (l.rec_jet R) l.sheet_model).prior hq
  price h := R.cost (l.cut_pair (add_nonneg hq h.nn)) (h.ok.2 l hq hp rfl)
  jet := l.jet_free R hq hp
  span {_ B C} h := by
    obtain ⟨hb,hc⟩ := h.nn
    dsimp [Table.prior]
    rw [add_zero]
    refine R.span _ (l.paid hq) (l.paid (add_nonneg hq hb)) (l.paid (add_nonneg hq hc)) ?_
    filter_upwards [l.growsPole Q,l.growsPole (Q+B),l.growsPole (Q+C),
      l.test_span hq hp h] with n h1 h2 h3 h4
    exact ⟨Register.cut_anti _ hq h1 h2 (by simpa),
      Register.cut_anti _ hq h1 h3 (by simpa),h4⟩
  direct h := l.see R hq hp h

public theorem outpost (hA : Provider A) (S : l.tr.Realized (fun n => (l.reg n).loc) T) :
    Nonempty (Station (reference p.u p.P p.a) (tariff r) p.W) := by
  refine ⟨{
    A, provider := hA, T, neutral := S.neutral, S := l.board S,
    serve := l.honors S, clone := ?_}⟩
  obtain ⟨d,h⟩ := S.clone
  refine ⟨d,h.sub ?_⟩
  intro _ m
  cases m with
  | cut hp => exact ⟨_,l.rec_cut S hp⟩
  | jet i x a => exact ⟨_,l.rec_jet S i x a⟩

end Lab
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
