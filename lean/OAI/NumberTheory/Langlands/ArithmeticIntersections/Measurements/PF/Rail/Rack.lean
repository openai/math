module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Boost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Choir

/-!
# Shifted generic flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Arith Clips Folio
open scoped PrimeCentral

variable {B : Base} {N L I S : Type} {α β : Shape}
variable [Compatible B.R]
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}
variable (s : Shelf X)
local notation "S" => album B.ground

namespace Track
variable (w : Track B α)

abbrev rack (c : ℝ≥0) (u : w.bank.Weights) :=
  w.st.rack c X.f.m u

lemma rack_fit (c u) :
    (w.rack (X := X) c u).Fitting s.q Good u := by
  let := s.agenda.slide
  let := s.agenda.sing
  obtain ⟨_, hp⟩ := s.agenda.suitable
  exact w.st.rack_fit _ (fun _ h => s.agenda.hues h c) s.law X.law.pos hp u

lemma choir_fit (c) : (w.st.choir c).Fitting s.q Good 0 := by
  rw [← w.st.rack_zero c X.f.m]
  exact w.rack_fit s _ _

end Track

namespace Car
variable (x : Car B L I α β)

variable (X) in
abbrev src (c) (d : x.Seat N) :=
  (x.left.rack (X := X) c d.inp).ports d.src
variable (X) in
abbrev tgt (c) (d : x.Seat N) :=
  (x.right.rack (X := X) c d.out).ports d.tgt
variable (X) in
/-- Bare entries in the shifted flags. -/
abbrev housed (c) (d : x.Seat N) (l i) :=
  ((S).unmask (x.src X c d) (x.tgt X c d)).symm (x.f l i)

private abbrev singIn (c : ℝ≥0) (d : x.Seat N) (l i) :=
  (x.P.openCase x.Q c d.src d.tgt).symm (x.f l i)

private lemma switch_eq (c) (d : x.Seat N) (l : L) :
    switch (x.P.choir c) (x.Q.choir c) (x.left.rack c d.inp) (x.right.rack c d.out)
      (x.singIn c d l) = x.housed X c d l := by
  funext i
  apply ((S).unmask (x.src X c d) (x.tgt X c d)).injective
  erw [housed, Equiv.apply_symm_apply]
  refine Eq.trans (switch_truss x.P.sum x.Q.sum (x.P.tones c) (x.Q.tones c)
    _ _ _ _ (x.singIn c d l) i d.src d.tgt) ?_
  exact (x.P.openCase x.Q c d.src d.tgt).apply_symm_apply (x.f l i)

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] in
private lemma printed (c) (d : x.Seat N) (l j) :
    x.print l j =
      (x.P.openCase x.Q c d.src d.tgt)
        (stamp (x.P.choir c).base (x.Q.choir c).base (x.singIn c d l) j) := by
  let U := (x.P.choir c).ports d.src
  let V := (x.Q.choir c).ports d.tgt
  symm
  refine ((S).unmask_seq U U V _ _).trans (congrArg₂ _ ((S).unmask_map _ _) ?_)
  refine ((S).unmask_seq U V V _ _).trans (congrArg₂ _ ?_ ((S).unmask_map _ _))
  exact ((S).unmask U V).apply_symm_apply _

variable [Finite I] [Finite L]
variable {x} {d : x.Seat N} (c : ℝ≥0)

theorem at_rack (h : x.Valid d) :
    Legal Good (x.src X c d) (x.tgt X c d) d.format d.score (x.housed X c d) ∧
    s.Shadow (X.generic.ofTrial (h.play.paint c))
      (s.full.token (x.src X c d) (x.tgt X c d) d.format d.score (x.housed X c d)) := by
  let p := x.P.choir c
  let q := x.Q.choir c
  have hf : Legal Good (p.ports d.src) (q.ports d.tgt)
      d.format d.score (x.singIn c d) :=
    ⟨fun i => (x.left.choir_fit s c i).obj,
      fun i => (x.right.choir_fit s c i).obj, h.scores,
      fun l i => by
        rw [(S).runs_iff]
        erw [Equiv.apply_symm_apply]
        exact h.runs l i⟩
  have hf' : Legal Good (p.ports d.src) (q.ports d.tgt)
      d.framed d.charge (fun l => stamp p.base q.base (x.singIn c d l)) :=
    ⟨hf.source, hf.target, (Flex.sites_score _ _).prod
      (h.scores.prod (Flex.sites_score _ _).neg), fun l =>
      (charge_ok d _ _ (hf.allowed l)).runs⟩
  have e := boosted_token s.full _ _ _ _
    (x.left.choir_fit s c) (x.right.choir_fit s c)
    (x.left.rack_fit s c d.inp) (x.right.rack_fit s c d.out) hf
  simp_rw [switch_eq] at e
  refine ⟨e.1, ?_⟩
  erw [← e.2, Scene.ofTrial_eq]
  simp only [Valid.play, Trial.paint]
  rw [show x.print = _ from funext fun l => funext fun j => printed x c d l j]
  apply s.shadow _ _ hf'
  all_goals
    intro i
    rw [Ports.vectors_eq]
  · exact accent_one ((p.ports d.src).wire i)
  · exact accent_one ((q.ports d.tgt).wire i)

end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
