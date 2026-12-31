module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.MotionProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.GermPush
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
# Core persistence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith TimeGroup Filter

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}
variable {m : Map R S}

theorem pays_extend (m : Map R S) (A : R.Bundle) {X : ℝ → A.Cut} {d}
    (h : A.Pays X d) :
    (m.bundle A).Pays (fun n => m.g.sub (X n)) d := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨Z,hz,k⟩ := hn
  exact ⟨m.g.sub Z, (m.dist_subCut A _ _).le.trans hz, k.trans (m.d_le_subCut A Z)⟩

abbrev placesEval (m : Map R S) (P : PrimePlaces R) (Q : PrimePlaces S) : EvalMap Q P :=
  fun p => m.eval (P.place p) (Q.place p)

variable [Ambient R] [Ambient S]

variable (E : EvalAssumption)
include E

theorem gap_spec {D} (hm : m.Matches P Q D) {p} (hp : p ∈ D) (e : Q.Eval p)
    (A : R.Bundle) (a b : ℝ) {X Y : A.Cut} (hx : A.Visible X) (hy : A.Visible Y) :
    e.gap (Q.sp p a b (m.bundle A) (m.g.sub X)) (Q.sp p a b (m.bundle A) (m.g.sub Y)) =
      (m.eval (P.place p) _ e).gap (P.sp p a b A X) (P.sp p a b A Y) := by
  have := hm.source.spec hp
  have := hm.target.spec hp
  have k := (E m hm.strong (hm.eq hp)).reads e
  unfold PrimePlaces.sp
  erw [m.sp_sub (hm.eq hp) (P.spec p) (Q.spec p) a b A hx,
    m.sp_sub (hm.eq hp) (P.spec p) (Q.spec p) a b A hy, Place.Eval.gap, ← m.exactC.subVia_inf,
    k.subVia, k.subVia, one_mul, one_mul]
  rfl

variable {G : Type} {s : Sample P G}

/-- Restricting selected germs. -/
theorem pull_selected (hm : m.Matches P Q s.uses) {γ : ReturnGerm Q}
    (k : γ.Selected (s.extend m Q)) :
    ∃ δ : ReturnGerm P, δ.Selected s ∧ δ.time = γ.time ∧
      δ.filter = map (indexMap (placesEval m P Q)) γ.filter := by
  obtain ⟨δ,ht,hf⟩ := exists_germ_map (placesEval m P Q) (D := s.uses)
    (fun p hp => (E m hm.strong (hm.eq hp)).mp) γ
    (k.eventually_uses.mono fun _ h => uses_subset s m Q h)
  refine ⟨δ, ?_, ht, hf⟩
  rw [ReturnGerm.Selected, hf]
  exact k

theorem directed_sub {D} (hm : m.Matches P Q D) (γ : ReturnGerm Q) (δ : ReturnGerm P)
    (k : ∀ᶠ i in γ.filter, i.2.1 ∈ D)
    (hf : δ.filter = map (indexMap (placesEval m P Q)) γ.filter)
    (A : R.Bundle) (b : ℝ) (X Y : ℝ → A.Cut)
    (hx : ∀ n, A.Visible (X n)) (hy : ∀ n, A.Visible (Y n)) :
    γ.directed (m.bundle A) b (fun n => m.g.sub (X n)) (fun n => m.g.sub (Y n)) =
      δ.directed A b X Y := by
  unfold ReturnGerm.directed ReturnGerm.lim limUnder
  rw [hf, map_map]
  apply congrArg
  apply Filter.map_congr
  filter_upwards [k] with i hi
  exact congrArg (· / _) (gap_spec E hm hi i.2.evaluation A _ _ (hx i.1) (hy i.1))

theorem matching [Group G] [TopologicalSpace G] (hm : m.Matches P Q s.uses)
    (A : R.Bundle) {X : TimeGroup G → A.Cut}
    (hx : ∀ z, A.Visible (X z)) (h : s.Matching A X) :
    (s.extend m Q).Matching (m.bundle A) (fun z => m.g.sub (X z)) := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := h ε hε
  refine ⟨c,hc,?_⟩
  intro z γ k b hb hb'
  obtain ⟨δ, sel, ht, hf⟩ := pull_selected E hm k
  have e : δ.theta s = γ.theta (s.extend m Q) := by
    unfold ReturnGerm.theta ReturnGerm.lim limUnder
    rw [ht, hf, map_map]
    rfl
  have d := directed_sub E hm γ δ
    (k.eventually_uses.mono fun _ h => uses_subset s m Q h)
    hf A b
  let Y := fun n => X (z * (δ.theta s)⁻¹ * tauBack n)
  rw [← e, ReturnGerm.distance,
    d (fun _ => X z) Y (fun _ => hx _) (fun _ => hx _),
    d Y (fun _ => X z) (fun _ => hx _) (fun _ => hx _)]
  exact h z δ sel hb hb'

theorem core_extend [Group G] [TopologicalSpace G]
    (hm : m.Matches P Q s.uses) {A : R.Bundle} {X}
    (h : s.IsCoreFamily A X) :
    (s.extend m Q).IsCoreFamily (m.bundle A) (fun z => m.g.sub (X z)) where
  neutral := Change.neutral hm.strong A h.neutral
  visible _ := m.visible_subCut A (h.visible _)
  continuous := (Isometry.of_dist_eq (m.dist_subCut A)).continuous.comp h.continuous
  cheap _ := pays_extend m A (h.cheap _)
  matching := matching E hm A h.visible h.matching

theorem coreProof : CoreMapAPI where
  horizon hm h := sampleHorizon E hm h
  family hm h := core_extend E hm h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
