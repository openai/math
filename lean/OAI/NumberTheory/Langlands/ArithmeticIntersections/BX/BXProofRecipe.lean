module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Collection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Recipe.Recipe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BX.BX
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Carry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Narrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch.Valid.Schedulable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Plus

/-! # Assemble both measurements (from F/T and selection) -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Filter

private theorem exhaust :
    ∃ E : ℕ → Set Nat.Primes, (∀ i, Initial (E i)) ∧ ∀ p, ∀ᶠ i in atTop, p ∈ E i := by
  refine ⟨fun i => {p | p.val ≤ i+3}, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · show Set.Finite (Subtype.val ⁻¹' Set.Iic (i+3) : Set Nat.Primes)
    exact (Set.finite_Iic _).preimage Subtype.val_injective.injOn
  · show 2 ≤ i+3; omega
  · show 3 ≤ i+3; omega
  · exact fun p => (eventually_ge_atTop p.val).mono fun _ hi =>
      hi.trans (Nat.le_add_right _ _)

open Selection in
private theorem draft_plus {B : Base} [HaveSun] [Full B.R] {K : LabelKit}
    {o : Loom K} {T : Meters.Script K}
    {S : Stage B o} (hs : S.Valid)
    {D : Draft S} (h : D.Valid)
    {M : Sky.Screen B D.sky T} (w : M.Valid Set.univ o.rate 1) :
    (⟨_,D.lift,M⟩ : Display B T).Plus := by
  have v := (h.play M w).1.divisions hs
  change ∃ m, Divisions (M.run D.lift) m Set.univ
  refine ⟨S.mixer,?_,v.shot,v.sample⟩
  intro L r
  change Divides _ _ (fun t => (D.gen t).line L r)
  simp only [h.anchor]
  exact v.line L r

namespace Recipe

variable [HaveSun] [Selection.Theory]
    {B : Base} [B.Valid] {T : PlaceTower} {C : GField → ℝ}
    {u : Basis} {b : Marking B}

/-- Select ordinary systems. Keep physical unselected
for use during preparation. -/
theorem collect {P : Roll B T C u .narrow}
    (w : P.Valid b Set.univ) :
    ∃ D : Collection B T C u, D.Valid b ∧
      D.ordMarking = P.ordMarking ∧ D.proto = P.proto ∧ ∀ o, (D.ordinary o).Plus := by
  choose S hs M hm e using fun o => (w.ordinary o).issue
  let D : Collection B T C u := ⟨fun o => ⟨_, (S o).lift, M o⟩, P.proto⟩
  have mm : D.ordMarking = P.ordMarking := iSup_congr fun o => e o _
  refine ⟨D, ?_, mm, rfl, fun o => draft_plus (w.ordinary o).stage (hs o) (hm o)⟩
  refine ⟨fun o => ⟨(hs o).lift, hm o, (hs o).mirror⟩,
    ⟨w.proto, w.proto.swatch.level Set.univ_nonempty⟩, ?_⟩
  rw [mm]
  exact fun p => w.joint p (Set.mem_univ _)

variable [Carry.Theory] [Digit.API] [Marking.TransportAPI]
    [First.BX] [B.R.Grouping] [B.R.GroupingEval]
    (h : Recipe T C u b)
include h

/-- First return and narrowing. -/
private theorem cook {E} (hi : Initial E) :
    ∃ Q : Roll B T C u .narrow, Q.Valid b E := by
  obtain ⟨_, _, _, _, P, ⟨_, _, r, _, L⟩, w⟩ := h.finite E hi
  obtain ⟨_, h'⟩ := Roll.carry r (D := fun _ => E) (E := E)
    (fun _ hp => Eventually.of_forall fun _ => hp)
    (fun _ => initial_nonempty hi) L (P := fun _ => P) (fun _ => w)
    (.inr inferInstance) (.inr inferInstance)
  exact narrow hi h'

/-- Second return with companion. -/
theorem roll : ∃ Q : Roll B T C u .narrow, Q.Valid b Set.univ := by
  obtain ⟨_, r, hf, L⟩ := h.exhausts
  obtain ⟨_, hi, he⟩ := exhaust
  choose P w using fun i => h.cook (hi i)
  exact Roll.carry r (E := Set.univ)
    (fun p _ => (he p).filter_mono hf)
    (fun i => initial_nonempty (hi i)) L (P := P) w
    (.inl fun i o => ((w i).ordinary o).level (initial_nonempty (hi i)))
    (.inl fun i => (w i).proto.swatch.level (initial_nonempty (hi i)))

theorem collection_plus : ∃ D : Collection B T C u, D.Valid b ∧ ∀ o, (D.ordinary o).Plus := by
  obtain ⟨_, w⟩ := h.roll
  obtain ⟨D, w, -, -, s⟩ := collect w
  exact ⟨D,w,s⟩

theorem collection : ∃ D : Collection B T C u, D.Valid b := by
  obtain ⟨D,hD,_⟩ := h.collection_plus
  exact ⟨D,hD⟩

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
