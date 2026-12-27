module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesStage

/-!
# Universal unary gauge at light budgets

For positive-length words only light budgets occur. Partition by
bare word and field level. Pack all unary requests in each class in
a single window. It is light, with budget determined by the ribbon
and endpoint scores; every other light shot on such requests is
locally a window step from this one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log P2 BSD.Bound

namespace Pebble

variable {C : Context} (p : Pebble C)

/-- Complexity score for one unary request. -/
def charge : ℝ :=
  max (max |p.X.gaugeSize 0| (ell p.v.sizeR)) (max (ell p.k) (ell p.l))

/-- Partition unary requests. -/
def classOf := (p.coeff.bare, (p.X.base p.X.star.root).stage)

namespace Day

abbrev Class := WW Unit × ℕ
abbrev Index (C : Context) (a : Class) :=
  {p : Pebble C // p.Unary ∧ p.classOf = a}
abbrev budget (C : Context) (a : Class) : Budget (Index C a) :=
  .basic (fun i => i.1.charge)

variable (C) (a : Class)

lemma stencil : Ribbon.Stencil (fun i : Index C a => i.1.X) := by
  refine Ribbon.Stencil.single ?_ ?_ (fun i => i.1.leaves)
  · refine (Set.finite_singleton a.1).subset ?_
    rintro _ ⟨i,rfl⟩
    exact Set.mem_singleton_iff.mpr (congrArg Prod.fst i.2.2)
  · obtain ⟨G,f,g⟩ := exists_ge_ge (Level.stageSeq a.2) (Level.stageSeq C.R.ref.stage)
    refine ⟨G,fun i x => ?_⟩
    by_cases e : x = i.1.X.star.root
    · subst x
      exact (i.1.X.base _).atLevel_stage.mono (by
        change Level.stageSeq i.1.classOf.2 ≤ _
        rw [i.2.2]
        exact f)
    · have off : x ∉ i.1.axes := by
        rw [i.2.1]; exact e
      have : i.1.X.base x = C.R.ref :=
        not_ne_iff.mp fun n => off (.inr n)
      rw [this]
      exact C.R.ref.atLevel_stage.mono g

lemma solo : Solo (budget C a) Subtype.val := by
  have m : Lin (budget C a).u (fun i => i.1.charge) := (budget C a).v_lin
  refine ⟨fun i => i.2.1, .inl (Budget.light_basic _),
    (stencil C a).geo_single (fun i => i.1.valid) (fun i => i.1.leaves)
      (m.of_le' fun i => (le_max_left ..).trans (le_max_left ..)),
    m.of_le' (fun i => ?_),m.of_le' (fun i => ?_),m.of_le' (fun i => ?_)⟩
  all_goals simp [charge, abs_of_nonneg (ell_nonneg _)]

/-- Selected dress in one class. -/
def dye : Index C a → Dress C :=
  (solo C a).exists_exact.choose

open Classical in
def tints : Tints C := fun p =>
  if h : p.Unary then dye C p.classOf ⟨p,h,rfl⟩ else p.cell.dress C p.axes

lemma tints_eq (i : Index C a) : tints C i.1 = dye C a i := by
  rcases i with ⟨p,h,rfl⟩
  rw [tints,dite_eq_left h]

end Day
end Pebble

namespace WX.Shot

variable {C : Context} {W : WX C} (s : W.Shot)

lemma charge : Lin W.b.u (fun i => (s.peek i).charge) :=
  (((s.lays.geo.gaugeSize 0).abs.max s.v.ctrl).max (Lin.max s.k.2 s.l.2))

lemma classOf : (Set.range (fun i => (s.peek i).classOf)).Finite := by
  have c := s.lays.geo
  refine (c.coeff.bare.prod (c.base (fun i => (s.X i).star.root)).pole_stage).subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩

open Pebble.Day

lemma day_class (h : s.Unary) (l : W.b.Light)
    (a : Class) (f : ∀ i, (s.peek i).classOf = a) :
    s.Exact (fun i => tints C (s.peek i)) := by
  let r : W.α → Index C a := fun i => ⟨_,h i,f i⟩
  rw [funext (fun i => tints_eq C a (r i))]
  refine (solo C a).apply (d := dye C a) ((solo C a).exists_exact.choose_spec)
    s r (l.linLe_iff.mpr ?_) (fun _ => rfl)
  exact ((Lin.const W.b.u 1).add s.charge.abs).congr fun i =>
    (Budget.basic_u (budget C a).v (r i)).symm

lemma day (h : s.Unary) (l : W.b.Light) :
    s.Exact (fun i => tints C (s.peek i)) :=
  s.exact_fix _ s.classOf fun _ r a f =>
    (s.narrow r).day_class (fun i => h (r i)) (l.comp r) a f

end WX.Shot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
