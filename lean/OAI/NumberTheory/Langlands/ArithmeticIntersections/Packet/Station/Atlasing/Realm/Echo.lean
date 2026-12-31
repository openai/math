module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Realm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement

/-!
# Slot expressions translate into physical predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Realm

variable {R : Realm} {V : Mat → Type} {X Y : Word} {a : Mat}

private theorem extendsTerm (f : X.Ar Y) (t : PPTerm V (R.L.block X a)) :
    ∃ s : PPTerm V (R.L.block Y a), ∀ v,
      R.L.extend R.S.toPP f (t.eval v) = s.eval v := by
  unfold Layout.extend RawPP.block
  classical
  induction (Finset.univ : Finset (R.L.Copy f)) using Finset.induction_on with
  | empty => exact ⟨.top, fun _ => by rw [Finset.inf_empty]; rfl⟩
  | @insert i _ _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨.inf (.pre ((R.L.split f a).proj i) t) s, fun _ => by rw [Finset.inf_insert, hs]; rfl⟩

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [LinearOrder ι]

variable (B : Station G ι R.kit) (T : R.kit.Stabilization)
variable (v : (κ → ι) → ∀ {a}, V a → R.S.pred a)

/-- Physical representation hypothesis: slots (up to renaming)
come from terms evaluated at v. -/
def Mirrors : Prop :=
  ∀ (n : ℕ) (g : Sym) (f : MP G κ),
    ∃ t : PPTerm V (R.L.block (stationWord n) Mat.one),
    ∀ e : κ → ι, g • R.view (B.slot n (f.mapDomain e)) = t.eval (v e)

private theorem echo_cells (h : Mirrors B v) (t : PPTerm (SlotVar G κ) a) :
    ∃ s : Set Wire, s.Finite ∧
      ∀ (X : Word) (d : X.Placement), s ⊆ d.range →
        ∃ z : (κ → ι) → (R.sys X).pred a, ∃ u : PPTerm V (R.L.block X a),
          (∀ e, T.put d (z e) = t.eval (slotEval _ (B.placed T) e)) ∧
          (∀ e, R.view (z e) = u.eval (v e)) := by
  induction t with
  | var x =>
    cases x with | slot p f =>
    let d₀ : (stationWord p.level).Placement := p.wire.place
    refine ⟨_, d₀.finite_range, fun X d hd => ?_⟩
    obtain ⟨i, hi⟩ := d₀.exists_pull d hd
    obtain ⟨t, ht⟩ := h p.level (R.perm i) f
    obtain ⟨u, hu⟩ := extendsTerm (R := R) i t
    refine ⟨fun e => R.cyl i (B.slot p.level (f.mapDomain e)), u, ?_, ?_⟩
    · intro e
      exact (T.put_cyl i d _).trans (by rw [hi]; rfl)
    · intro e
      rw [R.view_cyl, move, ht, hu]
  | top =>
    exact ⟨_, finite_empty, fun _ _ _ => ⟨fun _ => ⊤, .top, by simp, by simp⟩⟩
  | bot =>
    exact ⟨_, finite_empty, fun _ _ _ => ⟨fun _ => ⊥, .bot, by simp, by simp⟩⟩
  | sup _ _ p q =>
    obtain ⟨_, hf, p⟩ := p
    obtain ⟨_, hf', q⟩ := q
    refine ⟨_, hf.union hf', fun X d hd => ?_⟩
    obtain ⟨x, t, hx, ht⟩ := p _ d (subset_union_left.trans hd)
    obtain ⟨y, u, hy, hu⟩ := q _ d (subset_union_right.trans hd)
    exact ⟨fun e => x e ⊔ y e, .sup t u, by simp [hx, hy], by simp [ht, hu]⟩
  | inf _ _ p q =>
    obtain ⟨_, hf, p⟩ := p
    obtain ⟨_, hf', q⟩ := q
    refine ⟨_, hf.union hf', fun X d hd => ?_⟩
    obtain ⟨x, t, hx, ht⟩ := p _ d (subset_union_left.trans hd)
    obtain ⟨y, u, hy, hu⟩ := q _ d (subset_union_right.trans hd)
    exact ⟨fun e => x e ⊓ y e, .inf t u, by simp [hx, hy], by simp [ht, hu]⟩
  | map g _ p =>
    obtain ⟨_, hf, p⟩ := p
    refine ⟨_, hf, fun X d hd => ?_⟩
    obtain ⟨x, t, hx, ht⟩ := p _ d hd
    exact ⟨fun e => (R.sys X).map g (x e), .map ((R.L.block X).map g) t,
      fun e => ((T.put d).app_map g (x e)).trans (by rw [hx, PPTerm.eval]), by simp [ht]⟩
  | pre g _ p =>
    obtain ⟨_, hf, p⟩ := p
    refine ⟨_, hf, fun X d hd => ?_⟩
    obtain ⟨x, t, hx, ht⟩ := p _ d hd
    exact ⟨fun e => (R.sys X).pre g (x e), .pre ((R.L.block X).map g) t,
      fun e => ((T.put d).app_pre g (x e)).trans (by rw [hx, PPTerm.eval]), by simp [ht]⟩

/-- Transfer rank invariance from physical expressions. -/
theorem echo (h : Mirrors B v) {e e' : κ → ι}
    (inv : ∀ {b} (t : PPTerm V b), R.S.len (t.eval (v e)) = R.S.len (t.eval (v e')))
    (t : PPTerm (SlotVar G κ) a) :
    T.space.len (t.eval (slotEval _ (B.placed T) e)) =
      T.space.len (t.eval (slotEval _ (B.placed T) e')) := by
  obtain ⟨_, hf, hh⟩ := echo_cells B T v h t
  obtain ⟨X, d, hd⟩ := Word.Placement.exists_cover _ hf
  obtain ⟨z, u, hz, hu⟩ := hh _ d hd
  have p := inv u
  rw [← hu, ← hu, len_view, len_view] at p
  rw [← hz, ← hz, T.len_put, T.len_put]
  exact mul_left_cancel₀ (R.L.pos X).ne' p

end Realm
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
