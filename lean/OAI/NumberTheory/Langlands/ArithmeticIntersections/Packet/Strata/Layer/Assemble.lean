module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer
public import OAI.NumberTheory.Langlands.CutsGap

/-!
# Descent for layers

Common rules to build layers on products and ultraproducts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Layer

open scoped Ac NNReal

variable {I : Type} {S : I → RankPP Mat} {T : RankPP Mat}
  {L : ∀ i, Layer (S i)} {W : ℝ≥0 → T.Window}

/-- Destination predicates represented by families (`surj`); operations
coordinatewise; specializations also represented by families of
specializations; layer gap preservation passes through representatives. -/
structure Assemble (L : ∀ i, Layer (S i)) (W : ℝ≥0 → T.Window) where
  cls (d : ℝ≥0) {a} : (∀ i, (L i d).dst.pred a) → (W d).dst.pred a
  surj (d : ℝ≥0) {a} : Function.Surjective (@cls d a)
  cls_top (d) {a} : cls d (a := a) (fun _ => ⊤) = ⊤
  cls_bot (d) {a} : cls d (a := a) (fun _ => ⊥) = ⊥
  cls_sup (d) {a} (p q : ∀ i, (L i d).dst.pred a) :
    cls d (fun i => p i ⊔ q i) = cls d p ⊔ cls d q
  cls_inf (d) {a} (p q : ∀ i, (L i d).dst.pred a) :
    cls d (fun i => p i ⊓ q i) = cls d p ⊓ cls d q
  cls_map (d) {a b} (f : Mor a b) (p : ∀ i, (L i d).dst.pred a) :
    cls d (fun i => (L i d).dst.map f (p i)) = (W d).dst.map f (cls d p)
  sp_repr {a} (p : T.pred a) :
    ∃ q : ∀ i, (S i).pred a, ∀ d, cls d (fun i => (L i d).sp (q i)) = (W d).sp p
  gap {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a} (p q : ∀ i, (L i d).dst.pred a) :
    (W e).dst.len.gap (cls e (fun i => (L i).lift t h (p i)))
      (cls e (fun i => (L i).lift t h (q i))) = (W d).dst.len.gap (cls d p) (cls d q)

namespace Assemble

variable (A : Assemble L W)

def lift {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a} (p : (W d).dst.pred a) :
    (W e).dst.pred a :=
  A.cls e fun i => (L i).lift t h ((A.surj d p).choose i)

theorem lift_cls {d e : ℝ≥0} (t : ℝ≥0) (h : t + d ≤ e) {a}
    (p : ∀ i, (L i d).dst.pred a) :
    A.lift t h (A.cls d p) = A.cls e (fun i => (L i).lift t h (p i)) := by
  unfold lift
  apply le_antisymm <;>
    rw [← (W e).dst.strict.gap_eq_zero, A.gap, (A.surj d (A.cls d p)).choose_spec] <;>
    exact (W d).dst.len.gap_self _

/-- Assemble layers by representatives. -/
def layer : Layer T where
  atDepth := W
  lift := A.lift
  lift_gap t h _ p q := by
    obtain ⟨p, rfl⟩ := A.surj _ p
    obtain ⟨q, rfl⟩ := A.surj _ q
    rw [A.lift_cls, A.lift_cls, A.gap]
  lift_mid t h _ p := by
    obtain ⟨p, rfl⟩ := A.surj _ p
    choose q hq using fun i => (L i).lift_mid t h (p i)
    exact ⟨A.cls _ q, by
      rw [← A.cls_top, ← A.cls_bot, A.lift_cls, A.lift_cls, A.lift_cls,
        ← A.cls_inf, ← A.cls_sup]
      exact congrArg _ (funext hq)⟩
  lift_sp t h _ p := by
    obtain ⟨q, hq⟩ := A.sp_repr p
    rw [← hq, ← hq, ← A.cls_top, ← A.cls_bot, A.lift_cls, A.lift_cls,
      A.lift_cls, ← A.cls_inf, ← A.cls_sup]
    exact congrArg _ (funext fun i => (L i).lift_sp t h _)
  lift_map t h _ _ f p := by
    obtain ⟨p, rfl⟩ := A.surj _ p
    rw [← A.cls_map, ← A.cls_bot, A.lift_cls, A.lift_cls, A.lift_cls,
      ← A.cls_map, ← A.cls_sup]
    exact congrArg _ (funext fun i => (L i).lift_map t h _ _)
  lift_id h _ p := by
    obtain ⟨p, rfl⟩ := A.surj _ p
    rw [A.lift_cls]
    exact congrArg _ (funext fun i => (L i).lift_id h _)
  lift_seq s t h k l _ p := by
    obtain ⟨p, rfl⟩ := A.surj _ p
    rw [A.lift_cls, A.lift_cls, A.lift_cls]
    exact congrArg _ (funext fun i => (L i).lift_seq s t h k l _)
  lift_ends h k a := by
    have E := fun i => (L i).lift_ends h k a
    refine ⟨?_, ?_, ?_⟩
    · rw [← A.cls_bot, ← A.cls_bot, A.lift_cls]
      exact congrArg _ (funext fun i => (E i).1)
    · rw [← A.cls_top, ← A.cls_top, A.lift_cls]
      exact congrArg _ (funext fun i => (E i).2.1)
    · rw [← A.cls_top, ← A.cls_bot, A.lift_cls, A.lift_cls]
      exact congrArg _ (funext fun i => (E i).2.2)

end Assemble
end Strata.Layer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
