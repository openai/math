module

public import OAI.DifferentialTopology.Handles.SurgeryTraces

namespace OAI

@[expose] public section

/-! Composing independent transitions. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W A B U V K L M N R J : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]
 [TopologicalSpace W]
 [TopologicalSpace A]
 [TopologicalSpace B]
 [TopologicalSpace U]
 [TopologicalSpace V]
 [TopologicalSpace K]
 [TopologicalSpace L]
 [TopologicalSpace M]
 [TopologicalSpace N]
 [TopologicalSpace R]
 [TopologicalSpace J]

lemma ContinuousInjection.elim {x : K → X} {y : L → X}
    (p : ContinuousInjection x) (q : ContinuousInjection y)
    (e : ∀ u v, x u ≠ y v) :
    ContinuousInjection (Sum.elim x y) := ⟨p.continuous.sumElim q.continuous, p.injective.sumElim q.injective e⟩

lemma ContinuousInjection.sum {x : K → X} {y : L → Y} (p : ContinuousInjection x)
    (q : ContinuousInjection y) :
    ContinuousInjection (Sum.map x y) := ⟨p.continuous.sumMap q.continuous, p.injective.sumMap q.injective⟩

/-- If B is Y + K A and W is X + Y B then W is X + K A. -/
lemma CompactPushout.paste_pushouts {p : Y → X} {q : Y → B}
    {r : K → Y} {s : K → A} {t : A → B}
    {u : X → W} {v : B → W}
    (a : CompactPushout r s q t) (b : CompactPushout p q u v) :
    CompactPushout (p ∘ r) s u (v ∘ t) := by
  refine ⟨⟨b.leftInjection, a.rightInjection.join b.rightInjection,?_⟩, a.leftInterface.join b.leftInterface, a.rightInterface,?_⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨z, rfl, t0⟩ := (b.intersection _ _).mp e
      obtain ⟨w, rfl, rfl⟩ := (a.intersection _ _).mp t0
      exact ⟨w, rfl, rfl⟩
    · rintro ⟨w, rfl, rfl⟩
      simp only [comp_apply, b.eqn, a.eqn]
  intro w
  rcases b.cover w with d |⟨z, rfl⟩
  · exact .inl d
  rcases a.cover z with ⟨y, rfl⟩ | ⟨t, rfl⟩
  · exact .inl ⟨_, b.eqn y⟩
  exact .inr ⟨t, rfl⟩

section
variable {k : K → X} {f : K → Y} {l : L → X} {g : L → Z}
  {p : X → A} {q : Y → A} {m : A → W} {n : Z → W}

lemma CompactPushout.double (a : CompactPushout k f p q) (b : CompactPushout (p ∘ l) g m n)
    (v : ContinuousInjection (Sum.elim k l)) :
    CompactPushout (Sum.elim k l) (Sum.map f g) (m ∘ p) (Sum.elim (m ∘ q) n) := by
  refine ⟨⟨a.leftInjection.join b.leftInjection, (a.rightInjection.join b.leftInjection).elim b.rightInjection ?_, ?_⟩, v, a.rightInterface.sum b.rightInterface,?_⟩
  · intro y z e
    obtain ⟨x, h, _⟩ := (b.intersection _ _).mp e
    obtain ⟨w, d, _⟩ := (a.intersection _ _).mp h
    cases v.injective (a₁ := Sum.inl w) (a₂ := Sum.inr x) d
  · intro x y
    constructor
    · intro e
      cases y with
      | inl =>
        obtain ⟨w, rfl, rfl⟩ := (a.intersection _ _).mp (b.leftInjection.injective e)
        exact ⟨.inl w, rfl, rfl⟩
      | inr =>
        obtain ⟨w, d, rfl⟩ := (b.intersection _ _).mp e
        exact ⟨.inr w, a.leftInjection.injective d, rfl⟩
    rintro ⟨(w|w), rfl, rfl⟩
    · exact congr_arg m (a.eqn w)
    exact b.eqn w
  intro w
  rcases b.cover w with ⟨v, rfl⟩|⟨z, rfl⟩
  · rcases a.cover v with ⟨x, rfl⟩|⟨y, rfl⟩
    · exact .inl ⟨x, rfl⟩
    exact .inr ⟨.inl y, rfl⟩
  exact .inr ⟨.inr z, rfl⟩

lemma CompactPushout.double' (a : CompactPushout k f p q) (b : CompactPushout (p ∘ l) g m n)
    (v : ContinuousInjection (Sum.elim l k)) :
    CompactPushout (Sum.elim l k) (Sum.map g f) (m ∘ p) (Sum.elim n (m ∘ q)) := by
  have d : ContinuousInjection (Sum.elim k l) := by
    rw [show Sum.elim k l = (Sum.elim l k) ∘ Homeomorph.sumComm K L by
      funext x; cases x <;> rfl]
    exact v.comp (.of_homeomorph _)
  rw [show Sum.elim n (m ∘ q) = (Sum.elim (m ∘ q) n) ∘ Homeomorph.sumComm Z Y by
      funext x; cases x <;> rfl]
  exact (a.double b d).iso (.refl _) _ (.sumComm L K)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)

end

variable
 [CompactSpace X] [T2Space X]
 [CompactSpace Y]
 [CompactSpace Z] [T2Space Z]
 [CompactSpace K] [T2Space K]
 [CompactSpace L] [T2Space L]
 [CompactSpace M] [T2Space M]
 [CompactSpace N] [T2Space N]
 [CompactSpace A] [T2Space A]
 [CompactSpace B] [T2Space B]
 {k : K → X} {k' : M → X}
 {l : L → Y} {m : M → Y}
 {n : N → Z} {n' : L → Z}
 {f : K → A} {g : L → A}
 {i : M → B} {j : N → B}
 {s : Trace X Y} {t : Trace Y Z}
 {p : X → Y → Prop} {q : Y → Z → Prop}

omit [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] [CompactSpace K] [T2Space K]
    [CompactSpace L] [T2Space L] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
    [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B] in
lemma IsSurgeryTrace.composite_surgeryTrace (a : IsSurgeryTrace k l f g p s)
    (b : IsSurgeryTrace m n i j q t)
    (v : ContinuousInjection (Sum.elim k k'))
    (w : ContinuousInjection (Sum.elim n' n))
    (e : ∀ z, p (k' z) (m z))
    (d : ∀ z, q (l z) (n' z)) :
    IsSurgeryTrace (Sum.elim k k') (Sum.elim n' n)
      (Sum.map f i) (Sum.map g j)
      (fun x z => ∃ y, p x y ∧ q y z)
      (s •• t) := by
  obtain ⟨P, u, h, a, u0, h0, a0, rfl⟩ := a
  obtain ⟨Q, r, o, b, r0, o0, b0, rfl⟩ := b
  obtain ⟨T, x, y, tr⟩ := exists_compactPushout h0.leftInjection r0.leftInjection
  rw [compose_via_pushout tr]
  have f' := r0.paste_pushouts tr
  rw [show (h ∘ m) = (u ∘ k') by funext z; exact ((a0 _ _).mpr (e z)).symm] at f'
  have g' := h0.paste_pushouts tr.swap
  rw [show (r ∘ l) = (o ∘ n') by funext z; exact (b0 _ _).mpr (d z)] at g'
  refine IsSurgeryTrace.mk (u0.double f' v) (o0.double' g' w)
    (fun i j => (tr.intersection _ _).trans ?_)
  refine exists_congr (fun r' => ?_)
  rw [← a0,← b0, eq_comm]

end DifferentialTopology.Handles

end

end

end OAI
