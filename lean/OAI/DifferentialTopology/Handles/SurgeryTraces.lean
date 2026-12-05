module

public import OAI.DifferentialTopology.Handles.Cylinders

/-! Traces induced by replacing an attaching region while identifying the exteriors. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {L R X Y Z K A : Type}
 [TopologicalSpace L] [CompactSpace L] [T2Space L]
 [TopologicalSpace R] [CompactSpace R] [T2Space R]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace K] [CompactSpace K] [T2Space K]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

def IsSurgeryTrace (l : L → X) (r : R → Y) (f : L → Z) (g : R → Z)
    (pairs : X → Y → Prop) (s : Trace X Y) : Prop :=
  ∃ (W : CompactHausdorff) (p : X → W) (q : Y → W) (i : Z → W)
    (u : CompactPushout l f p i) (v : CompactPushout r g q i),
    (∀ x y, p x = q y ↔ pairs x y) ∧ u.leftInjection.trace v.leftInjection = s

variable {l : L → X} {r : R → Y} {f : L → Z} {g : R → Z}
  {pairs : X → Y → Prop} {s t : Trace X Y}

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma IsSurgeryTrace.mk {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {p : X → W} {q : Y → W} {i : Z → W}
    (u : CompactPushout l f p i) (v : CompactPushout r g q i)
    (e : ∀ x y, p x = q y ↔ pairs x y) :
    IsSurgeryTrace l r f g pairs (u.leftInjection.trace v.leftInjection) :=
  ⟨compactHausdorff W, p, q, i, u, v, e, rfl⟩

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma IsSurgeryTrace.swap (u : IsSurgeryTrace l r f g pairs s) :
    IsSurgeryTrace r l g f (fun y x => pairs x y) s.reverse := by
  obtain ⟨_, _, _, _, u, v, e, rfl⟩ := u
  exact IsSurgeryTrace.mk v u fun y x => eq_comm.trans (e x y)

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma IsSurgeryTrace.congr {d : X → Y → Prop} (a : IsSurgeryTrace l r f g pairs s)
    (e : ∀ x y, pairs x y ↔ d x y) : IsSurgeryTrace l r f g d s :=
  show (fun p => IsSurgeryTrace l r f g p s) _ from
    (show pairs = d from funext fun x => funext fun y => propext (e x y)) ▸ a

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [T2Space X] [CompactSpace Y]
    [T2Space Y] [T2Space Z] in
lemma IsSurgeryTrace.unique (a : IsSurgeryTrace l r f g pairs s)
    (b : IsSurgeryTrace l r f g pairs t) : s = t := by
  obtain ⟨W, p, q, i, u, v, e, rfl⟩ := a
  obtain ⟨V, p', q', i', u', v', e', rfl⟩ := b
  obtain ⟨h, c, d⟩ := u.compare u'
  refine trace_iff.mpr ⟨h, c, fun y => ?_⟩
  rcases u.cover (q y) with ⟨x, w⟩|⟨z, w⟩
  · rw [← w, c]
    exact ((e x y).trans (e' x y).symm).mp w
  obtain ⟨k, rfl, rfl⟩ := (v.swap.intersection _ _).mp w
  rw [v.eqn, d, v'.eqn]

variable {X' Y' L' R' Z' : Type}
 [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
 [TopologicalSpace Y'] [CompactSpace Y'] [T2Space Y']
 [TopologicalSpace L'] [CompactSpace L'] [T2Space L']
 [TopologicalSpace R'] [CompactSpace R'] [T2Space R']
 [TopologicalSpace Z'] [CompactSpace Z'] [T2Space Z']

omit [CompactSpace L] [T2Space L] [CompactSpace R] [T2Space R] [CompactSpace Z] [T2Space Z]
    [CompactSpace X'] [T2Space X'] [CompactSpace L'] [T2Space L'] [CompactSpace R'] [T2Space R']
    [CompactSpace Z'] [T2Space Z'] in
/-- Relabeling the five pieces of the surgery trace. -/
lemma IsSurgeryTrace.iso
    {l' : L' → X'} {r' : R' → Y'} {f' : L' → Z'} {g' : R' → Z'}
    {d : X' → Y' → Prop}
    (u : IsSurgeryTrace l r f g pairs s)
    (x : X' ≃ₜ X) (y : Y' ≃ₜ Y) (z : Z' ≃ₜ Z)
    (a : L' ≃ₜ L) (b : R' ≃ₜ R)
    (l0 : ∀ j, x (l' j) = l (a j)) (r0 : ∀ k, y (r' k) = r (b k))
    (f0 : ∀ j, z (f' j) = f (a j)) (g0 : ∀ k, z (g' k) = g (b k))
    (ec : ∀ p q, pairs (x p) (y q) ↔ d p q) :
    IsSurgeryTrace l' r' f' g' d (homeomorphTrace x •• s •• homeomorphTrace y.symm) := by
  obtain ⟨W, p, q, i, h, t, e, rfl⟩ := u
  rw [homeomorphTrace_right, homeomorphTrace_left]
  exact IsSurgeryTrace.mk (h.iso x z a l0 f0) (t.iso y z b r0 g0)
    (fun r s => (e _ _).trans (ec r s))

variable {kl : K → L} {kr : K → R} {ka : K → A} {i : A → X} {j : A → Y}

def HasCommonPreimage (i : A → X) (j : A → Y) (x : X) (y : Y) := ∃ a, i a = x ∧ j a = y

omit [T2Space L] [CompactSpace X] [CompactSpace Z] [T2Space Z] [CompactSpace K] [T2Space K]
    [T2Space A] in
lemma part {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {k : K → Z} {p : A → W} {q : Z → W}
    (a : CompactPushout kl ka l i) (e : ContinuousInjection f) (c : ∀ z, f (kl z) = k z)
    (b : CompactPushout ka k p q) :
    ∃ (t : X → W), CompactPushout l f t q ∧ ∀ x, t (i x) = p x := by
  have h : GluedEmbeddings kl ka (q ∘ f) p := by
    refine ⟨e.join b.rightInjection, b.leftInjection, fun u x =>
      (b.swap.intersection _ _).trans (exists_congr (fun z => ?_))⟩
    rw [← c, e.mem]
  obtain ⟨t, t0, t1, t2⟩ := a.into h
  refine ⟨t, ⟨⟨t0, b.rightInjection,?_⟩, a.leftInjection, e,?_⟩, t2⟩
  · intro x z
    constructor
    · intro d
      suffices x ∈ range l by
        obtain ⟨w, rfl⟩ := this
        exact ⟨w, rfl, b.rightInjection.injective ((t1 w).symm.trans d)⟩
      rcases a.cover x with g|⟨u, rfl⟩
      · exact g
      rw [t2] at d
      obtain ⟨n, rfl,-⟩ := (b.intersection _ _).mp d
      exact ⟨_, a.eqn n⟩
    · rintro ⟨w, rfl, rfl⟩; exact t1 _
  · intro w
    rcases b.cover w with ⟨u, rfl⟩|g
    · exact .inl ⟨_, t2 u⟩
    exact .inr g

omit [T2Space L] [T2Space R] [CompactSpace X] [CompactSpace Y] [T2Space K] in
lemma exists_surgeryTrace
    (a : CompactPushout kl ka l i) (b : CompactPushout kr ka r j)
    (w : GluedEmbeddings kl kr f g) :
    ∃ s, IsSurgeryTrace l r f g (HasCommonPreimage i j) s := by
  obtain ⟨W, p, q, h⟩ := exists_compactPushout a.rightInterface (a.leftInterface.join w.leftInjection)
  obtain ⟨t, u, u1⟩ := part a w.leftInjection (fun _ => rfl) h
  obtain ⟨s, v, v1⟩ := part b w.rightInjection w.swap.eqn h
  refine ⟨_, IsSurgeryTrace.mk u v ?_⟩
  intro x y
  constructor
  · intro e
    suffices x ∈ range i by
      obtain ⟨n, rfl⟩ := this
      rw [u1,← v1] at e
      exact ⟨n, rfl, v.leftInjection.injective e⟩
    rcases a.cover x with ⟨c, rfl⟩|d
    · rw [u.eqn] at e
      obtain ⟨m, h,-⟩ := (v.swap.intersection _ _).mp e
      obtain ⟨n, rfl,-⟩ := (w.intersection _ _).mp h.symm
      exact ⟨_, a.swap.eqn n⟩
    exact d
  · rintro ⟨n, rfl, rfl⟩; rw [u1, v1]

end DifferentialTopology.Handles

end

end

end OAI
