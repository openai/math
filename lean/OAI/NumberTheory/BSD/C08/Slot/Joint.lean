module

public import OAI.NumberTheory.BSD.C08.Slot.Pair
public import OAI.NumberTheory.BSD.C08.Slot.Families

/-!
# Joint families of tensor slots

Under the core laws `Slot.Core`, we show jointness for a subsingleton
family (`joint_subsingleton`), for postcomposition with a slot
(`Joint.post`), and crucially for combining two joint families
in a tensor product (`Joint.sum_tens`) or apart slots (`Joint.sum`).
These are the building blocks for jointness in any n-ary tensor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

variable {C : Stage} [C.Tensor] [Core C] {A B D P Q : C.Obj}
variable {ι κ : Type*} {X : ι → C.Obj} {Y : κ → C.Obj}
variable {s : ∀ i, Slot (X i) A} {t : ∀ i, Slot (Y i) B}

section Post
variable {U : Set ι}

/-- Supported slots may be postcomposed. -/
theorem Supported.post {p : Slot P A} (hp : Supported s U p) (f : Slot A B) :
    Supported (fun i => f.comp (s i)) U (f.comp p) := by
  induction hp with
  | leaf i => exact .leaf i
  | unit => rw [comp_unit]; exact .unit
  | mono _ h ip => exact ip.mono h
  | pre _ g ip => rw [← comp_assoc]; exact ip.pre g
  | pair _ _ h a ip iq => rw [comp_pair]; exact ip.pair iq h (a.post f)

/-- In a postcomposed joint family, supported slots lift. -/
theorem Joint.lift (hs : Joint s) (f : Slot A B)
    {p : Slot P B} (hp : Supported (fun i => f.comp (s i)) U p) :
    ∃ q : Slot P A, Supported s U q ∧ f.comp q = p := by
  induction hp with
  | leaf i => exact ⟨s i, .leaf i, rfl⟩
  | unit => exact ⟨unit A, .unit, comp_unit f⟩
  | mono _ h ip =>
    obtain ⟨p, hp, rfl⟩ := ip
    exact ⟨p, hp.mono h, rfl⟩
  | pre _ g ip =>
    obtain ⟨p, hp, rfl⟩ := ip
    exact ⟨_, hp.pre g, (comp_assoc f p g).symm⟩
  | pair _ _ h _ ip iq =>
    obtain ⟨p, hp, rfl⟩ := ip
    obtain ⟨q, hq, rfl⟩ := iq
    exact ⟨_, hp.pair hq h (hs hp hq h), comp_pair f p q _⟩

theorem Joint.post (hs : Joint s) (f : Slot A B) :
    Joint (fun i => f.comp (s i)) := by
  intro U V P Q p q hp hq h
  obtain ⟨p, hp', rfl⟩ := hs.lift f hp
  obtain ⟨q, hq', rfl⟩ := hs.lift f hq
  exact (hs hp' hq' h).post f

end Post

theorem Supported.subslot_unit {p : Slot P A} (hp : Supported s ∅ p) :
    p.Subslot (Slot.unit A) := by
  generalize hu : (∅ : Set ι) = U at hp
  induction hp with
  | leaf i => simp at hu
  | unit => exact .refl _
  | mono _ h ip =>
    subst_vars
    exact ip ((Set.empty_subset _).antisymm h)
  | pre _ g ip =>
    exact (ip hu).pre g
  | pair _ _ _ _ ip iq =>
    obtain ⟨h₁, h₂⟩ := sup_eq_bot_iff.mp hu.symm
    refine ((ip h₁.symm).pair (iq h₂.symm) (apart_unit_left _)).trans ?_
    rw [pair_unit_left]
    exact subslot_comp _ _

theorem joint_subsingleton [Subsingleton ι] (s : ∀ i, Slot (X i) A) : Joint s := by
  intro U V P Q p q hp hq h
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨i, hi⟩
  · exact (apart_unit_left q).mono hp.subslot_unit (.refl q)
  rcases Set.eq_empty_or_nonempty V with rfl | ⟨j, hj⟩
  · exact (apart_unit_right p).mono (.refl p) hq.subslot_unit
  · cases Subsingleton.elim i j
    exact (Set.disjoint_left.mp h hi hj).elim

section Sum

/-- In the sum of joint families in a tensor product, supported slots
factor through tensors of supported slots, one per summand. -/
theorem Joint.factor_tens (hs : Joint s) (ht : Joint t)
    {U : Set (ι ⊕ κ)} {p : Slot P (A ⊗ₒ B)}
    (hp : Supported (sum (fun i => (left A B).comp (s i))
      (fun j => (right A B).comp (t j))) U p) :
    ∃ (D E : C.Obj) (d : Slot D A) (e : Slot E B),
      Supported s (Sum.inl ⁻¹' U) d ∧ Supported t (Sum.inr ⁻¹' U) e ∧
        p.Subslot (d.tens e) := by
  induction hp with
  | leaf i =>
    cases i with
    | inl i =>
      exact ⟨_, _, s i, unit B, .of_mem rfl, Supported.unit.mono (Set.empty_subset _),
        _, tens_comp_left (s i) (unit B)⟩
    | inr j =>
      exact ⟨_, _, unit A, t j, Supported.unit.mono (Set.empty_subset _), .of_mem rfl,
        _, tens_comp_right (unit A) (t j)⟩
  | unit =>
    exact ⟨_, _, unit A, unit B, .unit, .unit, unit_subslot _⟩
  | mono _ h ip =>
    obtain ⟨_, _, d, e, hd, he, hp⟩ := ip
    exact ⟨_, _, d, e, hd.mono (Set.preimage_mono h), he.mono (Set.preimage_mono h), hp⟩
  | pre _ g ip =>
    obtain ⟨_, _, d, e, hd, he, hp⟩ := ip
    exact ⟨_, _, d, e, hd, he, hp.pre g⟩
  | pair _ _ h _ ip iq =>
    obtain ⟨_, _, d, e, hd, he, hp⟩ := ip
    obtain ⟨_, _, d', e', hd', he', hq⟩ := iq
    have ad := hs hd hd' (h.preimage _)
    have ae := ht he he' (h.preimage _)
    refine ⟨_, _, _, _, hd.pair hd' (h.preimage _) ad, he.pair he' (h.preimage _) ae,
      (hp.pair hq (ad.tens ae)).trans ?_⟩
    rw [pair_tens ad ae]
    exact subslot_comp _ _

/-- Jointness in the direct sum of position sets. -/
theorem Joint.sum_tens (hs : Joint s) (ht : Joint t) :
    Joint (sum (fun i => (left A B).comp (s i)) (fun j => (right A B).comp (t j))) := by
  intro U V P Q p q hp hq h
  obtain ⟨_, _, d, e, hd, he, lp⟩ := hs.factor_tens ht hp
  obtain ⟨_, _, d', e', hd', he', lq⟩ := hs.factor_tens ht hq
  exact ((hs hd hd' (h.preimage _)).tens (ht he he' (h.preimage _))).mono lp lq

theorem Joint.sum (hs : Joint s) (ht : Joint t)
    {p : Slot A D} {q : Slot B D} (h : p.Apart q) :
    Joint (Slot.sum (fun i => p.comp (s i)) (fun j => q.comp (t j))) := by
  let r := Slot.sum (fun i => (left A B).comp (s i)) (fun j => (right A B).comp (t j))
  have hr : Joint (fun i => (p.pair q h).comp (r i)) := (hs.sum_tens ht).post _
  refine (congrArg Joint ?_).mp hr
  funext i
  cases i <;> simp [r]

theorem Joint.tens {Z : ι → C.Obj} {t : ∀ i, Slot (Z i) B}
    (hs : Joint s) (ht : Joint t) :
    Joint (fun i => (s i).tens (t i)) := by
  have h := hs.sum_tens ht
  refine h.of_supported (fun i => {.inl i, .inr i}) ?_ ?_
  · intro i j e
    simpa using e.symm
  · intro i
    rw [← pair_left_right_comp]
    exact h.supported_pair (.inl i) (.inr i) (by simp)

end Sum

/-- Prepend to a `Fin` family using two apart slots. -/
theorem joint_fin_cons {n : ℕ} {Z : Fin (n+1) → C.Obj}
    {s : ∀ i : Fin n, Slot (Z i.succ) B} (hs : Joint s)
    {p : Slot (Z 0) A} {q : Slot B A} (h : p.Apart q)
    {t : ∀ i, Slot (Z i) A} (hz : t 0 = p)
    (ht : ∀ i : Fin n, t i.succ = q.comp (s i)) :
    Joint t := by
  have h' := (joint_subsingleton (fun _ : Unit => id (Z 0))).sum hs h
  simp only [comp_id] at h'
  let f : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
  refine h'.of_supported_singleton f ?_ ?_
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [f]
  · intro i
    induction i using Fin.cases with
    | zero =>
      rw [hz]
      exact supported_singleton _ (Sum.inl ())
    | succ i =>
      rw [ht]
      exact supported_singleton _ (Sum.inr i)

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
