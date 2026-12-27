module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Fake
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum

/-!
# Fake judgement rules

For a Tests (or Checks) proof, pay many costs at once (`Tests.and`, `Tests.all`),
then reason on the joint conclusion (`Tests.weaken`).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {Ω Θ I : Type} {c d : ℕ}

namespace TestsOn

private def both (s t : TestsOn Ω) : TestsOn Ω where
  T := s.T ⊕ t.T
  sig := Sum.elim s.sig t.sig

private def product [Fintype I] (s : I → TestsOn Ω) : TestsOn Ω where
  T := (i : I) × (s i).T
  sig t := (s t.1).sig t.2

private def pull (s : TestsOn Ω) (e : Θ → Ω) : TestsOn Θ where
  T := s.T
  sig t i θ := s.sig t i (e θ)

private lemma push_pass (s : TestsOn Ω) (e : Θ → Ω) (f : Fake Θ) (h : (s.pull e).pass f) :
    s.pass (f.push e) := by
  intro t; rcases h t with ⟨ω,h'⟩; exact ⟨_,h'⟩

end TestsOn

/-- Evaluating a family of test systems jointly. -/
private lemma prod_pass [Fintype I] (s : I → TestsOn Ω) (f : Fake Ω)
    (h : (TestsOn.product s).pass f) (i : I) : (s i).pass f :=
  fun t ↦ h ⟨i,t⟩

namespace Checks
variable {P Q : Fake Ω → Fake Ω → Prop} {V W : Fake Ω → Fake Ω → Prop}

/-- No need to pay. -/
lemma free (h : ∀ f g, P f g) : Checks 0 P V := by
  let s : TestsOn Ω := {T := Empty, sig := Empty.elim}
  exact ⟨s, by simp [TestsOn.size,s],
    fun f g _ _ ↦ ⟨h f g, fun _ t ↦ t.elim⟩⟩

lemma mono (h : Checks c P V) (l : c ≤ d) : Checks d P V := by
  obtain ⟨s,a,b⟩ := h; exact ⟨s,a.trans l,b⟩

lemma weaken (h : Checks c P V)
    (l : ∀ f g, P f g → Q f g ∧ (W f g → V f g)) : Checks c Q W := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s,a,?_⟩
  intro f g hf hg
  obtain ⟨p,w⟩ := b f g hf hg
  obtain ⟨q,v⟩ := l f g p
  exact ⟨q, fun h' ↦ w (v h')⟩

lemma and (h : Checks c P V) (k : Checks d Q W) :
    Checks (c+d) (fun f g ↦ P f g ∧ Q f g) (fun f g ↦ V f g ∧ W f g) := by
  obtain ⟨s,a,b⟩ := h
  obtain ⟨t,a',b'⟩ := k
  refine ⟨s.both t, ?_, ?_⟩
  · change Fintype.card (s.T ⊕ t.T) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add a a'
  intro f g hf hg
  obtain ⟨p,v⟩ := b f g (fun i ↦ hf (.inl i)) (fun i ↦ hg (.inl i))
  obtain ⟨q,w⟩ := b' f g (fun i ↦ hf (.inr i)) (fun i ↦ hg (.inr i))
  refine ⟨⟨p,q⟩, ?_⟩
  rintro ⟨hv,hw⟩ (i|i)
  · exact v hv i
  · exact w hw i

lemma all [Fintype I] {P : I → Fake Ω → Fake Ω → Prop} {V : I → Fake Ω → Fake Ω → Prop}
    {k : I → ℕ} (h : ∀ i, Checks (k i) (P i) (V i)) :
    Checks (∑ i, k i) (fun f g ↦ ∀ i, P i f g) (fun f g ↦ ∀ i, V i f g) := by
  let s i := Classical.choose (h i)
  have sc (i) := Classical.choose_spec (h i)
  refine ⟨TestsOn.product s, ?_, ?_⟩
  · change Fintype.card ((i : I) × (s i).T) ≤ _
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ ↦ (sc i).1
  intro f g hf hg
  have r i := (sc i).2 f g (prod_pass s f hf i) (prod_pass s g hg i)
  refine ⟨fun i ↦ (r i).1, ?_⟩
  rintro hall ⟨i,t⟩
  exact (r i).2 (hall i) t

/-- Pay in a different context/model (restriction to a sub-promise). -/
lemma pull (h : Checks c P V) (e : Θ → Ω) :
    Checks c (fun f g ↦ P (f.push e) (g.push e)) (fun f g ↦ V (f.push e) (g.push e)) := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s.pull e,a,?_⟩
  intro f g hf hg
  have r := b _ _ (s.push_pass e f hf) (s.push_pass e g hg)
  exact ⟨r.1, fun k ↦ r.2 k⟩

end Checks

namespace Tests
variable {P Q : Fake Ω → Prop} {V W : Fake Ω → Ω → Prop}

/-- No need to pay. -/
lemma free (h : ∀ f, P f) : Tests 0 P V := by
  let s : TestsOn Ω := {T := Empty, sig := Empty.elim}
  exact ⟨s, by simp [TestsOn.size,s],
    fun f _ ↦ ⟨h f, fun _ _ t ↦ t.elim⟩⟩

lemma mono (h : Tests c P V) (l : c ≤ d) : Tests d P V := by
  obtain ⟨s,a,b⟩ := h; exact ⟨s,a.trans l,b⟩

lemma weaken (h : Tests c P V)
    (l : ∀ f, P f → Q f ∧ (∀ g, W f g → V f g)) : Tests c Q W := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s,a,?_⟩
  intro f hf
  obtain ⟨p,w⟩ := b f hf
  obtain ⟨q,v⟩ := l f p
  exact ⟨q, fun g h' ↦ w g (v g h')⟩

lemma and (h : Tests c P V) (k : Tests d Q W) :
    Tests (c+d) (fun f ↦ P f ∧ Q f) (fun f g ↦ V f g ∧ W f g) := by
  obtain ⟨s,a,b⟩ := h
  obtain ⟨t,a',b'⟩ := k
  refine ⟨s.both t, ?_, ?_⟩
  · change Fintype.card (s.T ⊕ t.T) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add a a'
  intro f hf
  obtain ⟨p,v⟩ := b f (fun i ↦ hf (.inl i))
  obtain ⟨q,w⟩ := b' f (fun i ↦ hf (.inr i))
  refine ⟨⟨p,q⟩, ?_⟩
  rintro g ⟨hv,hw⟩ (i|i)
  · exact v g hv i
  · exact w g hw i

lemma all [Fintype I] {P : I → Fake Ω → Prop} {V : I → Fake Ω → Ω → Prop}
    {k : I → ℕ} (h : ∀ i, Tests (k i) (P i) (V i)) :
    Tests (∑ i, k i) (fun f ↦ ∀ i, P i f) (fun f g ↦ ∀ i, V i f g) := by
  let s i := Classical.choose (h i)
  have sc (i) := Classical.choose_spec (h i)
  refine ⟨TestsOn.product s, ?_, ?_⟩
  · change Fintype.card ((i : I) × (s i).T) ≤ _
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ ↦ (sc i).1
  intro f hf
  have r i := (sc i).2 f (prod_pass s f hf i)
  refine ⟨fun i ↦ (r i).1, ?_⟩
  rintro g hall ⟨i,t⟩
  exact (r i).2 g (hall i) t

/-- Pay in a different context/model (restriction to a sub-promise). -/
lemma pull (h : Tests c P V) (e : Θ → Ω) :
    Tests c (fun f ↦ P (f.push e)) (fun f g ↦ V (f.push e) (e g)) := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s.pull e,a,?_⟩
  intro f hf
  have r := b _ (s.push_pass e f hf)
  exact ⟨r.1, fun g k ↦ r.2 _ k⟩

end Tests

lemma Checks.unary {P V : Fake Ω → Fake Ω → Prop} (h : Checks c P V) :
    Tests c (fun f ↦ ∀ ω, P f (.trueAt ω)) (fun f ω ↦ V f (.trueAt ω)) := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s,a,fun f hf ↦ ?_⟩
  have r ω := b f _ hf (s.actual ω)
  exact ⟨fun ω ↦ (r ω).1, fun ω ↦ (r ω).2⟩

variable {α β γ : Type} [View α] [View β] [View γ]
variable {x : Ω → α} {y : Ω → β} {z : Ω → γ}

lemma Stable.reads (h : Stable c x y) : Reads c x y := Checks.unary h

namespace Stable

lemma mono (h : Stable c x y) (l : c ≤ d) : Stable d x y := Checks.mono h l

lemma id (x : Ω → α) : Stable 0 x x := Checks.free fun _ _ h ↦ h

lemma trans (h : Stable c x y) (k : Stable d y z) : Stable (c+d) x z :=
  (Checks.and h k).weaken fun _ _ ⟨hx,hy⟩ ↦
    ⟨fun t ↦ hy (hx t), fun t ↦ ⟨t,hx t⟩⟩

lemma wired (x : Ω → α) {u : α → β} (hu : Wired u) :
    Stable 0 x (fun ω ↦ u (x ω)) :=
  Checks.free fun _ _ h ↦ h.map hu

lemma const (x : Ω → α) (y : β) : Stable 0 x (fun _ ↦ y) := wired x (.const y)

lemma pair (h : Stable c x y) (k : Stable d x z) :
    Stable (c+d) x (fun ω ↦ (y ω, z ω)) :=
  (Checks.and h k).weaken fun _ _ ⟨hy,hz⟩ ↦
    ⟨fun t ↦ (Fake.same_prod ..).mpr ⟨hy t,hz t⟩,
     fun t ↦ ⟨t,t⟩⟩

lemma pi [Fintype I] {δ : I → Type} [∀ i, View (δ i)] {v : Ω → ∀ i, δ i}
    {m : I → ℕ} (h : ∀ i, Stable (m i) x (fun ω ↦ v ω i)) :
    Stable (∑ i, m i) x v :=
  (Checks.all h).weaken fun _ _ r ↦
    ⟨fun t ↦ (Fake.same_pi ..).mpr (fun i ↦ r i t), fun t _ ↦ t⟩

lemma pi_const [Fintype I] {δ : I → Type} [∀ i, View (δ i)] {v : Ω → ∀ i, δ i}
    (h : ∀ i, Stable c x (fun ω ↦ v ω i)) :
    Stable (Fintype.card I*c) x v := by
  simpa using pi h

lemma map (h : Stable c x y) {u : β → γ} (hu : Wired u) :
    Stable c x (fun ω ↦ u (y ω)) := h.trans (wired y hu)

lemma both (h : Stable c x y) : Stable c x (fun ω ↦ (x ω, y ω)) :=
  ((id x).pair h).mono (by simp)

lemma bind (h : Stable c x y) (k : Stable d (fun ω ↦ (x ω,y ω)) z) :
    Stable (c+d) x z := h.both.trans k

lemma pull (h : Stable c x y) (p : Θ → Ω) :
    Stable c (fun θ ↦ x (p θ)) (fun θ ↦ y (p θ)) :=
  Checks.pull h p

end Stable

namespace Reads

lemma mono (h : Reads c x y) (l : c ≤ d) : Reads d x y := Tests.mono h l

lemma id (x : Ω → α) : Reads 0 x x := Tests.free fun _ _ h ↦ h

lemma trans (h : Reads c x y) (k : Reads d y z) : Reads (c+d) x z :=
  (Tests.and h k).weaken fun _ ⟨hx,hy⟩ ↦
    ⟨fun _ t ↦ hy _ (hx _ t), fun _ t ↦ ⟨t,hx _ t⟩⟩

lemma wired (x : Ω → α) {u : α → β} (hu : Wired u) :
    Reads 0 x (fun ω ↦ u (x ω)) :=
  Tests.free fun _ _ h ↦ h.map hu

lemma const (x : Ω → α) (y : β) : Reads 0 x (fun _ ↦ y) := wired x (.const y)

lemma pair (h : Reads c x y) (k : Reads d x z) :
    Reads (c+d) x (fun ω ↦ (y ω, z ω)) :=
  (Tests.and h k).weaken fun _ ⟨hy,hz⟩ ↦
    ⟨fun _ t ↦ (Fake.sees_prod ..).mpr ⟨hy _ t,hz _ t⟩,
     fun _ t ↦ ⟨t,t⟩⟩

lemma pi [Fintype I] {δ : I → Type} [∀ i, View (δ i)] {v : Ω → ∀ i, δ i}
    {m : I → ℕ} (h : ∀ i, Reads (m i) x (fun ω ↦ v ω i)) :
    Reads (∑ i, m i) x v :=
  (Tests.all h).weaken fun _ r ↦
    ⟨fun _ t ↦ (Fake.sees_pi ..).mpr (fun i ↦ r i _ t), fun _ t _ ↦ t⟩

lemma pi_const [Fintype I] {δ : I → Type} [∀ i, View (δ i)] {v : Ω → ∀ i, δ i}
    (h : ∀ i, Reads c x (fun ω ↦ v ω i)) :
    Reads (Fintype.card I*c) x v := by
  simpa using pi h

lemma map (h : Reads c x y) {u : β → γ} (hu : Wired u) :
    Reads c x (fun ω ↦ u (y ω)) := h.trans (wired y hu)

lemma both (h : Reads c x y) : Reads c x (fun ω ↦ (x ω, y ω)) :=
  ((id x).pair h).mono (by simp)

lemma bind (h : Reads c x y) (k : Reads d (fun ω ↦ (x ω,y ω)) z) :
    Reads (c+d) x z := h.both.trans k

lemma pull (h : Reads c x y) (p : Θ → Ω) :
    Reads c (fun θ ↦ x (p θ)) (fun θ ↦ y (p θ)) :=
  (Tests.pull h p).weaken fun _ r ↦ ⟨fun θ ↦ r (p θ), fun _ a ↦ a⟩

end Reads

lemma Reads.atAll (h : Reads c x y) (p : Θ → Ω) :
    Tests c (fun f ↦ ∀ ω,
      f.Sees (fun θ ↦ x (p θ)) (x ω) → f.Sees (fun θ ↦ y (p θ)) (y ω))
      (fun f θ ↦ f.Sees (fun i ↦ x (p i)) (x (p θ))) := Tests.pull h p

lemma Runs.reads {u : α → β} (h : Runs c u) (x : Ω → α) :
    Reads c x (fun ω ↦ u (x ω)) := Reads.pull h x

lemma Runs.mono {u : α → β} (h : Runs c u) (l : c ≤ d) : Runs d u :=
  Reads.mono h l

lemma Runs.trans {u : α → β} {v : β → γ} (h : Runs c u) (k : Runs d v) :
    Runs (c+d) (fun a ↦ v (u a)) := Reads.trans h (k.reads u)

/-- A convenient strong form of a primitive operation. Can enforce by tests
that whenever the fake decodes x (even outside its promised range!), the output decodes
correctly relative to it. Also makes it a Stable operation (so a fortiori Reads). -/
@[expose] def Honors (c : ℕ) (x : Ω → α) (u : α → β) : Prop :=
  Checks c
    (fun f g ↦ (∀ a, f.Sees x a → f.Sees (fun ω ↦ u (x ω)) (u a)) ∧
      (f.Same g x → f.Same g (fun ω ↦ u (x ω))))
    (fun f g ↦ f.Same g x)

namespace Honors

variable {u : α → β}

lemma mono (h : Honors c x u) (l : c ≤ d) : Honors d x u := Checks.mono h l

lemma stable (h : Honors c x u) : Stable c x (fun ω ↦ u (x ω)) :=
  Checks.weaken h fun _ _ hh ↦ ⟨hh.2,fun a ↦ a⟩

lemma reads (h : Honors c x u) : Reads c x (fun ω ↦ u (x ω)) :=
  h.stable.reads

lemma tests (h : Honors c x u) :
    Tests c (fun f ↦ ∀ a, f.Sees x a → f.Sees (fun ω ↦ u (x ω)) (u a))
      (fun f ω ↦ f.Sees x (x ω)) := by
  obtain ⟨s,h₁,h₂⟩ := h
  exact ⟨s,h₁,fun f hf ↦
    ⟨(h₂ f f hf hf).1.1, fun ω ↦ (h₂ f _ hf (s.actual ω)).2⟩⟩

lemma wired (x : Ω → α) (h : Wired u) : Honors 0 x u :=
  Checks.free fun _ _ ↦ ⟨fun _ t ↦ t.map h, fun t ↦ t.map h⟩

end Honors
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
