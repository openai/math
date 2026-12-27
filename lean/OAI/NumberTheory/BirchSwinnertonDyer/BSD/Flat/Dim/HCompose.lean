module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Rules

/-!
# Composition of Honors certificates

`Honors c x u` concerns computing u : α → β on x : Ω → α.
On passing fakes for which x has a reading a : α (not necessarily
in the range of x!), u ∘ x has reading u(a). In addition, passing
fakes agreeing on x (even if they have no readings) agree on u ∘ x
and all tested signals.

Like Reads and Stable, composes. Also, in a readable setting one can
close feedback loops by mathematical uniqueness on all inputs.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {Ω Θ α β γ : Type} [View α] [View β] [View γ] {c d : ℕ}
variable {x : Ω → α} {u : α → β}

namespace Honors

lemma pull (h : Honors c x u) (p : Θ → Ω) :
    Honors c (fun θ ↦ x (p θ)) u :=
  Checks.pull h p

lemma of_full (h : Honors c (fun a ↦ a) u) (x : Ω → α) : Honors c x u :=
  h.pull x

lemma congr (h : Honors c x u) {v : α → β} (e : ∀ a, u a = v a) :
    Honors c x v := funext e ▸ h

lemma id (x : Ω → α) : Honors 0 x (fun a ↦ a) := wired x .id

lemma const (x : Ω → α) (b : β) : Honors 0 x (fun _ ↦ b) :=
  wired x (.const _)

lemma trans (h : Honors c x u) {v : β → γ} (k : Honors d (fun ω ↦ u (x ω)) v) :
    Honors (c+d) x (fun a ↦ v (u a)) :=
  (Checks.and h k).weaken fun _ _ ⟨hy,hz⟩ ↦
    ⟨⟨fun a t ↦ hz.1 _ (hy.1 a t), fun t ↦ hz.2 (hy.2 t)⟩,
     fun t ↦ ⟨t, hy.2 t⟩⟩

lemma map (h : Honors c x u) {v : β → γ} (w : Wired v) :
    Honors c x (fun a ↦ v (u a)) :=
  h.trans (wired _ w)

/-- Precompose with a wired map at no charge. -/
lemma pre (x : Ω → α) (w : Wired u)
    {v : β → γ} (h : Honors c (fun ω ↦ u (x ω)) v) :
    Honors c x (fun a ↦ v (u a)) :=
  ((wired x w).trans h).mono (by simp)

/-- Like trans, for a second map certified unrestricted. -/
lemma full_after (h : Honors c x u) {v : β → γ} (k : Honors d (fun b ↦ b) v) :
    Honors (c+d) x (fun a ↦ v (u a)) :=
  h.trans (k.of_full _)

lemma pair (h : Honors c x u) {v : α → γ} (k : Honors d x v) :
    Honors (c+d) x (fun a ↦ (u a,v a)) :=
  (Checks.and h k).weaken fun _ _ ⟨hy,hz⟩ ↦
    ⟨⟨fun a t ↦ (Fake.sees_prod ..).mpr ⟨hy.1 a t, hz.1 a t⟩,
      fun t ↦ (Fake.same_prod ..).mpr ⟨hy.2 t, hz.2 t⟩⟩, fun t ↦ ⟨t,t⟩⟩

lemma both (h : Honors c x u) : Honors c x (fun a ↦ (a, u a)) :=
  ((id x).pair h).mono (by simp)

/-- Like trans, also keeping access to original input. -/
lemma bind (h : Honors c x u) {v : α × β → γ}
    (k : Honors d (fun ω ↦ (x ω,u (x ω))) v) :
    Honors (c+d) x (fun a ↦ v (a,u a)) :=
  h.both.trans k

lemma fst {q : α → β × γ} (h : Honors c x q) :
    Honors c x (fun a ↦ (q a).1) :=
  h.map Wired.id.fst

lemma snd {q : α → β × γ} (h : Honors c x q) :
    Honors c x (fun a ↦ (q a).2) :=
  h.map Wired.id.snd

section

variable {I : Type} {δ : I → Type} [∀ i, View (δ i)] {q : α → ∀ i, δ i}

lemma app (h : Honors c x q) (i : I) :
    Honors c x (fun a ↦ q a i) := h.map (Wired.id.app i)

lemma pi [Fintype I] {m : I → ℕ} (h : ∀ i, Honors (m i) x (fun a ↦ q a i)) :
    Honors (∑ i, m i) x q :=
  (Checks.all h).weaken fun _ _ hy ↦
    ⟨⟨fun a t ↦ (Fake.sees_pi ..).mpr (fun i ↦ (hy i).1 a t),
      fun t ↦ (Fake.same_pi ..).mpr (fun i ↦ (hy i).2 t)⟩, fun t _ ↦ t⟩

lemma pi_const [Fintype I] (h : ∀ i, Honors c x (fun a ↦ q a i)) :
    Honors (Fintype.card I*c) x q := by simpa using pi h

end

/-- Alter u off the set of possible readings of x. -/
lemma congr_sees (h : Honors c x u) {v : α → β}
    (e : ∀ (f : Fake Ω) a, f.Sees x a → u a = v a) :
    Honors c x v := by
  have eq : (fun ω ↦ v (x ω)) = (fun ω ↦ u (x ω)) :=
    funext fun ω ↦ (e (.trueAt ω) _ (by simp)).symm
  refine Checks.weaken h fun f _ hy ↦ ?_
  rw [eq]
  refine ⟨⟨fun a t ↦ ?_, hy.2⟩, fun t ↦ t⟩
  rw [← e f a t]
  exact hy.1 a t

/-- To certify u it suffices to certify a re-encoding covering all
its observables. -/
lemma via {e : β → γ} (h : Honors c x (fun a ↦ e (u a)))
    (cover : ∀ s, Obs s → ∃ t, Obs t ∧ s = fun b ↦ t (e b)) :
    Honors c x u := by
  refine Checks.weaken h fun f g hy ↦ ⟨⟨?_, ?_⟩, fun t ↦ t⟩
  · intro a k s hs
    obtain ⟨_,ht,rfl⟩ := cover _ hs
    exact hy.1 a k _ ht
  · intro k s hs
    obtain ⟨_,ht,rfl⟩ := cover _ hs
    exact hy.2 k _ ht

lemma of_comap {β' : Type} (e : β' → γ) (he : Function.Injective e)
    {u : α → β'} (h : Honors c x (fun a ↦ e (u a))) :
    letI : View β' := View.comap e he
    Honors c x u := by
  let : View β' := View.comap e he
  exact via h (fun _ hz ↦ hz)

end Honors

/-- A Checks system can also be queried on either fake alone or on
the pair in reverse. -/
lemma Checks.square {P V : Fake Ω → Fake Ω → Prop}
    (h : Checks c P V) :
    Checks c (fun f g ↦ P f f ∧ P f g ∧ P g f ∧ P g g) V := by
  obtain ⟨s,size,law⟩ := h
  refine ⟨s,size,fun f g hf hg ↦ ?_⟩
  exact ⟨⟨(law f f hf hf).1, (law f g hf hg).1, (law g f hg hf).1, (law g g hg hg).1⟩,
         (law f g hf hg).2⟩

/-- A signal tuple admits readings in its value type on *all* fakes.
E.g. a Boolean vector (or a natural with bounded true values).
Pair and function types with readable fields are readable. -/
@[expose] def HasReadings (x : Ω → α) : Prop :=
  ∀ f : Fake Ω, ∃ a, f.Sees x a

namespace HasReadings

lemma pull (h : HasReadings x) (p : Θ → Ω) :
    HasReadings (fun θ ↦ x (p θ)) := fun f ↦ h (f.push p)

lemma map (h : HasReadings x) (w : Wired u) :
    HasReadings (fun ω ↦ u (x ω)) := by
  intro f
  obtain ⟨a,ha⟩ := h f
  exact ⟨_,ha.map w⟩

lemma const (a : α) : HasReadings (fun _ : Ω ↦ a) := fun f ↦ ⟨_,f.sees_const a⟩

lemma bool (z : Ω → Bool) : HasReadings z := fun f ↦ ⟨f z, by simp⟩

lemma prod {z : Ω → α × β}
    (h : HasReadings (fun ω ↦ (z ω).1)) (k : HasReadings (fun ω ↦ (z ω).2)) :
    HasReadings z := by
  intro f
  obtain ⟨a,ha⟩ := h f
  obtain ⟨b,hb⟩ := k f
  exact ⟨(a,b), (Fake.sees_prod ..).mpr ⟨ha,hb⟩⟩

lemma pair (h : HasReadings x) {y : Ω → β} (k : HasReadings y) :
    HasReadings (fun ω ↦ (x ω,y ω)) := prod h k

lemma pi {I : Type} {δ : I → Type} [∀ i, View (δ i)] {z : Ω → ∀ i, δ i}
    (h : ∀ i, HasReadings (fun ω ↦ z ω i)) :
    HasReadings z := by
  intro f
  choose a ha using fun i ↦ h i f
  exact ⟨a,(Fake.sees_pi ..).mpr ha⟩

end HasReadings

/-- Certify u by checking equations characterizing its value. Check
`F(a,b) = G(a,b)` at input a with putative output b; no need to
implement an explicit solution map. Actual solutions hold throughout
the promise. Require x and its true output signal tuple readable, and
uniqueness for solutions on *any* input. -/
lemma Honors.equations
    (xr : HasReadings x) (yr : HasReadings (fun ω ↦ u (x ω)))
    {F G : α × β → γ}
    (eq : ∀ ω, F (x ω,u (x ω)) = G (x ω,u (x ω)))
    (uniq : ∀ a b, F (a,b) = G (a,b) → b = u a)
    (h : Honors c (fun ω ↦ (x ω,u (x ω))) (fun p ↦ (F p,G p))) :
    Honors c x u := by
  have aux (f : Fake Ω) (a : α) (ha : f.Sees x a)
      (law : ∀ p, f.Sees (fun ω ↦ (x ω,u (x ω))) p →
              f.Sees (fun ω ↦ (F (x ω,u (x ω)), G (x ω,u (x ω)))) (F p,G p)) :
      f.Sees (fun ω ↦ u (x ω)) (u a) := by
    obtain ⟨b,hb⟩ := yr f
    obtain ⟨hf,hg⟩ := (Fake.sees_prod ..).mp (law (a,b) ((Fake.sees_prod ..).mpr ⟨ha,hb⟩))
    dsimp only at hf hg
    rw [funext eq] at hf
    rwa [← uniq a b (hf.unique hg)]
  refine (Checks.square h).weaken ?_
  rintro f g ⟨hf,_,_,hg⟩
  have agree : f.Same g x → f.Same g (fun ω ↦ u (x ω)) := by
    intro same
    obtain ⟨a,ha⟩ := xr g
    exact (aux f a (same.sees ha) hf.1).same (aux g a ha hg.1)
  exact ⟨⟨fun a ha ↦ aux f a ha hf.1,agree⟩,
    fun k ↦ (Fake.same_prod ..).mpr ⟨k,agree k⟩⟩

/-- Feedback: specialize to a fixed-point equation. -/
lemma Honors.feedback
    (xr : HasReadings x) (yr : HasReadings (fun ω ↦ u (x ω)))
    {F : α × β → β} (eq : ∀ ω, F (x ω,u (x ω)) = u (x ω))
    (uniq : ∀ a b, F (a,b) = b → b = u a)
    (h : Honors c (fun ω ↦ (x ω,u (x ω))) F) :
    Honors c x u :=
  Honors.equations xr yr (F := F) (G := Prod.snd) eq uniq (h.pair (.wired _ Wired.id.snd))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
