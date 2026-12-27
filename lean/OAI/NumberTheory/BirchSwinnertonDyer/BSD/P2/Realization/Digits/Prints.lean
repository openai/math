module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Cage

/-!
# Finite formulas

`Print` runs a single finite PP formula in parallel at all primes.
These prints, viewed, are dense exactly in the cage, letting us
extract finite-level approximations, run motions, and witness by
only countably many inputs.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD P3 Probe Probe.RAb Vol Support SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal ERankMetric RankMetric

attribute [-simp] End.one_def End.mul_def
attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Realization}

open Viewer

namespace Zoo

abbrev Stack (R : Realization) (A : Type) [Finite A] :=
  ∀ p : Nat.Primes, Subobject (Power (R.Wmod (p.val ^ 1)) A)

abbrev Row (R : Realization) :=
  ∀ p : Nat.Primes, At R (p.val ^ 1)

/-- Simultaneously presentable with one finite formula. -/
inductive Print (s : PrimeSets R) (t : Set (Word R)) :
    {A : Type} → [Finite A] → Stack R A → Prop
  | task (x : Row R) (hx : ∀ p, x p ∈ s p) : Print s t (fun p => picture (x p))
  | word (f : Word R) (hf : f ∈ t) : Print s t (fun _ => snap _ f)
  | top {A} [Finite A] : Print s t (⊤ : Stack R A)
  | bot {A} [Finite A] : Print s t (⊥ : Stack R A)
  | sum {A} [Finite A] {a b : Stack R A} : Print s t a → Print s t b → Print s t (a ⊔ b)
  | meet {A} [Finite A] {a b : Stack R A} : Print s t a → Print s t b → Print s t (a ⊓ b)
  | wire {A B} [Finite A] [Finite B] {a : Stack R A} (d : Wiring A B) :
    Print s t a → Print s t (fun p => (a p).push (d.run _))

variable (w : Well) {s s' : PrimeSets R} {t t' : Set (Word R)}
variable {A B : Type} [Finite A] [Finite B] {a : Stack R A}

lemma Print.good (h : Print s t a) : (w.cage s t).Good (see w.viewport a) := by
  induction h with
  | task x hx => erw [see_picture]; exact w.cage_showOp hx
  | word f hf => erw [see_snap]; exact w.cage_word hf
  | top => rw [see_top]; exact PPSystem.good_top _
  | bot => rw [see_bot]; exact PPSystem.good_bot _
  | sum _ _ i j => rw [see_sup]; exact i.sup j
  | meet _ _ i j => rw [see_inf]; exact i.inf j
  | wire d _ i =>
    erw [see_wire]
    exact i.push _ ((w.cage s t).wired_entries (d.wired _))

lemma Print.paint (hs : ∀ p x, x ∈ s p → x ∈ (Paint R _).maps)
    (ht : ∀ x, x ∈ t → Standard x) (h : Print s t a) (p : Nat.Primes) :
    (Paint R _).Good (a p) := by
  induction h with
  | task x hx => exact hs p _ (hx p)
  | word f hf => exact (ht f hf).paint _
  | top => exact PPSystem.good_top _
  | bot => exact PPSystem.good_bot _
  | sum _ _ i j => exact i.sup j
  | meet _ _ i j => exact i.inf j
  | wire d _ i => exact i.push _ ((Paint R _).wired_entries (d.wired _))

lemma move_wire (γ : R.Γ) {m : ℕ} (d : Wiring A B) (r : Subobject (Power (R.Wmod m) A)) :
    moveSub γ (r.push (d.run _)) = (moveSub γ r).push (d.run _) := by
  unfold moveSub
  rw [Relabel.Iso.sub_push (((R.modAction m).act γ).power A), Relabel.Iso.power_wiring]

lemma Print.move (γ : R.Γ) (hs : ∀ p x, x ∈ s p → moveAt γ x ∈ s' p)
    (ht : ∀ x, x ∈ t → moveWord γ x ∈ t') (h : Print s t a) :
    Print s' t' (fun p => moveSub γ (a p)) := by
  induction h with
  | task x hx => simp only [move_picture]; exact .task _ (fun p => hs p _ (hx p))
  | word f hf => simp only [move_snap]; exact .word _ (ht f hf)
  | top => simp only [Pi.top_apply, OrderIso.map_top]; exact Print.top
  | bot => simp only [Pi.bot_apply, OrderIso.map_bot]; exact Print.bot
  | sum _ _ i j => simp only [Pi.sup_apply, OrderIso.map_sup]; exact i.sum j
  | meet _ _ i j => simp only [Pi.inf_apply, OrderIso.map_inf]; exact i.meet j
  | wire d _ i => simp only [move_wire]; exact i.wire d

lemma Print.fixed (γ : R.Γ) (hs : ∀ p x, x ∈ s p → moveAt γ x = x)
    (ht : ∀ x, x ∈ t → moveWord γ x = x) (h : Print s t a) (p : Nat.Primes) :
    moveSub γ (a p) = a p := by
  induction h with
  | task x hx => rw [move_picture, hs p _ (hx p)]
  | word f hf => rw [move_snap, ht f hf]
  | top => exact OrderIso.map_top _
  | bot => exact OrderIso.map_bot _
  | sum _ _ i j => rw [Pi.sup_apply, OrderIso.map_sup, i, j]
  | meet _ _ i j => rw [Pi.inf_apply, OrderIso.map_inf, i, j]
  | wire d _ i => rw [move_wire, i]

/-! ## Density -/

section
variable (s t)

/-- Prints viewed in the length ultralimit. -/
def sights (A : Type) [Finite A] : Set (Subobject (Power (Viewer.V w.viewport R) A)) :=
  see w.viewport '' {a | Print s t a}

private lemma joins {X : Type*} [CompleteLattice X] [MetricSpace X]
    [LengthLattice X] [CompleteSpace X] {D : Set X}
    (b : ⊥ ∈ D) (c : ∀ x ∈ D, ∀ y ∈ D, x ⊔ y ∈ D)
    {S : Set X} (h : ∀ x ∈ S, x ∈ closure D) : sSup S ∈ closure D := by
  rw [sSup_eq_iSup']
  apply isClosed_closure.mem_of_tendsto (tendsto_finset_sup _)
  refine .of_forall fun _ => Finset.sup_induction (subset_closure b) ?_ (fun x _ => h x x.property)
  exact fun _ x _ y => map_mem_closure₂ continuous_sup x y c

/-- Gap closure is a PP system. -/
private def focus : PPSystem (Viewer.V w.viewport R) :=
  PPSystem.ofWiring (fun r => r ∈ closure (sights w s t _))
    (by
      intro A _ S
      refine joins (D := sights w s t A) ⟨_, Print.bot, see_bot _⟩ ?_
      rintro _ ⟨_, h, rfl⟩ _ ⟨_, k, rfl⟩
      exact ⟨_, Print.sum h k, see_sup ..⟩)
    (by
      intro A _ S
      refine joins (X := (Subobject (Power _ A))ᵒᵈ) (D := sights w s t A) ⟨_, Print.top, see_top _⟩ ?_
      rintro _ ⟨_, h, rfl⟩ _ ⟨_, k, rfl⟩
      exact ⟨_, Print.meet h k, see_inf ..⟩)
    (by
      intro _ _ _ _ _ h
      obtain ⟨d, rfl⟩ := h.exists_wiring
      refine Set.MapsTo.closure ?_ (lipschitzWith_push _).continuous
      rintro _ ⟨_, j, rfl⟩
      exact ⟨_, Print.wire d j, see_wire ..⟩)

lemma cage_good_iff (r : Subobject (Power (Viewer.V w.viewport R) A)) :
    (w.cage s t).Good r ↔ r ∈ closure (sights w s t A) := by
  constructor
  · suffices w.cage s t ≤ focus w s t from fun h => this h
    refine w.cage_le _ (fun x hx => ?_) (fun f hf => ?_)
    · change graphRel _ ∈ closure (sights w s t Bool)
      exact subset_closure ⟨_, Print.task x hx, see_picture ..⟩
    · change graphRel _ ∈ closure (sights w s t Bool)
      exact subset_closure ⟨_, Print.word f hf, see_snap ..⟩
  · apply closure_minimal _ (closed_relations (w.cage s t) A)
    rintro _ ⟨_, h, rfl⟩
    exact Print.good w h

end

variable {f : Word R}

def portrait (w : Well) (f : Word R) := graphRel (word w.viewport f).asHom

lemma portrait_injective : Function.Injective (portrait (R := R) w) :=
  fun _ _ h => word_injective _ (graphRel_injective h)

/-- Words in the screen precisely by sequences of formulas. -/
theorem screen_iff_print :
    f ∈ screen w s t ↔ ∃ a : ℕ → Stack R Bool, (∀ n, Print s t (a n)) ∧
      Tendsto (fun n => see w.viewport (a n)) atTop (𝓝 (portrait w f)) := by
  rw [mem_screen]
  change (w.cage s t).Good (portrait w f) ↔ _
  rw [cage_good_iff, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, h, c⟩
    choose a ha e using h
    exact ⟨a, ha, by simpa only [e]⟩
  · rintro ⟨a, h, c⟩
    exact ⟨_, fun n => ⟨_, h n, rfl⟩, c⟩

lemma tendsto_moved (γ : R.Γ) {a : ℕ → Stack R Bool}
    (h : Tendsto (fun n => see w.viewport (a n)) atTop (𝓝 (portrait w f))) :
    Tendsto (fun n => see w.viewport (fun p => moveSub γ (a n p))) atTop
      (𝓝 (portrait w (moveWord γ f))) := by
  rw [tendsto_iff_edist_tendsto_0, portrait, ← see_snap] at *
  simpa only [← move_snap, edist_move]

end Zoo
open Zoo

variable {f : Word R} (w : Well) {s s' : PrimeSets R} {t t' : Set (Word R)}

theorem screen_move (γ : R.Γ) (hs : ∀ p x, x ∈ s p → moveAt γ x ∈ s' p)
    (ht : ∀ x, x ∈ t → moveWord γ x ∈ t') (h : f ∈ screen w s t) :
    moveWord γ f ∈ screen w s' t' := by
  obtain ⟨a, ha, c⟩ := (screen_iff_print w).mp h
  exact (screen_iff_print w).mpr ⟨_, fun n => (ha n).move γ hs ht, tendsto_moved w γ c⟩

theorem screen_fixed (γ : R.Γ) (hs : ∀ p x, x ∈ s p → moveAt γ x = x)
    (ht : ∀ x, x ∈ t → moveWord γ x = x) (h : f ∈ screen w s t) :
    moveWord γ f = f := by
  obtain ⟨a, ha, c⟩ := (screen_iff_print w).mp h
  apply portrait_injective w
  apply tendsto_nhds_unique (tendsto_moved w γ c)
  refine c.congr fun n => ?_
  exact congrArg (see w.viewport) (funext ((ha n).fixed γ hs ht)).symm

/-- Extraction from formulas: select growing primes where the evaluated
formula approximates the snapshot to vanishing normalized gap. -/
theorem screen_shadows (hs : ∀ p x, x ∈ s p → x ∈ (Paint R _).maps)
    (ht : ∀ x, x ∈ t → Standard x) (h : f ∈ screen w s t) :
    Shadows (fun _ _ A => (Paint R _).Good A) f := by
  obtain ⟨a, ha, c⟩ := (screen_iff_print w).mp h
  obtain ⟨ε, -, hε, δ⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 from zero_lt_one)
  let d (n : ℕ) := edist (portrait w f) (see w.viewport (a n))
  have small : Tendsto (fun n => d n + ε n) atTop (𝓝 0) := by
    simpa [d] using ((tendsto_const_nhds (x := portrait w f)).edist c).add δ
  have step (n : ℕ) : ∃ p : Nat.Primes,
      n ≤ p.val ^ 1 ∧ loss (snap _ f) (a n p) < d n + ε n := by
    have lt : d n < d n + ε n := ENNReal.lt_add_right (edist_ne_top _ _) (hε n).1.ne'
    unfold d portrait at lt ⊢
    rw [← see_snap] at lt ⊢
    exact ((w.viewport.high.eventually (eventually_ge_atTop n)).and
      ((tendsto_loss ..).eventually (gt_mem_nhds lt))).exists
  choose p large gap using step
  exact ⟨p, fun _ => 1, fun n => a n (p n), fun n => (ha n).paint hs ht _,
    tendsto_atTop_mono large tendsto_id,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun _ => bot_le) (fun n => (gap n).le)⟩

theorem screen_of_iSup {ι : Type}
    (s : ι → PrimeSets R) (t : ι → Set (Word R))
    (d : ∀ c : Set ι, c.Countable → ∃ j, ∀ i ∈ c, s i ≤ s j ∧ t i ⊆ t j)
    (h : f ∈ screen w (⨆ i, s i) (⋃ i, t i)) :
    ∃ i, f ∈ screen w (s i) (t i) := by
  have stage {A} [Finite A] {a : Stack R A}
      (p : Print (⨆ i, s i) (⋃ i, t i) a) :
      ∃ c : Set ι, c.Countable ∧ ∀ j, (∀ i ∈ c, s i ≤ s j ∧ t i ⊆ t j) →
        Print (s j) (t j) a := by
    induction p with
    | task x hx =>
      simp only [iSup_apply] at hx
      choose k hk using fun p => Set.mem_iUnion.mp (hx p)
      exact ⟨_, Set.countable_range k, fun _ u => .task _
        (fun p => (u _ (Set.mem_range_self p)).1 p (hk p))⟩
    | word f hf =>
      obtain ⟨i, hf⟩ := Set.mem_iUnion.mp hf
      exact ⟨_, Set.countable_singleton i, fun _ u => .word f ((u i rfl).2 hf)⟩
    | top => exact ⟨_, Set.countable_empty, fun _ _ => .top⟩
    | bot => exact ⟨_, Set.countable_empty, fun _ _ => .bot⟩
    | sum _ _ l r =>
      obtain ⟨_, lc, l⟩ := l
      obtain ⟨_, rc, r⟩ := r
      exact ⟨_, lc.union rc, fun j u => .sum
        (l j (fun i v => u i (Or.inl v))) (r j (fun i v => u i (Or.inr v)))⟩
    | meet _ _ l r =>
      obtain ⟨_, lc, l⟩ := l
      obtain ⟨_, rc, r⟩ := r
      exact ⟨_, lc.union rc, fun j u => .meet
        (l j (fun i v => u i (Or.inl v))) (r j (fun i v => u i (Or.inr v)))⟩
    | wire e _ l =>
      obtain ⟨_, lc, l⟩ := l
      exact ⟨_, lc, fun j u => .wire e (l j u)⟩
  obtain ⟨a, ha, conv⟩ := (screen_iff_print w).mp h
  choose c hc hall using fun n => stage (ha n)
  obtain ⟨j, u⟩ := d _ (Set.countable_iUnion hc)
  exact ⟨j, (screen_iff_print w).mpr ⟨a,
    fun n => hall n j (fun i v => u i (Set.mem_iUnion.mpr ⟨n, v⟩)), conv⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
