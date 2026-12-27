module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Table

/-!
# Merging section laws

This is the observation that exact level-wise rank laws common
to several components get preserved in (possibly 2-step)
averaging-limits, as long as we can merge preserving the lattice
operations and size on sections of constant fiberwise size.
It suffices to have *eventual* laws per expression.

In particular, at a jump of a term score, we get exactly the
expected level and do not have to work up to atom-free thresholds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter

namespace BSD.P2
open SharedCat

variable {I : Type*}
variable {X : I → Type*}
  [∀ i, CompleteLattice (X i)] [∀ i, MetricSpace (X i)] [∀ i, LengthLattice (X i)]
variable {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

structure RoomMerge (u : Filter I) (φ : (∀ i, X i) → Y) : Prop where
  inf (x y) : φ (fun i => x i ⊓ y i) = φ x ⊓ φ y
  sup (x y) : φ (fun i => x i ⊔ y i) = φ x ⊔ φ y
  size_eq (x) {r} : (∀ᶠ i in u, size (x i) = r) → size (φ x) = r
  congr {x y} : (∀ᶠ i in u, x i = y i) → φ x = φ y

namespace RoomMerge

variable {u : Filter I} {φ : (∀ i, X i) → Y}

lemma bot (h : RoomMerge u φ) : φ (fun _ => ⊥) = ⊥ :=
  size_eq_zero.mp (h.size_eq _ (Eventually.of_forall fun _ => size_bot))

lemma le (h : RoomMerge u φ) {x y} (hle : ∀ᶠ i in u, x i ≤ y i) : φ x ≤ φ y := by
  rw [← inf_eq_left, ← h.inf]
  exact h.congr (hle.mono (fun _ => inf_eq_left.mpr))

lemma mono (h : RoomMerge u φ) : Monotone φ :=
  fun _ _ hle => h.le (Eventually.of_forall hle)

lemma finset_inf' (h : RoomMerge u φ) {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (f : ι → ∀ i, X i) :
    φ (fun i => s.inf' hne (fun a => f a i)) = s.inf' hne (fun a => φ (f a)) := by
  induction hne using Finset.Nonempty.cons_induction <;> simp [h.inf, *]

def initial (h : RoomMerge u φ) (K) (x : ∀ i, Iic (K i)) : Iic (φ K) :=
  ⟨φ (fun i => x i), h.mono (fun i => (x i).2)⟩

lemma interval (h : RoomMerge u φ) (K) : RoomMerge u (h.initial K) where
  inf _ _ := Subtype.ext (h.inf _ _)
  sup _ _ := Subtype.ext (h.sup _ _)
  size_eq x _ h' := h.size_eq (fun i => x i) h'
  congr h' := Subtype.ext (h.congr (h'.mono fun _ => congrArg Subtype.val))

variable [∀ i, CompleteSpace (X i)] [CompleteSpace Y]
variable {M : Type*}
open Score

/-- Validity of merged scores on the full lattice, for any merge
sending top to top. Applying to initial intervals below section
rooms will give the section law. -/
lemma exists_scores [u.NeBot] (h : RoomMerge u φ) (ht : φ (fun _ => ⊤) = ⊤)
    (f : ∀ i, M → Score (X i)) (r : Term M → ℝ → ℝ)
    (hr : ∀ e, ∀ᶠ i in u, ∀ a, size ((e.eval (f i)).level a) = r e a) :
    ∃ g : M → Score Y, ∀ (e : Term M) a,
      (e.eval g).level a = φ (fun i => (e.eval (f i)).level a) := by
  have htop : ∀ᶠ i in u, size (⊤ : Y) = size (⊤ : X i) := by
    have h₀ : ∀ᶠ i in u, size (⊤ : X i) = r (.const 0) 0 := by
      filter_upwards [hr (.const 0)] with i hi
      simpa using hi 0
    filter_upwards [h₀] with i hi
    rw [hi, ← ht, h.size_eq _ h₀]
  have val (e : Term M) : Score.Valid (fun a => φ (fun i => (e.eval (f i)).level a)) := by
    obtain ⟨i,hi,it⟩ := ((hr e).and htop).exists
    refine valid_of_rank_match ?_ (e.eval (f i)) ?_ it
    · exact fun _ _ ha => h.mono (fun i => (e.eval (f i)).antitone ha)
    · intro a
      rw [hi]
      exact h.size_eq _ ((hr e).mono (fun _ hm => hm a))
  let G e := Score.ofValid _ (val e)
  let g m := G (.atom m)
  refine ⟨g, fun e => ?_⟩
  induction e with
  | atom => exact fun _ => rfl
  | const c =>
    intro a
    by_cases hac : a ≤ c <;> simp [hac, ht, h.bot]
  | shift e c ih => simp [ih]
  | scale e c ih =>
    rcases le_or_gt c 0 with hc|hc
    · intro a
      by_cases ha : a ≤ 0 <;> simp [scale_of_nonpos _ hc,ha,ht,h.bot]
    · simp [level_scale _ hc,ih]
  | inf e d ih jh =>
    intro a
    rw [Term.eval,level_inf,ih,jh]
    exact (h.inf _ _).symm
  | add e d ih jh =>
    have hi : e.eval g + d.eval g = G (e.add d) := by
      rw [add_eq_iff']
      intro a b
      rw [ih,jh,← h.inf,← h.sup]
      exact ⟨h.mono (fun i => inf_le_level_add le_rfl),
        h.mono (fun i => level_add_le_sup le_rfl)⟩
    rw [Term.eval, hi]
    exact fun _ => rfl

lemma law_of_scores [u.NeBot] (h : RoomMerge u φ)
    {K : ∀ i, X i} {r : Term M → ℝ → ℝ}
    (f : ∀ i, M → Score (Iic (K i)))
    (hr : ∀ e, ∀ᶠ i in u, ∀ a, size ((e.eval (f i)).level a) = r e a) :
    Law r (φ K) (fun m a => φ (fun i => ((f i m).level a : X i))) := by
  obtain ⟨g,hg⟩ := (h.interval K).exists_scores rfl f r hr
  refine ⟨g, fun m a => congrArg Subtype.val (hg (.atom m) a), fun e a => ?_⟩
  rw [hg]
  exact (h.interval K).size_eq _ ((hr e).mono (fun _ hi => hi a))

lemma law [u.NeBot] (h : RoomMerge u φ)
    {K : ∀ i, X i} {d : ∀ i, M → ℝ → X i} {r : Term M → ℝ → ℝ}
    (hl : ∀ᶠ i in u, Law r (K i) (d i)) :
    Law r (φ K) (fun m a => φ (fun i => d i m a)) := by
  classical
  let f i := if hi : Law r (K i) (d i) then hi.scores else fun _ => 0
  have he : (fun m a => φ (fun i => d i m a)) =
      fun m a => φ (fun i => ((f i m).level a : X i)) := by
    funext m a
    apply h.congr
    filter_upwards [hl] with i hi
    rw [show f i = _ from _root_.dite_eq_left hi, hi.level]
  rw [he]
  apply h.law_of_scores
  intro e
  filter_upwards [hl] with i hi
  rw [show f i = _ from _root_.dite_eq_left hi]
  exact hi.size_eval e

end RoomMerge

variable {ι : Type} {P : ι → Pencil}

def Table.merge (φ : (∀ i, X i) → Y) (t : ∀ i, Table P (X i)) : Table P Y where
  cut Q := φ (fun i => (t i).cut Q)
  jet j x a := φ (fun i => (t i).jet j x a)

namespace RoomMerge
variable {u : Filter I} {φ : (∀ i, X i) → Y}

lemma raw (h : RoomMerge u φ) (t : ∀ i, Table P (X i)) (Q : Pole) :
    (Table.merge φ t).raw Q = fun m a => φ (fun i => (t i).raw Q m a) := by
  funext m a
  cases m
  · simp only [Table.raw]
    split_ifs <;> first | rfl | exact h.bot.symm
  · exact (h.inf _ _).symm

variable [∀ i, CompleteSpace (X i)] [CompleteSpace Y]

lemma models [u.NeBot] (h : RoomMerge u φ)
    {t : ∀ i, Table P (X i)} {r : ℝ → Term (Marker P) → ℝ → ℝ} {w : ℝ}
    (ht : ∀ᶠ i in u, (t i).Models r w) :
    (Table.merge φ t).Models r w where
  sup ha hb :=
    (h.congr (ht.mono (fun _ hi => hi.sup ha hb))).trans (h.inf _ _)
  size_eq ha := h.size_eq _ (ht.mono (fun _ hi => hi.size_eq ha))
  jet_le i x a := h.le (ht.mono (fun _ hi => hi.jet_le i x a))
  law ha := by rw [h.raw]; exact h.law (ht.mono (fun _ hi => hi.law ha))

end RoomMerge
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
