module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Topology

variable {α : Type*}

/-- A choice of weak or strict level. -/
inductive FlagBound
| ge (t : ℝ)
| gt (t : ℝ)

def Score.atBound {L : Type*} [CompleteLattice L] (f : Score L) : FlagBound → L
  | .ge t => f.level t
  | .gt t => f.strict t

namespace Synchrony

variable {L M : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  [CompleteLattice M] [MetricSpace M] [LengthLattice M] [CompleteSpace M]
variable (ok : α → Prop) (v : α → Score L) (w : α → Score M)

def gates : Set (L × M) :=
  {z | ∃ e : Term α, (∀ a ∈ e.vars, ok a) ∧
    (e.eval v).level 0 = z.1 ∧ (e.eval w).level 0 = z.2}

def Sync (x : L) (y : M) : Prop := (x,y) ∈ closure (gates ok v w)

def Aligned : Prop :=
  ∀ (e : Term α), (∀ a ∈ e.vars, ok a) → ∀ t,
    size ((e.eval v).level t) = size ((e.eval w).level t)


variable {ok} {v} {w} {ι : Type*}

lemma sync_eval (e : Term α) (he : ∀ a ∈ e.vars, ok a) (t : ℝ) :
    Sync ok v w ((e.eval v).level t) ((e.eval w).level t) :=
  subset_closure ⟨e.shift (-t), he, by simp, by simp⟩

lemma sync_bot : Sync ok v w ⊥ ⊥ := by
  simpa [not_le.mpr zero_lt_one] using sync_eval (ok := ok) (v := v) (w := w) (.const 0) (by simp) 1

lemma sync_top : Sync ok v w ⊤ ⊤ := by
  simpa using sync_eval (ok := ok) (v := v) (w := w) (.const 0) (by simp) 0

variable {x x' : L} {y y' : M}

lemma Sync.inf (h : Sync ok v w x y) (h' : Sync ok v w x' y') :
    Sync ok v w (x ⊓ x') (y ⊓ y') := by
  refine map_mem_closure₂ (f := fun (a b : L × M) => (a.1 ⊓ b.1, a.2 ⊓ b.2))
    (by unfold Function.uncurry; fun_prop) h h' ?_
  rintro ⟨x,y⟩ ⟨e,he,hx,hy⟩ ⟨x',y'⟩ ⟨f,hf,hx',hy'⟩
  refine ⟨e.inf f, ?_, congrArg₂ _ hx hx', congrArg₂ _ hy hy'⟩
  intro a ha
  exact ((Term.mem_vars_inf ..).mp ha).elim (he a) (hf a)

lemma sync_of_tendsto {l : Filter ι} [l.NeBot] {xₙ : ι → L} {yₙ : ι → M}
    (hx : Tendsto xₙ l (𝓝 x)) (hy : Tendsto yₙ l (𝓝 y))
    (h : ∀ i, Sync ok v w (xₙ i) (yₙ i)) :
    Sync ok v w x y :=
  isClosed_closure.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall h)

private lemma tendsto_iInf (x : ι → L) :
    Tendsto (fun s : Finset ι => s.inf x) atTop (𝓝 (⨅ i, x i)) := by
  have h : (⨅ s : Finset ι, s.inf x) = ⨅ i, x i := by
    apply le_antisymm
    · exact le_iInf fun i => iInf_le_of_le {i} (by simp)
    · exact le_iInf fun _ => Finset.le_inf fun i _ => iInf_le x i
  rw [← h]
  exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)

lemma sync_iInf {x : ι → L} {y : ι → M} (h : ∀ i, Sync ok v w (x i) (y i)) :
    Sync ok v w (⨅ i, x i) (⨅ i, y i) := by
  apply sync_of_tendsto (tendsto_iInf x) (tendsto_iInf y)
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using sync_top
  | cons i s _ ih =>
    rw [Finset.inf_cons, Finset.inf_cons]
    exact (h i).inf ih

lemma Aligned.size_eq (g : Aligned ok v w) (h : Sync ok v w x y) :
    size x = size y := by
  let s : Set (L × M) := {z | size z.1 = size z.2}
  have hs : IsClosed s := isClosed_eq (continuous_size.comp continuous_fst)
    (continuous_size.comp continuous_snd)
  refine closure_minimal ?_ hs h
  rintro z ⟨e,he,hx,hy⟩
  show size z.1 = size z.2
  rw [← hx, ← hy]
  exact g e he _

lemma Aligned.dist_eq (g : Aligned ok v w) (h : Sync ok v w x y) (h' : Sync ok v w x' y') :
    dist x x' = dist y y' := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add y]
  unfold dirDist
  rw [g.size_eq h, g.size_eq h', g.size_eq (h.inf h'), g.size_eq (h'.inf h)]

lemma Aligned.eq_iff (g : Aligned ok v w) (h : Sync ok v w x y) (h' : Sync ok v w x' y') :
    x = x' ↔ y = y' := by
  rw [← dist_eq_zero, g.dist_eq h h', dist_eq_zero]

end Synchrony
namespace Synchrony

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [Length C] [Length D] [Length.Complete C] [Length.Complete D]
variable {X X' : C} {Y Y' : D} (i : X ⟶ X') (j : Y ⟶ Y')
variable (ok : α → Prop) (v : α → Score (Subobject X')) (w : α → Score (Subobject Y'))
variable (f : α → Score (Subobject X)) (g : α → Score (Subobject Y))

/-- Criterion for synchronizing expression levels evaluated on two smaller
objects: a gate cutting out the smaller top; bounded atoms above;
atom levels below in sync; and levelwise pullback lifts through the first inclusion. -/
structure LowerPair : Prop where
  gate : ∃ Z : Term α, (∀ a ∈ Z.vars, ok a) ∧
    (Z.eval v).level 0 = imageSubobject i ∧
    (Z.eval w).level 0 = imageSubobject j
  bounded_v : ∀ a, ok a → (v a).Bounded
  bounded_w : ∀ a, ok a → (w a).Bounded
  atom : ∀ a, ok a → ∀ t,
    Sync ok v w (((f a).level t).push i) (((g a).level t).push j)
  lift : ∀ a, ok a → ∃ e : Term α, (∀ b ∈ e.vars, ok b) ∧
    ∀ t, ((e.eval v).level t).pull i = (f a).level t

variable {i j ok v w f g}

lemma LowerPair.image (h : LowerPair i j ok v w f g) :
    Sync ok v w (imageSubobject i) (imageSubobject j) := subset_closure h.gate

variable [Mono i] [Mono j]

lemma LowerPair.sync_level (h : LowerPair i j ok v w f g) (hal : Aligned ok v w)
    (e : Term α) (he : ∀ a ∈ e.vars, ok a) (t : ℝ) :
    Sync ok v w (((e.eval f).level t).push i) (((e.eval g).level t).push j) := by
  classical
  obtain ⟨Z,hZ,hi,hj⟩ := h.gate
  let : Nonempty (Term α) := ⟨.const 0⟩
  choose! k hk hl using h.lift
  have hr (a) (ha : ok a) (u) :
      (((k a).eval w).level u).pull j = (g a).level u := by
    apply Subobject.push_injective j
    rw [Subobject.push_pull]
    apply (hal.eq_iff (h.image.inf (sync_eval _ (hk a ha) _)) (h.atom a ha u)).mp
    rw [← Subobject.push_pull, hl a ha]
  have hi' := e.masked_push_maskWith i hi
    (fun a ha => Term.bounded_eval_of _ fun b hb => h.bounded_v b (hk a (he a ha) b hb))
    (fun a ha => hl a (he a ha))
  have hj' := e.masked_push_maskWith j hj
    (fun a ha => Term.bounded_eval_of _ fun b hb => h.bounded_w b (hk a (he a ha) b hb))
    (fun a ha => hr a (he a ha))
  refine sync_of_tendsto (hi'.tendsto t) (hj'.tendsto t) fun n => sync_eval _ ?_ _
  intro a ha
  rcases (Term.mem_vars_maskWith ..).mp ha with ⟨b,hb,ha⟩|ha
  · exact hk b (he b hb) a ha
  · exact hZ a ha

lemma LowerPair.sync_bound (h : LowerPair i j ok v w f g) (hal : Aligned ok v w)
    (e : Term α) (he : ∀ a ∈ e.vars, ok a) (b : FlagBound) :
    Sync ok v w (((e.eval f).atBound b).push i) (((e.eval g).atBound b).push j) := by
  cases b with
  | ge t => exact h.sync_level hal e he t
  | gt t =>
    exact sync_of_tendsto
      (((continuous_push i).tendsto _).comp ((e.eval f).tendsto_level_right t))
      (((continuous_push j).tendsto _).comp ((e.eval g).tendsto_level_right t))
      (h.sync_level hal e he)

end Synchrony

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
