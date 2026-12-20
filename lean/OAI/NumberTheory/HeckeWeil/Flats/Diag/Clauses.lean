module

public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec

/-!
# Cheap circuits to clauses

Homogeneous SIMD, or scalar by taking trivial group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {G V σ : Type} [AddMonoid G]

/-- Allowed moves shift all lanes by a fixed displacement. -/
def slideMoves (σ G : Type) [AddMonoid G] : Moves (σ × G) :=
  Set.range (fun d : G => fun p : σ × G => (p.1, p.2 + d))

/-- Equation template; left side is a variable, right side uses ≤2.
Shifts for SIMD. -/
structure Rule (G V : Type) where
  fst : V
  snd : V
  d : G
  e : G
  op : Bool → Bool → Bool

/-- Result of evaluating one rule in all lanes. -/
def Rule.rhs (q : Rule G V) (b : V → G → Bool) : G → Bool :=
  fun l => q.op (b q.fst (l + q.d)) (b q.snd (l + q.e))

/-- One rule per variable, imposing equality with the specified result. -/
def Obey (q : V → Rule G V) (b : V → G → Bool) : Prop :=
  ∀ v, b v = (q v).rhs b

/-- On variables in u the data match simulated signals x for scenario s. -/
private def Fits (u : Set V) (x : V → σ × G → Bool)
    (s : σ) (b : V → G → Bool) : Prop :=
  ∀ v ∈ u, b v = fun l => x v (s, l)

section

variable {u : Set V} {x : V → σ × G → Bool}
  {S T : Signals (σ × G)}

omit [AddMonoid G] in
private lemma reader {z : σ × G → Bool} (hz : z ∈ Signals.free (x '' u))
    (v : V) :
    ∃ i : V, ∃ f : Bool → Bool, ∀ s b, Fits u x s b → ∀ l, f (b i l) = z (s, l) := by
  rcases hz with ⟨i, hi, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨i, id, fun _ _ h l => congrFun (h i hi) l⟩
  · exact ⟨v, fun _ => k, by intros; rfl⟩

private lemma opReader {z : σ × G → Bool} (hz : Op (slideMoves σ G) S z)
    (hS : S ⊆ x '' u) (v : V) :
    ∃ q : Rule G V, ∀ s b, Fits u x s b → q.rhs b = fun l => z (s, l) := by
  have h := Signals.free_mono (hS.trans Set.subset_union_left)
  cases hz with
  | compute f hx hy =>
    obtain ⟨i, fi, hi⟩ := reader (h hx) v
    obtain ⟨j, fj, hj⟩ := reader (h hy) v
    exact ⟨⟨i, j, 0, 0, fun a b => f (fi a) (fj b)⟩,
      fun _ _ m => funext fun l => by simp [Rule.rhs, hi _ _ m, hj _ _ m]⟩
  | shift hf hx =>
    obtain ⟨d, rfl⟩ := hf
    obtain ⟨i, fi, hi⟩ := reader (h hx) v
    exact ⟨⟨i, i, d, d, fun a _ => fi a⟩,
      fun _ _ m => funext fun l => hi _ _ m (l + d)⟩

/-- Main induction. Use trivial readout equations for free outputs;
for an operation use a fresh spare and shift the remaining pool. -/
private lemma aux {o : Set V} {y : V → σ × G → Bool} {k : ℕ}
    (h : Makes (slideMoves σ G) S T k)
    (hS : S ⊆ x '' u)
    (hT : y '' o ⊆ T)
    (disj : Disjoint u o)
    (gap : Fin k ↪ V) (spare : ∀ i, gap i ∉ u ∧ gap i ∉ o) :
    ∃ (q : V → Rule G V) (b : σ → V → G → Bool),
      (∀ s a, Fits u x s a ∧ (∀ v ∉ u, a v = (q v).rhs a) ↔ a = b s) ∧
      (∀ s, Fits o y s (b s)) := by
  induction h generalizing x u with
  | free ht =>
    let z (v : V) := if v ∈ u then x v else if v ∈ o then y v else fun _ => false
    have hz (v : V) : z v ∈ Signals.free (x '' u) := by
      unfold z; split
      · exact .inl ⟨v, by assumption, rfl⟩
      split
      · exact Signals.free_mono (hS.trans Set.subset_union_left) (ht (hT ⟨v, by assumption, rfl⟩))
      exact .inr ⟨false, rfl⟩
    choose i f hj using fun v => reader (hz v) v
    let q (v : V) : Rule G V := ⟨i v, v, 0, 0, fun a _ => f v a⟩
    let b (s : σ) (v : V) (l : G) := z v (s, l)
    have hu s : Fits u x s (b s) := fun v hv => by simp [b, z, hv]
    have hq s a (ha : Fits u x s a) v : (q v).rhs a = b s v := by
      funext; simp [Rule.rhs, q, b, hj _ _ _ ha]
    refine ⟨q, b, fun s a => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨ha, hr⟩
      funext v
      by_cases hv : v ∈ u
      · exact (ha v hv).trans (hu s v hv).symm
      · exact (hr v hv).trans (hq _ _ ha v)
    · rintro rfl
      exact ⟨hu s, fun v _ => (hq _ _ (hu s) v).symm⟩
    · intro s v hv
      have hun : v ∉ u := fun h => Set.disjoint_left.mp disj h hv
      simp [b, z, hun, hv]
  | @step S T k z hz _ ih =>
    let w := gap 0
    have wu : w ∉ u := (spare 0).1
    let x' (v : V) := if v = w then z else x v
    have xw : x' w = z := by simp [x']
    have xu v (h : v ∈ u) : x' v = x v := ite_eq_right (by rintro rfl; contradiction)
    have hS' : insert z S ⊆ x' '' insert w u := by
      refine Set.insert_subset ⟨w, .inl rfl, xw⟩ ?_
      intro s hs
      obtain ⟨v, hv, rfl⟩ := hS hs
      exact ⟨v, .inr hv, xu v hv⟩
    obtain ⟨q, b, hq, hb⟩ := ih hS' hT (Set.disjoint_insert_left.mpr ⟨(spare 0).2, disj⟩)
      ((Function.Embedding.mk Fin.succ (Fin.succ_injective _)).trans gap)
      (fun i => ⟨by
        rintro (h | h)
        · exact i.succ_ne_zero (gap.injective h)
        · exact (spare i.succ).1 h, (spare i.succ).2⟩)
    obtain ⟨r, hr⟩ := opReader hz hS w
    refine ⟨fun v => if v = w then r else q v, b, fun s a => ?_, hb⟩
    rw [← hq]
    constructor
    · rintro ⟨ha, hp⟩
      constructor
      · rintro v (h | h)
        · subst v
          simpa only [ite_eq_left, hr _ _ ha, xw] using hp w wu
        rw [xu v h]; exact ha v h
      · intro v hv
        simp at hv
        simpa [hv.1] using hp v hv.2
    · rintro ⟨ha, hp⟩
      have h : Fits u x s a := fun v hv => by rw [← xu v hv]; exact ha v (.inr hv)
      refine ⟨h, fun v hv => ?_⟩
      dsimp only
      split
      · subst v
        rw [hr _ _ h, ← xw]
        exact ha w (.inl rfl)
      · exact hp v (by simpa [hv])

end

/-- Costed circuit, its input and output addresses plus workspace, to
one equation per variable. Once inputs are fixed, unique solution,
including padding; outputs of the circuit can be read there. -/
lemma clauses {I O : Type} {k : ℕ} {x : I → σ × G → Bool} {y : O → σ × G → Bool}
    (h : Makes (slideMoves σ G) (Set.range x) (Set.range y) k)
    (pos : (O ⊕ I ⊕ Fin k) ↪ V) :
    ∃ (q : V → Rule G V) (b : σ → V → G → Bool),
      (∀ s a, (∀ i l, a (pos (.inr (.inl i))) l = x i (s, l)) ∧ Obey q a ↔ a = b s) ∧
      ∀ s o l, b s (pos (.inl o)) l = y o (s, l) := by
  let inp (i : I) := pos (.inr (.inl i))
  let out (o : O) := pos (.inl o)
  let gap (k' : Fin k) := pos (.inr (.inr k'))
  have ii : Function.Injective inp := by intro i j; simp [inp, pos.injective.eq_iff]
  have io : Function.Injective out := by intro i j; simp [out, pos.injective.eq_iff]
  have ig : Function.Injective gap := by intro i j; simp [gap, pos.injective.eq_iff]
  let x' := Function.extend inp x (fun _ _ => false)
  let y' := Function.extend out y (fun _ _ => false)
  have hx i : x' (inp i) = x i := ii.extend_apply _ _ _
  have hy o : y' (out o) = y o := io.extend_apply _ _ _
  obtain ⟨q, b, hq, hb⟩ := aux (x := x') (y := y')
    (u := Set.range inp) (o := Set.range out) h
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hx _⟩)
    (by rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩; exact ⟨o, (hy _).symm⟩)
    (Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨o, e⟩; cases pos.injective e))
    ⟨gap, ig⟩
    (by intro k; constructor <;> rintro ⟨i, e⟩ <;> cases pos.injective e)
  let q' (v : V) : Rule G V :=
    if v ∈ Set.range inp then ⟨v, v, 0, 0, fun a _ => a⟩ else q v
  refine ⟨q', b, ?_, ?_⟩
  · intro s a
    rw [← hq]
    apply and_congr
    · constructor
      · rintro ha v ⟨i, rfl⟩
        rw [hx]; exact funext (ha i)
      · intro ha i l
        rw [← hx]; exact congrFun (ha _ ⟨i, rfl⟩) l
    · constructor
      · intro ha v hv; simpa only [q', ite_eq_right hv] using ha v
      · intro ha v; by_cases hv : v ∈ Set.range inp
        · funext; simp only [q', ite_eq_left hv, Rule.rhs, add_zero]
        · simpa only [q', ite_eq_right hv] using ha v hv
  · intro s o l
    rw [← hy]; exact congrFun (hb s _ ⟨o, rfl⟩) l

end OAI.NumberTheory.HeckeWeil.Flats.Diag
