module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Gibbs

/-!
# Broadcast from shared site
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

lemma mem_of_indicator_ne {X : Type} {B : Set X} {T : X → K} {x}
    (h : B.indicator T x ≠ 0) : x ∈ B ∧ T x ≠ 0 := by
  simpa [Set.indicator] using h

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X]
variable {V : View E X} {s : X → ℝ} {u z : Finset E} {a : E} {T : X → K} {f : X → I}

/-- Label locally known on support. -/
def Known (V : View E X) (T : X → K) (f : X → I) (a : E) : Prop :=
  ∀ x y, T x ≠ 0 → T y ≠ 0 → V.rel a x y → f x = f y

/-- Prices on label fibers. -/
def lots (V : View E X) (s : X → ℝ) (T : X → K) (f : X → I) (i : I) :=
  P.score V s ({x | f x = i}.indicator T)

lemma lots_direct [Fintype I] (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    (kn : ∀ a ∈ u, Known V T f a) :
    P.score V s T = soft (width u + C.c) (P.lots V s T f) := by
  unfold lots
  rw [← P.sc_direct hu hv hs, sum_bucket]
  intro a ha i j x y e hx hy
  replace hx : f x = i ∧ _ := (without_expected_type mem_of_indicator_ne hx)
  replace hy : f y = j ∧ _ := (without_expected_type mem_of_indicator_ne hy)
  exact hx.1.symm.trans ((kn a ha _ _ hx.2 hy.2 e).trans hy.1)

lemma broadcast [Finite I] (hv : V.Separates) (hs : V.Score s) (ha : a ∈ z)
    (kn : Known V T f a) :
    P.score (V ⊔ View.copies z f) s T ≤ P.score V s T +
      ↑((width z + C.c) * Real.log (Nat.card I)) := by
  let := Fintype.ofFinite I
  have h : P.score (ghzView z I) (fun _ => 0) (fun _ => 1) ≤
      ↑((width z + C.c) * Real.log (Nat.card I)) := by
    rw [P.ghz_score ⟨a, ha⟩]
    cases isEmpty_or_nonempty I
    · simp
    · simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]
  refine le_trans ?_ (add_le_add_right h _)
  rw [← P.sc_prod hs (.const _)]
  have ht : (V ⊔ View.copies z f).Score s := hs.comap id (fun _ _ _ e => e.1)
  refine P.sc_submatch (fun _ _ e => hv (fun b => (e b).1))
    (hv.prod (fun _ _ e => e a ha)) ht (hs.prod (.const _))
    (fun x : {x // T x ≠ 0} => x.val) (fun x => (x.val, f x.val))
    (fun _ _ _ => Iff.rfl) (fun _ _ => (add_zero _).symm.le)
    (fun _ => (mul_one _).symm) (fun x h => ⟨⟨x, h⟩, rfl⟩) ?_
  rintro ⟨x, i⟩ hx near
  obtain ⟨⟨y, hy⟩, e, k⟩ := near a
  have hn : T x ≠ 0 := by simpa using hx
  exact ⟨⟨x, hn⟩, Prod.ext rfl ((kn _ _ hn hy e).trans (k ha).symm)⟩

variable [Fintype I]

lemma lots_lower (hv : V.Separates) (hs : V.Score s) (ha : a ∈ z)
    (supp : V.supp ⊆ u) (sub : z ⊆ u)
    (kn : Known V T f a) (out : ∀ b ∈ u, b ∉ z → Known V T f b) :
    soft (width u + C.c) (P.lots V s T f) ≤ P.score V s T +
      ↑((width z + C.c) * Real.log (Nat.card I)) := by
  refine le_trans ?_ (P.broadcast hv hs ha kn)
  let W := V ⊔ View.copies z f
  have sp : W.supp ⊆ u := by
    rw [show W.supp = _ from V.supp_sup _]
    exact Set.union_subset supp (fun _ h => sub (View.supp_copies _ _ h))
  have ht : W.Score s := hs.comap id (fun _ _ _ e => e.1)
  rw [P.lots_direct ⟨_, sub ha⟩ sp ht (f := f)]
  · refine le_of_eq (soft_congr fun i => P.sc_congr ?_ (fun _ _ => rfl))
    intro x hx y hy b
    have p : f x = i := (mem_of_indicator_ne hx).1
    have q : f y = i := (mem_of_indicator_ne hy).1
    exact (and_iff_left (fun _ => p.trans q.symm)).symm
  · intro b hb x y hx hy e
    by_cases h : b ∈ z
    · exact e.2 h
    exact out b hb h _ _ hx hy e.1

lemma soft_raise {v w d : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (h : v ≤ w + d) (f : I → WithBot ℝ) :
    soft v f ≤ soft w f + ↑(d * Real.log (Nat.card I)) := by
  have k := soft_subadditive hw hd f (fun _ => 0)
  simp only [add_zero] at k
  refine (soft_mono_width hv h f).trans (k.trans (add_le_add_right ?_ _))
  cases isEmpty_or_nonempty I
  · simp
  · simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

lemma lots_upper (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (h : width u + C.c + u.card * C.c ≤ w + d) (T : X → K) (f : X → I) :
    P.score V s T ≤ soft w (P.lots V s T f) + ↑(d * Real.log (Nat.card I)) := by
  refine le_trans ?_ (soft_raise (P.fold hu).nonneg hw hd h _)
  simpa only [sum_bucket] using! P.sc_fold (P.fold hu) hv hs (fun i => {x | f x = i}.indicator T)

end Price

end OAI.NumberTheory.HeckeWeil.T
