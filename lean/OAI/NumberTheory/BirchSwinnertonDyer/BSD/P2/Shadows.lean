module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- A collection of runs and their shadows. -/
structure ShadowRuns {K J : Type} (p : K → Seam) (ε T : ℝ) (M : J → ℝ) where
  run (j : J) : TickRun
  width (j : J) : (run j).pole.width = (M j)⁺
  after (j : J) : (run j).pole.After T
  apart_run {j j'} : j ≠ j' → apart (run j).pole (run j').pole

  shadow (j : J) (a : Fin (run j).n) (k : K) : Pole
  covers (j a k) : (p k).Covers (shadow j a k) ((run j).tick a).pole
  nonneg (j a k) : 0 ≤ shadow j a k
  shadow_after (j a k) : (shadow j a k).After T
  shadow_width (j a k) : (shadow j a k).width = ((p k).mu - ε)⁺
  apart_shadow_run {j j'} : j ≠ j' → ∀ a k, apart (shadow j a k) (run j').pole
  apart_shadow {j j'} : j ≠ j' → ∀ a k a' k', apart (shadow j a k) (shadow j' a' k')


variable {I J K : Type}

namespace ShadowRuns

variable {p : K → Seam} {ε T : ℝ} {M : J → ℝ}
variable (s : ShadowRuns p ε T M)

lemma shadow_isAnchor (j a k) : (s.shadow j a k).IsAnchor :=
  (s.shadow_after j a k).1

lemma apart_shadow_same {k k'} (h : apart (p k) (p k')) (j a) :
    apart (s.shadow j a k) (s.shadow j a k') := by
  rw [Pole.apart_iff (s.nonneg _ _ _) (s.nonneg _ _ _)]
  refine (s.covers j a k).inf_eq (s.covers j a k') ((s.run j).tick a).pole_pos
    ?_ (s.nonneg _ _ _) (s.nonneg _ _ _)
  intro z
  rw [Profile.inf_apply, Profile.zero_apply, min_le_iff]
  exact (h z).imp Eq.le Eq.le

structure Bounds (F : Level) (B : ℝ) : Prop where
  card (j : J) : ((s.run j).n : ℝ) ≤ B
  level (j a) : ((s.run j).tick a).cell.F = F
  pole (j : J) : (s.run j).pole.BoundedBy B
  shadow_level (j a k) : (s.shadow j a k).AtLevel F
  shadow (j a k) : (s.shadow j a k).BoundedBy B

end ShadowRuns

variable {I' : Type} {u : I → ℝ} {u' : I' → ℝ}

/-- Runs in controlled families. Uniformly bounded cardinality and
times and absolute depths, at a common level. -/
def TickRun.WithControl (u : I → ℝ) (r : I → TickRun) : Prop :=
  ExpLin u (fun i => (r i).n) ∧ Controlled u (fun i => (r i).pole) ∧
    ∃ F, ∀ i a, ((r i).tick a).cell.F ≤ F

namespace TickRun.WithControl

variable {r : I → TickRun} (h : WithControl u r)
include h

lemma card : ExpLin u (fun i => (r i).n) := h.1

lemma pole : Controlled u (fun i => (r i).pole) := h.2.1

lemma tick (a : ∀ i, Fin (r i).n) :
    Controlled u (fun i => ((r i).tick (a i)).pole) := by
  obtain ⟨F,hF⟩ := h.2.2
  refine h.pole.pole_of_le (fun i => ?_) ⟨F, fun i => ?_⟩
  · rw [abs_of_nonneg (Tick.nonneg _), abs_of_nonneg (nonneg _)]
    exact tick_le _ _
  · exact (Tick.atLevel _).mono (hF _ _)

lemma reindex (f : I' → I) (hf : Lin u' (u ∘ f)) :
    WithControl u' (fun i => r (f i)) := by
  obtain ⟨F,hF⟩ := h.2.2
  exact ⟨(h.card.comp f).mono hf, h.pole.reindex f hf, F, fun i => hF (f i)⟩

lemma comp (f : I' → I) : WithControl (fun i => u (f i)) (fun i => r (f i)) :=
  h.reindex f (Lin.refl _)

lemma partialPole (s : ∀ i, Finset (Fin (r i).n)) :
    Controlled u (fun i => ∑ a ∈ s i, ((r i).tick a).pole) := by
  obtain ⟨F,hF⟩ := h.2.2
  refine h.pole.pole_of_le (fun i => ?_) ⟨F, fun i => ?_⟩
  · rw [abs_of_nonneg (nonneg _), abs_of_nonneg
      (Finset.sum_nonneg (fun _ _ => Tick.nonneg _))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Tick.nonneg _)
  · exact Pole.AtLevel.sum (fun _ _ => (Tick.atLevel _).mono (hF _ _))

end TickRun.WithControl

namespace ShadowRuns

variable {p : I → K → Seam} {ε T : I → ℝ} {M : I → J → ℝ}
variable {s : ∀ i, ShadowRuns (p i) (ε i) (T i) (M i)}

def WithControl (u : I → ℝ) (s : ∀ i, ShadowRuns (p i) (ε i) (T i) (M i)) : Prop :=
  ∃ F B, ExpLin u B ∧ ∀ i, (s i).Bounds F (B i)

namespace WithControl

variable (h : WithControl u s)
include h

lemma reindex (f : I' → I) (hf : Lin u' (u ∘ f)) :
    WithControl u' (fun i => s (f i)) :=
  let ⟨F,_,hB,h⟩ := h
  ⟨F,_,(hB.comp f).mono hf, fun i => h (f i)⟩

lemma comp (f : I' → I) : WithControl (fun i => u (f i)) (fun i => s (f i)) :=
  h.reindex f (Lin.refl _)

lemma run (j : I → J) : TickRun.WithControl u (fun i => (s i).run (j i)) := by
  obtain ⟨F,_,hB,hb⟩ := h
  refine ⟨hB.of_le' ?_, ?_, F, fun i a => ((hb i).level _ _).le⟩
  · intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (hb i).card _
  · exact ⟨⟨F, fun i => TickRun.atLevel _ (fun _ => ((hb i).level _ _).le)⟩,
      _, hB, fun i => (hb i).pole _⟩

lemma shadow (j : I → J) (a : ∀ i, Fin ((s i).run (j i)).n) (k : I → K) :
    Controlled u (fun i => (s i).shadow (j i) (a i) (k i)) :=
  let ⟨F,_,hB,hb⟩ := h
  ⟨⟨F, fun i => (hb i).shadow_level _ _ _⟩, _, hB, fun i => (hb i).shadow _ _ _⟩

end WithControl

end ShadowRuns

namespace TickRun
variable {p : Pole} {r : TickRun} {T : ℝ}

lemma tick_forall_apart (r : TickRun) :
    Pairwise fun i j => apart (r.tick i).pole (r.tick j).pole :=
  fun _ _ h => (Pole.apart_iff (Tick.nonneg _) (Tick.nonneg _)).mpr (r.disj h)

lemma tick_apart (h : apart r.pole p) (i) : apart (r.tick i).pole p :=
  fun x => (h x).imp_left fun e =>
    ((r.tick_le i x).trans_eq e).antisymm ((r.tick i).nonneg x)

lemma tick_after (h : r.pole.After T) (i) : (r.tick i).pole.After T :=
  ⟨Tick.isAnchor _, fun z hz =>
    h.2 z (((r.tick i).nonneg _).lt_of_ne hz.symm |>.trans_le (r.tick_le i _)).ne'⟩

lemma after_iff : r.pole.After T ↔ ∀ i, (r.tick i).pole.After T := by
  refine ⟨tick_after, fun h => ⟨r.isAnchor, ?_⟩⟩
  intro z hz
  obtain ⟨i,hi⟩ := r.pole_inr_pos.mp ((r.nonneg _).lt_of_ne hz.symm)
  exact (h i).2 _ (Tick.pole_inr_pos.mpr hi).ne'

lemma apart_iff : apart r.pole p ↔ ∀ i, apart (r.tick i).pole p := by
  refine ⟨tick_apart, fun h x => ?_⟩
  by_cases e : p x = 0
  · exact .inr e
  left
  rw [pole,Pole.sum_apply]
  exact Finset.sum_eq_zero (fun i _ => (h i x).resolve_right e)

end TickRun
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
