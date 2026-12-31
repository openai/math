module

public import OAI.NumberTheory.Langlands.BiproData.On.Basket
public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rank testing an interpolating family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open Filter
variable {C : Ac} [Abel C] [Measured C] {Y D : C}

/-- Reads, any n of which collectively identify Y with the product. -/
def Spans (n : ℕ) (x : ℕ → Mor Y D) : Prop :=
  ∀ f : Fin n ↪ ℕ, ∃ p : BiproData.On (fun _ : Fin n => D) Y, p.proj = x ∘ f

variable {n : ℕ} {x : ℕ → Mor Y D}

lemma Spans.rank (h : Spans n x) (hn : 0 < n) (F : AF C C) (P : Sb (F Y)) :
    ∀ᶠ i in cofinite,
      rk P * len C D ≤ rk ((F.map (x i)).push P) * len C Y := by
  rw [eventually_cofinite]
  by_contra bad
  let b := Set.Infinite.natEmbedding _ bad
  let f : Fin n ↪ ℕ := ⟨_, Subtype.val_injective.comp (b.injective.comp Fin.val_injective)⟩
  obtain ⟨p,e⟩ := h f
  have : NeZero n := ⟨hn.ne'⟩
  let q : BiproData.On (fun _ : Fin n => F D) (F Y) := (F.mapBipro p.data).toOn
  let S i := (q.proj i).push P
  have hb i : rk (S i) * len C Y < rk P * len C D := by
    change rk ((F.map (p.proj i)).push P) * _ < _
    rw [e]
    exact lt_of_not_ge (b i).property
  apply lt_irrefl (rk P * len C Y)
  calc
    _ ≤ rk (q.collect S) * len C Y :=
      mul_le_mul_of_nonneg_right (rk_mono (q.le_collect.mpr fun _ => le_rfl)) ((len C).nonneg Y)
    _ < ∑ _i : Fin n, rk P * len C D := by
      rw [Sb.rk_eq, q.sb_collect, Finset.sum_mul]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hb i
    _ = _ := by rw [← Finset.mul_sum, ← p.length_eq]

lemma Spans.select (h : Spans n x) (hn : 0 < n) (F : AF C C)
    {I : Type*} [Finite I] (P : I → Sb (F Y)) :
    ∃ f : Fin n ↪ ℕ, ∀ i j,
      rk (P i) * len C D ≤ rk ((F.map (x (f j))).push (P i)) * len C Y := by
  have H := eventually_all.mpr fun i => h.rank hn F (P i)
  let b := Set.Infinite.natEmbedding _ (frequently_cofinite_iff_infinite.mp H.frequently)
  exact ⟨⟨_, Subtype.val_injective.comp (b.injective.comp Fin.val_injective)⟩,
    fun i j => (b j).property i⟩

open scoped Ac

/-- The reads are product projections by joint injectivity
and the total length equality. -/
lemma cuts {I : Type*} [Fintype I] {Z : I → C} (g : ∀ i, Mor Y (Z i))
    (hj : ∀ v : El Y, (∀ i, g i v = 0) → v = 0)
    (hl : len C Y = ∑ i, len C (Z i)) :
    ∃ p : BiproData.On Z Y, p.proj = g := by
  have hm : (bipro.lift g).Monic := Mor.monic_iff.mpr fun v hv =>
    hj _ fun i => by rw [← bipro.lift_proj g i,Mor.seq_apply,hv]; simp
  have h : (bipro.lift g).IsIso := by
    rw [(len_faithful C).isIso_iff,(len_faithful C).monic_iff.mp hm,(len C).apply_bipro,hl]
    exact ⟨rfl,rfl⟩
  exact ⟨BiproData.On.ofIso h.iso,funext (bipro.lift_proj g)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
