module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Bits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Replay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Approximate copying
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

lemma stockpile {P : ℕ → A.World → Prop}
    (ext : ∀ i, Monotone (P i))
    (ren : ∀ i u, P i u → ∀ e, P i (u.rename e))
    (h : ∀ i, ∀ b, 0 < b → ∃ u, w.Cost u b ∧ P i u)
    (ε) (he : 0 < ε) :
    ∃ v, w.Cost v ε ∧ ∀ i, P i v := by
  let r (i : ℕ) := ε / 2^i
  have step (i : ℕ) (v) (hv : w ≤ v) :
      ∃ z, v.Cost z (r i - r (i+1)) ∧ P i z := by
    have d : r (i+1) < r i :=
      div_lt_div_of_pos_left he (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))
    obtain ⟨u, c, k⟩ := h i _ (sub_pos.mpr d)
    obtain ⟨ρ, _, _, s, t⟩ := c.replay hv
    exact ⟨_, t, ext i s (ren i u k ρ)⟩
  choose g c k using step
  let f : ℕ → {v // w ≤ v} := Nat.rec ⟨w, le_rfl⟩ fun i v =>
    ⟨_, v.property.trans (c i _ v.property).le⟩
  obtain ⟨_, m⟩ := chain_cost (fun i => (f i).val) r
    (fun _ => by unfold r; positivity) (fun i => c i _ (f i).property)
  exact ⟨_, (m 0).mono (by simp [r]),
    fun i => ext i (m (i+1)).le (k i _ (f i).property)⟩

open Assembly
variable [Engine] [Nontrivial N]
attribute [local instance] baseLaw

lemma copy {e} (he : w.Holds (0, t) e) (x)
    (h : ∀ b : ℝ, 0 < b → ∀ d, 0 < d →
      ∃ v, w.Cost v d ∧ v.Live t (Raw.bit κ e) ∧ ∃ X, v.Compact X ∧
        v.Val t (X - Raw.bit κ e) b ∧ v.Read x X 0) :
    w.Holds x e := by
  let P (i : ℕ) (v : A.World) := v.Live t (Raw.bit κ e) ∧
    ∃ X, v.Compact X ∧ v.Val t (X - Raw.bit κ e) (i+1) ∧ v.Read x X 0
  refine affording prepared_record (stockpile (P := P) ?_ ?_
    (fun i => h (i+1) (by positivity))) ?_
  · rintro i u v k ⟨l, _, f, g, h⟩
    exact ⟨l.extend k, _, f.extend k, g.extend k, h.extend k⟩
  · rintro i u ⟨l, _, f, g, h⟩ ρ
    have l := l.rename ρ
    have g := g.rename ρ
    rw [Raw.rename_bit] at l
    rw [map_sub, Raw.rename_bit] at g
    exact ⟨l, _, f.rename ρ, g, h.rename ρ⟩
  · intro v k a
    choose X f g d using fun i => (a i).2
    apply holds_back
    filter_upwards [(he.extend k).future, (a 0).1.future,
      eventually_countable_forall.mpr (fun i => (f i).future),
      eventually_countable_forall.mpr (fun i => (g i).future),
      eventually_countable_forall.mpr (fun i => (d i).future)]
      with u he l f g d r

    refine Law.copy (d := (A.stage r).rawData) (he r) x fun b _ _ hc => ?_
    obtain ⟨i, hi⟩ := exists_nat_gt b
    exact ⟨_, BaseLaw.cost_mono BaseLaw.cost_refl hc.le, l r,
      _, f i r, Data.Val.mono (g i r) (by linarith), d i r⟩

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
