module

public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Rate
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Pad
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Chain

/-!
# Slot stages and transition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Completion
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]

namespace Seed
variable {s : Seed W} {B A D : Box} {u v v' w x : ℝ} {p q r : Nat.Primes}
open Arr (comp_assoc comp_id id_comp)

def σ (w : ℝ) (n : ℕ) := w + n
def τ (w : ℝ) (n : ℕ) := σ w n + n

theorem tendsto_σ (w) : Tendsto (σ w) atTop atTop :=
  tendsto_atTop_add_const_left _ w tendsto_natCast_atTop_atTop

theorem le_σ (w) (n) : w ≤ σ w n := le_add_of_nonneg_right (by positivity)
theorem le_τ (w) (n) : σ w n ≤ τ w n := le_add_of_nonneg_right (by positivity)
theorem σ_mono (w) : Monotone (σ w) := by intro n m le; unfold σ; gcongr
theorem σ_succ (w) (n) : σ w n ≤ σ w (n+1) := σ_mono w (Nat.le_succ _)

theorem tendsto_τ (w) : Tendsto (τ w) atTop atTop :=
  tendsto_atTop_mono (le_τ w) (tendsto_σ w)

def pad (s : Seed W) (B) (w) (n) :=
  Pad.make (s.rad_on B s.b (σ w n) (τ w n)) (s.rad_on B s.a (σ w n) (τ w n))

variable {n : ℕ}

theorem Late.pad_reg (l : s.Late B (σ w n)) : (s.pad B w n).Regular :=
  ⟨l.isog s.hb (le_τ w n),l.isog s.ha (le_τ w n)⟩

def rise (s : Seed W) (B) (w) (n) :=
  (s.pad B w (n+1)).lift
    (s.rad B s.a (σ w n) (σ w (n+1)) ⊚ (s.pad B w n).l)
    (s.rad B s.b (σ w n) (σ w (n+1)) ⊚ (s.pad B w n).r)

theorem rise_spec (l : s.Late B (σ w n)) :
    (s.pad B w (n+1)).Lifts (s.pad B w n).V
      (s.rad B s.a (σ w n) (σ w (n+1)) ⊚ (s.pad B w n).l)
      (s.rad B s.b (σ w n) (σ w (n+1)) ⊚ (s.pad B w n).r)
      (s.rise B w n) := by
  let z := τ w n + 1
  have h₁ : σ w (n+1) ≤ z := by simp [z,τ,σ]; linarith
  have h₂ : z ≤ τ w (n+1) := by simp [z,τ,σ]; linarith
  have g := l.toGood
  have g₁ := g.mono (σ_succ ..)
  have g₂ := g.mono (le_τ ..)
  have gz := g₁.mono h₁
  have eqn : σ w (n+1) - σ w n = z - τ w n := by simp [z,τ,σ]
  have eqm : z - τ w n = τ w (n+1) - z := by simp [z,τ,σ]; ring
  apply Pad.lifts (ha := by wt) (hb := by wt)
  rwₒ [← rad_comp g₁ s.b h₁ h₂,← rad_comp g₁ s.a h₁ h₂]
  conv_lhs => rw [comp_assoc, ← comp_assoc _ _ (Pad.l _),rad_comm g g₁ g₂ gz _ _ eqn,
    comp_assoc,(s.pad B w n).comm,← comp_assoc,
    rad_comm g₂ gz gz (gz.mono h₂) _ _ eqm]
  conv_rhs => rw [comp_assoc, ← comp_assoc _ _ (Pad.r _),rad_comm g g₁ g₂ gz _ _ eqn,
    comp_assoc,← comp_assoc]

def stages (s : Seed W) (B : Box) (w : ℝ) : Chain W where
  X n := (s.pad B w n).V
  i := s.rise B w
  gate n := s.Late B (σ w n)
  ready := (tendsto_σ w).eventually (s.late B)
  succ g := g.mono (σ_succ ..)
  next l := by
    have l' := l.mono (σ_succ ..)
    apply l'.pad_reg.left.of_comp_left (rise_spec l).on
    rw [(rise_spec l).left]
    exact (l.isog s.ha (σ_succ ..)).comp l.pad_reg.left

theorem degree_upper (l : s.Late B (σ w n)) :
    W.d (s.pad B w n).V ≤ s.slope B * w + s.offset B (σ w n) := by
  have h := l.pad_reg
  have iso := l.first.iso s.hb s.ab le_rfl (le_τ ..)
  have eq := h.left.total_square (W.place s.a) h.right h.fst h.snd
    (h.local_right iso) iso (s.pad B w n).comm
  have le : s.slope B * (n : ℝ) ≤ W.d (s.U B (σ w n)) - W.d (s.pad B w n).V :=
    (l.cost_rate (by positivity)).trans (eq.ge.trans (h.left.total_le (W.place s.a)))
  unfold offset
  rw [show s.slope B * σ w n = s.slope B * w + s.slope B * n from mul_add ..]
  linarith

theorem stages_degree (s : Seed W) (B) (w) :
    Tendsto (fun n ↦ W.d ((s.stages B w).X n)) atTop
      (𝓝 (s.slope B * w + s.intercept B)) := by
  have t := (s.tendsto_offset B).comp (tendsto_σ w)
  have t' := (s.tendsto_offset B).comp (tendsto_τ w)
  have tl : Tendsto (fun n ↦ s.slope B * w + (2 * s.offset B (σ w n) - s.offset B (τ w n)))
      atTop (𝓝 (s.slope B * w + s.intercept B)) := by
    apply tendsto_const_nhds.add
    rw [show s.intercept B = 2*s.intercept B - s.intercept B by ring]
    exact (t.const_mul 2).sub t'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tl (tendsto_const_nhds.add t)
  · filter_upwards [(tendsto_σ w).eventually (s.late B)] with n l
    apply le_trans _ l.pad_reg.degree
    apply le_of_eq; unfold offset τ σ; ring
  · filter_upwards [(tendsto_σ w).eventually (s.late B)] with n l
    exact degree_upper l

theorem left_local (l : s.Late B (σ w n)) (o : s.Other B p (σ w n)) (ne : p ≠ s.a) :
    (W.place p).LocalIso (s.pad B w n).l :=
  l.pad_reg.local_left (o.iso s.ha ne le_rfl (le_τ ..))

theorem right_local (l : s.Late B (σ w n)) :
    (W.place s.a).LocalIso (s.pad B w n).r :=
  l.pad_reg.local_right (l.first.iso s.hb s.ab le_rfl (le_τ ..))

theorem rise_local (l : s.Late B (σ w n)) (o : s.Other B p (σ w n)) :
    (W.place p).LocalIso (s.rise B w n) := by
  have h := rise_spec l
  have le := σ_succ w n
  have l' := l.mono le
  by_cases ne : p = s.a
  · subst p
    exact (o.iso s.hb s.ab le_rfl le).of_square (right_local l) (right_local l')
      (by wt) (by wt) h.right
  · exact (o.iso s.ha ne le_rfl le).of_square (left_local l o ne)
      (left_local l' (o.mono le) ne) (by wt) (by wt) h.left

end Seed
end OAI.NumberTheory.BSD.RADCOM.Completion
