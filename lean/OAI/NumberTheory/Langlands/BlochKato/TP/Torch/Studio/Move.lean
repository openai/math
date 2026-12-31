module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Regular
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink

/-!
# Two-sided profile transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter MPoly MvPolynomial

structure Move (u : Ultrafilter ℕ) (F : GField) (p : Pin) (α : ℕ → K) : Prop where
  desc : ∀ᶠ n in u, α n ∈ F.subfield
  plays (ε : ℝ) : 0 < ε → ∀ᶠ n in u, ∀ x : PinPoint,
    cap n p (-ε) x ≤ x.abv (α n) ∧ x.abv (α n) ≤ cap n p ε x

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p : Pin} {α : ℕ → K}

namespace Move

lemma light (h : Move u F p α) : Light u F p α :=
  ⟨h.desc, fun _ he => (h.plays _ he).mono fun _ hn x => (hn x).2⟩

lemma inv (h : Move u F p α) : Move u F (-p) (α⁻¹) := by
  refine ⟨h.desc.mono fun _ hn => F.subfield.inv_mem hn, fun ε he => ?_⟩
  filter_upwards [h.plays ε he] with n hn x
  rw [Pi.inv_apply, map_inv₀, cap_neg]
  constructor
  · exact inv_anti₀ ((cap_pos ..).trans_le (hn x).1) (hn x).2
  · rw [← neg_neg ε, cap_neg]
    exact inv_anti₀ (cap_pos ..) (hn x).1

lemma eventual_ne (h : Move u F p α) : ∀ᶠ n in u, α n ≠ 0 := by
  obtain ⟨x,_⟩ := PinPoint.rational_surjective noon
  exact (h.plays 1 zero_lt_one).mono fun _ hn =>
    x.abv.pos_iff.mp ((cap_pos ..).trans_le (hn x).1)

lemma cancel (h : Move u F p α) : (wick u α : Raw μ u) * wick u α⁻¹ = 1 := by
  rw [← map_mul, wick_eq]
  refine Germ.coe_eq (g := 1) |>.mpr ?_
  filter_upwards [h.eventual_ne] with _ hn
  rw [Pi.mul_apply, Pi.inv_apply, mul_inv_cancel₀ hn, map_one, Pi.one_apply]

lemma ne (h : Move u F p α) : (wick u α : Raw μ u) ≠ 0 :=
  left_ne_zero_of_mul (by rw [h.cancel]; exact one_ne_zero)

lemma times_eq (h : Move u F p α) {X Y : Word μ u} (h₁ : Sends (shine u α) X Y)
    (h₂ : Sends (shine u α⁻¹) Y X) : times (wick u α) X = Y := by
  ext y
  rw [mem_times]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h₁ hx
  · intro hy
    exact ⟨wick u α⁻¹ * y, h₂ hy, by rw [← mul_assoc, h.cancel, one_mul]⟩

variable [Finite μ]

lemma times_book (hp : Move u F p α) (q : Pin) (l h : μ → ℝ) :
    times (wick u α) (book u F q l h) = book u F (p+q) l h :=
  hp.times_eq (hp.light.sendBook ..) (by simpa using hp.inv.light.sendBook (p+q) l h)

lemma times_lit (hp : Move u F p α) (q : Pin) (a : μ → ℝ) (d : Dial μ) (t) :
    times (wick u α) (d.lit u F q a t) = d.lit u F (p+q) a t :=
  hp.times_eq (hp.light.sendLit ..) (by simpa using hp.inv.light.sendLit (p+q) a d t)

end Move

/-- Sequence stamped by ink at factorial scale. -/
structure Stamp (F : GField) (p : Pin) (α : ℕ → K) : Prop where
  desc (n) : α n ∈ F.subfield
  ink : ∃ C : ℝ, ∀ n, Inky ((n.factorial : ℝ) • p) C (α n)

lemma Stamp.move (hu : (u : Filter ℕ) ≤ atTop) (h : Stamp F p α) : Move u F p α := by
  obtain ⟨C,hC⟩ := h.ink
  refine ⟨Eventually.of_forall h.desc, fun ε he => ?_⟩
  filter_upwards [((fac_grows.mono_left hu).atTop_mul_const he).eventually
    (eventually_ge_atTop C)] with n hn x
  have hp := le_trans ((hC n).error x) (mul_le_mul_of_nonneg_right hn (speck_pos _).le)
  rw [abs_le, Voice.smul_apply] at hp
  have hne := x.abv.pos_iff.mpr (hC n).ne
  rw [cap, cap, ← Real.le_log_iff_exp_le hne, ← Real.log_le_iff_le_exp hne]
  constructor <;> linarith

lemma Stamp.regular (hu : (u : Filter ℕ) ≤ atTop) (h : Stamp F p α) :
    Regular (wick u α : Raw μ u) := by
  classical
  have hm := h.move hu
  refine ⟨hm.ne, ⟨_, hm.light.over⟩, ⟨_, hm.light.bound⟩, ⟨_, _, wick_rect⟩, ?_⟩
  obtain ⟨S,hS⟩ := support_pin p
  refine ⟨insert noon S, ?_⟩
  have he := film_ok (wick u α : Raw μ u)
  rw [wick_eq, Germ.coe_eq] at he
  rw [wick_eq]
  filter_upwards [he] with n hn x hx
  rw [hn]
  simp only [Finset.mem_insert, not_or] at hx
  obtain ⟨_,hC⟩ := h.ink
  have heq := (hC n).unit x hx.1 (by simp [hS x hx.2])
  refine ⟨fun e => ?_, 0, by simpa [coeff_C]⟩
  rw [coeff_C]
  split
  · exact heq.le
  · simp

lemma exists_stamp [InkAPI] (hp : p.Through F) (hw : Pin.width p = 0) :
    ∃ α, Stamp F p α := by
  obtain ⟨C,_,h⟩ := ink_ray F hp hw
  choose b hb using h
  exact ⟨_, fun _ => F.emb_mem_subfield _, C, fun _ => hb _⟩

lemma shift_pin [InkAPI] [Finite μ] (hu : (u : Filter ℕ) ≤ atTop) {q : Pin}
    (hp : p.Through F) (hq : q.Through F) (hw : Pin.width p = Pin.width q) :
    ∃ τ : Raw μ u, Regular τ ∧ τ ∈ over u F ∧
      ∀ (a : μ → ℝ) (d : Dial μ) (t : ℝ), times τ (d.lit u F p a t) = d.lit u F q a t := by
  obtain ⟨α,h⟩ := exists_stamp (hq.sub hp) (by rw [map_sub, hw, sub_self])
  exact ⟨_, h.regular hu, (h.move hu).light.over, fun _ _ _ => by
    rw [(h.move hu).times_lit, sub_add_cancel]⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
