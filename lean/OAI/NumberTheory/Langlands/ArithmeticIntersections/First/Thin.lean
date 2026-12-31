module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Probe

/-!
# Distant thin testers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

open scoped _root_.Topology

/-- `ε`-good tester. -/
structure Thin (w ε : ℝ) (b : Bin F) : Prop where
  len : b.ℓ ≤ ε
  high : b.h / b.ℓ^2 ≤ ε
  value : 1 / (Real.exp b.x * b.μ) ≤ ε
  distant : 1/ε ≤ b.x
  inset : 1/ε ≤ w/b.h - b.x

lemma Thin.mono {w ε δ} {b : Bin F} (h : Thin w ε b) (hle : ε ≤ δ) : Thin w δ b :=
  have k := one_div_le_one_div_of_le (b.ℓ_pos.trans_le h.len) hle
  ⟨h.len.trans hle,h.high.trans hle,h.value.trans hle,k.trans h.distant,k.trans h.inset⟩

def thin (F : GField) (w : ℝ) : Filter (Bin F) where
  sets := {s | ∃ ε > 0, ∀ b : Bin F, Thin w ε b → b ∈ s}
  univ_sets := ⟨1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨ε,p,h⟩ g
    exact ⟨ε,p,fun b hb => g (h b hb)⟩
  inter_sets := by
    rintro s t ⟨ε,p,h⟩ ⟨δ,q,g⟩
    exact ⟨_,lt_min p q,fun b hb => ⟨h b (hb.mono (min_le_left ..)),
      g b (hb.mono (min_le_right ..))⟩⟩

variable (F) (w : ℝ)

lemma eventually_thin (P : Bin F → Prop) :
    (∀ᶠ b in thin F w, P b) ↔ ∃ ε > 0, ∀ b, Thin w ε b → P b := Iff.rfl

private lemma to_zero (z : Bin F → ℝ) (nonneg : ∀ b, 0 ≤ z b)
    (h : ∀ ε b, Thin w ε b → z b ≤ ε) :
    Tendsto z (thin F w) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => .of_forall (fun b => ha.trans_le (nonneg b)),?_⟩
  intro t ht
  obtain ⟨ε,hε,he⟩ := exists_between ht
  exact ⟨ε,hε,fun b hb => (h ε b hb).trans_lt he⟩

private lemma to_inf (z : Bin F → ℝ)
    (h : ∀ ε b, Thin w ε b → 1/ε ≤ z b) :
    Tendsto z (thin F w) atTop := by
  refine tendsto_atTop.2 (fun t => ?_)
  obtain ⟨a,p,ha⟩ : ∃ a : ℝ, 0 < a ∧ t ≤ a :=
    ⟨_, one_pos.trans_le (le_max_right t 1), le_max_left ..⟩
  exact ⟨a⁻¹, inv_pos.mpr p, fun b hb => ha.trans (by simpa using h _ b hb)⟩

lemma thin_len : Tendsto Bin.ℓ (thin F w) (𝓝 0) :=
  to_zero _ _ _ (fun b => b.ℓ_pos.le) (fun _ _ h => h.len)

lemma thin_high : Tendsto (fun b => b.h / b.ℓ^2) (thin F w) (𝓝 0) :=
  to_zero _ _ _ (fun b => div_nonneg b.h_pos.le (sq_nonneg _)) (fun _ _ h => h.high)

lemma thin_value : Tendsto (fun b => 1/(Real.exp b.x * b.μ)) (thin F w) (𝓝 0) :=
  to_zero _ _ _ (fun b => one_div_nonneg.mpr
    (mul_nonneg (Real.exp_pos _).le b.μ_pos.le)) (fun _ _ h => h.value)

lemma thin_x : Tendsto Bin.x (thin F w) atTop :=
  to_inf _ _ _ (fun _ _ h => h.distant)

lemma thin_inset : Tendsto (fun b => w/b.h - b.x) (thin F w) atTop :=
  to_inf _ _ _ (fun _ _ h => h.inset)

lemma thin_h : Tendsto Bin.h (thin F w) (𝓝 0) := by
  have l := (thin_high F w).mul ((thin_len F w).pow 2)
  rw [zero_mul] at l
  exact l.congr (fun b => div_mul_cancel₀ _ (pow_ne_zero _ b.ℓ_pos.ne'))

lemma thin_active (p : Nat.Primes) :
    Tendsto (fun b => b.active p) (thin F w) (𝓝 0) := by
  simpa only [Bin.active,zero_mul] using (thin_h F w).mul_const (Real.log (p : ℕ))

lemma thin_fee (c : ℝ) :
    Tendsto (fun b => b.fee c w) (thin F w) (𝓝 w) := by
  simp_rw [Bin.fee,mul_div_assoc]
  simpa using tendsto_const_nhds (x := w) |>.add ((thin_high F w).const_mul c)

lemma thin_bill (m : o.Axes) (C : GField → ℝ) :
    Tendsto (fun b => b.bill C m w / Real.exp b.x / b.μ) (thin F w) (𝓝 (m.ρ * w)) := by
  have hl : Tendsto Bin.ℓ (thin F w) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨thin_len F w,.of_forall fun b => b.ℓ_pos.ne'⟩
  have hs : Tendsto (fun b => b.ℓ⁻¹ * (Real.exp b.ℓ - 1)) (thin F w) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hl
  have h := (hs.const_mul m.ρ).mul (thin_fee F w (C F))
  rw [mul_one] at h
  apply h.congr
  intro b
  have e : Real.exp b.y = Real.exp b.x * Real.exp b.ℓ := by
    rw [← Real.exp_add]; congr 1; unfold Bin.ℓ; ring
  rw [Bin.bill,Bin.μ,Bin.ω,Bin.ν,e]
  have := b.ℓ_pos
  have := b.h_pos
  field_simp

variable {F}

namespace Machine

/-- The crossing input for MDS. -/
def Probes (M : Machine o T) : Prop :=
  ∀ {F : GField} (m : o.Axes) {W : o.Width}, 0 < W.w →
    ∀ {f : Profile F.G}, f.Step → ∀ {a}, a < f.mass →
      ∀ᶠ b in thin F W.w, M.Probe m W f b a

lemma Calibrated.thin_gap (cal : M.Calibrated R) (ps : M.Probes)
    (hw : 0 < W.w) (hf : f.Step) (over : W.w < f.mass)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in thin F W.w, gap (M.slot F m W b.profile) (M.slot F m W f) ≤ δ * b.profile.mass := by
  obtain ⟨a,ha,ha'⟩ := exists_between over
  have hgap : 0 < a-W.w := sub_pos.mpr ha
  have hd : 0 < (F.d : ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨y,hy,_⟩ := EReal.exists_between_coe_real
    (cal.finite (m := m) (W := W) hf)
  have act := thin_active F W.w two
  have tend : Tendsto
      (fun b => (b.bill M.C m W.w / Real.exp b.x + y / Real.exp b.x -
        (W.w - 2 * b.active two) * (m.ρ * b.μ))/b.μ)
      (thin F W.w) (𝓝 0) := by
    have s := ((thin_bill F W.w m M.C).add ((thin_value F W.w).const_mul y)).sub
      ((tendsto_const_nhds (x := W.w) |>.sub (act.const_mul 2)).mul_const m.ρ)
    rw [mul_zero,mul_zero,add_zero,sub_zero,mul_comm m.ρ W.w,sub_self] at s
    apply s.congr
    intro b
    have := b.μ_pos
    field_simp
  have ht := mul_pos hgap (div_pos hδ hd)
  filter_upwards [act.eventually (ge_mem_nhds hw),
    ps m hw hf ha',tend.eventually (ge_mem_nhds ht)] with b ab probe k
  apply le_of_mul_le_mul_left _ hgap
  refine (cal.probe_gap hy.le b ab probe).trans
    (((div_le_iff₀ b.μ_pos).mp k).trans_eq ?_)
  rw [← b.mass]
  field_simp

end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
