module

public import OAI.NumberTheory.Beal.JetBounds.Lower
public import OAI.NumberTheory.Beal.JetBounds.Gate
public import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

/-! ## Choosing the budget -/

theorem exists_budget (p : Nat.Primes) (E : ℝ) (s n : ℕ) :
    ∃ b : Budget p, E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((p.val:ℝ)^s * max E 1 / Real.log p.val)
  let m := p.val^d * d.factorial
  have hm : 0 < m := mul_pos (pow_pos p.prop.pos d) (Nat.factorial_pos d)
  let l := 4+n+d
  have hl : l ≤ m*l := Nat.le_mul_of_pos_left l hm
  rw [div_lt_iff₀ (log_prime_pos p)] at hd
  refine ⟨⟨max E 1, lt_max_of_lt_right one_pos, s, m*l, ?_,
    d, ?_, hd.le, dvd_mul_right _ l⟩, le_max_left .., le_rfl, ?_⟩
  all_goals exact le_trans (by dsimp [l]; omega) hl

/-- Our interface with realized frames. -/
structure Ready (T : Frame L.series P b) : Prop where
  pos : 0 < κ
  real : Realized T

theorem available (h : Available v P) (L : ScaledModel v κ) (hk : 0 < κ)
    (E : ℝ) (s n : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b),
      Ready T ∧ E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := exists_budget v.resPrime E s n
  obtain ⟨T, r⟩ := h L hk b
  exact ⟨b, T, ⟨hk, r⟩, he, hs, hn⟩

/-! ## Embeddings -/

theorem emb_norm (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    ‖emb v τ x‖ = v.abv (τ⁻¹ x) := by simp [emb_apply]

theorem discr_norm (v : FinPlace K) :
    ‖(discr K : ℂ_[v.resPrime])‖ = v.abv (discr K) := by
  simpa using emb_norm v 1 (discr K)

theorem emb_inj (v : FinPlace K) : Function.Injective (emb v) := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply (emb v 1).injective
  simpa [emb_apply] using DFunLike.congr_fun h x

theorem emb_surj (v : FinPlace K) [IsGalois ℚ K] : Function.Surjective (emb v) := by
  refine (Fintype.bijective_iff_injective_and_card (emb v)).mpr ⟨emb_inj v, ?_⟩ |>.surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-! ## Global values -/

variable {c : Cut} {A : BProbe L.series c.J T.X}

namespace Frame

def global (T : Frame L.series P b) (i : L.ι) : 𝓞 K →+* T.X i :=
  (T.literal i).comp (modO _)

def push (T : Frame L.series P b) (W : World L.series) :
    W.Val (fun _ => 𝓞 K) →+* W.Val T.X where
  toFun x i w := T.global i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (T.global i)
  map_one' := funext fun i => funext fun _ => map_one (T.global i)
  map_mul' _ _ := funext fun i => funext fun _ => map_mul (T.global i) _ _
  map_add' _ _ := funext fun i => funext fun _ => map_add (T.global i) _ _

theorem push_smul (T : Frame L.series P b) (x : W.Val (fun _ => 𝓞 K)) (a : 𝓞 K) :
    T.push W (a • x) = fun i w => T.global i a * T.push W x i w :=
  funext fun i => funext fun _ => map_mul (T.global i) _ _

theorem supply_smul (h : A.Stable) (hx : W.Supplies c A (T.push W x)) (a : 𝓞 K) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.mul_const h _

theorem supply_star {a : 𝓞 K} (hx : W.Supplies c (T.C.star (P.of a) A) (T.push W x)) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.image.congr <| (T.compatible a).mono fun i hi =>
    funext fun w => congrArg (· * T.push W x i w) hi

theorem supply_exact {t : ℝ} (hc : A.Ceil t) (hx : W.HasTapMod c t 0 x) :
    W.Supplies c A (T.push W x) :=
  (hx.send_exact (fun i => (T.global i).toAddMonoidHom)).mono (Probe.focus_mono c.le hc)

theorem supply_lit (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c A (T.push W x)) :
    W.Supplies c (A.pull T.lit) (fun i w => modO _ (x i w)) :=
  World.supplies_pull.mpr
    ⟨World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.map _, hf.map _⟩), hx⟩

end Frame

/-! ## Shifted frequencies -/

def freq (v : FinPlace K) (κ : ℝ) (m : ℕ) : ℝ :=
  κ * v.resPrime.val ^ m

@[simp] theorem freq_zero : freq v κ 0 = κ := by simp [freq]

theorem freq_pos (hk : 0 < κ) {m : ℕ} : 0 < freq v κ m :=
  mul_pos hk (pow_pos (one_pos.trans (prime_gt _)) _)

theorem scaled_win (hk : 0 < κ) (m : ℕ) (g : Strip b) :
    Window 0 (fun r => g (r / freq v κ m)) := by
  simpa only [div_eq_inv_mul] using g.win.dilate (inv_pos.mpr (freq_pos (v := v) (m := m) hk))

namespace Ready

variable (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b} {f : ℝ → ℝ}
include h

theorem iff_realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) ↔
      L.RealizesProfile W c (fun r => g (r / freq v κ m)) (τ⁻¹ • x) := by
  rw [T.one_eq_ghost c.J (s := (m,_)) hm]
  exact h.real hm τ g c x ht hf

omit h in
theorem typed (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.Typed c.I x := by
  rw [← smul_inv_smul τ x]
  exact hx.typed.map fun _ x => τ • x

omit h in
theorem floor (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.At 0 x := by
  rw [← smul_inv_smul τ x]
  exact hx.floor.map fun _ x => τ • x

variable [Profiles]

theorem of_realizesProfile (hm : m ≤ b.shifts) (hx : L.RealizesProfile W c f (τ⁻¹ • x)) (hw : Window 0 f)
    (le : ∀ r, 0 < r → g r ≤ f (freq v κ m * r)) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) := by
  apply (h.iff_realizesProfile hm (typed hx) (floor hx)).mpr
  apply hx.mono hw.toRadial (scaled_win h.pos m g).toRadial
  intro r hr
  refine (le _ (div_pos hr (freq_pos h.pos))).trans ?_
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

theorem realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x))
    (hw : Window 0 f) (le : ∀ r, 0 < r → f (freq v κ m * r) ≤ g r) :
    L.RealizesProfile W c f (τ⁻¹ • x) := by
  refine ((h.iff_realizesProfile hm ht hf).mp hx).mono
    (scaled_win h.pos m g).toRadial hw.toRadial ?_
  intro r hr
  refine le_trans ?_ (le _ (div_pos hr (freq_pos h.pos)))
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

end Ready
end OAI.NumberTheory.Beal.Jets
