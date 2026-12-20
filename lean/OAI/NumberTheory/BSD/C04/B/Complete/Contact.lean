module

public import OAI.NumberTheory.ShaFiniteness.Twist.Grid
public import OAI.NumberTheory.RankCircuits.EC.Disk
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley
import OAI.NumberTheory.ShaFiniteness.Green.Local
import OAI.NumberTheory.RankCircuits.Place.Uniformizer
import OAI.NumberTheory.ShaFiniteness.Twist.GridBounds
import OAI.NumberTheory.ShaFiniteness.Pad.Global

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC ShaFiniteness Real

/-- Contact length between *distinct* points; diagonal totalized to zero. -/
def contact (E : Geo) (w : World) (P Q : Pt) : ℝ :=
  -log (ShaFiniteness.green E w (P - Q))

section

variable (E : Geo) (w : World) (P Q : Pt)

@[simp]
lemma contact_self : contact E w P P = 0 := by
  simp [contact]

lemma contact_comm : contact E w P Q = contact E w Q P := by
  rw [contact, contact, ← green_neg, neg_sub]

lemma contact_eq_zero_of_eq {P Q : Pt} (h : P = Q) : contact E w P Q = 0 := by
  rw [h, contact_self]

lemma contact_wact (g : AutC) :
    contact E (wact w g) P Q = contact E w (E.auto g P) (E.auto g Q) := by
  rw [contact, contact, green_wact, map_sub]

lemma contact_asum : ShaFiniteness.asum (fun w => contact E w P Q) = ShaFiniteness.height E (P - Q) := by
  rw [ShaFiniteness.height, ← map_neg]; rfl

end

variable {E : Geo} {P Q R : Pt} {p : Nat.Primes} {w w' : World} {K L : Amb}

lemma contact_congr (h : ∀ x ∈ K, w.v x = w'.v x)
    (hp : P ∈ Defined E K) (hq : Q ∈ Defined E K) :
    contact E w P Q = contact E w' P Q := by
  rw [contact, contact, green_congr h ((Defined E K).sub_mem hp hq)]

section Good
variable (e : ℂ ≃+* Cp p) (good : E.Good p)
include good

lemma contact_rho (hne : P ≠ Q) :
    contact E (.fin e) P Q = -log (E.rho (.fin e) (P - Q)) := by
  rw [contact, green_of_ne _ _ (sub_ne_zero.mpr hne), E.delta_good e good]

lemma rho_eq_exp (hne : P ≠ Q) :
    E.rho (.fin e) (P - Q) = exp (-contact E (.fin e) P Q) := by
  rw [contact_rho e good hne, neg_neg, exp_log (E.rho_pos _ (sub_ne_zero.mpr hne))]

lemma contact_nonneg (P Q : Pt) : 0 ≤ contact E (.fin e) P Q := by
  rcases eq_or_ne P Q with rfl | hne
  · simp
  rw [contact_rho e good hne]
  exact neg_nonneg.mpr <| log_nonpos (E.rho_nonneg _ _) (E.rho_le_one _ _)

lemma contact_pos_iff (hne : P ≠ Q) :
    0 < contact E (.fin e) P Q ↔ E.rho (.fin e) (P - Q) < 1 := by
  rw [rho_eq_exp e good hne, exp_lt_one_iff, neg_lt_zero]

lemma contact_x (hne : P ≠ Q) :
    contact E (.fin e) P Q =
      1 / 2 * log (max 1 ((World.fin e).v (E.T.x (P - Q)))) := by
  have ne := sub_ne_zero.mpr hne
  have h := congrArg log (E.rho_x (.fin e) ne)
  rw [log_mul (pow_ne_zero _ (E.rho_pos _ ne).ne') (by positivity), log_pow, log_one] at h
  rw [contact_rho e good hne]
  push_cast at h
  linarith

lemma contact_triangle (hne : P ≠ R) (Q : Pt) :
    min (contact E (.fin e) P Q) (contact E (.fin e) Q R) ≤ contact E (.fin e) P R := by
  rcases eq_or_ne P Q with rfl | h₁
  · exact min_le_right ..
  rcases eq_or_ne Q R with rfl | h₂
  · exact min_le_left ..
  have h := E.rho_ultra (.fin e) (P - Q) (Q - R)
  rw [sub_add_sub_cancel, rho_eq_exp e good hne,
    rho_eq_exp e good h₁, rho_eq_exp e good h₂] at h
  simpa only [le_max_iff, exp_le_exp, neg_le_neg_iff, ← min_le_iff] using h

lemma contact_grid {n : ℕ} (hn : ¬ p.val ∣ n) (hp : P ∈ grid n) (hq : Q ∈ grid n) :
    contact E (.fin e) P Q = 0 := by
  rcases eq_or_ne P Q with rfl | hne
  · simp
  rw [contact_rho e good hne,
    E.rho_grid_unit _ ((World.v_nat_unit e n).mpr hn)
      ((grid n).sub_mem hp hq) (sub_ne_zero.mpr hne),
    log_one, neg_zero]

end Good

section Unram

variable [NumberField K] [IsGalois ℚ K]

lemma unram_discrete (unr : Unram K p) (v : FinEmb K p) (x : K) (hx : 0 < ‖v x‖) (hx' : ‖v x‖ ≤ 1) :
    ∃ n : ℕ, ‖v x‖ = (p.val : ℝ)⁻¹ ^ n := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hx hx'
    (inv_pos.mpr (zero_lt_one.trans hp)) (inv_lt_one_of_one_lt₀ hp)
  refine ⟨n, ?_⟩
  by_contra hne
  have hdiv : ‖v (x / (p.val : K) ^ n)‖ = ‖v x‖ / (p.val : ℝ)⁻¹ ^ n := by
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, cp_norm_p]
  have hpos : 0 < (p.val : ℝ)⁻¹ ^ n := pow_pos (inv_pos.mpr (zero_lt_one.trans hp)) n
  have hlt : ‖v (x / (p.val : K) ^ n)‖ < 1 := by
    rw [hdiv, div_lt_one hpos]
    exact lt_of_le_of_ne hn' hne
  have hle := unr.le_inv_p v hlt
  rw [hdiv, div_le_iff₀ hpos, ← pow_succ'] at hle
  exact hn.not_ge hle

lemma contact_unram (e : ℂ ≃+* Cp p) (good : E.Good p) (unr : Unram K p)
    (hp : P ∈ Defined E K) (hq : Q ∈ Defined E K) :
    ∃ n : ℕ, contact E (.fin e) P Q = n * log p.val := by
  rcases eq_or_ne P Q with rfl | hne
  · exact ⟨0, by simp⟩
  rw [contact_rho e good hne]
  rcases (E.rho_le_one (.fin e) (P - Q)).eq_or_lt with he | hl
  · exact ⟨0, by rw [he]; simp⟩
  have hz : 0 < E.rho (.fin e) (P - Q) := E.rho_pos _ (sub_ne_zero.mpr hne)
  obtain ⟨hx, hy⟩ := mem_defined.mp ((Defined E K).sub_mem hp hq)
  let x : K := ⟨E.param (P - Q), K.div_mem hx hy⟩
  let v : FinEmb K p := e.toRingHom.comp K.val.toRingHom
  have he : ‖v x‖ = E.rho (.fin e) (P - Q) := E.v_param _ hl
  obtain ⟨n, hn⟩ := unram_discrete unr v x (by rw [he]; exact hz) (by rw [he]; exact hl.le)
  exact ⟨n, by rw [← he, hn, log_pow, log_inv, mul_neg, neg_neg]⟩

end Unram

section Fields

attribute [local instance] ShaFiniteness.pads

lemma unram_gridField {m : ℕ} [NeZero m] (good : E.Good p) (prime : ¬ p.val ∣ m) :
    Unram (gridField E m) p :=
  ShaFiniteness.unram_gridField good prime

lemma rdLog_gridField (E : Geo) (S : Finset Nat.Primes)
    (good : ∀ p ∉ S, E.Good p) (m : ℕ) [NeZero m] :
    rdLog (gridField E m) ≤ (∑ p ∈ S, log p.val) + 5 * log m :=
  ShaFiniteness.rdLog_gridField E S good m

lemma rdLog_sup (K L : Amb) [NumberField K] [NumberField L] :
    rdLog ↥(K ⊔ L) ≤ rdLog K + rdLog L :=
  ShaFiniteness.Pads.rdLog_sup K L

variable [NumberField K] [NumberField L]

lemma unram_mono (h : L ≤ K) : Unram K p → Unram L p :=
  ShaFiniteness.Pads.unram_mono h

lemma unram_sup (hK : Unram K p) (hL : Unram L p) : Unram ↥(K ⊔ L) p :=
  ShaFiniteness.Pads.unram_sup hK hL

end Fields

end OAI.NumberTheory.BSD
