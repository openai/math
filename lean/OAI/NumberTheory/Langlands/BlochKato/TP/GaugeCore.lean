module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Color
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapLabel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Cost

/-!
# Radius of elliptic pulses: core
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED Cap

variable {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]
variable {Q A : Subring R} {F : ℝ → AddSubgroup R} {M : ℕ}

namespace Cap

lemma Cost.mul_scalar (C : Cost F) {b : ℝ} (hb : 0 ≤ b)
    {x : R} (hx : x ∈ F b) (a : K0) :
    x * algebraMap K0 R a ∈ F b := by
  simpa only [add_zero] using C.mul hb le_rfl hx (C.scalar a)

lemma Cost.reference [Quartic] [Package] [NeZero M] (C : Cost F)
    {b : ℝ} (hb : 0 ≤ b)
    {x : Label R (J M)} (hx : ∀ a, Label.cell x a ∈ F b) :
    In (F b) (J.reference x) := by
  intro i j
  rw [J.reference_sum]
  exact sum_mem fun a _ => C.mul_scalar hb (hx a) _

lemma Cost.tor [Quartic] [Package] [NeZero M] (C : Cost F)
    {b : ℝ} (hb : 0 ≤ b)
    {x : Label R (J M)} (hx : ∀ a, Label.cell x a ∈ F b) :
    Under (F b) (J.tor M R x) :=
  ⟨_, J.caps_reference _, C.reference hb hx⟩

end Cap

namespace Color

variable [Quartic] [Package]

/-- Estimate the size of the elliptic pulse within a given sensor A, via
a label representative admitting a low cap: entries at cost `(r/M) ^ 2`
in the relevant filtration F. -/
def Gauge (A : Subring R) (F : ℝ → AddSubgroup R) (r : ℝ)
    (x : Color Q (J M)) : Prop :=
  0 ≤ r ∧ x ∈ part Q A (J M) ∧
    ∃ ℓ, of Q ℓ = x ∧ Under (F ((r/M) ^ 2)) (J.tor M R ℓ)

/-- Cost hypotheses for gauge laws, separating algebraic cap calculus
from the actual packet ring. -/
structure Ready (Q A : Subring R) (F : ℝ → AddSubgroup R) : Prop extends Cost F where
  noise {b : ℝ} (hb : 0 < b) : (Q : Set R) ⊆ F b
  full : (A : Set R) ⊆ F 1

namespace Gauge

variable {x y : Color Q (J M)} {r s : ℝ}

lemma nonneg (h : Gauge A F r x) : 0 ≤ r := h.1

lemma mem (h : Gauge A F r x) : x ∈ part Q A (J M) := h.2.1

lemma mono (h : Gauge A F r x) (C : Cost F) (hrs : r ≤ s) : Gauge A F s x := by
  rcases h with ⟨hr, hm, ℓ, he, hu⟩
  refine ⟨hr.trans hrs, hm, ℓ, he, hu.mono (C.mono (sq_nonneg _) ?_)⟩
  gcongr

lemma larger (h : Gauge A F r x) {B : Subring R} {G : ℝ → AddSubgroup R}
    (hab : A ≤ B) (hf : ∀ b, 0 ≤ b → F b ≤ G b) :
    Gauge B G r x := by
  rcases h with ⟨hr, hm, ℓ, he, hu⟩
  exact ⟨hr, part_mono hab hm, ℓ, he, hu.mono (hf _ (sq_nonneg _))⟩

lemma move (h : Gauge A F r x) {Q' B : Subring S} {G : ℝ → AddSubgroup S}
    (f : R →ₐ[K0] S) (hq : Q ≤ Q'.comap f.toRingHom)
    (hab : A ≤ B.comap f.toRingHom)
    (hf : ∀ b, 0 ≤ b → ∀ ⦃t⦄, t ∈ F b → f t ∈ G b) :
    Gauge B G r (move f.toRingHom hq x) := by
  rcases h with ⟨hr, hm, ℓ, rfl, hu⟩
  refine ⟨hr, move_mem_part _ hq hab hm, _, (move_of _ _ _).symm, ?_⟩
  rw [← J.map_tor]
  exact hu.map _ (hf _ (sq_nonneg _))

lemma zero (C : Cost F) (hr : 0 ≤ r) :
    Gauge A F r (0 : Color Q (J M)) := by
  refine ⟨hr, zero_mem _, 0, map_zero _, ?_⟩
  rw [map_zero]
  exact Under.zero C (sq_nonneg _)

lemma add (h : Gauge A F r x) (k : Gauge A F r y) (C : Cost F) :
    Gauge A F (4 * r) (x + y) := by
  rcases h with ⟨hr, hm, ℓ, rfl, hu⟩
  rcases k with ⟨_, km, ℓ', rfl, ku⟩
  refine ⟨by positivity, add_mem hm km, ℓ+ℓ', map_add .., ?_⟩
  rw [map_add]
  refine (hu.add ku C (sq_nonneg _)).mono (C.mono (by positivity) ?_)
  rw [mul_div_assoc, mul_pow]
  gcongr; norm_num

lemma zsmul (h : Gauge A F r x) (C : Cost F) (n : ℤ) :
    Gauge A F (2*|(n : ℝ)| * r) (n • x) := by
  by_cases hn : n = 0
  · simpa [hn] using (zero (Q := Q) (M := M) (A := A) C le_rfl)
  rcases h with ⟨hr, hm, ℓ, rfl, hu⟩
  refine ⟨by positivity, zsmul_mem hm n, n • ℓ, map_zsmul .., ?_⟩
  rw [map_zsmul]
  refine (hu.zsmul C (sq_nonneg _) n).mono (C.mono (by positivity) ?_)
  rw [mul_div_assoc, mul_pow, mul_pow, sq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (show 1 ≤ n ^ 2 by have := sq_pos_of_ne_zero hn; omega)
  linarith

variable [NeZero M]

lemma all (C : Ready Q A F) (h : x ∈ part Q A (J M)) : Gauge A F M x := by
  refine ⟨Nat.cast_nonneg _, h, ?_⟩
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_part.mp h
  rw [div_self (by exact_mod_cast NeZero.ne M), one_pow]
  exact ⟨ℓ, rfl, C.toCost.tor zero_le_one (fun a => C.full (hℓ a))⟩

lemma under (h : Gauge A F r x) (C : Ready Q A F) (hr : 0 < r)
    (ℓ : Label R (J M)) (hℓ : of Q ℓ = x) :
    Under (F (10 * (r/M) ^ 2)) (J.tor M R ℓ) := by
  obtain ⟨_, _, y, hy, hu⟩ := h
  have hn := of_eq.mp (hℓ.trans hy.symm)
  rw [← sub_add_cancel ℓ y, map_add]
  refine Under.add ?_ hu C.toCost (sq_nonneg _)
  have := NeZero.pos M
  exact C.toCost.tor (sq_nonneg _) fun a => C.noise (by positivity) (hn a)

/-- Vanishing test through a scalar divisible by n. -/
lemma detect (C : Ready Q A F)
    (detect : ∀ {e : R}, IsIdempotentElem e → e ∈ F (1/2) → e ∈ Q)
    (hr : 0 < r) {n : ℕ} (hd : n ∣ M)
    (hx : Gauge A F r (n • y)) (h : 8 * r ≤ n) : n • y = 0 := by
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => NeZero.ne M (hk.trans (by simp [h0]))
  obtain ⟨t, rfl⟩ := of_surjective Q y
  obtain ⟨P, hP, hI⟩ := hx.under C hr (n • t) (map_nsmul _ _ _)
  rw [← map_nsmul, of_eq_zero]
  intro a
  apply detect (Label.cell_idem ..)
  have hkill p : k • (n • t) p = 0 := by
    change k • n • t p = 0
    rw [← mul_smul, mul_comm, ← hk]
    exact J.killed _ _
  rw [← J.indicator_tor hkpos hkill hP]
  have hcost := C.toCost.indicator (by positivity) k (J.into M a) hI
  refine C.mono (by positivity) ?_ hcost
  have hsmall : k * (r/M) ≤ 1/8 := by
    have := NeZero.pos M
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < M)]
    have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)
    have : (M : ℝ) = n * k := by exact_mod_cast hk
    linarith
  calc
    _ = 10 * (k * (r/M)) ^ 2 := by ring
    _ ≤ 10 * (1/8 : ℝ) ^ 2 := by gcongr
    _ ≤ 1/2 := by norm_num

end Gauge
end Color
end OAI.NumberTheory.Langlands.BlochKato.TP
