module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Rungs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tuned
import OAI.NumberTheory.Langlands.BlochKato.TP.Creek
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Pouring into the lake

Given comparison coverage at powers (`spill`), construct the ProLattice.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BellTower

open Set

variable {E : Point} {T : BellTower E} {low : T.Banks} {i c : ℕ}

namespace Ink

variable (h : T.Ink i low)
include h

public theorem lake_mono {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    T.lake low r ⊆ T.lake low s :=
  fun _ hx m _ => h.mono m hr hrs (hx m)

public theorem shore_mono (m) [NeZero m] {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    T.shore low m r ⊆ T.shore low m s :=
  image_mono (h.lake_mono hr hrs)

public theorem creek (t : T.Tuned) (stone : ∀ m [NeZero m], E.Stone (T.V m)) :
    T.Creek low :=
  ⟨stone, fun m _ => (t.res m).surj, h.compact, h.red⟩

end Ink

public structure Pour (T : BellTower E) (low : T.Banks) (i c : ℕ) (v : ℝ) : Prop where
  tuned : T.Tuned
  ink : T.Ink i low
  large : 2 ≤ i
  stone (m) [NeZero m] : E.Stone (T.V m)
  finite (m) [NeZero m] : E.length (T.V m) ≠ ⊤
  nn : 0 ≤ v
  spill (m) [NeZero m] (a k : ℕ) (ha : 2 ≤ a) (hm : m = a ^ k)
    {H : ℝ} (hH : 2 ≤ H) (x : T.V m) :
    E.Force (c * v / H) (fun g =>
      g • x ∈ T.shore low m ((H * a) ^ c * m))

namespace Pour

variable {v : ℝ} (p : T.Pour low i c v)
include p

public lemma creek : T.Creek low := p.ink.creek p.tuned p.stone

/-- Coverage, pulling back spill along a quotient mod m. -/
public theorem quote_cost
    (m) [NeZero m] (a k : ℕ) (ha : 2 ≤ a) (hm : m = a ^ k)
    {H : ℝ} (hH : 2 ≤ H)
    {X : Type} [AddCommGroup X] [Module E.R X] {B : Set X}
    (f : X →ₗ[E.R] T.V m) (res : StrumRes m f)
    (lift : T.lake low ((H * a) ^ c * m) ⊆ {z | T.proj m z ∈ f '' B}) :
    E.h univ {x | ∃ y, x - m • y ∈ B} ≤ .ofReal (c * v / H) := by
  refine Point.Force.h_le fun x _ => ?_
  refine (p.spill m a k ha hm hH (f x)).imp ?_
  rintro g ⟨z, hz, e⟩
  obtain ⟨b, hb, he⟩ := lift hz
  have : f (g • x - b) = 0 := by
    rw [map_sub, E.equivar_linearMap _ g x, he, e, sub_self]
  obtain ⟨y, h⟩ := (res.ker _).mp this
  beta_reduce at h
  exact ⟨y, by rwa [h, sub_sub_cancel]⟩

private lemma cover {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 < l) :
    ∃ r, 1 ≤ r ∧ E.h univ {x | ∃ y, x - m • y ∈ T.lake low r} ≤ .ofReal l := by
  obtain ⟨a, k, ha, e⟩ : ∃ a k : ℕ, 2 ≤ a ∧ m = a ^ k := by
    by_cases h : 2 ≤ m
    · exact ⟨m, 1, h, (pow_one m).symm⟩
    · exact ⟨2, 0, le_rfl, by rw [pow_zero]; omega⟩
  have : NeZero m := ⟨hm.ne'⟩
  let H := max 2 (c * v / l)
  have hH : 2 ≤ H := le_max_left ..
  have cmp : c * v / H ≤ l :=
    (div_le_iff₀' (by linarith)).mpr ((div_le_iff₀ hl).mp (le_max_right ..))
  refine ⟨(H * a) ^ c * m, ?_, le_trans ?_ (ENNReal.ofReal_le_ofReal cmp)⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
        (by exact_mod_cast show 1 ≤ a by omega)))
      (by exact_mod_cast hm)
  · exact p.quote_cost m a k ha e hH _ (p.tuned.res m) (fun _ h => ⟨_, h, rfl⟩)

private lemma dyadic (k : ℕ) {C : ℕ} (hc : 2 * c ≤ C) {H : ℝ} (hH : 2 ≤ H) :
    E.h univ {x | ∃ y, x - (2 ^ k : ℕ) • y ∈ T.lake low (H ^ C * 2 ^ k)}
      ≤ .ofReal (C * v / H) := by
  have H1 : 1 ≤ H := by linarith
  have H0 := zero_le_one.trans H1
  have cost : c * v / H ≤ C * v / H := by
    have := p.nn
    gcongr
    omega
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal cost)
  apply p.quote_cost (2 ^ k) 2 k le_rfl rfl hH _ (p.tuned.res _)
  intro z hz
  refine ⟨z, p.ink.lake_mono ?_ ?_ hz, rfl⟩
  · push_cast
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by norm_num))
  · push_cast
    have : H * 2 ≤ H ^ 2 := by rw [sq]; gcongr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_left₀ (by positivity) this c).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ H1 hc)

private lemma finite_cost {m : ℕ} (hm : 0 < m) :
    E.h univ {x : T.Full | ∃ y, x = m • y} ≠ ⊤ := by
  have : NeZero m := ⟨hm.ne'⟩
  have e : {x | ∃ y, x = m • y} = T.proj m ⁻¹' {0} := by
    ext x
    change (∃ y, _) ↔ _ = 0
    rw [(p.tuned.res m).ker]
    exact exists_congr fun _ => eq_comm
  rw [e, (E.equivar_linearMap _).h_preimage, image_univ, (p.tuned.res m).surj.range_eq]
  exact p.finite m

private lemma one_le : (1 : ℝ) ≤ i := by
  exact_mod_cast (show 1 ≤ i from le_trans (by decide) p.large)

private lemma inflate {C : ℕ} (hi : i ≤ C) (m) [NeZero m]
    {r : ℝ} (hr : 1 ≤ r) : low m (i * r) ⊆ low m (C * r) :=
  p.ink.mono m (one_le_mul_of_one_le_of_one_le p.one_le hr)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (zero_le_one.trans hr))

private def fill {C : ℕ} (hi : i ≤ C) (hc : 2 * c ≤ C) : ProLattice E T.Full where
  stone := p.creek.stone_full
  ball := T.lake low
  C := C
  two_le := p.large.trans hi
  v := C * v
  v_nn := mul_nonneg (by positivity) p.nn
  stable hr := (p.creek.lake_compact hr).stable
  zero_mem hr m _ := by
    rw [map_zero]
    exact p.ink.mono m le_rfl hr (p.ink.zero m)
  mono := p.ink.lake_mono
  neg hr hx m _ := by
    rw [map_neg]
    exact p.inflate hi m hr (p.ink.neg m hr _ (hx m))
  sum hr hk _ hx m _ := by
    rw [map_sum]
    exact p.inflate hi m (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) hr)
      (p.ink.sum m hk hr _ (fun j => hx j m))
  div {r n x} hr hn hx m _ := by
    have : NeZero n := ⟨hn.ne'⟩
    apply p.inflate hi m hr
    rw [← T.red_proj (dvd_mul_left m n)]
    apply p.ink.div _ _ _ hr
    rw [← map_nsmul]; exact hx _
  detect {r n x} hr hn hx := by
    have r0 := zero_le_one.trans hr
    have : NeZero n := ⟨(Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)).ne'⟩
    have lt : i * r < n := lt_of_le_of_lt (by gcongr) hn
    apply p.tuned.free n
    beta_reduce
    rw [smul_zero]
    apply T.ext
    intro m _
    have high := hx (n * m)
    rw [map_nsmul] at high
    rw [map_zero, ← T.red_proj (dvd_mul_left m n), map_nsmul,
      p.ink.detect _ n (dvd_mul_right n m) hr lt _ high, map_zero]
  cover := p.cover
  dyadic k := p.dyadic k hc
  finite := p.finite_cost

public theorem brim {C : ℕ} (hi : i ≤ C) (hc : 2 * c ≤ C) (final : T.Banks)
    (eq : ∀ m [NeZero m] {r}, 1 ≤ r → final m r = T.shore low m r) :
    ∃ A, T.Rungs A final ∧ A.C = C ∧ A.v = C * v := by
  refine ⟨p.fill hi hc, ?_, rfl, rfl⟩
  refine ⟨p.stone, p.creek.onto, ?_, ?_, ?_, fun m _ _ hr => (eq m hr).symm⟩
  · intro m _ x
    rw [(p.tuned.res m).ker]
    exact exists_congr fun _ => eq_comm
  · intro m _ r hr
    rw [eq m hr]
    exact p.creek.shore_compact m hr
  · intro r hr
    apply Subset.antisymm
    · intro x hx m _
      rw [eq m hr]
      exact ⟨x, hx, rfl⟩
    · intro x hx m _
      have z := hx m
      rw [eq m hr] at z
      exact T.shore_le _ _ _ z

end Pour

end OAI.NumberTheory.Langlands.BlochKato.TP.BellTower
