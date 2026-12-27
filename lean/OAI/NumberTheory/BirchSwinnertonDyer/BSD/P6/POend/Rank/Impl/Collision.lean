module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Transfer

/-!
# Collision A: orbit rationality

A violation has a dyadic column `v` in the common kernel, detected
by a row vanishing on all rational points of that kernel. By
pigeonhole (`short_multiple`), at a large depth there is a short integer
column approximating a multiple of `v` to that depth and still detected.
Hence this column is *not* in the kernel.

Take the deepest common vanishing of the evaluations of the translated
rows on this short column; call its depth `t` (the minimum valuation).
Choose our basic width by rounding `t / p` for a suitable constant `p`.
By the height saving, the short-column bound makes this column hot at
width `p`. But we can now transfer a short interval on the cold row
so that it unlocks bits on the column starting around depth `t`.
This contradicts comparison.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl
open Matrix Submodule Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]
  (ρ : G →* Matrix ι ι ℤ_[2])

private def rationalPart (e : ι → ℤ) :=
  span ℚ_[2] {y | Dead ρ e y ∧ ∃ z : ι → ℚ, y = fun i ↦ (z i : ℚ_[2])}

/-- Integral witnesses of a violation. -/
private lemma witnesses (e : ι → ℤ) {x} (hx : Dead ρ e x)
    (bad : x ∉ rationalPart ρ e) :
    ∃ ell v : L ι, ell ⬝ᵥ v ≠ 0 ∧ (∀ g, orbit ρ e g ⬝ᵥ v = 0) ∧
      ∀ z : ι → ℤ, ell ⬝ᵥ zrow z ≠ 0 → ∃ g, orbit ρ e g ⬝ᵥ zrow z ≠ 0 := by
  obtain ⟨ell,ne,ann⟩ := separate bad
  obtain ⟨c,hc,v,hv⟩ := integralize x
  rw [dead_iff] at hx
  refine ⟨ell, v, ?_, ?_, fun z nz ↦ ?_⟩
  · rw [← PadicInt.coe_ne_zero, cast_dot, hv, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hc ne
  · intro g
    rw [← PadicInt.coe_eq_zero, cast_dot, hv, dotProduct_smul, hx, smul_zero]
  · by_contra! hn
    have e0 := ann (up (zrow z)) (subset_span
      ⟨(dead_up ρ e _).mpr hn, fun i ↦ z i, by simp [up_zrow]⟩)
    rw [← cast_dot, PadicInt.coe_eq_zero] at e0
    exact nz e0

/-- A short column `z` formula at the chosen basic width. -/
private structure Shot (e : ι → ℤ) (p u m : ℕ) (z : ι → ℤ) (g : G) : Prop where
  short : ∀ i, |z i| ≤ 2 ^ (u * m)
  deep : ∀ k, 2 ^ (p * m) ∣ orbit ρ e k ⬝ᵥ zrow z
  shallow : orbit ρ e g ⬝ᵥ zrow z ∣ 2 ^ (p * m + 2*p)

private lemma round_depth {p t k : ℕ} (hp : 0 < p) (h : p*(2*k) ≤ t) :
    ∃ m : ℕ, Even m ∧ 2*k ≤ m ∧ p*m ≤ t ∧ t ≤ p*m + 2*p := by
  have pos : 0 < 2*p := by positivity
  refine ⟨2 * (t/(2*p)), even_two_mul _, Nat.mul_le_mul_left 2
    ((Nat.le_div_iff_mul_le pos).mpr (by rwa [show k*(2*p) = p*(2*k) by ring])), ?_⟩
  rw [← mul_assoc, mul_comm p 2]
  have := Nat.div_add_mod t (2*p)
  have := Nat.mod_lt t pos
  omega

private lemma shoot (e : ι → ℤ) {x} (hx : Dead ρ e x)
    (bad : x ∉ rationalPart ρ e) (C u : ℕ) (hu : u = C * Fintype.card ι + 1) (n : ℕ) :
    ∃ m z g, n < m ∧ Even m ∧ Shot ρ e (C+u) u m z g := by
  let p := C+u
  have pos : 0 < p := by dsimp [p]; omega
  obtain ⟨ell,v,ne,ann,det⟩ := witnesses ρ e hx bad
  let k := n + 1 + (ell ⬝ᵥ v).valuation
  let M := 2*k
  have room : C * M * Fintype.card ι + (ell ⬝ᵥ v).valuation < p * M := by
    have lt : (ell ⬝ᵥ v).valuation < M := by dsimp [M,k]; omega
    rw [show p*M = C*M + (C * M * Fintype.card ι + M) by dsimp [p]; rw [hu]; ring]
    omega
  obtain ⟨z,sz,nz,dz⟩ := short_multiple ell v ne (p*M) (u*M) (C*M)
    (by dsimp [p]; ring) room
  obtain ⟨g,t,gn,tg,sh,dp⟩ := shallowest _ (det z nz)
  have le : p*M ≤ t := by
    rw [tg]
    exact (slot_le gn _).mp (dz _ (ann g))
  obtain ⟨m,em,large,left,right⟩ := round_depth pos le
  have nm : n < m := by dsimp [k] at large; omega
  refine ⟨m,z,g,nm,em,fun i ↦ ?_,fun g' ↦ ?_,?_⟩
  · exact (sz i).trans
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left u large))
  · exact (pow_dvd_pow _ left).trans (dp g')
  · exact sh.trans (pow_dvd_pow _ right)

private lemma unlockShot (e : ι → ℤ) {p u m z g} (h : Shot ρ e p u m z g) (s : ℕ) :
    Unlock (zrow z) (p*m + 2*p) (p*m+s) (layer (lattice ρ e) s)
      (orbit ρ e g) 0 s := by
  have dp (k) : 2 ^ (p*m+s) ∣ 2 ^ s * (orbit ρ e k ⬝ᵥ zrow z) := by
    rw [pow_add, mul_comm _ ((2 : ℤ_[2]) ^ s)]
    exact mul_dvd_mul_left _ (h.deep k)
  refine ⟨?_, dp g, by simpa using h.shallow⟩
  rw [lattice, layer_span_le]
  exact fun k ↦ blackout_cycle.mpr (dp k)

public theorem rationality (e : ι → ℤ) (C : ℕ)
    (cmp : ∀ (u : ℕ) (s : Schedule), ∃ D > C + u,
      Compare ρ s D (ShortScores s D C u e))
    (x : ι → ℚ_[2]) (hx : Dead ρ e x) :
    x ∈ span ℚ_[2]
      {y | Dead ρ e y ∧ ∃ z : ι → ℚ, y = fun i ↦ (z i : ℚ_[2])} := by
  by_contra bad
  let u := C * Fintype.card ι + 1
  let p := C + u
  choose m z g hm using shoot ρ e hx bad C u rfl
  let s : Schedule := {
    u := Ultrafilter.of atTop
    m := m
    pos := fun n ↦ (Nat.zero_le _).trans_lt (hm n).1
    even := fun n ↦ (hm n).2.1
    large := tendsto_atTop_mono (f := id) (fun n ↦ (hm n).1.le)
      (tendsto_id.mono_left (Ultrafilter.of_le _)) }
  obtain ⟨D,large,d,δ,rd,pos,comparison⟩ := cmp u s
  -- Transfer from depth 0 through a short band of positive width.
  obtain ⟨β,hβ,beta⟩ := exists_between (lt_min pos zero_lt_one)
  have rb := ratio_mark s hβ.le
  have safe := layer_robust (lattice_stable ρ e) rd (ratio_zero s) rb hβ
    (by simpa using lt_of_lt_of_le beta (min_le_left ..)) (zrow_mem ρ e)
  have rp := ratio_step s p
  refine comparison.collision _ safe 1 p g (fun n ↦ zrow (z n))
    (fun _ good ↦ good.cold)
    (fun _ good ↦ good.hot z (Eventually.of_forall fun n ↦ (hm n).2.2.short))
    (rp.add (ratio_const s (2*p))) (rp.add rb)
    (add_lt_add_right hβ _) ?_
  have lt := lt_of_lt_of_le beta (min_le_right ..)
  filter_upwards [rb.ev_le (ratio_step s 1) (by simpa)] with n hn
  exact ⟨hn, Nat.le_add_right .., (add_le_add_right hn _).trans
    (by rw [← step_add]; exact step_mono large _), unlockShot _ _ (hm n).2.2 _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl
