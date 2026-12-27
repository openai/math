module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Deep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Sq.Badge

/-! # Odd valuation forces a unique prime with residue degree one -/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
open Star.Two NumberField IsUltrametricDist

variable [Places K]

private lemma residue (n : ℕ) (v : FPlace K)
    (h : ‖(n : v.Completion) - algebraMap K v.Completion θ‖ < 1) :
    v.q = v.p.val ∧ ∀ a b c : ℤ, (a + b*gen + c*gen^2 ∈ v.asIdeal ↔
      (v.p.val : ℤ) ∣ a + b*n + c*(n:ℤ)^2) := by
  have hp := v.charP_quotient
  let r := Ideal.Quotient.mk v.asIdeal
  have e : (n:𝓞 K) - gen ∈ v.asIdeal :=
    (v.norm_algebraMap_int_lt _).mp (by simpa)
  have hr : r gen = n := by
    symm
    simpa [r,sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr e
  let f := ZMod.castHom (m := v.p.val) dvd_rfl (𝓞 K ⧸ v.asIdeal)
  constructor
  · have : Function.Surjective f := by
      intro x
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a,b,c,rfl⟩ := integral_coords x
      exact ⟨a+b*n+c*n^2, by change _ = r _; simp [hr]⟩
    rw [v.q_eq,Ideal.absNorm_apply]
    exact (Nat.card_congr (Equiv.ofBijective f ⟨f.injective,this⟩).symm).trans (by simp)
  · intro a b c
    rw [← CharP.intCast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) v.p.val, ← Ideal.Quotient.eq_zero_iff_mem]
    change r _ = 0 ↔ _
    simp [hr]

private lemma locate (n : ℕ) (v w : FPlace K) (e : v.p = w.p)
    (hv : ‖(n : v.Completion) - algebraMap K v.Completion θ‖ < 1)
    (hw : ‖(n : w.Completion) - algebraMap K w.Completion θ‖ < 1) :
    v.q = v.p.val ∧ v = w := by
  refine ⟨(residue n v hv).1, FPlace.equivPrime.injective ?_⟩
  ext x
  change _ ∈ v.asIdeal ↔ _ ∈ w.asIdeal
  obtain ⟨a,b,c,rfl⟩ := integral_coords x
  rw [(residue n v hv).2, (residue n w hw).2,e]

omit [Places K] in
private lemma high (p : Nat.Primes) (x y r : ℚ_[p.val]) (hr : ‖r‖ = 1)
    (e : y^2 = x^3 + 2*r*x^2 - 8*r^2*x + 2*r^3) (h : 1 < ‖x‖) :
    ‖y/x‖^2 = ‖x‖ := by
  have h2 := Padic.norm_int_le_one (p:=p.val) 2
  have h8 := Padic.norm_int_le_one (p:=p.val) 8
  norm_num at h2 h8
  let z := 2*r*x^2 + -(8*r^2*x) + 2*r^3
  have hz : ‖z‖ < ‖x^3‖ := by
    rw [norm_pow]
    refine (norm_add_le_max ..).trans_lt (max_lt
      ((norm_add_le_max ..).trans_lt (max_lt ?_ ?_)) ?_)
    all_goals simp only [norm_neg,norm_mul,norm_pow,hr,one_pow,mul_one]
    · exact (mul_le_of_le_one_left (sq_nonneg _) h2).trans_lt
        (pow_lt_pow_right₀ h (by decide))
    · exact (mul_le_of_le_one_left (norm_nonneg _) h8).trans_lt (lt_self_pow₀ h (by decide))
    · exact h2.trans_lt (one_lt_pow₀ h (by decide))
  rw [norm_div,div_pow, ← norm_pow, e,
    show x^3+2*r*x^2-8*r^2*x + 2*r^3 = x^3+z by unfold z; ring,
    norm_add_eq_max_of_norm_ne_norm hz.ne', max_eq_left hz.le, norm_pow,
    div_eq_iff (pow_ne_zero _ (by linarith))]
  ring

private lemma close (p : Nat.Primes) (x y r : ℚ_[p.val]) (hr : ‖r‖ = 1)
    (e : y^2 = x^3 + 2*r*x^2 - 8*r^2*x + 2*r^3)
    (ξ : Sq K) (v : FPlace K) (odd : ξ.OddAt v)
    (i : ℚ_[p.val] →+* v.Completion) (hi : ∀ t, ‖i t‖ = ‖t‖)
    (m : Sq.map (algebraMap K v.Completion) ξ =
      sc (i x - i r * algebraMap K v.Completion θ)) :
    ‖x/r‖ ≤ 1 ∧ ‖i (x/r) - algebraMap K v.Completion θ‖ < 1 := by
  let z := i (x/r)
  let t := algebraMap K v.Completion θ
  have rn : r ≠ 0 := norm_pos_iff.mp (by simp [hr])
  have ht : ‖t‖ ≤ 1 := by simpa [t] using v.norm_algebraMap_int_le gen
  have hz : ‖z‖ = ‖x‖ := (hi _).trans (by rw [norm_div,hr,div_one])
  have ne (b : v.Completion) : ‖z-t‖ ≠ ‖b‖^2 := by
    convert! odd.obstruct m (b := b) using 1
    rw [show i x = i r * z by dsimp [z]; rw [← map_mul,mul_div_cancel₀ _ rn],
      ← mul_sub,norm_mul,hi,hr,one_mul]
  have low : ‖z‖ ≤ 1 := by
    by_contra! h
    have lt : ‖-t‖ < ‖z‖ := by rw [norm_neg]; exact ht.trans_lt h
    apply ne (i (y/x))
    rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm lt.ne',max_eq_left lt.le,
      hz,hi,high p x y r hr e (hz ▸ h)]
  refine ⟨by rw [← hi]; exact low, lt_of_le_of_ne ?_ (by simpa [z,t] using ne 1)⟩
  rw [sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le low (by rw [norm_neg]; exact ht))

public lemma focus (ξ : Sq K) (hn : Sq.norm ℚ ξ = 0)
    (points : ∀ p : Nat.Primes, p.val ≠ 2 → ∃ x y r : ℚ_[p.val],
      ‖r‖ = 1 ∧ y^2 = x^3 + 2*r*x^2 - 8*r^2*x + 2*r^3 ∧
      ∀ v : FPlace K, ∀ i : ℚ_[p.val] →+* v.Completion,
        Sq.map (algebraMap K v.Completion) ξ =
          sc (i x - i r * algebraMap K v.Completion θ)) :
    ξ ∈ Sq.badge K := by
  apply Sq.mem_badge hn
  intro p v w hv hw ov ow
  suffices h : ∃ n : ℕ, ∀ v : FPlace K, v.p = p → ξ.OddAt v →
      ‖(n : v.Completion) - algebraMap K v.Completion θ‖ < 1 by
    obtain ⟨n,ok⟩ := h
    rw [← hv]
    exact locate n v w (hv.trans hw.symm) (ok v hv ov) (ok w hw ow)
  by_cases hp : p.val = 2
  · refine ⟨0,fun v hv _ => ?_⟩
    rw [Nat.cast_zero,zero_sub,norm_neg,← gen_val,v.norm_algebraMap_int_lt,
      ideal_eq v (hv.symm ▸ hp)]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨x,y,r,hr,e,m⟩ := points p hp
  have key (v : FPlace K) (hv : v.p = p) (o : ξ.OddAt v) :
      ‖x/r‖ ≤ 1 ∧ ∀ n : ℕ, dist (x/r) n < 1 →
        ‖(n : v.Completion) - algebraMap K v.Completion θ‖ < 1 := by
    -- On places above p we use the standard isometric inclusion.
    obtain ⟨i,hi⟩ : ∃ i : ℚ_[p.val] →+* v.Completion, ∀ z, ‖i z‖ = ‖z‖ := by
      rw [← hv]
      exact ⟨algebraMap _ _, fun _ => by rw [norm_algebraMap,norm_one,mul_one]⟩
    obtain ⟨h1,h2⟩ := close p x y r hr e ξ v o i hi (m v i)
    refine ⟨h1,fun n h => ?_⟩
    rw [← sub_add_sub_cancel _ (i (x/r))]
    refine (norm_add_le_max ..).trans_lt (max_lt ?_ h2)
    rw [← map_natCast i,← map_sub,hi,←dist_eq_norm,dist_comm]; exact h
  let z : ℤ_[p.val] := ⟨x/r,(key v hv ov).1⟩
  obtain ⟨n,hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt z one_pos
  change dist (x/r) ((n : ℤ_[p.val]) : ℚ_[p.val]) < 1 at hn
  exact ⟨n,fun v hv ov => (key v hv ov).2 n (by simpa using hn)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent
