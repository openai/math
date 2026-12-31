module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Reg
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
## Legs on different branches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

private lemma dies (x y : AinfC p →+* R)
    (c : ℕ) (rat : ∀ m : ℕ, y (z p) ^ m ∣ x (z p) ^ (m + c))
    (jac : ∀ u : R, IsUnit (p * u + 1))
    {f g : ℤ} (lt : g < f) (hx : x (phi p f (z p)) = p) (hy : (p : R) ∣ y (phi p g (z p))) :
    ∃ m : ℕ, (p : R) ^ m = 0 := by
  let F := c + f.toNat
  have lg : g ≤ F := by omega
  have lf : f ≤ F := by omega
  let d := p ^ (↑F - f).toNat
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hd : 0 < d := pow_pos (by omega) _
  have di : (p : R) ^ (3 * d + 1) ∣ (p : R) ^ (3 * d) := calc
    _ ∣ (p : R) ^ (p ^ (↑F - g).toNat * 2) := by
      apply pow_dvd_pow
      have : d * 2 ≤ p ^ (↑F - g).toNat := calc
        _ ≤ p ^ ((↑F - f).toNat + 1) := by rw [pow_succ]; gcongr
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    _ ∣ (y (z p)) ^ (p ^ F * 2) := by
      rw [pow_mul, pow_mul, ← map_pow, ← phi_nat_z, ← phi_z_pow p lg, map_pow]
      exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd hy _) _
    _ ∣ (x (z p)) ^ (p ^ F * 2 + c) := rat _
    _ ∣ (x (z p)) ^ (p ^ F * 3) := pow_dvd_pow _ (by
        have : F < p ^ F := Nat.lt_pow_self hp
        omega)
    _ = _ := by
      rw [pow_mul, ← map_pow, ← phi_nat_z, ← phi_z_pow p lf, map_pow, hx, ← pow_mul, mul_comm _ 3]
  obtain ⟨u, hu⟩ := di
  rw [pow_succ] at hu
  refine ⟨3 * d, (jac (-u)).mul_right_cancel ?_⟩
  linear_combination hu

section

variable (x y : AinfC p →+* R)
    (rat : ∃ c : ℕ, ∀ m : ℕ, y (z p) ^ m ∣ x (z p) ^ (m + c))
    (jac : ∀ u : R, IsUnit (p * u + 1))
    {S : Type*} [CommRing S] (l : R →+* S) (hp : IsUnit (p : S))

include rat jac hp

private lemma earlier {f g : ℤ} (lt : g < f)
    (s : AinfC p) (d : ℝ) (h : Depth p (residue p s) d) (hd : d ≤ (p : ℝ) ^ g) :
    IsCoprime (l (x (ξ p f))) (l (y s)) := by
  obtain ⟨c, hc⟩ := rat
  let I := Ideal.span {x (ξ p f), y s}
  let q := Ideal.Quotient.mk I
  have nil : ∃ m : ℕ, (p : R ⧸ I) ^ m = 0 := by
    apply dies (q.comp x) (q.comp y) c _ _ lt
    · have : q (x (ξ p f)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp))
      rw [ξ, map_sub, map_sub, map_natCast, map_natCast] at this
      exact sub_eq_zero.mp this
    · obtain ⟨u, v, e⟩ := depth_div h (depth_phi_z p g) hd
      have : (q.comp y) s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp))
      rw [e, map_add, map_mul, map_mul, map_natCast, this, zero_mul, zero_add]
      exact dvd_mul_right _ _
    · intro m; simpa using map_dvd q (hc m)
    · intro u
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
      simpa using (jac u).map q
  obtain ⟨m, hm⟩ := nil
  obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp (show (p : R) ^ m ∈ I from
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hm))
  obtain ⟨u, hu⟩ := (hp.pow m).exists_right_inv
  have he := congrArg l e
  rw [map_add, map_mul, map_mul, map_pow, map_natCast] at he
  refine ⟨l a * u, l b * u, ?_⟩
  linear_combination u * he + hu

private lemma leg_tate {f : ℤ} {j : Cut} (h : j ≤ ↑f) :
    IsCoprime (l (x (ξ p f))) (l (y (δ p j))) := by
  apply IsCoprime.of_isCoprime_of_dvd_right _ (map_dvd l (map_dvd y (δ_dvd p h)))
  have lt : f - 1 < f := by omega
  have ee := δ_succ p (f - 1)
  rw [sub_add_cancel] at ee
  rw [ee, map_mul, map_mul]
  apply IsCoprime.mul_right
  · refine earlier x y rat jac l hp lt _ _ (depth_δ p _) ?_
    rw [hz_coe]
    exact div_le_self (by positivity)
      (by have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
          linarith)
  · exact (earlier x y rat jac l hp lt _ _ (depth_ξ p _) le_rfl).of_isCoprime_of_dvd_right
      (map_dvd l (map_dvd y (ξ_assoc_xi p _).symm.dvd))

end

namespace Test.Sound

variable {T : Test p R} (h : T.Sound)

include h

lemma sep : Separated (p : R) := by
  have := h.complete
  exact separated_of_mem (I := Ideal.span {(p : R), T.Z}) (Ideal.subset_span (by simp))

lemma pair : Pair (p : R) T.Z :=
  Pair.of_sep h.regular h.sep h.regular_z

lemma jac (u : R) : IsUnit (p * u + 1) := by
  have := h.complete
  exact Ideal.mem_jacobson_bot.mp
    (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : R), T.Z}) (Ideal.subset_span (by simp))) u

lemma ratio_nat : ∃ c : ℕ, ∀ m : ℕ, T.Z ^ m ∣ T.Y ^ (m + c) := by
  obtain ⟨u, ⟨n, hn⟩, hu⟩ := h.ratio
  refine ⟨n, fun m => dvd_cancel (h.pair.snd.pow n) ?_⟩
  rw [← pow_add, add_comm n]
  exact (hu _).trans (mul_dvd_mul_right hn _)

lemma pair_y : Pair (p : R) T.Y := by
  obtain ⟨c, hc⟩ := h.ratio_rev
  exact (h.pair.pow_right (1 + c)).of_dvd_right (by simpa using hc 1)

variable {S : Type*} [CommRing S] (l : R →+* S) (hp : IsUnit (p : S))
include hp

lemma xξ_yδ {f : ℤ} {j : Cut} (hj : j ≤ ↑f) :
    IsCoprime (l (T.x (ξ p f))) (l (T.y (δ p j))) :=
  leg_tate _ _ h.ratio_rev h.jac l hp hj

lemma yξ_xδ {f : ℤ} {j : Cut} (hj : j ≤ ↑f) :
    IsCoprime (l (T.y (ξ p f))) (l (T.x (δ p j))) :=
  leg_tate _ _ h.ratio_nat h.jac l hp hj

lemma xξ_yξ {f g : ℤ} (hne : f ≠ g) :
    IsCoprime (l (T.x (ξ p f))) (l (T.y (ξ p g))) := by
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact (earlier _ _ h.ratio_nat h.jac l hp lt _ _ (depth_ξ p _) le_rfl).symm
  · exact earlier _ _ h.ratio_rev h.jac l hp gt _ _ (depth_ξ p _) le_rfl

lemma xξ_yjump {f : ℤ} {i j : Cut} (le : i ≤ j) (hf : j ≤ ↑f ∨ ↑f < i) :
    IsCoprime (l (T.x (ξ p f))) (l (T.y (jump p i j))) :=
  (jump_coprime (x := l (T.x (ξ p f))) (l.comp T.y) le hf
    (fun _ h' => (h.xξ_yδ l hp h').symm)
    (fun _ lt => (h.xξ_yξ l hp lt.ne).symm)).symm

lemma yξ_xjump {f : ℤ} {i j : Cut} (le : i ≤ j) (hf : j ≤ ↑f ∨ ↑f < i) :
    IsCoprime (l (T.y (ξ p f))) (l (T.x (jump p i j))) :=
  (jump_coprime (x := l (T.y (ξ p f))) (l.comp T.x) le hf
    (fun _ h' => (h.yξ_xδ l hp h').symm)
    (fun _ lt => h.xξ_yξ l hp lt.ne')).symm

end Test.Sound

variable {d : ℝ} {w : AinfC p}

lemma map_depth_div (x : AinfC p →+* R) (h : Depth p (residue p w) d)
    (n : ℕ) (le : d ≤ n) : ∃ u v, x (z p) ^ n = x w * u + p * v := by
  obtain ⟨u, v, e⟩ := depth_div (y := z p ^ n) h
    (by rw [map_pow]; simpa using (depth_z p).pow n) le
  rw [← map_pow, e, map_add, map_mul, map_mul, map_natCast]
  exact ⟨_, _, rfl⟩

lemma Pair.depth {x : AinfC p →+* R}
    (hx : Pair (p : R) (x (z p))) (sep : Separated (p : R)) (h : Depth p (residue p w) d) :
    Pair (p : R) (x w) := by
  obtain ⟨_, _, e⟩ := map_depth_div x h _ (Nat.le_ceil d)
  exact (hx.pow_right _).of_mod sep _ _ e

lemma depth_coprime (x : AinfC p →+* R)
    (hz : IsUnit (x (z p))) (h : Depth p (residue p w) d) :
    IsCoprime (x w) (p : R) := by
  obtain ⟨u, v, e⟩ := map_depth_div x h _ (Nat.le_ceil d)
  obtain ⟨s, hs⟩ := (hz.pow ⌈d⌉₊).exists_right_inv
  exact ⟨s*u, s*v, by linear_combination hs - s*e⟩


variable {T : Test p R}

lemma Test.Z_unit (T : Test p R) : IsUnit (T.loc T.Z) :=
  IsLocalization.Away.algebraMap_isUnit _

lemma Test.Sound.Y_unit (h : T.Sound) : IsUnit (T.loc T.Y) := by
  obtain ⟨c, hc⟩ := h.ratio_rev
  have hd := map_dvd T.loc (hc 1)
  rw [pow_one, map_pow] at hd
  exact isUnit_of_dvd_unit hd (T.Z_unit.pow _)

lemma Test.Sound.loc_inj (h : T.Sound) : Function.Injective T.loc :=
  away_inj _ h.pair.snd

lemma Test.Sound.sep_loc (h : T.Sound) : Separated (p : T.S) := by
  simpa using h.pair.sep_away T.S h.sep

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
