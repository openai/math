module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl.Glimmer

/-!
# Collision C: echo shift across the dummy axis

Suppose the dyadic limit of our short columns isn't fixed. Detect
a bit of its displacement in some coordinate. Repeated squaring tunes
that bit to a depth r of small positive width; the corresponding
cold row reads it. Transfer from identity to this packet, on the
last r cold bits. This unlocks the first r hot bits!
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Submodule Filter
open scoped Topology

namespace Rank.Impl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {G : Type} [Group G] (ρ : G →* Matrix ι ι ℤ_[2])

section Cast
variable (F : Fan ι) (v j : ι)

omit [Fintype ι] in
lemma probe_cast : zrow (F.probe v) =
    (2 ^ F.p : ℤ_[2]) • zrow F.x + (2 ^ F.u : ℤ_[2]) • Pi.single v 1 := by
  ext; simp [zrow, Fan.probe, Pi.single_apply]

lemma echo_cast : zrow (F.echo v j) =
    (2 ^ F.q : ℤ_[2]) • zrow (F.y j) +
      (- (zrow (F.y j) ⬝ᵥ zrow F.x) * 2 ^ F.u) • Pi.single v 1 := by
  ext; simp [zrow, Fan.echo, Pi.single_apply, dotProduct]

end Cast

omit [Fintype ι] [DecidableEq ι] in
def off (v : ι) : Cell ι :=
  LinearMap.ker (LinearMap.proj v)

section Marker

variable {v : ι}
  (axis : ∀ g i, ρ g v i = (1 : Matrix ι ι ℤ_[2]) v i ∧ ρ g i v = (1 : Matrix ι ι ℤ_[2]) i v)
  {F : Fan ι} {gap : ℕ} (hf : F.Fits v gap)

include axis

lemma label_axis (g : G) :
    label ρ g (Pi.single v 1) = Pi.single v 1 := by
  ext
  simp [label, (axis _ _).1, one_apply, Pi.single_apply, eq_comm]

lemma label_coord (g : G) (y : L ι) :
    label ρ g y v = y v := by
  simp [label, vecMul, dotProduct, (axis _ _).2, one_apply]

lemma jump0 (g : G) (x : L ι) : (ρ g *ᵥ x - x) v = 0 := by
  simp [mulVec, dotProduct, (axis _ _).1, one_apply]

lemma off_stable : Stable ρ (off v) := by
  intro g z hz
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
  change label ρ g y v = 0
  rw [label_coord ρ axis]
  exact hy

include hf

lemma echo_probe (g : G) (j : ι) :
    label ρ g⁻¹ (zrow (F.echo v j)) ⬝ᵥ zrow (F.probe v) =
      2 ^ gap * (zrow (F.y j) ⬝ᵥ (ρ g *ᵥ zrow F.x - zrow F.x)) := by
  have hy : label ρ g⁻¹ (zrow (F.y j)) v = 0 := by
    rw [label_coord ρ axis]; simp [zrow, hf.y0]
  have hx : zrow F.x v = 0 := by simp [zrow, hf.x0]
  have lbl : zrow (F.y j) ⬝ᵥ (ρ g *ᵥ zrow F.x) =
      label ρ g⁻¹ (zrow (F.y j)) ⬝ᵥ zrow F.x := by
    simp [label, dotProduct_mulVec]
  rw [echo_cast, probe_cast, map_add, map_smul, map_smul,
      label_axis ρ axis, dotProduct_sub, lbl]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    single_dotProduct, dotProduct_single, Pi.add_apply, Pi.smul_apply, hy, hx, Pi.single_eq_same, smul_eq_mul]
  rw [mul_sub]
  conv_rhs =>
    lhs; rw [← hf.sum, pow_add]
  conv_rhs =>
    rhs; rw [← hf.double, pow_add]
  ring

/-!
Mask all the moving rows at sufficient depth. Precision beyond the
last r cold bits allows masking r bits deeper still, so the masked
part stays blacked out through the r bits we'd unlock.
-/

omit hf in
lemma safe_pair (F : Fan ι) (j : ι) {hi r d : ℕ} (hr : r ≤ hi) (hd : r+r ≤ d) :
    Safe ρ (layer (off v) (hi+F.q+r)) (zrow (F.echo v j)) (hi-r) hi d := by
  refine ⟨Nat.sub_le .., (off_stable ρ axis).layer _, fun h g near ↦ ?_⟩
  let z := zrow (F.y j)
  choose y hy using fun i ↦ (pow_dvd_pow _ hd).trans (near.eval z i)
  have he : label ρ h z - label ρ g z = (2^(r+r) : ℤ_[2]) • y := funext hy
  have hv : y v = 0 := by
    have := hy v
    rw [Pi.sub_apply, label_coord ρ axis, label_coord ρ axis, sub_self] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (by norm_num))
  rw [echo_cast, map_add, map_add]
  simp only [map_smul, label_axis ρ axis, add_sub_add_right_eq_sub]
  rw [← smul_sub, he, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add]
  exact mem_layer.mpr ⟨y, hv, by congr 2; omega⟩

lemma expose_pair {g : G} {j : ι} {r hi start : ℕ}
    (bit : Bit (ρ g *ᵥ zrow F.x - zrow F.x) r j)
    (hr : r ≤ hi) (add : hi + gap = start) :
    Unlock (zrow (F.probe v)) start (start+r)
      (layer (off v) (hi+F.q+r)) (label ρ g⁻¹ (zrow (F.echo v j))) (hi-r) hi := by
  obtain ⟨dip,rise⟩ := bit.read hf (jump0 ρ axis ..)
  unfold Unlock
  rw [echo_probe ρ axis hf]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_layer.mp hz
    change 2^(start+r) ∣ _ ⬝ᵥ zrow (F.probe v)
    rw [smul_dotProduct, smul_eq_mul, probe_cast, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_single, show y v = 0 from hy, zero_mul, smul_zero, add_zero,
        smul_eq_mul, ← mul_assoc, ← pow_add, show hi+F.q+r+F.p = start+r by
          have := hf.sum; omega]
    exact dvd_mul_right _ _
  · rw [← mul_assoc, ← pow_add, add, pow_add]
    exact mul_dvd_mul_left _ dip
  · rw [← mul_assoc, ← pow_add, show start = hi-r+gap+r by omega, pow_add _ _ r]
    exact mul_dvd_mul_left _ rise

end Marker

public theorem shadow (v : ι)
    (axis : ∀ g i, ρ g v i = (1 : Matrix ι ι ℤ_[2]) v i ∧ ρ g i v = (1 : Matrix ι ι ℤ_[2]) i v)
    (four : ∀ g i j, 4 ∣ (ρ g - 1) i j)
    (s : Schedule) (D a b : ℕ) (ha : 0 < a) (ab : a ≤ b) (hb : b < D)
    (F : ℕ → Fan ι)
    (fits : ∀ᶠ n in s.u, (F n).Fits v ((b-a) * s.m n))
    (cmp : Compare ρ s D (PairScores s D a b v F)) :
    ∃ z : L ι, z ≠ 0 ∧ z v = 0 ∧ ∀ g, ρ g *ᵥ z = z := by
  obtain ⟨z, nz, zer, t⟩ := silhouette fits
  refine ⟨z, nz, zer, fun g ↦ ?_⟩
  by_contra moved
  obtain ⟨k, j, bit⟩ := bit_some (sub_ne_zero.mpr moved)

  obtain ⟨d, δ, rd, pos, comparison⟩ := cmp
  obtain ⟨α, hα, bnd⟩ := exists_between (lt_min (half_pos pos) zero_lt_one)
  obtain ⟨half, lt⟩ := lt_min_iff.mp bnd
  let r := mark s α
  have rr : Ratio s r α := ratio_mark s hα.le
  have small := rr.ev_le (ratio_step s a) (lt.trans_le (by exact_mod_cast ha))

  let T : Test ι := {
    H := fun n ↦ layer (off v) (step s a n + (F n).q + r n)
    e := fun n ↦ zrow ((F n).echo v j)
    lo := fun n ↦ step s a n - r n
    hi := step s a }
  let x (n) := zrow ((F n).probe v)
  have safe : Robust ρ s d T := by
    filter_upwards [small, (rr.add rr).ev_le rd (by linarith only [half])] with n sm pr
    exact safe_pair ρ axis (F n) j sm pr

  have unlock : ∀ᶠ n in s.u, ∃ h : G,
      Unlock (x n) (step s b n) (step s b n + r n)
        (T.H n) (label ρ h (T.e n)) (T.lo n) (T.hi n) := by
    filter_upwards [fits, small, bit.tail t, (ratio_const s k).ev_le rr hα] with n hf sm bn kr
    obtain ⟨h, hh⟩ := bn.tune four kr
    refine ⟨h⁻¹, expose_pair ρ axis hf hh sm ?_⟩
    change step s a n + step s (b-a) n = _
    rw [← step_add, Nat.add_sub_of_le ab]

  obtain ⟨h, hh⟩ := unlock.choice
  have rb := ratio_step s b
  refine comparison.collision T safe a b h x (fun _ good ↦ good.cold j) (fun _ good ↦ good.hot)
    rb (rb.add rr) (by linarith only [hα]) ?_
  have le : (b : ℝ) + 1 ≤ D := by exact_mod_cast hb
  filter_upwards [hh, (rb.add rr).ev_le (ratio_step s D) (by linarith only [le,lt])]
    with n hn en
  exact ⟨le_rfl, le_rfl, en, hn⟩

end Rank.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
