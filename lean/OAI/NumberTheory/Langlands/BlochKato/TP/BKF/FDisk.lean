module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Surface
public import OAI.ArithmeticGeometry.Langlands.FF.Theta
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
import OAI.NumberTheory.Langlands.ValuationFraction
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Extension

/-!
## From FF disk to bounded open disk
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands.FF

variable (p : ℕ) [Fact p.Prime]

lemma ppos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos

abbrev tail := Region.plusTail (p : ℝ)⁻¹ (inv_pos.mpr (ppos p))
abbrev FDisk [Theory] := Bt p (Cp p) (tail p)

variable [Theory] [WittData]

abbrev onto : AQ p →+* FDisk p := (B.ofLaurent ..).toRingHom

open B

omit [WittData] in
def unitDisk : Subring (FDisk p) where
  carrier := {x | gauss (p : ℝ)⁻¹ x ≤ 1}
  zero_mem' := by change gauss _ _ ≤ _;simp
  one_mem' := by change gauss _ _ ≤ _;simp
  neg_mem' h := by change gauss _ _ ≤ _;rwa [gauss_neg]
  add_mem' h k := (gauss_add ..).trans (max_le h k)
  mul_mem' h k := by
    change gauss _ _ ≤ _
    rw [gauss_mul]; exact (mul_le_of_le_one_left (gauss_nonneg ..) h).trans k

private lemma inside {x : AinfC p} {k : ℕ}
    (hx : gauss (p : ℝ)⁻¹ (onto p (incQ p x)) ≤ (p : ℝ)⁻¹ ^ k) :
    let b := board p
    (p : b.D p) ^ k ∣ b.inD p x := by
  let b := board p
  change (p : b.D p) ^ k ∣ _
  obtain ⟨y, e⟩ := WittVector.dvd_sub_sum x k
  rw [sub_eq_iff_eq_add.mp e, map_add, map_mul, map_pow, map_natCast, map_sum]
  refine dvd_add (dvd_mul_right ..) (Finset.dvd_sum fun i hi => ?_)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.mp hi).le
  have di := (gauss_ofWitt_le_iff (show (p : ℝ)⁻¹ ∈ tail p from Set.self_mem_Ici) x _).mp hx i
  rw [hj, pow_add] at di
  have hp : 0 < (p : ℝ) := ppos p
  have hi := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_iff_right₀ (by positivity)).mp di) p
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) (Fact.out : p.Prime).ne_zero, pow_right_comm] at hi
  have div : ((Tilt.pFlat p) ^ p) ^ j ∣ WittVector.digit x i := by
    rw [unitBall.dvd_iff_norm_le, norm_pow, norm_pow,
      show ‖Tilt.pFlat p‖=(p : ℝ)⁻¹ from Tilt.norm_pFlat p]
    exact hi
  rw [hj, pow_add, map_mul, map_pow, map_natCast, mul_comm _ ((p:b.D p) ^ j)]
  apply mul_dvd_mul_right
  apply dvd_trans _ (map_dvd (b.inD p) (map_dvd (WittVector.teichmuller p) div))
  rw [map_pow, map_pow, map_pow, show WittVector.teichmuller _ _ = b.z from rfl,
    ← b.ptD, mul_pow]
  exact dvd_mul_right ..

lemma disk_of_FF :
    ∃ d : FDisk p →+* (board p).B p, ∀ x,
      d (onto p (incQ p x)) = (board p).i p x := by
  let b := board p
  let g : AQ p →+* b.B p := IsLocalization.Away.lift (p:AinfC p) (g := b.i p)
    (by rw [map_natCast]; exact b.unit_p p)
  have gi (x) : g (incQ p x) = b.i p x := IsLocalization.Away.lift_eq ..
  have up : IsUnit (p:AQ p) := by
    rw [← map_natCast (incQ p)]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hp := ppos p
  refine (b.extend_disk (Fact.out : p.Prime).pos (onto p) g (unitDisk p) up
    (fun x => ?_) (fun x => ?_) (fun x hx => ?_)).imp fun _ hd x => (hd _).trans (gi x)
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (gauss (p : ℝ)⁻¹ x)
      (show 1 < (p : ℝ) from by exact_mod_cast (Fact.out : p.Prime).one_lt)
    refine ⟨k, ?_⟩
    change gauss _ _ ≤ _
    rw [gauss_mul, gauss_pow, gauss_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hk.le
  · have ran : DenseRange (onto p) := denseRange_ofLaurent trivial
    obtain ⟨y, hy⟩ := ran.exists_mem_open
      (s := {z | gauss (p : ℝ)⁻¹ (x - z)< (p : ℝ)⁻¹})
      (isOpen_lt ((continuous_gauss _).comp (continuous_const.sub continuous_id')) continuous_const)
      ⟨x, by change gauss _ _ < _;rw [sub_self, gauss_zero]; positivity⟩
    obtain ⟨z, hz⟩ : (p:FDisk p) ∣ x - onto p y := by
      have : IsUnit (p:FDisk p) := by simpa using up.map (onto p)
      exact this.dvd
    refine ⟨y, z, ?_, hz⟩
    change gauss _ _ < _ at hy
    rw [hz, gauss_mul, gauss_p] at hy
    change gauss _ _ ≤ _
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp (by simpa using hy.le)
  · obtain ⟨k, r, he⟩ := IsLocalization.Away.surj (p:AinfC p) x
    have e : incQ p r = (p:AQ p) ^ k * x := by rw [mul_comm, ← map_natCast (incQ p), he]
    obtain ⟨s, hs⟩ := inside p (x := r) (k := k) (by
      rw [e, map_mul, map_pow, map_natCast, gauss_mul, gauss_pow, gauss_p]
      exact mul_le_of_le_one_right (by positivity) hx)
    have hi : b.i p r = b.j p (b.inD p r) := rfl
    rw [← gi, e, map_mul, map_pow, map_natCast, hs, map_mul, map_pow, map_natCast] at hi
    rw [((b.unit_p p).pow k).mul_left_cancel hi]
    exact b.j_ball _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
