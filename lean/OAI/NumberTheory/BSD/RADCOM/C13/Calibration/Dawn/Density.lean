module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Basic
import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracCone
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap

/-!
# Rank density at a matched pair
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Cones Finset

abbrev Bank.Space (b : Bank) := Z b.G × ℝ

def Bank.rest (b : Bank) (z : b.Space) := max (b.e - b.L * z.2) 0

namespace Target

variable {b : Bank} (x : Target b) (i j : ℕ)

def area (a : HMat ℕ) : ℝ :=
  ∏ k ∈ ((x.axes.erase i).erase j), a.diagonal k

/-- Density at a pair. -/
def dens (a : HMat ℕ) (z : b.Space) : ℝ :=
  x.area i j a *
    (b.rest z ^ x.p.s.card /
     (z.1.R * x.p.s.card.factorial * ∏ k ∈ x.p.s.erase i, x.capAt a k z.1.t))

variable {x i j} {a : HMat ℕ}

namespace Spot

variable (ha : x.Spot a)
include ha


lemma area_pos : 0 < x.area i j a :=
  prod_pos fun _ hk => ha.dp.pos (mem_of_mem_erase (mem_of_mem_erase hk))

lemma cap_pos (hi : i ∈ x.p.s) (t) : 0 < x.capAt a i t :=
  Cones.cap_pos (ha.i_pos (x.pair hi)) (ha.j_pos (x.pair hi)) _

private lemma denom_pos (z : b.Space) :
    0 < z.1.R * x.p.s.card.factorial * ∏ k ∈ x.p.s.erase i, x.capAt a k z.1.t :=
  mul_pos (mul_pos z.1.R_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))) <|
    prod_pos fun _ hk => ha.cap_pos (mem_of_mem_erase hk) _

lemma dens_nonneg (z) : 0 ≤ x.dens i j a z :=
  mul_nonneg ha.area_pos.le (div_nonneg (pow_nonneg (le_max_right _ _) _) (ha.denom_pos z).le)

lemma continuous_dens (i j) : Continuous (x.dens i j a) := by
  unfold dens Bank.rest
  refine continuous_const.mul (Continuous.div (by fun_prop)
    (Continuous.mul (by fun_prop) (continuous_finsetProd _ fun k hk => ?_))
    (fun z => (ha.denom_pos z).ne'))
  have p := x.pair (mem_of_mem_erase hk)
  exact (continuous_cap (ha.i_pos p) (ha.j_pos p)).comp (Z.continuous_t.comp continuous_fst)

private lemma frac {z : b.Space} (hz : z ∈ b.B.profile.hypo) (hn : x.p.s.Nonempty) :
    x.ev.frac (x.capAt a) (z.1.t, z.2) = b.rest z ^ x.p.s.card /
      (x.p.s.card.factorial * ∏ k ∈ x.p.s, x.capAt a k z.1.t) := by

  rw [Box.hypo_profile] at hz
  refine Event.frac_simplex hn (fun k hk => ha.cap_pos hk _) ?_
  intro k hk
  apply le_trans _ (ha.small hk (Set.Ioo_subset_Icc_self hz.1)).le
  exact max_le (sub_le_self _ (mul_nonneg (b.B.nuHi_pos.le.trans b.slope) hz.2.1)) b.nonneg

omit ha in
private lemma factor (U V F G : ℝ) {t d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (d*(e*U)) * (V / (F * (cap d e t * G))) =
      let D := U * (V / (Real.exp t * F * G))
      d * (D * Real.exp t) + e * D := by
  simp only [div_eq_mul_inv, mul_inv_rev, cap_inv hd he]
  field_simp
  ring

lemma density (p : x.Pair i j) {z : b.Space} (hz : z ∈ b.B.profile.hypo) :
    (∏ k ∈ x.axes, a.diagonal k) * x.ev.frac (x.capAt a) (z.1.t, z.2) =
      a.diagonal i * (x.dens i j a z * z.1.R) + a.diagonal j * x.dens i j a z := by
  rw [← mul_prod_erase _ _ p.i_mem,
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨p.ne.symm,p.j_mem⟩),
    ha.frac hz ⟨i,p.mem⟩,
    ← mul_prod_erase _ _ p.mem,
    show x.capAt a i = cap (a.diagonal i) (a.diagonal j) by rw [← p.mate]]
  exact factor _ _ _ _ (ha.i_pos p) (ha.j_pos p)

end Spot


lemma Pair.dens_eq (p : x.Pair i j) {a' : HMat ℕ}
    (h : ∀ k, k ≠ i → k ≠ j → a.diagonal k = a'.diagonal k) :
    x.dens i j a = x.dens i j a' := by
  have ha : x.area i j a = x.area i j a' :=
    prod_congr rfl fun k hk =>
      h k (mem_erase.mp (mem_of_mem_erase hk)).1 (mem_erase.mp hk).1
  have hc (k) (hk : k ∈ x.p.s.erase i) : x.capAt a k = x.capAt a' k := by
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    have q := x.pair hk
    unfold capAt
    rw [h k hne (fun e => p.not_y (e ▸ q.y)),
      h _ (fun e => p.not_z (e ▸ q.z)) (p.j_ne hk hne)]
  unfold dens
  rw [ha]
  funext z
  rw [prod_congr rfl (fun k hk => congrFun (hc k hk) z.1.t)]

lemma Pair.dens_step (p : x.Pair i j) {k : ℕ} (hk : k = i ∨ k = j) :
    x.dens i j (a + HMat.diagId {k}) = x.dens i j a := by
  refine p.dens_eq fun l hli hlj => ?_
  rcases hk with rfl|rfl
  · simp [HMat.diagonal_diagId,hli]
  · simp [HMat.diagonal_diagId,hlj]


lemma Pair.dens_one (p : x.Pair i j) (hz : x.z = {j}) (hs : x.p.s = {i})
    (w : b.Space) :
    x.dens i j a w =
      (∏ k ∈ b.y.erase i, a.diagonal k) * Trials.D b.e b.L (w.1.t, w.2) := by
  have ee : ((x.axes.erase i).erase j) = b.y.erase i := by
    rw [erase_right_comm]
    simp [axes,hz,p.not_y]
  simp [dens,area,hs,ee,Trials.D,Bank.rest,Z.R]

end Target
end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
