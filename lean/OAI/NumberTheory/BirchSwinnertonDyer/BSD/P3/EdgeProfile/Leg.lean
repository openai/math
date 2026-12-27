module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

open Common.Hodge

variable {p : Nat.Primes} (h : EdgeProfile p)

private lemma xi_zPow (j : ℤ) :
    AInf.xi p j ∣ AInf.zPow p ((p : ℚ≥0)^j) - p :=
  (AInf.associated_xi p j).dvd

private lemma xi_red (j : ℤ) : AInf.red (AInf.xi p j) ≠ 0 :=
  AInf.red_xi_ne_zero p j

private lemma xi_smul (g : Gp p) (j : ℤ) :
    Associated (g • AInf.xi p j) (AInf.xi p j) :=
  AInf.smul_xi_associated p g j

lemma isUnitL_x_xi (j : ℤ) : IsUnit (h.toLaurent (h.x (AInf.xi p j))) :=
  h.isUnitL_x (xi_red _)

lemma isUnitL_y_xi (j : ℤ) : IsUnit (h.toLaurent (h.y (AInf.xi p j))) :=
  h.isUnitL_y (xi_red _)

lemma dvd_x_xi_punct (j : ℤ) (a : h.R)
    (H : h.toPunct (h.x (AInf.xi p j)) ∣ h.toPunct a) :
    h.x (AInf.xi p j) ∣ a := by
  obtain ⟨n,d⟩ := h.punct_dvd H
  have hp : 0 < (p : ℚ≥0) := by exact_mod_cast p.2.pos
  obtain ⟨m,hm⟩ := exists_lt_nsmul (zpow_pos hp j) (1 * n)
  rw [nsmul_eq_mul,mul_comm (m : ℚ≥0)] at hm
  have E : h.X ^ n ∣ h.x (AInf.zPow p ((p : ℚ≥0)^j)) ^ m := by
    rw [← map_pow, ← AInf.zPow_mul_natCast, ← add_tsub_cancel_of_le hm.le,
      AInf.zPow_add, AInf.zPow_mul_natCast, AInf.zPow_one, map_mul, map_pow]
    exact dvd_mul_right _ _
  have d' := d.trans (mul_dvd_mul_right E a)
  have s := map_dvd h.x (xi_zPow (p := p) j)
  rw [map_sub,map_natCast] at s
  have s' := dvd_mul_of_dvd_left (s.trans (sub_dvd_pow_sub_pow _ _ m)) a
  rw [sub_mul] at s'
  exact (h.cancel_pow_p _ (h.isUnitL_x_xi _) m a).mp (by simpa using dvd_sub d' s')

lemma dvd_x_xi_prod_punct {ι : Type*} (S : Finset ι) (f : ι → ℤ) (a : h.R)
    (H : h.toPunct (∏ i ∈ S, h.x (AInf.xi p (f i))) ∣ h.toPunct a) :
    (∏ i ∈ S, h.x (AInf.xi p (f i))) ∣ a := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,map_mul] at H
    obtain ⟨b,rfl⟩ := h.dvd_x_xi_punct (f i) a ((dvd_mul_right ..).trans H)
    rw [Finset.prod_insert hi]
    apply mul_dvd_mul_left
    apply ih b
    obtain ⟨c,e⟩ := H
    rw [map_mul,mul_assoc] at e
    refine ⟨c,h.punct_toLaurent_injective ((h.isUnitL_x_xi (f i)).mul_left_cancel ?_)⟩
    rw [← of_toPunct, ← map_mul, ← map_mul (PComp.of p),e]

lemma associated_xi_onDegree {d : ℤ} (hd : h.OnDegree d)
    (j : ℤ) (hj : h.height d ≤ (p : ℝ)^j) :
    Associated (h.x (AInf.xi p j)) (h.y (AInf.xi p (j+d))) := by
  obtain ⟨g,eg⟩ := WeilGroup.deg_surjective (p := p) (-d)
  have H := (h.align g).associated_xi (hd.align eg) j (by simpa [height_align,eg])
  have e : h.alignEquiv g (h.y (WeilGroup.gal g • (AInf.xi p (j+d)))) =
      (h.align g).y (AInf.xi p j) := by
    have fact := g.hat_xi j
    rw [eg, sub_neg_eq_add] at fact
    simp [← fact]
  rw [← e, ← h.alignEquiv_x] at H
  apply Associated.trans _ ((xi_smul (WeilGroup.gal g) (j+d)).map h.y)
  simpa only [AlgEquiv.symm_apply_apply] using H.map (h.alignEquiv g).symm

lemma leg_dvd (S T : Finset ℤ)
    (bound : ∀ d ∈ h.degrees, ∀ j ∈ S, h.height d ≤ (p : ℝ)^j ∧ j+d ∈ T) :
    (∏ j ∈ S, h.x (AInf.xi p j)) ∣ ∏ j ∈ T, h.y (AInf.xi p j) := by
  apply h.dvd_x_xi_prod_punct S id
  refine h.dvdP_of_local fun g mg ↦ ?_
  let d := g.deg
  let k := h.piece d
  have b := bound d (h.mem_degrees.mpr ⟨g,mg,rfl⟩)
  refine ⟨fiber p d,rfl,?_⟩
  rw [resP_toPunct,resP_toPunct]
  apply map_dvd
  simp only [map_prod,res_x,res_y,id_eq]
  have sub : S.image (· + d) ⊆ T := by
    intro z mz
    obtain ⟨j,mj,rfl⟩ := Finset.mem_image.mp mz
    exact (b _ mj).2
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  rw [Finset.prod_image (by intro a _ b _ e; exact add_right_cancel e)]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j mj ↦
    (k.associated_xi_onDegree (h.piece_onDegree _) _ (by rw [height_piece]; exact (b _ mj).1)).dvd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
