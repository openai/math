module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.GradeSig
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped unitInterval
universe u

variable {L : Type u} [RankLat L]

private lemma two_leg (A T H : F L) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dist A H ^ 2 / (a+b) ≤ dist H T ^ 2 / b + dist A T ^ 2 / a := by
  calc
    _ ≤ (dist A T + dist T H) ^ 2 / (a+b) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) _) (by positivity)
    _ ≤ _ := by
      rw [dist_comm T H]
      field_simp
      linarith only [sq_nonneg (a * dist H T - b * dist A T)]

variable {d h : Deg L ℝ}

lemma Compare.refl (hd : d.EBase) (vis : Set L) : d.Compare d vis 1 0 := by
  intro A T H hA hT hH t ε ht ht' hε
  have hp : 0 < 1 + t := by positivity
  let p : I := ⟨1 / (1+t), by positivity, (div_le_one hp).mpr (by linarith only [ht])⟩
  refine ⟨chord A H p, hd.finReg_chord hA hH p, ?_⟩
  have hg : t * d.fd A + d.fd H ≤ (1+t) * d.fd (chord A H p) := by
    apply (div_le_iff₀' hp).mp
    rw [show (t * d.fd A + d.fd H) / (1+t) =
        (1 - (p : ℝ)) * d.fd A + p * d.fd H by
      dsimp [p]; field_simp; ring]
    exact hd.le_fd_chord hA hH p
  rw [dist_chord_left, mul_sub (1+t), mul_zero, add_zero, mul_one,
    show (1+t) * (((p : ℝ) * dist A H)^2 / 2) = dist A H ^ 2 / (2*(1-t) + 4*t) by
      rw [show 2*(1-t) + 4*t = 2*(1+t) by ring]; dsimp [p]; field_simp]
  exact (sub_le_self _ hε.le).trans (by
    rw [sub_sub]
    exact sub_le_sub hg (two_leg A T H (by have := sub_pos.mpr ht'; positivity)
      (by positivity)))

lemma Compare.sub_left {vis : Set L} {β c : ℝ} (q : d.Compare h vis β c)
    (hd : d.EBase) {d' : Deg L ℝ} (hd' : d'.EBase) (hsub : d'.Subdegree d)
    (he : ∀ x, d'.FinReg x → (d'.charge x 1).energy = (d.charge x 1).energy) :
    d'.Compare h vis β c := by
  intro A T H hA hT hH t ε ht ht' hε
  obtain ⟨P,r,u⟩ := q (hsub.finReg hA) hT hH ht ht' (half_pos hε)
  rw [cost_obj hd A r] at u
  have hp : 0 < 1+t := by positivity
  have hb : (((d.charge A 1).obj P - ε/2 / (1+t) : ℝ) : EReal) <
      (d'.charge A 1).energy := by
    rw [he A hA]
    exact (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (by positivity))).trans_le
      (FinReg.obj_le_energy r)
  obtain ⟨Q,r',u'⟩ := lt_energy_iff.mp hb
  have r'' : d'.FinReg Q := r'
  rw [EReal.coe_lt_coe_iff, sub_lt_comm, lt_div_iff₀' hp] at u'
  refine ⟨Q,r'',?_⟩
  rw [cost_obj hd' A r'', hsub.fd_fin hA]
  linarith only [u, u']

lemma Subdegree.compare (q : d.Subdegree h) (hd : d.EBase) (hh : h.EBase)
    (he : ∀ x, d.FinReg x → (d.charge x 1).energy = (h.charge x 1).energy) :
    d.Compare h Set.univ 1 0 :=
  Compare.sub_left (Compare.refl hh _) hh hd q he

lemma Subdegree.grade_energy_eq [CompareGrade.{u}] (q : d.Subdegree h)
    (hd : d.EBase) (hh : h.EBase)
    (he : ∀ x, d.FinReg x → (d.charge x 1).energy = (h.charge x 1).energy)
    {k : FChain L} (rd : d.ChainReg k) :
    (d.grade k).energy = (h.grade k).energy := by
  refine le_antisymm (q.grade rd).energy_le ?_
  have hg := Compare.grade_energy_le (q.compare hd hh he) one_pos hd hh rd
    (q.chainReg rd) (fun _ _ => Set.mem_univ _) (fun _ => q.eq)
  rw [EReal.coe_zero, zero_add, EReal.coe_one, mul_one] at hg
  have hb : 0 ≤ (((2:ℝ)⁻¹ : ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
  have hc : (((2:ℝ)⁻¹ : ℝ) : EReal) * 2 = 1 := by
    have ht : ((2:ℝ) : EReal) = 2 := by simp [← one_add_one_eq_two]
    rw [← ht, ← EReal.coe_mul, inv_mul_cancel₀ (by norm_num), EReal.coe_one]
  simpa only [← mul_assoc, hc, one_mul] using mul_le_mul_of_nonneg_left hg hb

end OAI.NumberTheory.BSD.RADCOM.Deg
