module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing

-- internal

/-!
# Polarization spanning lemma

Read in a screen basis: DeWitt pairing there becomes twice the dot product
of two-component readings. Thus the stereo pair gives orthogonal readings;
after subtraction the residual is pure gauge.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false

open ER

variable {g : Ten ℝ} {q : X 4} {v : Fin 2 → Ten ℝ}

-- begin internal

open ER.Raw
open scoped Matrix

private lemma orthogonal {c : ℝ} (hc : 0 < c) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j, 2 * (M i ⬝ᵥ M j) = if i = j then c else 0)
    (x : X 2) (hx : ∀ i, M i ⬝ᵥ x = 0) : x = 0 := by
  have hm : M * ((2/c) • M.transpose) = 1 := by
    rw [Matrix.mul_smul]
    ext i j
    change (2/c) * (M i ⬝ᵥ M j) = _
    rw [div_mul_eq_mul_div, hM, Matrix.one_apply]
    split
    · exact div_self hc.ne'
    · exact zero_div _
  rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.mp hm, ← Matrix.mulVec_mulVec,
    show M *ᵥ x = 0 from funext hx, Matrix.mulVec_zero]

private lemma twice (q w : X 4) :
    (2 : ℝ) • symMul q w = symMul q ((2 : ℝ) • w) := by
  apply ext_ten; intro i j
  change 2 * unpack (symMul q w) i j = _
  simp only [symMul, unpack_pack, Pi.smul_apply, smul_eq_mul]
  ring

-- end internal

/-- A stereo pair spans all Lorenz polarizations modulo pure gauges. -/
theorem Stereo.span (h : Stereo g q v) (hg : Temporal (unpack g))
    (hq : Raw.quad (invTen g) q = 0) (hne : q ≠ 0)
    {t : Ten ℝ} (ht : Raw.symC (invTen g) q t = 0) :
    ∃ (a : Fin 2 → ℝ) (b : X 4), t = (∑ i, a i • v i) + Raw.symMul q b := /-impl-/ by
  obtain ⟨hcst, hcst_pos, hpair⟩ := h.pair
  obtain ⟨h0, i, hi⟩ := null_spatial hg hq hne
  have he := gramScreen_screen hg hi
  have hn := timePartner_pair hq h0
  have hu := invTen_isInv_temporal hg
  let a i := deWitt (invTen g) (v i) t / hcst
  let r := t - (a 0 • v 0 + a 1 • v 1)
  have hr : symC (invTen g) q r = 0 := by
    have hc := symC_linear (invTen g) q
    simp only [r, hc.map_sub, hc.map_add, hc.map_smul, ht, h.lorenz, smul_zero, add_zero, sub_zero]
  have hz (i : Fin 2) : deWitt (invTen g) (v i) r = 0 := by
    have hw := deWitt_linear (invTen g) (v i)
    simp only [r, hw.map_sub, hw.map_add, hw.map_smul, smul_eq_mul, hpair]
    fin_cases i <;> simp [a, hcst_pos.ne']
  have hr' : readTT (gramScreen i g (X.tail q)) r = 0 := by
    refine orthogonal hcst_pos (Matrix.of fun k => readTT (gramScreen i g (X.tail q)) (v k))
      (fun k l => (deWitt_screen hu hn he (h.lorenz k) (h.lorenz l)).symm.trans (hpair k l))
      _ ?_
    intro k
    exact (mul_eq_zero.mp ((deWitt_screen hu hn he (h.lorenz k) hr).symm.trans (hz k))).resolve_left
      (by norm_num)
  have hj := gauge_of_read_zero hu hn he hr hr'
  rw [symJ, twice] at hj
  refine ⟨a, ?_⟩
  simp only [Fin.sum_univ_two]
  exact ⟨_, eq_add_of_sub_eq' hj⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
