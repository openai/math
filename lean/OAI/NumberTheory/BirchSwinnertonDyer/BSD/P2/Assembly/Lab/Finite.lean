module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pool


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly.Lab
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}
    (l : Lab p r)

open Score Real

variable (R : Register p) {A : Pole} {d : ℝ}

def unitScore (A : Pole) (d : ℝ) := ((R.depth A).scale d⁻¹).shift (-1)

lemma unit_bounds (ha : 0 < A) (hl : A.AtLevel R.F)
    (hd : 0 < d) (hw : d = p.W / A.width) :
    const (-1) ≤ unitScore R A d ∧ unitScore R A d ≤ 0 := by
  have h := R.depth_le ha hl
  rw [← hw] at h
  constructor
  · simpa [unitScore] using
      shift_mono (scale_mono d⁻¹ (R.depth_nonneg ha hl)) (le_refl (-1))
  · simpa [unitScore,scale_const (inv_pos.mpr hd).le,hd.ne'] using!
      shift_mono (scale_mono d⁻¹ h) (le_refl (-1))

lemma unit_level (ha : 0 < A) (hl : A.AtLevel R.F) (hd : 0 < d) (t) :
    (unitScore R A d).level t = R.cut (((t+1)*d)⁺ • A) := by
  simp [unitScore,level_scale _ (inv_pos.mpr hd),R.depth_level ha hl]

lemma test (a : Route) (n : ℕ) (ok : a.tint.Allowed (Set.Iic (l.reg n).F))
    (hd : 0 < d) (hw : d = p.W / a.target.pole.width)
    (x) (hx : exp x * d = 1) :
    Transport.TwinTest (l.reg n).loc a.sec
      (unitScore (l.reg n) a.target.pole d) (unitScore (l.reg n) (a.pool x) d) := by
  let R := l.reg n
  have hf : 0 < a.target.pole :=
    lt_of_le_of_ne a.target.pole_nonneg fun e => a.target.width_pos.ne
      (by rw [← e,Pole.width_zero])
  have hz := a.pool_pos x
  have hl := a.atLevel_target ok
  have hl' := a.pool_atLevel x ok
  obtain ⟨f₀,f₁⟩ := unit_bounds R hf hl hd hw
  refine ⟨⟨f₀,f₁,unit_bounds R hz hl' hd (by rwa [a.pool_width])⟩,
    fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · rw [unit_level R hf hl hd, unit_level R hz hl' hd,
      R.size_cut (smul_nonneg (posPart_nonneg _) hf.le) (hl.smul _),
      R.size_cut (smul_nonneg (posPart_nonneg _) hz.le) (hl'.smul _),
      Pole.width_smul,Pole.width_smul,a.pool_width]
  · rw [unit_level R hf hl hd]
    exact R.comp_cut (smul_nonneg (posPart_nonneg _) hf.le) (hl.smul _)
  · rw [unit_level R hf hl hd]
    exact l.cost_pin n (a.target.isPin_pole.smul _)
  · intro r s hr hrs hs
    have hlt := mul_lt_mul_of_pos_right (add_lt_add_left (neg_lt_neg hrs) 1) hd
    have hn : 0 ≤ (-s+1)*d := mul_nonneg (by linarith) hd.le
    rw [unit_level R hf hl hd,unit_level R hz hl' hd,
      posPart_of_nonneg hn, posPart_of_nonneg (hn.trans hlt.le)]
    rcases hn.eq_or_lt with e|ht
    · rw [← e,zero_smul,R.cut_zero]
      exact (l.tests n).le_of_le le_top
    rw [show s-r = exp x * ((-r+1)*d - (-s+1)*d) by linear_combination (r-s) * hx]
    refine ((l.tests n).period p.W_pos).digit a x ok ht hlt ?_
    rw [_root_.ite_eq_left rfl,mul_assoc,← (div_eq_iff a.target.width_pos.ne').mp hw.symm]
    exact mul_le_of_le_one_left p.W_pos.le (by linarith)

public lemma finite_pin (a : Route) :
    l.tr.Rec (fun n => (l.reg n).depth a.target.pole) := by
  let d := p.W / a.target.pole.width
  have hd : 0 < d := div_pos p.W_pos a.target.width_pos
  let x := log d⁻¹
  have hx : exp x * d = 1 := by rw [exp_log (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  have hz := l.anchor (a.pool_isAnchor x) (a.pool_pos x)
  have h : l.tr.Rec (fun n => unitScore (l.reg n) a.target.pole d) :=
    l.receives a.sec ((hz.scale d⁻¹).shift (-1))
      ((l.growsTint _).mono fun _ ok => l.test a _ ok hd rfl x hx)
  refine ((h.shift 1).scale d).congr (.of_forall fun n => ?_)
  ext t : 1
  simp [unitScore,level_scale _ hd,level_scale _ (inv_pos.mpr hd),hd.ne']

end BSD.P2.Assembly.Lab

end OAI.NumberTheory.BirchSwinnertonDyer
