module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.MaskKit
public import OAI.NumberTheory.Langlands.ED.Code.Masks

/-!
# The second pencil leg in theta ratios
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code
open scoped Ac

variable [Division] [TorsionData] [Phases]
  {d : Type} [Fintype d] {G : Ac.{0}} {T : Target G} {A : Diagram d G}

namespace Mask

variable [TorsionLaws] [PhaseLaws]

def sqFn := thetaBar 0 * thetaBar 0

omit [TorsionLaws] in
lemma sqFn_apply (x) : sqFn x = thetaFn x ^ 2 := by simp [sqFn, thetaBar, pow_two]

omit [Phases] [PhaseLaws] in
lemma X0 : thetaX 0 ≠ 0 :=
  (TorsionLaws.nonvanishing 0).resolve_left
    (not_not.mpr ((TorsionLaws.zero_iff 0).mpr period_zero))

lemma formula_unary [UnaryLaws] : ∃ (z : P) (a b : K0),
    ¬ Period z ∧ b ≠ 0 ∧ thetaX = a • sqFn + b • (thetaBar z * thetaBar (-z)) := by
  obtain ⟨z,hz⟩ : ∃ z, ¬Period z := ⟨_,not_period_half⟩
  let g := thetaBar z * thetaBar (-z)
  have hz' : ¬Period (-z) := fun h => hz (by simpa using h.neg)
  have hg x : g x = thetaFn (x + z) * thetaFn (x + -z) := by
    simp [g,thetaBar]
    field_simp [phase_ne]
  have g0 : g 0 ≠ 0 := by simp [hg,TorsionLaws.zero_iff,hz,hz']
  have sz : sqFn z ≠ 0 := by simp [sqFn_apply,TorsionLaws.zero_iff,hz]
  refine ⟨z,thetaX z / sqFn z,thetaX 0 / g 0,hz,div_ne_zero X0 g0,?_⟩
  let t : Fin 2 → P := ![0,z]
  have hi := (eval_injective_iff (d := 2) 0 (t := t) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t, hz, Ne.symm (mt red_eq_zero.mp hz)]) (by simp)).mpr
      (by simpa [t,Fin.sum_univ_two])
  refine congrArg Subtype.val (hi (a₁ := ⟨_, ?_⟩) (a₂ := ⟨_, ?_⟩) ?_)
  · rw [code_no_twist]
    exact TorsionLaws.thetaX_mem
  · refine (code 2 0).add_mem ((code 2 0).smul_mem _ ?_) ((code 2 0).smul_mem _ ?_)
    · rw [funext sqFn_apply, code_no_twist]
      simp_rw [pow_two]
      exact TorsionLaws.mul TorsionLaws.theta_mem TorsionLaws.theta_mem
    · change g ∈ _
      rw [funext hg]
      simpa using! code_add_mul (theta_shift z) (theta_shift (-z))
  · funext i
    simp only [eval_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change thetaX (t i) = _ * sqFn (t i) + _ * g (t i)
    have gz : g z = 0 := by simp [hg, TorsionLaws.zero_iff, period_zero]
    have s0 : sqFn 0 = 0 := by simp [sqFn_apply,TorsionLaws.zero_iff,period_zero]
    fin_cases i <;> simp [t,gz,s0,g0,sz]

variable [InfiniteLaws]

omit [PhaseLaws] in
private lemma split_one {z} (hz : ¬Period z) {r : ℚ} (hr : 3 < r)
    {f} (hf : f ∈ unary r) :
    ∃ g ∈ unary (r-2), ∃ h ∈ unary (r-1), f = sqFn*g + thetaBar z*h := by
  have ht : red 0 ≠ red z := by rw [map_zero]; exact Ne.symm (mt red_eq_zero.mp hz)
  obtain ⟨g,hg,h,hh,rfl⟩ := thetaBar_generate ht (by linarith) hf
  obtain ⟨g',hg',h',hh',rfl⟩ := thetaBar_generate ht (by linarith) hg
  refine ⟨g',by rwa [show r-2 = r-1-1 by ring],thetaBar 0*h' + h,
    (unary _).add_mem ?_ hh, by unfold sqFn; ring⟩
  simpa using unary_mul (thetaBar_mem 0) hh'

lemma split_unary [UnaryLaws] {r : ℚ} (hr : 4 < r) {f} (hf : f ∈ unary r) :
    ∃ g ∈ unary (r-2), ∃ h ∈ unary (r-2), f = sqFn*g + thetaX*h := by
  obtain ⟨z,a,b,hz,hb,h⟩ := formula_unary
  have hz' : ¬Period (-z) := fun h => hz (by simpa using h.neg)
  obtain ⟨g,hg,k,hk,rfl⟩ := split_one hz (by linarith) hf
  obtain ⟨g',hg',k',hk',rfl⟩ := split_one hz' (by linarith) hk
  rw [show r-1-1 = r-2 by ring] at hk'
  refine ⟨g + thetaBar z*g' - (a/b) • k', (unary _).sub_mem
    ((unary _).add_mem hg ?_) ((unary _).smul_mem _ hk'), _, (unary _).smul_mem b⁻¹ hk', ?_⟩
  · convert unary_mul (thetaBar_mem z) hg' using 2
    ring
  rw [h]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring


def charS (p : d → P) := thetaAlong p 0 * thetaAlong p 0

def charT (p : d → P) (x : d → P) := thetaX (p ⬝ᵥ x)

section
omit [InfiniteLaws]

lemma evalS (W : Width d) (p) : arEval (Division.sqS W p) = charS p := by
  rw [Division.sqS, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
    TorsionLaws.eval_id, mul_one]
  funext x
  rw [TorsionLaws.eval_pull,TorsionLaws.eval_s]
  exact (sqFn_apply _).symm

omit [Phases] [PhaseLaws] in
lemma evalT (W : Width d) (p) : arEval (Division.sqT W p) = charT p := by
  rw [Division.sqT, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
    TorsionLaws.eval_id, mul_one]
  funext x
  rw [TorsionLaws.eval_pull,TorsionLaws.eval_t]
  rfl

lemma memS (p : d → P) : charS p ∈ gamma (twice p) := by
  rw [← evalS 0 p]
  simpa using arEval_mem (Division.sqS 0 p)

omit [Phases] [PhaseLaws] in
lemma memT (p : d → P) : charT p ∈ gamma (twice p) := by
  rw [← evalT 0 p]
  simpa using arEval_mem (Division.sqT 0 p)

lemma actS (A : Diagram d G) (W p) : i₀ A W p = A.act W _ (charS p) := by
  rw [← evalS W, A.act_arEval]
  rfl

omit [Phases] [PhaseLaws] in
lemma actT (A : Diagram d G) (W p) : i₁ A W p = A.act W _ (charT p) := by
  rw [← evalT W, A.act_arEval]
  rfl

end

lemma iso (h : IsPencil T Set.univ A) {p} (hd : Denominators A p) (W) :
    (i₀ A W p).IsIso := by
  have e : W + twice p - (W + Width.sq p) = Width.sq p := by
    rw [twice, two_smul ℚ]
    abel
  rw [actS, charS, h.act_mul (V := W + Width.sq p)
    (by rw [add_sub_cancel_left]; exact thetaAlong_mem ..)
    (by rw [e]; exact thetaAlong_mem ..)]
  exact (hd W).seq (hd.iso e)

lemma formula {z} {a b : K0}
    (he : thetaX = a • sqFn + b • (thetaBar z * thetaBar (-z)))
    (h : IsPencil T Set.univ A) {p} (hd : Denominators A p) (W) :
    i₀ A W p ≫ₐ legPoly T A p z a b _ = i₁ A W p ∧
    legPoly T A p z a b W ≫ₐ i₀ A W p = i₁ A W p := by
  have e (c : K0) : i₀ A W p ≫ₐ T.scalar c _ = T.scalar c _ ≫ₐ i₀ A W p := by
    rw [actS, ← h.act_smul_right, h.act_smul_left]
  have e' (t : P) : i₀ A W p ≫ₐ ratio A p t _ = ratio A p t W ≫ₐ i₀ A W p :=
    ratio_natural h hd t (Set.mem_univ _) (Set.mem_univ _) _
  suffices legPoly T A p z a b W ≫ₐ i₀ A W p = i₁ A W p by
    refine ⟨?_, this⟩
    rw [← this]
    rw [legPoly,legPoly, Mor.add_seq, Mor.seq_add, e,
      ← Mor.seq_assoc, e, Mor.seq_assoc,
      ← Mor.seq_assoc (i₀ ..), e', Mor.seq_assoc, e', Mor.seq_assoc, Mor.seq_assoc]
  have m t : thetaAlong p t ∈ gamma (W+twice p-W-Width.sq p) := by
    rw [add_sub_cancel_left,twice,two_smul ℚ,add_sub_cancel_right]
    exact thetaAlong_mem ..
  have ee : charT p = a • charS p + b • (thetaAlong p (-z) * thetaAlong p z) := by
    rw [mul_comm]
    funext x
    exact congrFun he _
  rw [legPoly, actS, actT, ee, h.act_add, h.act_smul_left, h.act_smul_left,
    Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, ratio_pull h hd z (m _),
    mul_comm (thetaAlong p (-z)), ratio_pull h hd (-z) (m _)]
  rfl

end Mask
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
