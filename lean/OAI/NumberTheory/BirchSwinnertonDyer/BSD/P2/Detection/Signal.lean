module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Router.Router
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open Real Finset Filter
open BSD.H.Mat

namespace BSD.P2.Detection
open Collision

/-- Cost parameters. `d` and `e` are (different) target depths.
`w` the residue budget varying with the pair of nodes. -/
structure BudgetPlan (F : Level) (I : Type*) where
  d : Pole
  e : Pole
  w : I → I → Pole
  d_eff : Effective F d
  e_eff : Effective F e
  w_eff (i j) : Effective F (w i j)
  w_sep (i j) : e ⊓ w i j = 0

variable {F : Level} {I : Type*} (p : BudgetPlan F I)

/-- Signal and approximate factorization. -/
structure Signal (b : ℕ) where
  r : Rate
  C : I → I → Box r
  L : I → Fin b → Box r
  R : I → Fin b → Box r
  err : Pole
  err_eff : Effective F err
  sep : p.e ⊓ err = 0
  diag (i) : C i i = 1
  off {i j} : i ≠ j → Budget F (p.w i j - p.d) (C i j)
  left (i c) : Budget F err (L i c)
  right (j c) : Budget F err (R j c)
  residue (i j) :
    Budget F (p.w i j + (err+err) - p.e) (C i j - ∑ c, R j c * L i c)

/-- Numerical conditions used to get the signal. -/
structure Resources (b : ℕ) where
  rate : ℝ
  pos : 0 < rate
  l : ℕ
  x : I → F
  far (i) (v : AbsPlace) (h : v.IsArch) :
    2 ≤ v.abs ↑(1 + -x i)
  expense {i j} (h : i ≠ j) (v : AbsPlace) :
    ∃ t, v.abs ↑(1 + (x i + -x j)) = exp t ∧ (v.IsArch → 2 ≤ exp t) ∧
      rate * (|t| - l*t + (1 + 2*l)*Pole.H (.inl v)) ≤ (p.w i j - p.d) (.inl v)
  close (v : AbsPlace) (h : 0 < p.e (.inl v)) :
    ¬ v.IsArch ∧ ∃ s, 0 < s ∧
      (∀ i, v.abs (x i) ≤ exp (-s)) ∧ p.e (.inl v) ≤ rate*((b-1)*s)

end BSD.P2.Detection
end

/-! ## Proof via the router -/

noncomputable section
open Real Finset Filter
open BSD.H.Mat

namespace BSD.P2.Detection
open Collision
variable {F : Level} {I : Type*} {p : BudgetPlan F I} {b : ℕ}

namespace Resources

variable (s : Resources p b)

def av (F : Level) (v : AbsPlace) : Gauge F where
  av := v.abs.comp F.toIntermediateField.val.toRingHom.injective
  H := Pole.H (.inl v)
  cases := by rw [Pole.H_inl]; split <;> simp
  ultra := by
    intro h a b
    apply v.nonarch (by intro h'; rw [Pole.H_inl,_root_.ite_eq_left h'] at h; exact one_ne_zero h)

def r : Rate where
  dim n := ⌈s.rate * (n+1)⌉₊
  pos n := Nat.ceil_pos.mpr (mul_pos s.pos (by positivity))
  poly := ⟨⌈s.rate⌉₊, 1, fun n => by
    rw [pow_one]
    apply Nat.ceil_le.mpr; push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)⟩

lemma pointwise (w ε : ℝ) (hε : 0 < ε) (σ : Speed) :
    ∀ᶠ n in σ.scale.f, exp (s.r.dim n * (w/s.rate)) ≤ σ.scale.rad n (w+ε) := by
  let c := w/s.rate
  filter_upwards [σ.scale.s_top.eventually (eventually_ge_atTop (c/ε))] with n hn
  change c/ε ≤ ↑(n+1 : ℕ) at hn
  push_cast at hn
  change exp (s.r.dim n * c) ≤ exp (↑(n+1 : ℕ) * (w+ε))
  rw [exp_le_exp]; push_cast
  have h : (s.rate * (n+1))*c = (n+1)*w := by
    rw [mul_comm s.rate,mul_assoc,mul_div_cancel₀ _ s.pos.ne']
  rcases le_total c 0 with hc|hc
  · exact (mul_le_mul_of_nonpos_right (Nat.le_ceil _) hc).trans
      (h.le.trans (by gcongr; exact le_add_of_nonneg_right hε.le))
  · apply (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg s.pos.le (by positivity))).le hc).trans
    rw [add_one_mul,h,mul_add]
    exact add_le_add le_rfl ((div_le_iff₀ hε).mp hn)

def coe (k : ℕ) : Router.Sq k F →+* Router.Sq k Qbar :=
  F.toIntermediateField.val.toRingHom.mapMatrix

lemma budget (q : Pole) (M : ∀ n, Router.Sq (s.r.dim n) F)
    (h : ∀ n v j i, (av F v).av (M n j i) ≤ exp (s.r.dim n * (q (.inl v) / s.rate))) :
    Budget (r := s.r) F q (fun n => coe _ (M n)) := by
  intro σ
  refine ⟨Eventually.of_forall (fun n i => (M n i.1 i.2).property), ?_, ?_⟩
  · intro v ε hε
    filter_upwards [s.pointwise (q (.inl v)) ε hε σ] with n hn i
    exact (h n v i.1 i.2).trans hn
  · refine ⟨q.finite_baseSupport.toFinset, Eventually.of_forall (fun n i v hv => ?_)⟩
    have hz : q (.inl v) = 0 := by
      by_contra hz; exact hv ((Set.Finite.mem_toFinset _).mpr (Pole.mem_baseSupport hz))
    exact (h n v i.1 i.2).trans (by simp [hz])

lemma high (F : Level) (v : AbsPlace) {r : ℝ} (h : v.IsArch → 2 ≤ r) (hv : (av F v).H = 1) :
    2 ≤ r ∧ ∃ σ : F →+* ℂ, ∀ x, (av F v).av x = ‖σ x‖ := by
  have ha : v.IsArch := by
    by_contra ha
    simp [av,Pole.H_inl,ha] at hv
  obtain ⟨w,hw⟩ := ha.res F
  refine ⟨h ha,w.toInfinite.embedding, fun x => ?_⟩
  change v.abs x = _
  rw [v.abs_coe,hw,NumberField.InfinitePlace.norm_embedding_eq]
  exact w.norm_eq _

def C (i j : I) : Box s.r :=
  fun n => coe _ (Router.reply _ (s.l*s.r.dim n) (s.x i + -s.x j))

lemma diag (i : I) : s.C i i = 1 := by funext n; simp [C]

lemma off {i j : I} (hij : i ≠ j) : Budget F (p.w i j - p.d) (s.C i j) := by
  unfold C
  refine s.budget _ _ fun n v i' j' => ?_
  obtain ⟨t,ht,ha,h⟩ := s.expense hij v
  rw [Router.reply,Matrix.of_apply]
  apply (Router.lift_bound (av F v) (t := t) ht (high F v ha) j'.isLt i').trans
  rw [exp_le_exp, Nat.cast_mul]
  change _ + _ * Pole.H (.inl v) ≤ _
  apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' s.pos).mpr h) (Nat.cast_nonneg _)).trans'
  exact le_of_eq (by rw [← posPart_add_negPart]; ring)

def log (i : I) := Pole.growth ↑(1 + -s.x i)

lemma exp_log (i) (v : AbsPlace) :
    (av F v).av (1 + -s.x i) = exp (s.log i (.inl v)) := by
  obtain ⟨u,h⟩ := AbsPlace.surjective_base (.infinite ratInf)
  have pos := (by norm_num : (0:ℝ) < 2).trans_le (s.far i u h)
  rw [log,Pole.growth_inl,Real.exp_log (v.abs.pos_iff.mpr (u.abs.pos_iff.mp pos))]
  rfl

def L (i : I) (c : Fin b) : Box s.r :=
  fun _ => coe _ (Router.exitMat _ (s.x i) c)

def R (j : I) (c : Fin b) : Box s.r :=
  fun n => coe _ (Router.branch _ (s.l*s.r.dim n) (-s.x j) c)

def leftFee (i : I) : Pole :=
  (b:ℝ) • ((s.log i)⁺ + (3:ℝ) • Pole.H)

def rightFee (i : I) : Pole :=
  (s.log i)⁺ - (s.l:ℝ) • s.log i + (b:ℝ) • (s.log i)⁻ + (1 + 2*(s.l:ℝ)) • Pole.H

lemma left_local (i c) : Budget F (s.rate • s.leftFee i) (s.L i c) := by
  unfold L
  refine s.budget _ _ fun n v i' j' => ?_
  have h := Router.y_bound _ (s.exp_log i v)
  rw [AbsoluteValue.map_neg] at h
  apply (Router.exit_bound _ h (add_nonneg (posPart_nonneg _) (av F v).H_nn) c j' i').trans
  simp only [exp_le_exp,leftFee,Pole.smul_apply,Pole.posPart_apply,Pole.add_apply,
    mul_div_cancel_left₀ _ s.pos.ne',av]
  exact le_of_eq (by ring)

lemma right_local (j c) : Budget F (s.rate • s.rightFee j) (s.R j c) := by
  unfold R
  refine s.budget _ _ fun n v i' j' => ?_
  have h : v.IsArch → 2 ≤ exp (s.log j (.inl v)) := by rw [← s.exp_log]; exact s.far j v
  rw [Router.branch,Matrix.of_apply]
  apply (Router.lift_bound _ (s.exp_log j v) (high F v h) (Router.slot_lt c j') i').trans
  simp only [exp_le_exp,rightFee,Pole.smul_apply,Pole.posPart_apply,Pole.add_apply,Pole.sub_apply,
    Pole.negPart_apply,Nat.cast_mul,mul_div_cancel_left₀ _ s.pos.ne',av]
  exact le_of_eq (by ring)

def fee (i) := s.rate • (s.leftFee i ⊔ s.rightFee i)⁺

lemma fee_eff (i) : Effective F (s.fee i) := by
  have h : (s.log i).Valid F := ⟨Pole.isPin_growth _,Pole.growth_atLevel _⟩
  have hp := h.sup .zero
  have hn := h.neg.sup .zero
  exact (Effective.posPart
    (((hp.add (Pole.Valid.H.smul _)).smul _).sup
      (((hp.sub (h.smul _)).add (hn.smul _)).add (Pole.Valid.H.smul _)))).smul s.pos.le

variable [Fintype I]

def err := ∑ i, s.fee i

lemma eff : Effective F s.err :=
  sum_induction _ _ (fun _ _ => Effective.add) .zero (fun i _ => s.fee_eff i)

lemma le_err (i) : s.fee i ≤ s.err :=
  single_le_sum (fun j _ => (s.fee_eff j).nonneg) (mem_univ i)

lemma left (i c) : Budget F s.err (s.L i c) :=
  (s.left_local i c).mono ((smul_le_smul_of_nonneg_left
    ((le_posPart _).trans' le_sup_left) s.pos.le).trans (s.le_err i))

lemma right (i c) : Budget F s.err (s.R i c) :=
  (s.right_local i c).mono ((smul_le_smul_of_nonneg_left
    ((le_posPart _).trans' le_sup_right) s.pos.le).trans (s.le_err i))

lemma err_zero (v : AbsPlace) (h : 0 < p.e (.inl v)) :
    s.err (.inl v) = 0 := by
  obtain ⟨ha,d,hd,hx,-⟩ := s.close v h
  rw [err,Pole.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  have ht : s.log i (.inl v) = 0 := by
    rw [log,Pole.growth_inl]; push_cast
    rw [(AbsPlace.nonarch ha).add_eq_left_of_lt v.abs.map_neg,map_one,Real.log_one]
    rw [AbsoluteValue.map_neg,map_one]
    exact (hx i).trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  simp [fee,leftFee,rightFee,Pole.H_inl,ha,ht]

lemma residue (i j) :
    Budget F (p.w i j + (s.err+s.err) - p.e) (s.C i j - ∑ c, s.R j c * s.L i c) := by
  have hw := (p.w_eff i j).nonneg
  have he := add_nonneg s.eff.nonneg s.eff.nonneg
  have hC : Budget F (p.w i j) (s.C i j) := by
    by_cases h : i = j
    · subst i; rw [s.diag]; exact Budget.one.mono hw
    · exact (s.off h).mono (sub_le_self _ p.d_eff.nonneg)
  have hb : Budget F (p.w i j + (s.err+s.err)) (s.C i j - ∑ c, s.R j c * s.L i c) := by
    rw [sub_eq_add_neg]
    apply (hC.mono (le_add_of_nonneg_right he)).add
    apply Budget.neg; refine Budget.mono ?_ (le_add_of_nonneg_left hw)
    exact sum_induction _ _ (fun _ _ => Budget.add) Budget.zero
      (fun c _ => (s.right j c).mul (s.left i c))
  intro σ
  refine ⟨(hb σ).mem, ?_, (hb σ).outside⟩
  intro v ε hε
  rcases (p.e_eff.nonneg (.inl v)).eq_or_lt with h|h
  · change 0 = _ at h
    rw [Pole.sub_apply,← h,sub_zero]
    exact (hb σ).point v ε hε
  obtain ⟨ht,d,hd,hx,he'⟩ := s.close v h
  filter_upwards [s.pointwise ((p.w i j+(s.err+s.err)-p.e) (.inl v)) ε hε σ] with n hn a
  apply hn.trans'
  have hu : (s.C i j - ∑ c, s.R j c * s.L i c) n =
      coe _ (Router.residue _ (s.l*s.r.dim n) b (-s.x j) (s.x i)) := by
    simp [Finset.sum_apply,C,R,L, Router.residue]
  rw [hu]
  change (av F v).av (Router.residue _ (s.l*s.r.dim n) b (-s.x j) (s.x i) a.1 a.2) ≤ _
  have h0 : (av F v).H = 0 := by simp [av,Pole.H_inl,ht]
  apply (Router.residue_bound (av F v) h0 hd
    (by rw [AbsoluteValue.map_neg]; exact hx j) (hx i) a.1 a.2).trans
  rw [exp_le_exp, show -(((b:ℝ)*s.r.dim n-s.r.dim n)*d) =
    (s.r.dim n:ℝ)*(-(((b:ℝ)-1)*d)) by ring, Pole.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [le_div_iff₀' s.pos,mul_neg]
  exact (neg_le_neg he').trans (le_add_of_nonneg_left (add_nonneg hw he (.inl v)))


include s in
public theorem exists_signal : Nonempty (Signal p b) := by
  refine ⟨⟨_,_,_,_,_,s.eff, ?_, s.diag, s.off, s.left, s.right,s.residue⟩⟩
  refine le_antisymm ?_ (le_inf p.e_eff.nonneg s.eff.nonneg)
  rintro (v|z)
  · rcases le_or_gt (p.e (.inl v)) 0 with h|h
    · exact min_le_of_left_le h
    · exact min_le_of_right_le (s.err_zero _ h).le
  · exact min_le_of_left_le (p.e_eff.valid.1 z).le

end Resources

end BSD.P2.Detection

end
end OAI.NumberTheory.BirchSwinnertonDyer
