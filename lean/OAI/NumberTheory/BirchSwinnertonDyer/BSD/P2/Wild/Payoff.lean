module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Light
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic

/-!
# Integrating literal depths and identifying local lengths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Wild

open _root_.CategoryTheory CategoryTheory H Realm Tape
open _root_.MeasureTheory MeasureTheory Filter Topology Set Displacement
open scoped ENNReal Pointwise

universe u
variable {F : Level} {A : Arith.{u}} [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]

namespace Light

variable {T} {C : Casting} (R : Light T C)

lemma show_sum (s : Finset (Place F)) (a : Place F → ℝ) :
    R.Shows (∑ w ∈ s, a w • coin A F w) (fun ω => ∑ w ∈ s, a w * C.e F w ω) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using R.zero
  | insert w s h ih =>
    simpa [h] using ((R.show_e F w).smul (a w)).add ih

private lemma distinct {v w : Place F} {ω} (h : 0 < C.e F w ω) (ne : v ≠ w) :
    C.e F v ω = 0 :=
  (C.e_nonneg ..).antisymm' (not_lt.mp fun k => (lt_min k h).ne' (C.e_disjoint ne ω))

lemma one_place (lit : C.Literal) (w : Place F) :
    ∀ᵐ ω ∂C.P, 0 < C.e F w ω →
      C.xi F ω = ENNReal.ofReal (C.e F w ω) • gamma F w := by
  filter_upwards [lit F] with ω e h
  rw [e]
  ext s i
  rw [Measure.sum_apply _ i,tsum_eq_single w (fun v ne => by simp [distinct h ne])]

end Light

/-- Existence of a simultaneous literal casting. -/
def TrueLight : Prop := ∃ C : Casting, Nonempty (Light T C) ∧ C.Literal

namespace TrueLight

variable {T} {f : F.Time → ℝ}

variable (l : TrueLight T)
include l

lemma depth_literal (i : Integrable f (gammaTotal F)) (nn : 0 ≤ f) :
    HasSum (fun w => (∫ x, f x ∂gamma F w) • coin A F w) (depth T f) := by
  obtain ⟨C,⟨R⟩,lit⟩ := l
  let a w := ∫ x, f x ∂gamma F w
  have le (s : Finset (Place F)) : ∑ w ∈ s, a w • coin A F w ≤ depth T f := by
    apply ((R.show_sum s a).order (R.show_depth i)).mpr
    filter_upwards [ae_all_iff.mpr fun w : s => Light.one_place lit w.val] with ω h
    by_cases ex : ∃ w ∈ s, 0 < C.e F w ω
    · obtain ⟨w,ws,pos⟩ := ex
      rw [Finset.sum_eq_single_of_mem w ws (fun v _ ne => by simp [Light.distinct pos ne]),
        h ⟨w,ws⟩ pos, integral_smul_measure, ENNReal.toReal_ofReal pos.le, smul_eq_mul,mul_comm]
    have z w (ws : w ∈ s) : C.e F w ω = 0 := (C.e_nonneg ..).antisymm'
      (not_lt.mp fun k => ex ⟨w,ws,k⟩)
    rw [Finset.sum_eq_zero fun w ws => by simp [z w ws]]
    exact integral_nonneg nn
  have e := (R.show_depth i).cost_eq.trans (C.integral_xi i)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have t := (hasSum_integral_gammaTotal F i).const_sub (∫ x, f x ∂gammaTotal F)
  rw [sub_self] at t
  refine t.congr fun s => ?_
  rw [dist_eq_norm_sub,norm_sub_rev,norm_eq_cost (sub_nonneg.mpr (le s))]
  simp [a,e,cost_coin,mul_comm]

lemma finite_depth (h : High f) :
    ∃ s : Finset (Place F), (∀ w ∉ s, (∫ x, f x ∂gamma F w) = 0) ∧
      depth T f = ∑ w ∈ s, (∫ x, f x ∂gamma F w) • coin A F w := by
  classical
  let fin : {w | ¬ f =ᵐ[gamma F w] 0}.Finite := eventually_ae_gamma_eq_zero F h.good.1
  have z w (hw : w ∉ fin.toFinset) : (∫ x, f x ∂gamma F w) = 0 :=
    integral_eq_zero_of_ae (by simpa using hw)
  exact ⟨_, z, (l.depth_literal h.integrable h.nonneg).unique
    (hasSum_sum_of_ne_finset_zero fun w hw => by simp [z w hw])⟩

lemma meet (h : High f) (w : Place F) (n : ℝ) :
    depth T f ⊓ n • coin A F w = min (∫ x, f x ∂gamma F w) n • coin A F w := by
  obtain ⟨s,z,e⟩ := l.finite_depth h
  obtain ⟨C,⟨R⟩,-⟩ := l
  let a v := ∫ x, f x ∂gamma F v
  rw [e]
  apply (((R.show_sum s a).inf ((R.show_e F w).smul n)).eq ((R.show_e F w).smul _)).mpr
  refine .of_forall fun ω => ?_
  dsimp only
  rcases (C.e_nonneg F w ω).eq_or_lt with eq|pos
  · rw [← eq,mul_zero,mul_zero]
    exact min_eq_right (Finset.sum_nonneg fun v _ =>
      mul_nonneg (integral_nonneg h.nonneg) (C.e_nonneg ..))
  rw [Finset.sum_eq_single w (fun v _ ne => by simp [Light.distinct pos ne])
    (fun ws => by simp [a,z w ws])]
  exact (monotone_mul_right_of_nonneg pos.le).map_min.symm

lemma selects (w : Place F) :
    Selects T (coin A F w) (ENNReal.ofReal (F.mass w) • gamma F w) := by
  refine ⟨coin_nonneg ..,
    Measure.le_sum (fun v => ENNReal.ofReal (F.mass v) • gamma F v) w,
    fun {f} h => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (∫ x, f x ∂gamma F w))] with n hn
  rw [integral_smul_measure, ENNReal.toReal_ofReal (F.mass_pos w).le,
    ← Nat.cast_smul_eq_nsmul ℝ,l.meet h,min_eq_left hn,map_smul,cost_coin,
    smul_eq_mul,smul_eq_mul,mul_comm]

open Rx

end TrueLight

open Rx

variable {D P Q R S : Rx} {d p q : Profile} {U V : Pole}
variable {w : ℝ} (v : Place F)

/-- Local-length defect (predicted zero). -/
def err (w : ℝ) (D P Q : Rx) : ℝ :=
  T.placeLen w D P Q v - P.localContact Q v

omit [H.Good A] [T.Good] [T.Detection] in
lemma err_symm (h : Square F w D P Q) :
    err T v w D P Q = err T v w D Q P := by
  rw [err,err,placeLen_comm,localContact_comm h.left h.right h.apart]

lemma err_add (h : Square F w D (P+R) Q) (hp : P.Reg F) (hr : R.Reg F) :
    err T v w D (P+R) Q = err T v w D P Q + err T v w (D+P) R Q := by
  unfold err
  rw [h.len_add T hp hr,localContact_add_left hp hr h.right h.apart]; ring

lemma err_right (h : Square F w D P (Q+R)) (hq : Q.Reg F) (hr : R.Reg F) :
    err T v w D P (Q+R) = err T v w D P Q + err T v w (D+Q) P R := by
  rw [err_symm T v h,err_add T v h.symm hq hr,
    err_symm T v (h.symm.first hq hr),err_symm T v (h.symm.second hq hr)]

/-- Four parts, seam increments first; priors gain only seams. -/
lemma err_four (h : Square F w D (P+R) (Q+S))
    (a : P.Reg F) (b : R.Reg F) (c : Q.Reg F) (e : S.Reg F) :
    err T v w D (P+R) (Q+S) =
      err T v w D P Q + err T v w (D+Q) P S +
      (err T v w (D+P) R Q + err T v w (D+P+Q) R S) := by
  rw [err_add T v h a b, err_right T v (h.first a b) c e,
    err_right T v (h.second a b) c e]

/-- Alternating formula stripping two parts of a prior. -/
lemma err_alternate (h : Square F w D (P+R) (Q+S))
    (a : P.Reg F) (b : R.Reg F) (c : Q.Reg F) (e : S.Reg F) :
    err T v w (D+P+Q) R S =
      err T v w D (P+R) (Q+S) - err T v w D P (Q+S) -
      err T v w D (P+R) Q + err T v w D P Q := by
  rw [err_four T v h a b c e, err_right T v (h.first a b) c e,
    err_add T v (h.symm.first c e).symm a b]
  ring

lemma err_pins (h : Square F w D (ofX U) (ofX V)) :
    err T v w D (ofX U) (ofX V) = 0 := by
  have z := le_antisymm ((h.len_le T v).trans_eq (by simp)) (placeLen_nonneg ..)
  simp [err,z,localContact_pin]

lemma err_both (h : Square F w (ofSeam d) (ofSeam p) (ofX U)) :
    err T v w (ofSeam d) (ofSeam p) (ofX U) = 0 :=
  sub_eq_zero.mpr (pin_length T h v)

lemma err_seams (l : TrueLight T) (h : Square F w (ofSeam d) (ofSeam p) (ofSeam q)) :
    err T v w (ofSeam d) (ofSeam p) (ofSeam q) = 0 := by
  rw [err, ← event_coin T h, (l.selects v).formula h, localContact_seam,
    bill, seamContact, ← integral_const_mul]
  refine sub_eq_zero.mpr (integral_congr_ae (.of_forall fun x => ?_))
  simp only [pred,view,potential,integral_smul_measure,integral_mul_const,
    ENNReal.toReal_ofReal (F.mass_pos v).le,smul_eq_mul]
  ring

lemma pieces (h : P.Reg F) :
    ∃ p U, P = ofSeam p + ofX U ∧ (ofSeam p).Reg F ∧ (ofX U).Reg F :=
  ⟨_, _, by apply Rx.ext <;> simp [h.y],.ofSeam h.reg,.ofX h.x h.pin h.level.x⟩

lemma err_mix (l : TrueLight T) (h : Square F w (ofSeam d) P Q) :
    err T v w (ofSeam d) P Q = 0 := by
  obtain ⟨p,U,rfl,a,b⟩ := pieces h.left
  obtain ⟨q,V,rfl,c,e⟩ := pieces h.right
  have x := (h.first a b).symm
  have y := (h.second a b).symm
  have k := (x.second c e).symm
  have t := (y.first c e)
  rw [err_four T v h a b c e, err_seams T v l (x.first c e).symm,
    err_pins T v (y.second c e).symm, err_symm T v t.symm]
  rw [← ofSeam_add] at k t
  rw [← ofSeam_add,← ofSeam_add,err_both T v k,err_both T v t]
  ring

lemma partition (h : Square F w D P Q) :
    ∃ d R S, D = ofSeam d + R + S ∧ R.Reg F ∧ S.Reg F ∧
      Square F w (ofSeam d) (R+P) (S+Q) := by
  classical
  let u := Pole.map₂ (fun p x => if p = 0 then 0 else x) (by simp) P.x D.x
  let t := Pole.map₂ (fun p x => if p = 0 then x else 0) (by simp) P.x D.x
  have hp := h.left
  have hd := h.prior
  have a : (ofX u).Reg F := .ofX
    (fun x => by simp only [u,Pole.map₂_apply]; split; exact le_rfl; exact hd.x x)
    (hp.pin.map₂ hd.pin _ _) (hp.level.x.map₂ hd.level.x _ _)
  have b : (ofX t).Reg F := .ofX
    (fun x => by simp only [t,Pole.map₂_apply]; split; exact hd.x x; exact le_rfl)
    (hp.pin.map₂ hd.pin _ _) (hp.level.x.map₂ hd.level.x _ _)
  have e : D = ofSeam D.seam + ofX u + ofX t := by
    apply Rx.ext <;> simp [hd.y]
    ext x
    by_cases g : P.x x = 0 <;> simp [u,t,g]
  refine ⟨_,_,_,e,a,b,.ofSeam hd.reg,a.add hp,b.add h.right,?_,?_⟩
  · refine le_antisymm ?_ (le_inf (a.add hp).nonneg (b.add h.right).nonneg)
    refine ⟨?_,?_,?_⟩
    · change (0+P.seam) ⊓ (0+Q.seam) ≤ 0
      simpa using (congrArg Rx.seam h.apart).le
    · intro x
      change min (u x + P.x x) (t x + Q.x x) ≤ 0
      have z : min (P.x x) (Q.x x) = 0 := congrArg (fun r => r.x x) h.apart
      by_cases g : P.x x = 0
      · simp [u,g]
      · have : Q.x x = 0 := by
          rcases min_choice (P.x x) (Q.x x) with c|c
          · exact False.elim (g (c.symm.trans z))
          · exact c.symm.trans z
        simp [t,g,this]
    · change (0+P.y) ⊓ (0+Q.y) ≤ 0
      simpa using (congrArg Rx.y h.apart).le
  · rw [← add_assoc,← add_assoc,add_right_comm _ P,← e]
    exact h.wide

theorem length (l : TrueLight T) (h : Square F w D P Q) :
    T.placeLen w D P Q v = P.localContact Q v := by
  obtain ⟨d,R,S,rfl,a,b,k⟩ := partition h
  have hp := h.left
  have hq := h.right
  refine sub_eq_zero.mp (show err T v w _ _ _ = 0 from ?_)
  rw [err_alternate T v k a hp b hq, err_mix T v l k, err_mix T v l (k.first a hp),
    err_mix T v l (k.symm.first b hq).symm, err_mix T v l ((k.first a hp).symm.first b hq).symm]
  ring


/-! ### Literal two-box payment -/

variable {X Y : Strip F} {h k : ℝ}

/-- A cover with the box payment at each place. -/
lemma box (hp : Cap F p h) (hq : Cap F q k)
    (x : On p X.set) (y : On q Y.set) (xy : Disjoint X.set Y.set) :
    ∃ f : F.Time → ℝ, High f ∧ Cover T F p q (depth T f) ∧
      ∀ v, (∫ x, f x ∂gamma F v) =
        (h+k) * Real.exp X.b * (gamma F v).real (X.set⁻¹ * Y.set) := by
  have g := Good.strip ((X.one_notMem_inv_mul Y).mpr xy)
  rw [Strip.set_mul,Strip.set_inv] at g
  have nn := g.high (mul_nonneg (add_nonneg hp.nn hq.nn) (Real.exp_pos X.b).le)
  refine ⟨_,nn,depth_upper T nn hp hq.reg X.compact x (fun _ ha => ha.1.2) ?_, fun v => ?_⟩
  · intro a ha b hb
    rw [indicator_of_mem (mul_mem_mul (inv_mem_inv.mpr ha) (y hb.ne'))]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hq.bound b)) (Real.exp_pos _).le
  · rw [integral_indicator g.meas,setIntegral_const,smul_eq_mul,mul_comm]

/-- The two-box tile bound after any prior profile.
Vertical shifts are literal. -/
theorem tile (l : TrueLight T)
    {d p q : Profile} {X Y : Strip F} {h k : ℝ} {V : Pole}
    (hd : d.Regular F) (hp : p.Regular F) (hq : q.Regular F)
    (hX : ∀ t, p.down F t ≠ 0 → t ∈ X.set)
    (hY : ∀ t, q.down F t ≠ 0 → t ∈ Y.set)
    (hh : ∀ t, p.down F t ≤ h) (hk : ∀ t, q.down F t ≤ k)
    (hXY : Disjoint X.set Y.set)
    (hV : 0 ≤ V) (pV : V.IsPin) (lV : V.AtLevel F)
    (rate : ∀ v, (h+k) * Real.exp X.b * (gamma F v).real (X.set⁻¹ * Y.set) ≤ V.down F v)
    (hw : (d+p+q).mu < w) :
    (A.depth V).onSub (sat (T.kernel w d)) ≤
      sat (T.kernel w (d+p)) ⊔ sat (T.kernel w (d+q)) := by
  obtain ⟨f,g,c,m⟩ := box T ⟨hp,hh⟩ ⟨hq,hk⟩ hX hY hXY
  have le : depth T f ≤ paper A V := by
    obtain ⟨s,-,e⟩ := l.finite_depth g
    rw [e]
    exact sum_coin_le_paper _ _ _ hV lV (fun v _ => (m v).trans_le (rate v))
  have h := (slide_anti _ le).trans (c hd hw)
  rwa [K_kernel,K_kernel,K_kernel,paper_orig hV pV,← orig_sup,orig_le] at h

end Wild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
