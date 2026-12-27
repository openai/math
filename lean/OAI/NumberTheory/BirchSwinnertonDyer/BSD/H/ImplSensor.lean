module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Newton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Table.Table

/-!
# Funding sensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Sensor
open PF Newton Filter Topology

variable {F : Type} [Field F] [NumberField F] [Places F] {A Λ : Type}
    (s : Sensor F A) (f : Λ → A) (p : Pose) (t : Temp)

abbrev watch : Obs F Λ := (⟨_, f, .ink s⟩, p)

/-- Endpoint and cash perturbations. Positive increases scores. -/
def tap (a : s.I → ℝ) (r : ℝ) (i : s.I) := p.size * (s.band i).a - r*a i

def back (b : s.I → ℝ) (r : ℝ) (i : s.I) := p.size * (s.band i).b - r*b i

def base := ∑ i, (s.band i).base t
def note (c r : ℝ) := -(p.size*s.base t) + r*(c/t)

def net (a b : s.I → ℝ) (r : ℝ) : Layout Point s.Pair :=
  (Layout.leg (p.atBase s.axis) (fun m => -wt (s.tap p a r) m / t)).prod
    (Layout.leg (p.atBase (-s.axis.val)) (fun n => -wt (s.back p b r) n / t))

def path (x : A → s.Pair → F) (a b : s.I → ℝ) (c r : ℝ) : Factor Point F Λ :=
  Factor.of (s.net p t a b r) (x ∘ f) * Factor.cash (s.note p t c r)

abbrev setBands (k : s.I → Band) : Sensor F A := {s with band := k}

lemma path_eq (k : s.I → Band) (a b : s.I → ℝ) (c r e : ℝ)
    (ha : ∀ i, s.tap p a r i = p.size * (k i).a)
    (hb : ∀ i, s.back p b r i = p.size * (k i).b)
    (he : s.note p t c r = -(p.size*∑ i, (k i).base t) + e) :
    Factor.record p.center f * s.path f p t s.plain a b c r =
      (s.setBands k).factor f p t * Factor.cash e := by
  rw [path,Sensor.factor,mul_assoc]
  congr 1
  simp only [setBands,Band.factor,Factor.of_mul_cash,Factor.prod_of]
  apply Factor.of_equiv (Equiv.arrowProdEquivProdArrow ..).symm
  · simp [net,Band.layout,forall_and,funext_iff]
    intros; exact and_congr forall_comm forall_comm
  · intro mn
    simp [net,Band.layout,wt,ha,hb,he,Finset.sum_add_distrib, Finset.mul_sum,
      div_mul_eq_mul_div, ← Finset.sum_div, add_assoc]
  · exact fun _ _ => rfl

lemma path_zero (a b) (c) :
    Factor.record p.center f * s.path f p t s.plain a b c 0 = s.factor f p t := by
  simpa [setBands] using s.path_eq f p t s.band a b c 0 0 (by simp [tap]) (by simp [back])
    (by simp [note,base])

variable [Finite Λ] {s f p t}

lemma Clean.equivalent {x a r} (h : s.Clean x (s.tap p a r)) (b : s.I → ℝ) (c : ℝ) :
    Equivalent t (s.path f p t s.plain a b c r) (s.path f p t x a b c r) := by
  intro _ _ _ _ hr
  rw [path,path,map_mul,map_mul]
  apply Factor.EqualRate.right
  apply Factor.Gauges.triangular (Newton.wf _ h.1)
  intro m
  obtain ⟨S,c,hc,e⟩ := h.2 m
  refine ⟨S,c,fun k hk => ⟨(hc k hk).1,?_⟩,fun l j => e (f l,j)⟩
  rw [← sub_div,neg_sub_neg]
  apply hr.scalar _ _ (div_nonneg (sub_nonneg.mpr (hc k hk).1.le) (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)]
  simpa using (hc k hk).2

variable (s f p t)

def leak (i : s.I) := arch (s.cert.v i)

def tapPay (δ : ℝ) (i : s.I) := s.fee i + (s.leak i + δ)

omit [Finite Λ] in
lemma penalty_arch (δ C) (m n) :
    arch (s.penalty δ C (m,n)) = wt (s.tapPay δ) m + wt (-s.fee) n + arch C := by
  let V i := s.cert.u i + (s.cert.v i + fun _ => δ)
  have e : s.penalty δ C (m,n) =
      (∑ i, (m i : ℝ) • V i) - (∑ i, (n i : ℝ) • s.cert.u i) + C := by
    funext
    simp [penalty,u,v,wt,Finset.sum_apply,V,mul_comm,mul_add]
  rw [e]
  simp [V, wt, tapPay,fee,leak,mul_add,mul_comm,sub_eq_add_neg]

omit [Finite Λ] in
lemma wt_direction (x a : s.I → ℝ) (r : ℝ) (m : s.M) :
    wt (fun i => x i - r*a i) m = wt x m - r*wt a m := by
  simp [wt,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

omit [Finite Λ] in
lemma ledger (D : s.Dye) (δ C)
    (h : ∀ x, Fits (D.val x) (s.penalty δ C) 1) :
    ∃ L : Ledger F Λ t, L.path = s.path f p t D.val (s.tapPay δ) (-s.fee) (arch C) := by
  refine ⟨{
    I := s.Pair
    entry := D.val ∘ f
    basic := D.basic.mono fun _ h l => h _
    L r := (s.net p t (s.tapPay δ) (-s.fee) r).shift (s.note p t (arch C) r)
    point _ := rfl
    pen := s.penalty δ C
    sep := ?_
    line := ?_
    fits l := h _
  }, funext fun _ => (Factor.of_mul_cash ..).symm⟩
  · intro σ
    unfold penalty
    simp only [sub_eq_add_neg]
    refine Format.ASep.add (Format.ASep.add ?_ ?_) (Format.ASep.const _)
    · exact Format.Local.asep (p:=p.atBase s.axis) fun _ _ h => congrArg _ (h.1 rfl)
    · exact Format.Local.asep (p:=p.atBase (-s.axis.val)) fun _ _ h => congrArg (fun x => -wt (s.u σ) x) (h.2 rfl)
  · rintro r ⟨m,n⟩
    rw [penalty_arch]
    simp only [Layout.shift_score,net,Layout.prod_score,Layout.leg_score]
    unfold note tap back
    rw [s.wt_direction (fun i => p.size * (s.band i).a),
        s.wt_direction (fun i => p.size * (s.band i).b)]
    simp
    ring

/-! Budgets in a fixed background -/

variable (W : Config F Λ)

abbrev mark := prePrice none (s.watch f p ::ₘ W) t

def Budget (a b : s.I → ℝ) (c x : ℝ) : Prop :=
  Pays (s.mark f p t W) x (fun r =>
    W.factor t * Factor.record p.center f * s.path f p t s.plain a b c r)

omit [Finite Λ] in
private lemma wt_mid (x a b : s.I → ℝ) (r : ℝ) (m : s.M) :
    -wt (fun i => x i - r*((a + b) i)) m / (t:ℝ) =
      (1-1/2)*(-wt (fun i => x i - 2*r*a i) m / (t:ℝ)) +
      (1/2)*(-wt (fun i => x i - 2*r*b i) m / (t:ℝ)) := by
  rw [s.wt_direction x (a+b), s.wt_direction x a, s.wt_direction x b]
  rw [show wt (a+b) m = wt a m + wt b m by simp [wt,add_mul,Finset.sum_add_distrib]]
  ring

variable {s f p t W}

lemma Budget.add {a b a' b' c c' x y}
    (h : s.Budget f p t W a b c x)
    (k : s.Budget f p t W a' b' c' y) :
    s.Budget f p t W (a+a') (b+b') (c+c') (x+y) := by
  refine Pays.add h k (fun r => ?_)
  refine .mul (.refl ..) (.mul (.of ?_ _) (.cash ?_))
  · refine .prod (.leg (Step.refl ..) ?_) (.leg (Step.refl ..) ?_)
    · exact s.wt_mid t (fun i => p.size * (s.band i).a) a a' r
    · exact s.wt_mid t (fun i => p.size * (s.band i).b) b b' r
  · unfold note; ring

variable (s f p t W) [Nonempty Λ]

lemma budget_constant (c : ℝ) :
    s.Budget f p t W 0 0 c (c/t) := by
  apply Pays.of_exact
  refine Eventually.of_forall fun r => ?_
  have h := s.path_eq f p t s.band 0 0 c r (r*(c/t)) (by simp [tap])
    (by simp [back]) rfl
  rw [mul_assoc,h, ← mul_assoc,Factor.price_mul_cash,EReal.coe_add]
  exact add_le_add (Obs.geo_eq (s.watch f p) W t).le le_rfl

variable {s f p t W}

lemma Budget.sum {J : Type*} {a b : J → s.I → ℝ} {x : J → ℝ}
    (h : ∀ j, s.Budget f p t W (a j) (b j) 0 (x j)) (R : Finset J) :
    s.Budget f p t W (∑ j ∈ R, a j) (∑ j ∈ R, b j) 0 (∑ j ∈ R, x j) := by
  classical
  induction R using Finset.induction_on with
  | empty => simpa using s.budget_constant f p t W 0
  | @insert j R hj ih => simpa [hj] using (h j).add ih

variable (s f p t W)

open Classical in
def single (i : s.I) (x : ℝ) (j : s.I) := if j = i then x else 0

omit [Finite Λ] [Nonempty Λ] in
lemma path_single (i : s.I) (x y r : ℝ) (b : Band)
    (ha : p.size*(s.band i).a - r*x = p.size*b.a)
    (hb : p.size*(s.band i).b - r*y = p.size*b.b) :
    Factor.record p.center f *
      s.path f p t s.plain (s.single i x) (s.single i y) 0 r =
      (s.patch i b).factor f p t *
        Factor.cash (p.size*(b.base t - (s.band i).base t)) := by
  classical
  refine s.path_eq _ _ _ (Function.update s.band i b) _ _ _ _ _ ?_ ?_ ?_
  · intro j
    rcases eq_or_ne j i with rfl | h
    · simpa [single,tap]
    · simp [single,tap,h]
  · intro j
    rcases eq_or_ne j i with rfl | h
    · simpa [single,back]
    · simp [single,back,h]
  have e : (∑ j, (Function.update s.band i b j).base t) - s.base t =
      b.base t - (s.band i).base t := by
    rw [base, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp
  rw [← e,note]; ring

lemma budget_tap (hp : 0 < (p.size:ℝ)) (i : s.I) (x : ℝ) (hx : 0 ≤ x) :
    s.Budget f p t W (s.single i x) (s.single i 0) 0 (x/(s.band i).a) := by
  intro D hd
  let w (r : ℝ) := r*x/p.size
  have tw : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    suffices Continuous w from by
      simpa [w,ContinuousWithinAt] using this.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
    unfold w; fun_prop
  have ha := (s.band i).pos
  have ta : Tendsto (fun r => (s.band i).a - w r) (𝓝[>] 0) (𝓝 (s.band i).a) := by
    simpa using tw.const_sub (s.band i).a
  filter_upwards [self_mem_nhdsWithin, ta.eventually (lt_mem_nhds ha),
      (tendsto_const_nhds.div ta ha.ne').eventually (gt_mem_nhds hd)] with r hr hpos hd
  change 0 < r at hr
  have hw : 0 ≤ w r := div_nonneg (mul_nonneg hr.le hx) hp.le
  let b : Band := ⟨_,_,hpos,(sub_le_self _ hw).trans_lt (s.band i).lt⟩
  have e : p.size*(s.band i).a - r*x = p.size*b.a := by
    change _ = _ * (_ - w r)
    unfold w
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  have h := s.allow_tap (Reader.geo t) f p i b hw rfl rfl (W.factor t)
  rw [loaded,loaded,PF.map_id,PF.map_id] at h
  rw [mul_assoc,s.path_single f p t i _ _ _ b e (by rw [mul_zero,sub_zero]),
    ← mul_assoc, Factor.price_mul_cash]
  have ep : (W.factor t * s.factor f p t).price (supply F).geo = s.mark f p t W :=
    Obs.geo_eq (s.watch f p) W t
  rw [ep] at h
  apply (add_le_add h le_rfl).trans
  rw [← EReal.coe_add, ← EReal.coe_add,EReal.coe_le_coe_iff,add_assoc]
  apply add_le_add le_rfl
  change x/b.a < D at hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd.le hr.le)
  unfold w
  exact le_of_eq (by field_simp [hp.ne',b.pos.ne']; ring)

abbrev tariff := (s.watch f p).current W t

def bid (d : Scheme F A → ℝ) (i : s.I) (x : ℝ) :=
  x * (if 0 ≤ x then s.actPlus d i else s.actMinus d i)

private lemma limit_bid {d : Scheme F A → ℝ} (h : s.Admissible d)
    (i : s.I) (x c : ℝ) (hc : 0 < c) :
    Tendsto (fun r => c * (s.resp d i (r*x/c) - d (.ink s)) / r)
      (𝓝[>] (0:ℝ)) (𝓝 (s.bid d i x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [bid]
  have ta : Tendsto (fun r => r*x/c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0))).mul_const x).div_const c)
  have ts : Tendsto (fun r => (s.resp d i (r*x/c)- d (.ink s))/(r*x/c)) (𝓝[>] (0:ℝ))
      (𝓝 (if 0 ≤ x then s.actPlus d i else s.actMinus d i)) := by
    split
    · refine (h.tendsto_actPlus i).comp (tendsto_nhdsWithin_iff.mpr ⟨ta, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_pos (mul_pos hr (by positivity)) hc
    · rename_i hneg
      refine (h.tendsto_actMinus i).comp (tendsto_nhdsWithin_iff.mpr ⟨ta, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr (lt_of_not_ge hneg)) hc
  apply (ts.const_mul x).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  field_simp

lemma budget_bid (hp : 0 < (p.size:ℝ)) (i : s.I) (x : ℝ) :
    s.Budget f p t W (s.single i x) (s.single i (-x)) 0
      (s.bid (s.tariff f p t W) i x) := by
  intro D hd
  have h := s.limit_bid ((s.watch f p).current_ok W t s) i x _ hp
  let w (r : ℝ) := r*x/p.size
  have tw : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    suffices Continuous w from by
      simpa [w,ContinuousWithinAt] using this.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
    unfold w; fun_prop
  filter_upwards [self_mem_nhdsWithin,tw (s.band i).interval_mem,h.eventually (gt_mem_nhds hd)]
    with r hr hw h
  change 0 < r at hr
  change w r ∈ (s.band i).interval at hw
  rw [mul_assoc,s.path_single f p t i _ _ r ((s.band i).grow (w r)) ?_ ?_,
    Band.base_grow _ _ hw,sub_self,mul_zero,Factor.cash_zero,mul_one]
  · change (W.factor t * ((s.grow i (w r)).watch f p).factor t).price _ ≤ _
    rw [Obs.geo_eq,EReal.coe_le_coe_iff]
    let P := (s.grow i (w r)).mark f p t W
    let Q := s.mark f p t W
    change (p.size:ℝ) * ((P-Q)/p.size - (Q-Q)/p.size) / r < D at h
    rw [sub_self, zero_div, sub_zero,mul_div_cancel₀ _ hp.ne',div_lt_iff₀' hr] at h
    exact (sub_le_iff_le_add'.mp h.le)
  · rw [Band.grow_a _ hw,mul_sub]
    unfold w; rw [mul_div_cancel₀ _ hp.ne']
  · rw [Band.grow_b _ hw,mul_add,mul_neg,sub_neg_eq_add]
    unfold w; rw [mul_div_cancel₀ _ hp.ne']

def doors := ∑ i, 1/(s.band i).a

lemma budget_main (hp : 0 < (p.size:ℝ)) (δ : ℝ) (hδ : 0 < δ) (c : ℝ) :
    s.Budget f p t W (s.tapPay δ) (-s.fee) c
      (s.charge (s.tariff f p t W) + δ*s.doors + c/t) := by
  classical
  have hv (i : s.I) : 0 ≤ s.leak i :=
    (arch_const 0).symm.trans_le (arch_mono fun _ => s.cert.nonneg i _)
  have h := ((Budget.sum (fun i => s.budget_bid f p t W hp i (s.fee i)) Finset.univ).add
      (Budget.sum (fun i => s.budget_tap f p t W hp i _ (add_nonneg (hv i) hδ.le)) Finset.univ)).add
        (s.budget_constant f p t W c)
  have e (a : s.I → ℝ) : (∑ i, s.single i (a i)) = a := by
    ext; simp [Finset.sum_apply,single]
  rw [e,e,e (fun i => -s.fee i), e (fun _ => 0), show (fun _ : s.I => (0:ℝ)) = 0 from rfl] at h
  simpa [tapPay,leak,doors,bid,Sensor.charge,slack,div_eq_mul_inv,add_mul,
    Finset.mul_sum,Finset.sum_add_distrib,add_assoc] using! h

lemma funded (hp : 0 < (p.size:ℝ)) (D : s.Dye)
    (hclean : ∀ᶠ w in 𝓝 (fun i => (p.size:ℝ)*(s.band i).a), s.Clean D.val w)
    (δ : ℝ) (hδ : 0 < δ) (C : IPlace F → ℝ)
    (h : ∀ x, Fits (D.val x) (s.penalty δ C) 1) :
    Funded t (s.factor f p t) (W.factor t) (s.mark f p t W)
      (s.charge (s.tariff f p t W) + δ*s.doors + arch C /t) := by
  obtain ⟨L,e⟩ := s.ledger f p t D δ C h
  let a := s.tapPay δ
  let b := -s.fee
  let c := arch C
  let Y := s.path f p t s.plain a b c
  have eq : ∀ᶠ r in 𝓝 (0:ℝ), Equivalent t (Y r) (L.path r) := by
    have ht : Tendsto (s.tap p a) (𝓝 (0:ℝ)) (𝓝 (fun i => (p.size:ℝ)*(s.band i).a)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      simpa [tap] using tendsto_const_nhds.sub ((tendsto_id (x:=𝓝 (0:ℝ))).mul_const (a i))
    rw [e]
    exact (ht.eventually hclean).mono fun r hr => Clean.equivalent hr b c
  rw [← s.path_zero f p t a b c, ← zero_add (_ + arch C / _)]
  apply Funded.mul
  · refine Funded.record _ _ ?_
    rw [mul_right_comm,mul_assoc,path_zero]
    exact ((s.watch f p).geo_eq W t).le
  · refine ⟨L, eq.self_of_nhds, ?_⟩
    apply Pays.of_le (s.budget_main f p t W hp δ hδ c)
    exact (eq.filter_mono nhdsWithin_le_nhds).mono fun r hr => (hr.geo _).ge

lemma eligible : (s.watch f p).Eligible := by
  obtain ⟨D⟩ := s.exists_dye
  obtain ⟨K,hK⟩ := eventually_atTop.mp D.clean
  refine Obs.eligible K ?_ p
  intro q hq hk W ε he
  have third : 0 < ε/3 := by positivity
  have lim : Tendsto (fun δ => δ*s.doors) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0))).mul_const s.doors
  obtain ⟨δ,hδ,hdoor⟩ := (eventually_mem_nhdsWithin.and (lim.eventually (gt_mem_nhds third))).exists
  change δ*s.doors < ε/3 at hdoor
  obtain ⟨C,h⟩ := D.cover δ hδ
  filter_upwards [(s.watch f q).charge_upper W (lt_add_of_pos_right _ third),
      ((tendsto_const_nhds (x:=arch C)).div_atTop uTemp_real).eventually (gt_mem_nhds third)]
    with t hf hc
  refine (s.funded f q t W hq D (hK _ hk) δ hδ C h).mono ?_
  let m := s.charge ((s.watch f q).tariff W)
  rw [Obs.charge, _root_.ite_eq_right (NNReal.coe_pos.mp hq).ne']
  change _ ≤ m + ε
  change s.charge (s.tariff f q t W) < m + ε/3 at hf
  change arch C / t < ε/3 at hc
  linarith only [hdoor,hf,hc]

end BSD.H.Sensor

namespace BSD.H

variable {F : Type} [Field F] [NumberField F] [Places F] {Λ : Type} [Finite Λ] [Nonempty Λ]

lemma Obs.valid_all (o : Obs F Λ) : o.Valid := by
  rcases o with ⟨⟨_,f,s|d⟩,p⟩
  · exact (s.eligible f p).valid
  · exact d.valid f p

theorem Config.cap_impl (W : Config F Λ) : W.Capped := W.capped_valid (fun o _ => o.valid_all)

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
