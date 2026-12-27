module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stage.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.SiteMap.Mellin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix

/-!
# Closure properties and consequences of the local conditions for generation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter Topology Row H2
open BSD.P2.Count (Scale)
open scoped NumberField
open CategoryTheory MonoidalCategory

variable {F : Type} [Field F] [NumberField F] [Places F] {v : FPlace F}
  {m : Menu Tick} {σ : Scale} {s : Finset (FPlace F)} {X Y : m.rig (𝓞 F)}
  {x x' : Trail σ s X} {y : Trail σ s Y}

lemma vol_ray {Z : Type*} [Lattice Z] [Shifted Z] [MetricSpace Z]
    [Loose Z] [Zero Z] [Based Z] [CAT.CAT0 Z] {p : ℝ → Z} {a : ℝ}
    (h : CAT.Ray p a) (e : p 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    vol (p t) = t * vol (p 1) := by
  have f {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
      vol (p r) = r/s * vol (p s) := by
    have l := CAT.in_div hr hs
    rw [(h.radial_div hr hs).eq_mix l, vol_mix l,e,vol_zero,mul_zero,zero_add]
  rcases le_total t 1 with l|l
  · rw [f ht l, div_one]
  · rw [f zero_le_one l]
    have : 0 < t := by linarith
    field_simp

namespace Trail.Straight

lemma congr (h : x.Straight) (e : x.Agree x') : x'.Straight := by
  filter_upwards [h,e] with n h e
  obtain ⟨b,h⟩ := h
  refine ⟨b, fun v r => ?_⟩
  obtain ⟨o,k,w⟩ := h v r
  specialize e v r
  rw [← e 1 zero_le_one, ← e 0 le_rfl]
  refine ⟨o, fun p q hp hq => ?_, w⟩
  rw [← e p hp, ← e q hq, k hp hq]

lemma tensor (h : x.Straight) (k : y.Straight) : (x.tensor y).Straight := by
  unfold Trail.tensor
  filter_upwards [h,k] with n h k
  obtain ⟨b,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨b+d, fun v r => ?_⟩
  obtain ⟨o,h,w⟩ := h v r
  obtain ⟨o',k,w'⟩ := k v r
  refine ⟨by rw [o,o',Raw.ten_zero_zero], fun p q hp hq => ?_, by rw [Raw.vol_ten,w,w']⟩
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  dsimp only
  rw [Stage.dist_ten_sq, mul_pow, sq_abs,
    ← Raw.ten_zero_zero _ X Y, Stage.dist_ten_sq,
    vol_zero, vol_zero,
    vol_ray h o hp, vol_ray h o hq, vol_ray k o' hp, vol_ray k o' hq,
    h hp hq, k hp hq, mul_pow, mul_pow, sq_abs]
  ring

lemma sym (h : x.Straight) (e : X ≅ Y) : (x.sym e).Straight := by
  unfold Trail.sym
  filter_upwards [h] with n h
  obtain ⟨b,h⟩ := h
  refine ⟨b, fun v r => ?_⟩
  obtain ⟨o,h,w⟩ := h v r
  refine ⟨by rw [o,Raw.act_zero], fun p q hp hq => ?_, by rw [Raw.vol_act,w]⟩
  dsimp only
  rw [← Raw.act_zero _ e, Device.dist_act, Device.dist_act, h hp hq]

lemma dil (h : x.Straight) {c : ℝ} (hc : 0 ≤ c) : (x.dil c).Straight := by
  unfold Trail.dil
  filter_upwards [h] with n h
  obtain ⟨b,h⟩ := h
  refine ⟨c*b, fun v r => ?_⟩
  obtain ⟨o,h,w⟩ := h v r
  rw [mul_one,mul_zero]
  refine ⟨o, fun p q hp hq => ?_, by rw [vol_ray h o hc,w]⟩
  dsimp only
  have e := h.dist_zero hc
  rw [o,dist_comm] at e
  rw [h (mul_nonneg hc hp) (mul_nonneg hc hq), e, ← mul_sub, abs_mul, abs_of_nonneg hc]
  ring

lemma basis {A} (e : Coords X.shape A (𝓞 F)) (f : Score A) :
    (Trail.basis σ s X e f).Straight := by
  unfold Trail.basis
  refine Eventually.of_forall fun n =>
    ⟨limUnder (tickAt n) (fun i => (∑ b, f i b) / A.card i), fun v r => ?_⟩
  let z : Site v.val := ⟨n,r⟩
  dsimp only
  rw [one_smul,zero_smul]
  refine ⟨Stage.basis_zero .., fun p q _ _ => Stage.dist_basis_smul .., Eq.symm ?_⟩
  have eu : Ultrafilter.map Draw.toTick z.u = tickAt n := Ultrafilter.eq_of_le z.tick
  apply Tendsto.limUnder_eq
  rw [← eu,Ultrafilter.coe_map,tendsto_map'_iff]
  exact Stage.vol_basis (z.atlas σ m) X e f

end Trail.Straight

variable {b : Wagon s X.shape} {c : Wagon s Y.shape}

def Wagon.tensor {A B} (b : Wagon s A) (c : Wagon s B) : Wagon s (A*B) :=
  fun t v => (b t v).tensor (c t v)

def Wagon.dil {A} (b : Wagon s A) (c : ℝ) : Wagon s A :=
  fun t v => b (c*t) v

def Wagon.act {A B} (b : Wagon s A) (e : Mat B A (𝓞 F)) : Wagon s B :=
  fun t v => (b t v).act (Mat.map (coeff v.val) e)

def Wagon.chart (σ : Scale) (s : Finset (FPlace F)) {A B}
    (e : Coords A B (𝓞 F)) (f : Score B) : Wagon s A :=
  fun t v i => Factor.of (.leg 0 (fun d => U σ i.toShot * (t * f i d)))
    (Mat.map (coeff v.val) e.mat i)

variable {z : Site v}

abbrev Site.left (z : Site v) (σ : Scale) (X : m.rig (𝓞 F))
    (b : Scroll X.shape (CPlus v.p)) : (z.siteMap σ).RowType X :=
  fun i => b i.toTick

lemma Site.chart (z : Site v) {s : Finset (FPlace F)} (h : v ∈ s) (t : ℝ)
    {A} (e : Coords X.shape A (𝓞 F)) (f : Score A) :
    z.left σ X (Wagon.chart σ s e f t ⟨v,h⟩) =
      (z.siteMap σ).table e (t • f) := rfl

lemma Site.moment (z : Site v) {y x x' : (z.siteMap σ).RowType X}
    (h : (z.siteMap σ).Pair y x) (h' : (z.siteMap σ).Aligned x') {d : ℝ} (hd : 0 < d) :
    ∃ p : ℝ, (z.siteMap σ).quote y x' d = p ∧
      Moment ((z.atlas σ m).eval X x) ((z.atlas σ m).eval X x') d p :=
  let A := z.atlas σ m
  ⟨_, (A.coe_quote X h h' hd).symm, A.integrable_exp X h h' hd, (A.exp_quote X h h' hd).symm⟩

namespace RealizesAt

variable {u : Scroll X.shape (CPlus v.p)} {w : (z.atlas σ m).geo.pt X} {d r : ℝ}

lemma moments (h : RealizesAt σ X z u w d r) (hd : 0 < d) :
    (∃ p, Moment w 0 d p ∧ p ≤ r) ∧ ∃ p, Moment 0 w d p ∧ p ≤ r := by
  obtain ⟨x,h,rfl,h1,h2⟩ := h
  have o := (z.atlas σ m).pair_origin X
  obtain ⟨p,e,mp⟩ := z.moment h o.aligned hd
  obtain ⟨q,k,mq⟩ := z.moment o h.aligned hd
  rw [Stage.eval_origin] at mp mq
  exact ⟨⟨p,mp,EReal.coe_le_coe_iff.mp (le_trans e.symm.le h1)⟩,
    ⟨q,mq,EReal.coe_le_coe_iff.mp (le_trans k.symm.le h2)⟩⟩

private lemma of_pair (hd : 0 < d) {x : (z.siteMap σ).RowType X}
    (h : (z.siteMap σ).Pair (z.left σ X u) x) (e : (z.atlas σ m).eval X x = w)
    (light : ∀ p q, Moment w 0 d p → Moment 0 w d q → p ≤ r ∧ q ≤ r) :
    RealizesAt σ X z u w d r := by
  have o := (z.atlas σ m).pair_origin X
  obtain ⟨p,j,mp⟩ := z.moment h o.aligned hd
  obtain ⟨q,k,mq⟩ := z.moment o h.aligned hd
  rw [Stage.eval_origin,e] at mp mq
  have l := light p q mp mq
  exact ⟨x,h,e, j.le.trans (EReal.coe_le_coe_iff.mpr l.1), k.le.trans (EReal.coe_le_coe_iff.mpr l.2)⟩

end RealizesAt

private lemma disp_act (e : X ≅ Y) (u w : (z.atlas σ m).geo.pt X) :
    disp (e ◃ u) (e ◃ w) = disp u w := by
  refine disp_eq (disp_integrable ..) fun d => ?_
  rw [disp_call, ← Raw.act_shift, gap, gap, ← Raw.act_sup, Raw.vol_act, Raw.vol_act]

private lemma Moment.of_act {e : X ≅ Y} {u w : (z.atlas σ m).geo.pt X} {d r : ℝ}
    (h : Moment (e ◃ u) (e ◃ w) d r) : Moment u w d r := by
  obtain ⟨i,j⟩ := h
  rw [disp_act] at i j
  exact ⟨i,j⟩

open MeasureTheory in
private lemma Moment.upper {Z : Type*} [Lattice Z] [Shifted Z] [MetricSpace Z] [Loose Z]
    (mass1 : mass Z = 1) {u w : Z} {d p r : ℝ}
    (h : Moment u w d p) (hd : 0 < d) (le : w ≤ shift r u) : p ≤ r := by
  have l := integral_mono_ae h.integrable (integrable_const (Real.exp (r/d))) <|
    (disp_ae_upper le).mono fun _ e => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right e hd.le)
  rwa [h.integral, integral_const, disp_real_univ, mass1, one_smul, Real.exp_le_exp,
    div_le_div_iff_of_pos_right hd] at l

namespace Fit

lemma congr (h : Fit x b) (e : x.Agree x') : Fit x' b := by
  refine ⟨h.straight.congr e, fun d hd => ?_⟩
  obtain ⟨C,g⟩ := h.represents d hd
  refine ⟨C, ?_⟩
  filter_upwards [e,g] with n e g v r t ht
  rw [← e v r t ht.le]
  exact g v r t ht

lemma dil (h : Fit x b) {c : ℝ} (hc : 0 < c) :
    Fit (x.dil c) (b.dil c) := by
  refine ⟨h.straight.dil hc.le, fun d hd => ?_⟩
  obtain ⟨C,g⟩ := h.represents (d/c) (by positivity)
  refine ⟨c*C, ?_⟩
  filter_upwards [g] with n g v r t ht
  have i := g v r (c*t) (by positivity)
  rw [show c*t*(d/c) = t*d by field_simp, mul_comm c t, mul_assoc t] at i
  unfold Wagon.dil Trail.dil
  rw [mul_comm c t]
  exact i

lemma sym (h : Fit x b) (e : X ≅ Y) :
    Fit (x.sym e) (b.act (Reg.mat e.inv).tr) := by
  refine ⟨h.straight.sym e, fun d hd => ?_⟩
  obtain ⟨C,g⟩ := h.represents d hd
  refine ⟨C, ?_⟩
  filter_upwards [g] with n g v r t ht
  have pos := mul_pos ht hd
  have i := g v r t ht
  obtain ⟨⟨p,j,l⟩,q,k,l'⟩ := i.moments pos
  obtain ⟨u,w,a,_⟩ := i
  let A := (Site.mk (v := v.val) n r).atlas σ m
  unfold Trail.sym
  refine RealizesAt.of_pair pos (A.pair_act e w)
    ((A.eval_act e w.aligned).trans (congrArg (e ◃ ·) a)) ?_
  rw [← A.geo.act_zero e]
  intro P Q j' k'
  exact ⟨(Moment.mono pos j'.of_act j le_rfl).trans l,
    (Moment.mono pos k'.of_act k le_rfl).trans l'⟩

lemma basis {A} (e : Coords X.shape A (𝓞 F)) (f : Score A) :
    Fit (.basis σ s X e f) (.chart σ s e.dual (-f)) := by
  refine ⟨Trail.Straight.basis .., fun d hd => ?_⟩
  obtain ⟨B,l⟩ := f.bound
  refine ⟨B, Eventually.of_forall fun n v r t ht => ?_⟩
  let z : Site v.val := ⟨n,r⟩
  let R := z.atlas σ m
  refine RealizesAt.of_pair (x:=(z.siteMap σ).table e (t • f)) (by positivity) ?_ rfl ?_
  · rw [Site.chart, smul_neg]
    exact R.pair_table ..
  · intro p q h k
    obtain ⟨a,b⟩ := R.bound_basis X e (t • f) (c:=t*B) (fun i d => by
      rw [Score.smul_apply, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (l ..) ht.le)
    refine ⟨h.upper (R.geo.mass_eq _) (by positivity) ?_,
      k.upper (R.geo.mass_eq _) (by positivity) b⟩
    simpa using! monotone_shift (t*B) a
end Fit

section Tensor

variable {I K : Type} [NormedField K] {A B : Shape I}

lemma record_xy {D L R : Type} (p : Point) (f : D → L) (g : D → R) :
    (Factor.record p (fun i => (f i,g i)) : Factor Point K D) =
      Factor.record p f * Factor.record p g := by
  let a : Factor Point K D := Factor.record p (fun i => (f i,g i))
  let b : Factor Point K D := Factor.record p f
  let c : Factor Point K D := Factor.record p g
  have af : a * b = a := Factor.Holds.mul_record fun _ _ e =>
    congrArg Prod.fst (Factor.holds_record (K:=K) p (fun i => (f i,g i)) e)
  have ag : a * c = a := Factor.Holds.mul_record fun _ _ e =>
    congrArg Prod.snd (Factor.holds_record (K:=K) p (fun i => (f i,g i)) e)
  calc
    a = b*c*a := by rw [mul_comm _ a, ← mul_assoc, af, ag]
    _ = b*c := Factor.Holds.mul_record fun _ _ e => Prod.ext
      ((Factor.holds_record (K:=K) p f).mul c e)
      ((Factor.holds_record (K:=K) p g).dvd (dvd_mul_left _ b) e)

lemma tensor_origin :
    (Scroll.origin A : Scroll A K).tensor (.origin B) = .origin (A*B) := by
  funext i; exact (record_xy 0 Prod.fst Prod.snd).symm

lemma quote_tensor (S : Setup I K) (ha : ∀ i, 0 < A.card i) (hb : ∀ i, 0 < B.card i)
    {u v : Scroll A K} {u' v' : Scroll B K} {d p q : ℝ}
    (h : S.quote u v d = p) (k : S.quote u' v' d = q) :
    S.quote (u.tensor u') (v.tensor v') d = ((p+q:ℝ):EReal) := by
  refine tendsto_nhds_unique (S.tendsto_quote ..) ?_
  have i := S.tendsto_quote u v d
  have j := S.tendsto_quote u' v' d
  rw [h] at i
  rw [k] at j
  have t : Tendsto (fun r => S.bill u v d r + S.bill u' v' d r)
      S.u (𝓝 ((p+q:ℝ):EReal)) := by
    rw [EReal.coe_add]
    exact (EReal.continuousAt_add (by simp) (by simp)).tendsto.comp (i.prodMk_nhds j)
  refine t.congr fun i => ?_
  have e : S.test (u.tensor u') (v.tensor v') d i =
      Factor.pull Prod.fst (S.test u v d i) * Factor.pull Prod.snd (S.test u' v' d i) := by
    simp only [Setup.test, Scroll.tensor_apply, map_mul, Factor.pull_map]
    exact mul_mul_mul_comm ..
  unfold Setup.bill
  rw [e, Factor.price_prod, EReal.add_div_of_nonneg_right (by exact_mod_cast (S.L_pos i).le),
    Shape.card_mul, Nat.cast_mul, Real.log_mul
      (by exact_mod_cast (ha i).ne') (by exact_mod_cast (hb i).ne'),
    mul_add, EReal.coe_add, EReal.add_sub_add_comm (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul])]

end Tensor

lemma RealizesAt.tensor {u : Scroll X.shape (CPlus v.p)} {w : Scroll Y.shape (CPlus v.p)}
    {a : (z.atlas σ m).geo.pt X} {b : (z.atlas σ m).geo.pt Y} {d p q : ℝ} (hd : 0 < d)
    (h : RealizesAt σ X z u a d p) (k : RealizesAt σ Y z w b d q) :
    RealizesAt σ (X ⊗ Y) z (u.tensor w) (a ⊗ₛ b) d (p+q) := by
  obtain ⟨u',hu,rfl,i,j⟩ := h
  obtain ⟨w',hw,rfl,i',j'⟩ := k
  let R := z.atlas σ m
  refine ⟨_, R.pair_tensor X Y hu hw, R.eval_tensor X Y hu.aligned hw.aligned, ?_, ?_⟩
  · obtain ⟨r,e,_⟩ := z.moment hu (R.pair_origin X).aligned hd
    obtain ⟨s,f,_⟩ := z.moment hw (R.pair_origin Y).aligned hd
    rw [e] at i; rw [f] at i'
    have l := quote_tensor _ (by exact fun _ => Reg.pos X _) (by exact fun _ => Reg.pos Y _) e f
    rw [tensor_origin,EReal.coe_add] at l
    rw [EReal.coe_add]
    exact l.le.trans (add_le_add i i')
  · obtain ⟨r,e,_⟩ := z.moment (R.pair_origin X) hu.aligned hd
    obtain ⟨s,f,_⟩ := z.moment (R.pair_origin Y) hw.aligned hd
    rw [e] at j; rw [f] at j'
    have l := quote_tensor _ (by exact fun _ => Reg.pos X _) (by exact fun _ => Reg.pos Y _) e f
    rw [tensor_origin,EReal.coe_add] at l
    rw [EReal.coe_add]
    exact l.le.trans (add_le_add j j')

lemma Fit.tensor (h : Fit x b) (k : Fit y c) : Fit (x.tensor y) (b.tensor c) := by
  refine ⟨h.straight.tensor k.straight, fun d hd => ?_⟩
  obtain ⟨A,l⟩ := h.represents d hd
  obtain ⟨B,r⟩ := k.represents d hd
  refine ⟨A+B, ?_⟩
  filter_upwards [l,r] with n l r v s t ht
  rw [mul_add]
  exact (l v s t ht).tensor (by positivity) (r v s t ht)

open MeasureTheory
section Crop

variable {Z : Type*} [Lattice Z] [Shifted Z] [MetricSpace Z] [Loose Z]

lemma Moment.area {u w : Z} {p : ℝ} (h : Moment u w 1 p) :
    area w u ≤ 2 * Real.exp p := by
  obtain ⟨i,j⟩ := h
  simp only [div_one] at i j
  rw [← disp_sq_pos, ← j, ← integral_const_mul]
  apply integral_mono (sq_pos_aux u w).1 (i.const_mul _)
  intro t
  change t⁺ ^ 2 ≤ _
  rcases le_total 0 t with l|l
  · rw [posPart_of_nonneg l]
    have := Real.pow_div_factorial_le_exp _ l 2
    norm_num [Nat.factorial] at this
    linarith
  · simp [posPart_of_nonpos l, (Real.exp_pos _).le]

lemma Moment.crop [Tight Z] {u w : Z} {p q C : ℝ} (h : Moment u w 1 p)
    (k : Moment w u 1 q) (l : p ≤ C) (l' : q ≤ C) (r : ℝ) :
    dist (crop w r u) u ≤ 2 * Real.sqrt (2 * Real.exp (C-r)) := by
  rw [two_mul, H2.crop]
  refine (dist_triangle _ (u ⊓ shift r w) u).trans ?_
  refine add_le_add ((dist_inf_right_le ..).trans ?_) ?_
  · rw [dist_comm, Real.le_sqrt dist_nonneg (by positivity), ← (near u _).area_sup]
    apply (h.shift_right (-r)).area.trans
    gcongr
    linarith
  · rw [dist_comm, Real.le_sqrt dist_nonneg (by positivity), ← (near u _).area_inf]
    apply (k.shift_left r).area.trans
    gcongr

end Crop

lemma Fit.bounded (h : Fit x b) :
    ∃ C : ℝ, ∀ᶠ n in σ.f, ∀ v r, dist (x v ⟨n,r⟩ 1) 0 ≤ C := by
  obtain ⟨C,g⟩ := h.represents _ one_pos
  refine ⟨2 * Real.sqrt (2 * Real.exp C), ?_⟩
  filter_upwards [g] with n g v r
  specialize g v r _ one_pos
  rw [one_mul,one_mul] at g
  obtain ⟨⟨_,p,l⟩,_,q,l'⟩ := g.moments one_pos
  rw [dist_comm]
  simpa [crop] using p.crop q l l' 0

lemma Fit.tight (h : Fit x b) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in σ.f, ∀ v r,
      dist (crop 0 C (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t) ≤ ε := by
  rcases ht.eq_or_lt with ht|ht
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [h.straight] with n g v r
    obtain ⟨_,g⟩ := g
    rw [← ht,(g v r).1,crop_self _ le_rfl,dist_self]
    exact he.le
  obtain ⟨C,g⟩ := h.represents t⁻¹ (by positivity)
  have l := Real.tendsto_exp_atBot.comp
    (show Tendsto (fun r => t*C-r) atTop atBot from tendsto_atBot.2 <| fun r =>
      (eventually_ge_atTop (t*C-r)).mono fun _ => sub_le_comm.mp)
  have k := (l.const_mul 2).sqrt.const_mul 2
  rw [mul_zero,Real.sqrt_zero,mul_zero] at k
  obtain ⟨R,hR,l⟩ := ((eventually_ge_atTop 0).and (k.eventually (ge_mem_nhds he))).exists
  refine ⟨R,hR,?_⟩
  filter_upwards [g] with n g v r
  specialize g v r t ht
  rw [mul_inv_cancel₀ ht.ne'] at g
  obtain ⟨⟨_,p,j⟩,_,q,j'⟩ := g.moments one_pos
  exact (p.crop q j j' R).trans l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
