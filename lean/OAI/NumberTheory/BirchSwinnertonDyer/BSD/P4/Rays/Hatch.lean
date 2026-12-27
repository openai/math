module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Lustre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
# A hatch for the pair

From a nested coupon on the arithmetic window to a family of
nested arrows for two-axis ribbons. Both poles explicit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open _root_.CategoryTheory CategoryTheory Depth RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Time Ribbon Wide Log

variable {C : Context} {W : WX C}

lemma SpotMark.post {s t} {A B D Q : Raw C.R.A} {q : A ⟶ Q} {f g : A ⟶ B}
    (h : SpotMark s t q f g) (k : B ⟶ D) :
    SpotMark s t q (f ≫ k) (g ≫ k) where
  neg e := (h.neg e).post k
  pos e := by rw [← Preadditive.sub_comp]; exact (h.pos e).post k

lemma SpotMark.of_inc {y : Ribbon} {c d} (hc : (y.wide C).High c) (cd : c ≤ d)
    {s t} {A Q : Raw C.R.A} {q : A ⟶ Q} {f g : A ⟶ (y.wide C).E c}
    (h : SpotMark s t q (f ≫ (y.wide C).inc hc cd) (g ≫ (y.wide C).inc hc cd)) :
    SpotMark s t q f g := by
  simpa using h.post ((y.frame C).pull hc cd .two).retraction

/-- Trial with common cheap divisor, from `BoxTrial`. -/
def Spotted {x : Ribbon} (hx : x.Valid C) (j : ℝ) (s : Set ℝ) (ε : ℝ)
    {a b} (ha : (x.wide C).High a) (ab : a ≤ b)
    (H : (x.wide C).E a ⟶ (x.wide C).E b) : Prop :=
  ∃ Q, ∃ q : (x.wide C).E a ⟶ Q, rk q ≤ ε ∧
  ∀ {y} (hy : y.Valid C) (r : x.Shrink y)
    {c} (hc : (y.wide C).High c) (bc : b ≤ c),
    SpotMark (y.star.spoke j).times s q
      (H ≫ (res C _ _).onE (ha.mono ab) hc ((r.restrict.fits hx hy).le bc))
      ((res C _ _).onE ha hc ((r.restrict.fits hx hy).le (ab.trans bc)))

local notation "ar" => (Place.infinite () : Place ℚ)

lemma Spotted.trial {x : Ribbon} {hx : x.Valid C} {j s ε a b}
    {ha : (x.wide C).High a} {ab : a ≤ b} {H}
    (h : Spotted hx j s ε ha ab H) :
    Trial hx j s ε ha ab H := by
  obtain ⟨_,_,l,k⟩ := h
  intro y hy r c hc bc
  have m := k hy r hc bc
  exact ⟨fun e => dist_divides l (by rw [sub_zero]; exact m.neg e),
    fun e => dist_divides l (m.pos e)⟩

namespace Jig

variable (j : Jig W) {X : W.α → Ribbon} (hx : j.pose.Lays X)
variable {a b : W.Cap} {ha : hx.wireBox.High a} {hb : hx.wireBox.High b} (ab : a ≤ b)
    {H : hx.records.E a ha ⟶ hx.records.E b hb}
    {s : W.α → Set ℝ} {ε : W.α → ℝ}

include hx

private lemma oneSide {i : W.α} {y} (hy : y.Valid C) (s : (X i).Shrink y) :
    ∃ Y, j.pose.Lays Y ∧ (∀ i, (X i).Shrink (Y i)) ∧ Y i = y := by
  classical
  let Y k := if k = i then y else X k
  have sh k : (X k).Shrink (Y k) := by
    unfold Y; split
    · subst k; exact s
    · exact .refl _
  have ctrl : Ribbon.Ctrl C W.b.u Y :=
    (Ribbon.Ctrl.const _ hy).ite hx.ctrl _
  refine ⟨_, ⟨⟨ctrl,hx.weight.imp_right (fun e k => by rw [← (sh k).coeff]; exact e _),?_⟩,
    fun k => (hx.root k).trans (sh k).root, fun k => (hx.leaves k).trans (sh k).leaves⟩, sh,
    by simp [Y]⟩
  exact fun k => ((sh k).live _).ge.trans (hx.axes k)

private lemma trial (redeem : BoxTrial (j.crossing hx) s ε (hx.wireBox.refinesE ab)
    (hx.records.capturesE a ha).rep (hx.records.capturesE b hb).rep H) (i) :
    Spotted (hx.valid i) (j.leaf i) (s i) (ε i) (j.top hx ha i) (ab i) (H.raw i) := by
  obtain ⟨_,_,l,p⟩ := redeem i
  refine ⟨_,_,l,?_⟩
  intro y hy s c hc bc
  obtain ⟨Y,hy',sh,rfl⟩ := j.oneSide hx hy s
  let v := Places.const W.b.u Place.two
  let d := v.bump (b ⊔ P2.Ctrl.const W.b.u c) hy'.wireBox.ceil
  have hd : hy'.wireBox.High d := v.high_bump _ _
  have le := show b ⊔ P2.Ctrl.const W.b.u c ≤ d from v.le_bump _ _
  have bd : b ≤ d := le_sup_left.trans le
  have cd : c ≤ d i := (le_sup_right.trans le) i
  apply SpotMark.of_inc hc cd
  have r := j.refines hx hy' sh
  have u := p ((r.boxE b).trans (hy'.wireBox.refinesE bd))
    (hy'.records.capturesE d hd).rep _ (j.smaller hx hy' sh)
    (hy'.cut_mem j.inPose)
  erw [(hx.records.lifts_inc ha ab).eq i, (hx.records.lifts_onE hy'.records r hb hd bd).eq i,
    Hom.inc_onE, j.times hy'] at u
  rw [Category.assoc, Hom.onE_inc, Hom.onE_inc,
    Hom.congr_onE (s.restrict.res_eq (hx.valid i) hy),
    Hom.congr_onE (s.restrict.res_eq (hx.valid i) hy)]
  exact u

private lemma covering (i) :
    let s := j.spoke X i
    Envelope ((j.crossing hx).p i) s.rootmax s.span := by
  intro s
  have d := (j.ctrl hx).valid i
  refine ⟨fun z => ?_,d.rootmax_nonneg, s.lo,s.hi,d.lo_le_hi,le_rfl,
    j.times hx i ▸ d.times_subset⟩
  erw [j.profile,d.apply z]
  exact d.le_rootmax ..

private lemma quoteFee {v} (geo : Geo v X) :
    ∃ c, ∀ i, ∀ m N : ℝ,
      Fare ((j.crossing hx).p i) (2 * |N| + m)
        (tariff ar (X i).reef (v i) c (m * (j.spoke X i).rootmax) N) := by
  have h := geo.spoke (j.mem hx)
  obtain ⟨c,_,k⟩ := le_rate (h.rootmax.mul ((ExpLin.const _ 10000).add
    ((ExpLin.const _ 3).mul h.span.expLin)))
  refine ⟨c,fun i m N => ?_⟩
  have e := j.covering hx i
  refine Fare.of_span tariff_nonneg e ?_ ?_
  · rw [tariff_here (hx.valid i).infinite_mem_reef]
    refine le_trans ?_ (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right (k i)
      (by positivity)))
    erw [mul_comm m, mul_assoc (j.spoke X i).rootmax, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ e.nonneg
    nlinarith [abs_nonneg N,e.width]
  · intro p hp
    refine le_trans (le_trans (mul_le_mul_of_nonneg_left (by linarith [e.width]) e.nonneg)
      (k i)) (tariff_rate_le ?_)
    have ep : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    by_contra t
    exact (((h.valid i).span_lt_iff _ ep).mpr
      ((hx.valid i).off_reef.mp t _ (j.mem hx i))).not_ge hp

end Jig

structure FitsTick (s : Spoke) (g f : Ticks) : Prop where
  width : f.h ≤ 1 + s.span
  loss : f.loss ≤ g.loss
  bin (x) : x ∈ s.times → f.bin x = g.bin x

lemma fitsTick {s : Spoke} (h : s.Valid) (g : Ticks) : ∃ f, FitsTick s g f := by
  obtain ⟨f,width,eq⟩ := g.cap (1 + s.span) s.lo (by linarith [h.span_nonneg])
  refine ⟨f, by rw [width]; exact min_le_right .., ?_, ?_⟩
  · refine max_le ?_ g.loss_nonneg
    rw [width]
    rcases le_total g.h (1 + s.span) with e|e
    · rw [min_eq_left e]
      exact le_max_left ..
    · rw [min_eq_right e]
      exact (neg_nonpos.mpr (Real.log_nonneg
        (by linarith [h.span_nonneg]))).trans g.loss_nonneg
  · intro x e
    apply eq
    obtain ⟨l,u⟩ := h.times_subset e
    exact ⟨l, by unfold Spoke.span; linarith⟩

/-- Collect one coupon at a grid of moderate log-loss, making the
price bounds explicit (charge the *original* loss even if we narrow an
oversized mesh via `FitsTick`). Use tile precision 2n. The caller chooses
the menu: ordinary odd-bin joint assembly, or scalar assembly without
counting bins at all. -/
lemma Jig.collect (j : Jig W) {X : W.α → Ribbon} (hx : j.pose.Lays X)
    {v} (lv : Lin W.b.u v) (geo : Geo v X)
    {g : W.α → Ticks} (lg : ExpLin W.b.u (fun i => (g i).loss))
    {f} (fit : ∀ i, FitsTick (j.spoke X i) (g i) (f i))
    {n : W.α → ℝ} (hn : ExpLin W.b.u n)
    {S} (menu : j.Menu hx S (fun i => 2 * n i))
    {a} (ha : hx.wireBox.High a) :
    let N i := 2 * n i
    let b c i := a i + tariff ar (X i).reef (v i) c (displacement (X i) (j.leaf i) (g i)) (n i)
    ∃ c mb k,
      ∃ ab : a ≤ (⟨b c, mb⟩ : W.Cap), ∃ hb H,
        j.Medal hx ha hb ab f S N (dimly W.b k N) H ∧
        ∀ i, Spotted (hx.valid i) (j.leaf i) ((g i).bin ⁻¹' S i) (dimly W.b k N i)
          (j.top hx ha i) (ab i) (H.raw i) := by
  intro N b
  obtain ⟨c,fare⟩ := j.quoteFee hx geo
  have r := j.ctrl hx
  let m i := displacement (X i) (j.leaf i) (g i)
  have t : PoleCtrl W.b.u (fun i => tariff ar (X i).reef (v i) c (m i) (n i)) := by
    apply PoleCtrl.mk
    · have e := (lg.mul r.rootmax).abs.add (((rate_expLin v c).mono lv).mul
        ((ExpLin.const _ 1).add hn.abs))
      refine (e.comp Sigma.fst).of_le' fun i => ?_
      rw [abs_of_nonneg (tariff_nonneg _)]
      exact tariff_le
    · exact (hx.geo.reef_height.comp Sigma.fst).of_le' fun i =>
        abs_le_placeHeight _ (tariff_support (Finsupp.mem_support_iff.mpr i.snd.property))
  have ab : a ≤ a + (⟨_,t⟩ : W.Cap) := le_add_of_nonneg_right (fun _ => tariff_nonneg)
  obtain ⟨k,H,h⟩ := j.medal hx menu
    (((ExpLin.const _ 1).add r.span.expLin).of_le' (fun i =>
        (abs_of_pos (f i).pos).le.trans (fit i).width))
    (lg.of_le' (fun i => (abs_of_nonneg (f i).loss_nonneg).le.trans (fit i).loss))
    (fun i => (fare i _ _).mono (add_le_add
      (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]) (fit i).loss)) ha
    (ha.trans (P2.Ctrl.deg_mono ab)) ab
  refine ⟨c,_,k,ab,_,H,h,fun i => ?_⟩
  obtain ⟨_,_,l,p⟩ := j.trial hx ab h.test i
  refine ⟨_,_,l,?_⟩
  intro y hy s c hc bc
  have e := p hy s hc bc
  have eq z (hz : z ∈ (y.star.spoke (j.leaf i)).times) :
      (f i).bin z ∈ S i ↔ (g i).bin z ∈ S i := by
    rw [(fit i).bin]
    obtain ⟨p,n⟩ := hz
    exact ⟨p,n.trans_le (s.spoke _ (j.mem hx i) _ _)⟩
  exact ⟨fun t => e.neg fun z a h => t a ((eq z a).mp h),
    fun t => e.pos fun z a => (eq z a).mpr (t a)⟩

variable {I : Type} {u v j : I → ℝ} {X : I → Ribbon}

/-- Applying the coupon at precision 2n: budgeting the index by
√|n| permits exp(O(|n|)) tile cells at moderate cost and still
leaves error O(exp(−|n|)) at fixed original data. -/
private lemma budget {w} (pw : Poly u w) :
    ∃ z : I × ℝ → ℝ,
      Poly (daytime u) z ∧ Lin (Budget.basic z).u (fun p => w p.1) ∧
      Poly z Prod.snd ∧
      ∀ c, Vanishes u (fun i n => dimly (Budget.basic z) c (fun p => 2 * p.2) (i,n)) := by
  let b := Budget.basic (fun p : I × ℝ => |w p.1| + Real.sqrt |p.2|)
  have eu p : b.u p = 1 + (|w p.1| + Real.sqrt |p.2|) := by
    change Bound.scale 0 * (1 + abs (|w p.1| + Real.sqrt |p.2|)) = _
    rw [scale_zero,one_mul,abs_of_nonneg (by positivity : 0 ≤ |w p.1| + Real.sqrt |p.2|)]
  have bv : Poly (daytime u) b.v :=
    ((pw.comp Prod.fst).abs.mono (daytime_fst u)).add
      (((Poly.const _ 1).add (daytime_snd u).abs).of_le' fun p => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sq_sqrt (abs_nonneg p.2), sq_nonneg (Real.sqrt |p.2| - 1)])
  refine ⟨b.v,bv,(Lin.refl b.u).of_le' ?_, ?_, ?_⟩
  · intro p
    rw [eu]
    linarith [Real.sqrt_nonneg |p.2|]
  · refine ((Poly.refl _).pow 2).of_le' fun p => ?_
    change |p.2| ≤ (|w p.1| + Real.sqrt |p.2|)^2
    nlinarith [Real.sqrt_nonneg |p.2|,abs_nonneg (w p.1),Real.sq_sqrt (abs_nonneg p.2)]
  · intro c
    refine ⟨fun _ _ => Real.exp_nonneg _, _,
      ((Poly.const u c).mul ((Poly.const _ 1).add pw.abs)).add
        (.const _ (3*c*c/4)), fun i n => Real.exp_le_exp.mpr ?_⟩
    change c * b.u (i,n) - 2 * |2 * n| / 3 ≤ _
    rw [eu]
    dsimp only
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [Real.sq_sqrt (abs_nonneg n),sq_nonneg (Real.sqrt |n| - 3*c/2)]

lemma pairNest (hx : Speed C u v X)
    (duo : ∀ i, Rays.Duo (X i) (j i)) (solo : ∀ i, (X i).axes C ⊆ (X i).star.face)
    {g : I → Ticks} (mg : Moderate u (fun i => (g i).loss)) :
    Nest hx j g (fun i => (X i).reef) := by
  intro a ma ha
  obtain ⟨w, pw, vw, cw, mw, aw⟩ := ((boost_poly u).and (hx.poly.boost.and
    (hx.ctrl_boost.and (mg.boost.and ma.boost)))).exists
  obtain ⟨z,p,l,sn,van⟩ := budget pw
  have d : Board C (Budget.basic z) (fun q => X q.1) (fun q => j q.1) :=
    ⟨fun _ => duo _,fun _ => solo _,(cw.comp Prod.fst).mono l,.inl (Budget.light_basic _)⟩
  let r := d.lays.records
  have hi := (r.high ⟨_, (aw.comp Prod.fst).mono l⟩).mpr (fun _ => ha _)
  choose f fit using fun i => fitsTick ((hx.toGeo.spoke (fun i => (duo i).mem)).valid i) (g i)
  obtain ⟨c,mb,k,ab,hb,H,h,test⟩ := d.jig.collect d.lays
    ((vw.comp Prod.fst).mono l) (hx.toGeo.comp Prod.fst)
    ((mw.comp Prod.fst).mono l) (fun q => fit _)
    ((sn.expLin).mono d.win.b.v_lin)
    (d.jig.odd_menu d.lays (((Poly.const _ 2).mul sn).abs.exp.scaled _)) hi
  refine ⟨c,_,fun i n => H.raw (i,n), fun i n => ab (i,n),
    fun i _ _ le => add_le_add le_rfl (tariff_mono le_rfl le_rfl le_rfl le),
    van k, ?_, ?_, fun i n => (test (i,n)).trial, ?_⟩
  · have s := d.lays.strict (Budget.light_basic _)
    have tame : C.tame.GoodMap z H.raw := Raw.goodMap
      ((VP.good_iff_concrete (s.strictE _ hi) (s.strictE _ hb) _).mp H.good)
    exact tame.mono p
  · intro i n
    rw [Context.inBlock, ← d.support (i,n)]
    exact H.over (i,n)
  · intro i m n le
    exact d.stable (S := fun _ => {n | Odd n}) h (Budget.light_basic _) i m n
      (add_le_add le_rfl (tariff_mono le_rfl le_rfl le_rfl le))
      (by rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left le (abs_nonneg _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
