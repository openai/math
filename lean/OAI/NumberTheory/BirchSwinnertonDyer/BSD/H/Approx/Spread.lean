module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.Bus


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter Topology Row H2
open BSD.P2.Count (Scale)
open scoped NumberField
open CategoryTheory MonoidalCategory

variable {F : Type} [Field F] [NumberField F] [Places F] {v : FPlace F}
  {m : Menu Tick} {σ : Scale} {s : Finset (FPlace F)} {X Y : m.rig (𝓞 F)}
  {x x' : Trail σ s X} {y : Trail σ s Y}


def total (s : Finset (FPlace F)) := ∑ v ∈ s, wf v

lemma total_pos (h : s.Nonempty) : 0 < total s :=
  Finset.sum_pos (fun v _ => wf_pos v) h

lemma total_eq : total s = ∑ v : s, wf v.val := (Finset.sum_attach ..).symm

/-- A bounded site observable. -/
structure Reading (s : Finset (FPlace F)) where
  val : ∀ v : s, Draw v.val → ℝ
  dom : ∀ v, Dom (val v)

namespace Reading

variable (x : Reading s)

def expected (b : Shot) (v : s) (c : ∀ t, Mean (Coin v.val t)) :=
  limUnder uTemp (fun t => c t (fun ω => x.val v ⟨⟨b,t⟩,ω⟩))

def full (b : Shot) (v : s) :=
  x.expected b v ((supply F).mean v.val)

def site (v : s) (z : Site v.val) := limUnder z.u (x.val v)

def mean (v : s) (n : ℕ) := sampleMean v.val (fun r => x.site v ⟨n,r⟩)

/-- Comparison of two readings at a single shot. -/
def Compare (y : Reading s) (b : Shot) (p : ℝ) : Prop :=
  ∀ v : s, ∀ r : Reweight v.val,
    total s * x.expected b v r.mean ≤ (∑ w : s, wf w.val * y.full b w) + p

lemma expected_limit (b : Shot) (v : s) (c : ∀ t, Mean (Coin v.val t)) :
    Tendsto (fun t => c t (fun ω => x.val v ⟨⟨b,t⟩,ω⟩)) uTemp (𝓝 (x.expected b v c)) :=
  converges_dom uTemp ⟨_, fun t => (c t).abs_le_of (fun _ => (x.dom v).choose_spec _)⟩

lemma site_limit (v : s) (z : Site v.val) : Tendsto (x.val v) z.u (𝓝 (x.site v z)) :=
  converges_dom _ (x.dom v)

lemma site_dom (v : s) : Dom (x.site v) :=
  ⟨_, fun z => le_of_tendsto' (x.site_limit v z).abs (x.dom v).choose_spec⟩

lemma mean_limit (v : s) (n : ℕ) :
    Tendsto (fun d : Draft => x.full (d.shoot n) v) uDraft (𝓝 (x.mean v n)) :=
  sampleMean_eq n (x.dom v)

private lemma pick_limit (v : s) (z : Site v.val) :
    Tendsto (fun d => limUnder (z.sample d).u (x.val v ∘ Toss.draw (d.shoot z.n)))
      uDraft (𝓝 (x.site v z)) := by
  rw [tendsto_order]
  have h := tendsto_order.mp (x.site_limit v z)
  have l (d) := converges_dom (z.sample d).u ((x.dom v).comp (Toss.draw (d.shoot z.n)))
  constructor
  · intro a ha
    obtain ⟨b,i,j⟩ := exists_between ha
    filter_upwards [Site.eventually.mp (h.1 _ j)] with d hd
    exact i.trans_le (ge_of_tendsto (l d) (hd.mono fun _ h => h.le))
  · intro a ha
    obtain ⟨b,i,j⟩ := exists_between ha
    filter_upwards [Site.eventually.mp (h.2 _ i)] with d hd
    exact lt_of_le_of_lt (le_of_tendsto (l d) (hd.mono fun _ h => h.le)) j

lemma draft_shot {P : Shot → Prop} :
    (∀ᶠ b in (shot σ).toFilter, P b) ↔ ∀ᶠ n in σ.f, ∀ᶠ d in uDraft.toFilter, P (d.shoot n) := Iff.rfl

lemma lift (y : Reading s) {p : ℝ} (h : ∀ᶠ b in (shot σ).toFilter, x.Compare y b p) :
    ∀ᶠ n in σ.f, ∀ v r,
      total s * x.site v ⟨n,r⟩ ≤ (∑ w : s, wf w.val * y.mean w n) + p := by
  rw [draft_shot] at h
  filter_upwards [h] with n h v r
  refine le_of_tendsto_of_tendsto ((x.pick_limit v ⟨n,r⟩).const_mul _)
    ((tendsto_finsetSum _ fun w _ => (y.mean_limit w n).const_mul (wf w.val)).add_const p) ?_
  have t := total_pos (s:=s) ⟨_,v.property⟩
  filter_upwards [h] with d h
  rw [← le_div_iff₀' t]
  apply Pick.bound _ ((x.dom v).comp _)
  exact fun r => (le_div_iff₀' t).mpr (h v r)

end Reading

/-- A matrix ray on an arbitrary shape, to test against. -/
structure Target (X : m.rig (𝓞 F)) where
  col : Shape Tick
  e : Coords X.shape col (𝓞 F)
  f : Score col
  cheap : e.Small
  B : ℝ
  nonneg : 0 ≤ B
  bound : ∀ i a, |f i a| ≤ B

namespace Target
variable (T : Target X)

def trail (σ : Scale) (s : Finset (FPlace F)) : Trail σ s X :=
  .basis σ s X T.e T.f

lemma straight (σ : Scale) (s : Finset (FPlace F)) : (T.trail σ s).Straight :=
  Trail.Straight.basis ..

lemma bounded (v : s) (z : Site v.val) {c : ℝ} (hc : 0 ≤ c) :
    shift (-(c*T.B)) 0 ≤ T.trail σ s v z c ∧
      T.trail σ s v z c ≤ shift (c*T.B) 0 := by
  refine Stage.bound_basis _ X T.e _ ?_
  intro i a
  rw [Score.smul_apply, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (T.bound ..) hc

@[simp] lemma zero (v : s) (z : Site v.val) : T.trail σ s v z 0 = 0 := by
  simp [trail, Trail.basis]

/-- Raw finite-price (or zero) experiment, right leg with score. -/
def experiment (σ : Scale) (b : Wagon s X.shape)
    (d u t : ℝ) (v : s) (i : Tick) : Factor Point (CPlus v.val.p) (X.shape i) :=
  Factor.map (Space.map (· + (-(U σ i.toShot*d) • (east:Base)))) (b u v i) *
    Wagon.chart σ s T.e T.f t v i

/-- Spread, in price units. -/
def spread (σ : Scale) (b : Wagon s X.shape)
    (d u t : ℝ) (v : s) (i : Draw v.val) : ℝ :=
  (T.experiment σ b d u t v i.toTick).cost i.tf -
    (T.experiment σ b d u 0 v i.toTick).cost i.tf

/-- Reading of spread, units normalized by `U*t/j`. Clip at an a priori
bound to simplify boundedness aspects of pressure means. -/
def read (σ : Scale) (b : Wagon s X.shape) (j u t : ℝ) : Reading s where
  val v i := j * min T.B (max (-T.B)
    (T.spread σ b (u*j) u t v i / U σ i.toShot / t))
  dom v := by
    refine ⟨|j| * T.B, fun i => ?_⟩
    rw [abs_mul]; gcongr
    exact abs_le.mpr ⟨le_min (neg_le_self T.nonneg) (le_max_left ..), min_le_left ..⟩

private lemma trial (b : Wagon s X.shape) (u t : ℝ) (v : s) (z : Site v.val)
    {x : (z.siteMap σ).RowType X}
    (pair : (z.siteMap σ).Pair (z.left σ X (b u v)) x) {d : ℝ} (hd : 0 < d) :
    ∃ p, Moment ((z.atlas σ m).eval X x) (T.trail σ s v z t) d p ∧
      Tendsto (fun i : Draw v.val =>
        (T.experiment σ b d u t v i.toTick).cost i.tf / U σ i.toShot -
          d * Real.log (X.shape.card i.toTick)) z.u (𝓝 p) := by
  have align := (z.atlas σ m).aligned_table X T.e (t • T.f)
  obtain ⟨p,j,k⟩ := z.moment pair align hd
  exact ⟨p,k,(Setup.quote_eq_coe_iff _ _ |>.mp j).2⟩

private lemma law (b : Wagon s X.shape) (v : s) (z : Site v.val) {u j t : ℝ}
    (ht : 0 < t) (hd : 0 < u*j)
    {x : (z.siteMap σ).RowType X}
    (pair : (z.siteMap σ).Pair (z.left σ X (b u v)) x) :
    ∃ p q,
      Moment ((z.atlas σ m).eval X x) (T.trail σ s v z t) (u*j) p ∧
      Moment ((z.atlas σ m).eval X x) 0 (u*j) q ∧
      t * (T.read σ b j u t).site v z = j*(p-q) := by
  obtain ⟨p,mp,h⟩ := T.trial b u t v z pair hd
  obtain ⟨q,mq,k⟩ := T.trial b u 0 v z pair hd
  rw [T.zero] at mq
  obtain ⟨lo,hi⟩ := T.bounded (σ:=σ) v z ht.le
  have i : -T.B ≤ (p-q)/t := (le_div_iff₀ ht).mpr <| by
    linarith only [Moment.mono hd (mq.shift_right _) mp lo]
  have a : (p-q)/t ≤ T.B := (div_le_iff₀ ht).mpr <| by
    linarith only [Moment.mono hd mp (mq.shift_right _) hi]
  have l : Tendsto (fun w => T.spread σ b (u*j) u t v w / U σ w.toShot / t)
      z.u (𝓝 ((p-q)/t)) := by
    refine ((h.sub k).div_const t).congr fun w => ?_
    rw [sub_sub_sub_cancel_right, spread, sub_div (Factor.cost ..) _ (U ..)]
  have g := ((tendsto_const_nhds (x:=T.B)).min
    ((tendsto_const_nhds (x:=-T.B)).max l)).const_mul j
  rw [max_eq_right i, min_eq_right a] at g
  have e := tendsto_nhds_unique ((T.read σ b j u t).site_limit v z) g
  exact ⟨p,q,mp,mq, by rw [e]; field_simp⟩
end Target

private lemma proxy {Z : Type*} [MetricSpace Z] [CAT.CAT0 Z] [CompleteSpace Z] [Zero Z]
    {u : ℝ → Z} {a : ℝ} (h : CAT.Ray u a) (e : u 0 = 0)
    (v : Z) {t : ℝ} (ht : 0 < t) :
    |(dist (u t) v ^ 2 - dist (u t) 0 ^ 2)/(2*t) + fee u v| ≤ dist v 0 ^ 2 / (2*t) := by
  have val (r : ℝ) (hr : 0 < r) :
      h.dir.q 0 v r = (dist (u r) v ^ 2 - dist (u r) 0 ^ 2)/(2*r) := by
    rw [CAT.Direction.q, ← e, h.dir_flow hr.le, dist_comm v,
      h.dir_speed, dist_comm (u r) (u 0), h.dist_zero hr.le, mul_pow]
  have eq : fee u v = - h.dir.bus 0 v := by
    refine Tendsto.limUnder_eq ((h.dir.q_lim 0 v).neg.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [val _ hr]; ring
  rw [eq, ← val _ ht, ← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.mpr (h.dir.bus_le_q 0 v ht))]
  linarith only [h.dir.q_le 0 v ht]

open MeasureTheory in
private lemma dist_bound {Z : Type*} [Lattice Z] [Shifted Z] [MetricSpace Z]
    [Loose Z] [Tight Z] (mass1 : mass Z = 1) {w v : Z} {B : ℝ}
    (lo : shift (-B) v ≤ w) (hi : w ≤ shift B v) : dist w v ^ 2 ≤ B^2 := by
  rw [dist_comm, ← (near v w).disp_sq]
  have := disp_prob mass1 v w
  apply le_trans _ (Eq.trans (integral_const (μ:=disp v w) (B^2)) (by simp)).le
  refine integral_mono_ae (disp_integrable_sq ..) (integrable_const _) ?_
  filter_upwards [disp_ae_lower lo, disp_ae_upper hi] with r l h
  nlinarith

variable {b : Wagon s X.shape}

lemma Target.approx (T : Target X) (h : Fit x b) {u : ℝ → ℝ}
    (hu : Tendsto u atTop atTop) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in σ.f, ∀ v r,
      let z := Site.mk n r
      |(T.read σ b j (u j) t).site v z -
        (j + vol (x v z 1)) * vol (T.trail σ s v z 1) +
        fee (x v z) (T.trail σ s v z t) / t| ≤ ε := by
  obtain ⟨C,g⟩ := h.represents 1 one_pos
  let B := t*T.B
  let A := 4*B*(8*Real.exp (2*C))
  let D := 8*B^2*(1+8*Real.exp (2*C))
  have err : Tendsto (fun j => A/j + D/u j + 2*B^2/u j + B^2/(2*u j))
      atTop (𝓝 0) := by
    simpa only [add_zero] using!
      ((((tendsto_const_nhds (x:=A)).div_atTop tendsto_id).add
        ((tendsto_const_nhds (x:=D)).div_atTop hu)).add
        ((tendsto_const_nhds (x:=2*B^2)).div_atTop hu) |>.add
        ((tendsto_const_nhds (x:=B^2)).div_atTop
          (hu.const_mul_atTop (by norm_num : (0:ℝ)<2))))
  filter_upwards [eventually_ge_atTop 2, hu.eventually (eventually_gt_atTop 0),
    (hu.atTop_mul_atTop₀ tendsto_id).eventually (eventually_ge_atTop (2*B)),
    err.eventually (ge_mem_nhds (mul_pos ht he))] with j hj up big small
  filter_upwards [h.straight,g,T.straight σ s] with n a g a' v r
  let z := Site.mk (v:=v.val) n r
  specialize g v r (u j) up
  rw [mul_one] at g
  obtain ⟨⟨_,mp,hp⟩,_,mq,hq⟩ := g.moments up
  obtain ⟨_,pair,e,_⟩ := g
  obtain ⟨p,q,ip,iq,val⟩ := T.law b v z ht (mul_pos up (show 0 < j by linarith)) pair
  rw [e] at ip iq
  obtain ⟨o,k,_⟩ := a.choose_spec v r
  obtain ⟨o',k',_⟩ := a'.choose_spec v r
  obtain ⟨lo,hi⟩ := T.bounded (σ:=σ) v z ht.le
  have mass1 := (z.atlas σ m).geo.mass_eq X
  have est := Moment.estimate mass1 hj up ip iq mp mq hp hq
    (by rw [vol_zero,sub_zero]; exact vol_ray k o up.le)
    (mul_nonneg ht.le T.nonneg) big lo hi
  rw [← val, vol_zero, sub_zero, vol_ray k' o' ht.le] at est
  have endgame := (proxy k o (T.trail σ s v z t) up).trans
    (div_le_div_of_nonneg_right (dist_bound mass1 lo hi) (by positivity))
  dsimp only
  apply le_of_mul_le_mul_left _ ht
  apply le_trans _ (((abs_add_le ..).trans (add_le_add est endgame)).trans small)
  conv_lhs => lhs; rw [← abs_of_pos ht]
  rw [← abs_mul, mul_add, mul_div_cancel₀ _ ht.ne', mul_sub,
    ← add_assoc, sub_add_cancel, mul_left_comm t (_+_)]

/-- The large time horizon in contraction. -/
def horizon (j : ℝ) := j^3

/-- Ratio making the short leg. -/
def tiny (j : ℝ) := j⁻¹^2/2

lemma horizon_pos {j : ℝ} (h : 0 < j) : 0 < horizon j := pow_pos h _

lemma tiny_pos {j : ℝ} (h : 0 < j) : 0 < tiny j := by unfold tiny; positivity

lemma long_top {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => c * horizon j) atTop atTop :=
  (tendsto_pow_atTop (by decide : 3≠0)).const_mul_atTop hc

lemma short_top : Tendsto (fun j => tiny j * horizon j) atTop atTop := by
  refine (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  dsimp [tiny,horizon]; field_simp

/-- Transfer hypothesis at shot level. -/
def Transfer (σ : Scale) (X : m.rig (𝓞 F)) (b : Wagon s X.shape) (p : ℝ) : Prop :=
  ∀ T : Target X, ∀ c > 0, ∀ ε > 0,
    ∀ᶠ j in atTop, ∀ᶠ k in (shot σ).toFilter,
      (T.read σ b j (c * horizon j) c).Compare
        (T.read σ b j (tiny j * horizon j) 1) k (p+ε)

theorem Fit.follows (h : Fit x b) {p : ℝ} (test : Tester x')
    (trans : s.Nonempty → Transfer σ X b p) :
    Follows x x' p := by
  intro c hc ε he
  by_cases ne : s.Nonempty
  swap
  · exact Eventually.of_forall fun _ v => (ne ⟨_,v.property⟩).elim
  obtain ⟨A,e,f,cheap,agree⟩ := test
  obtain ⟨B,l⟩ := f.bound
  let T : Target X := ⟨A,e,f,cheap,max B 0,le_max_right ..,
    fun i a => (l ..).trans (le_max_left ..)⟩
  change x'.Agree (T.trail σ s) at agree
  have w := total_pos ne
  let δ := ε/3/total s
  have pd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨j,press,long,short⟩ := ((trans ne T c hc (ε/3) (by positivity)).and
    ((T.approx h (long_top hc) hc pd).and (T.approx h short_top one_pos pd))).exists
  filter_upwards [Reading.lift _ _ press,long,short,h.straight,
    T.straight σ s, agree] with n press long short a a' agree v r
  obtain ⟨u,a⟩ := a
  obtain ⟨u',a'⟩ := a'
  let L := T.read σ b j (c*horizon j) c
  let S := T.read σ b j (tiny j*horizon j) 1
  let D := (j+u)*u'
  let G t (v : s) r := fee (x v ⟨n,r⟩) (x' v ⟨n,r⟩ t)
  let z : Site v.val := ⟨n,r⟩
  have xl : -δ ≤ L.site v z - D + G c v r / c := by
    specialize long v r
    dsimp only at long
    rw [(a v r).2.2, (a' v r).2.2, ← agree v r _ hc.le] at long
    exact (abs_le.mp long).1
  have ys (w : s) : S.mean w n - D + sampleMean w.val (G 1 w) ≤ δ := by
    rw [Reading.mean, ← (sampleMean w.val).const D, ← map_sub, ← map_add]
    refine le_trans (le_abs_self _) (Mean.abs_le_of _ fun r => ?_)
    specialize short w r
    dsimp only at short
    rw [(a w r).2.2,(a' w r).2.2, div_one, ← agree w r _ zero_le_one] at short
    exact short
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (ys w) (wf_pos w.val).le
  simp only [mul_add,mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← total_eq] at sum
  have val : total s * δ = ε/3 := mul_div_cancel₀ _ w.ne'
  rw [val] at sum
  specialize press v r
  change total s * L.site v z ≤ (∑ w : s, wf w.val * S.mean w n) + _ at press
  change (∑ w : s, wf w.val * sampleMean w.val (G 1 w)) ≤
    p + ε + (total s) / c * G c v r
  linarith only [sum,press,val,mul_le_mul_of_nonneg_left xl w.le,
    div_mul_eq_mul_div (total s) c (G c v r), mul_div_assoc (total s) (G c v r) c]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
