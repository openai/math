module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Pages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Codec

/-!
# G archive: arbitrarily many steps

Here is the actual iteration, reducing the archive theorem to a
local transfer problem (`Law`). Roughly:

* Over the reals we will keep a checkpoint condition (`Pass`), with
  room to spare on either side. It should be affordable to take one step
  even if we ask to meet this condition at the *next* scale. Thus the
  condition has to ensure the next stage of the iteration can do the
  same, without keeping a long-term history.
* To verify one-step existence it suffices to verify this claim for
  *standard* heights (how much regularity we want good accuracy in)
  and sufficiently large frequency scales; there is then no issue of
  giving uniform estimates for unbounded orders of differentiation.
  Thus we prove this existence by compactness.
* It follows we can also continue indefinitely and take a limit, with
  the heights growing slowly to infinity.
* The remaining local transfer problems put us in position to start
  (from the given model and launch), and certify the limiting equations
  as we leave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealArith

open ZoomCalc Ultra AxK
open scoped FastInstances Matrix ContDiff
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Filter

/-! ## Retreat -/

def retreat (F : ℝ) := 1/4 - (Real.log F)⁻¹

section
variable [Zoom]

def iris (r : ℝ) := 1/4 - (K.real r * K.logSize)⁻¹
def slip := (4*K.logSize)⁻¹
def entering := iris 1 + slip

private theorem log_large {r : ℝ} (hr : 0 < r) : 4 < K.real r * K.logSize := by
  have hp : 0 < K.real r := by simpa using K.real_strictMono hr
  rw [← div_lt_iff₀' hp]
  simpa [map_ofNat] using K.real_lt_logSize (4/r)

theorem reads_iris {r : ℝ} (hr : 0 < r) : Reads (iris r) (retreat (freqR r)) := by
  have h [UIdx] : Real.log (freqR r) = r * Real.log Zoom.big := Real.log_rpow Zoom.big_pos r
  simp only [retreat,h]
  exact (Reads.one.div (.ofNat 4) (by norm_num)).sub
    (((Reads.real r).mul .logSize).inv (lt_trans (by norm_num) (log_large hr)).ne')

theorem iris_bounds {r : ℝ} (hr : 0 < r) : iris r ∈ Set.Ioo 0 (1/4) := by
  have hl := log_large hr
  exact ⟨sub_pos.mpr (by rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hl),
    sub_lt_self _ (inv_pos.mpr (lt_trans (by norm_num) hl))⟩

theorem slip_pos : 0 < slip := inv_pos.mpr (mul_pos (by norm_num) K.logSize_pos)

theorem entering_gt : iris 1 < entering := lt_add_of_pos_right _ slip_pos

theorem leaving_lt : entering + slip < iris HG := by
  have h : 2 < K.real HG := by
    simpa only [map_ofNat] using K.real_strictMono (show 2 < HG by rarith)
  have hh := one_div_lt_one_div_of_lt (mul_pos zero_lt_two K.logSize_pos)
    (mul_lt_mul_of_pos_right h K.logSize_pos)
  simp only [one_div,mul_inv_rev] at hh
  simp only [entering,iris,slip,map_one,one_mul,mul_inv_rev]
  linarith only [hh]

theorem entering_bounds : entering ∈ Set.Ioo 0 (1/4) :=
  ⟨(iris_bounds one_pos).1.trans entering_gt,
    (lt_add_of_pos_right _ slip_pos).trans (leaving_lt.trans (iris_bounds HG_pos).2)⟩

theorem slip_le : slip ≤ 1/4 :=
  ((lt_add_of_pos_left _ entering_bounds.1).trans
    (leaving_lt.trans (iris_bounds HG_pos).2)).le

theorem slip_price : Price 0 slip⁻¹ := by
  rw [slip, inv_inv]
  simpa using (Price.ofNat 4).mul ExactPrice.logSize.price

end

/-! ## The local transfer interface -/

/-- Pass condition at retreat `retreat F`. -/
abbrev Test := ℝ → ℕ → Seed ℝ → Catalyst ℝ → Prop

/-- Width condition, so the collar fits in the halo. -/
def Room [Zoom] (b : Ticks K) (r : ℝ) : Prop :=
  Price (-(r * (σG/1000))) b.halo⁻¹

structure Law (Pass : Test) : Prop where
  save [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {c : Catalyst K} {raw : Hy (Catalyst ℝ)}
      {e : K} {w : Cache K KC} {r : ℝ} {k : ℕ} :
    0 < r → 0 < k → Room s.toTicks r → Printed s u →
    c.Fits raw → Ev (raw.GoodR (freqR r)) →
    -1/4 ≤ e → e < iris r → Check.Output s e w c r k →
    Ev (Pass (freqR r) k u raw)
  openPass [Zoom] {s : Stage} {c : Catalyst K} {raw : Hy (Catalyst ℝ)} :
    0 < s.k → s.Good → s.e = entering →
    c.Fits raw → Ev (raw.GoodR (freqR 1)) →
    Ev (Pass (freqR 1) s.k s.raw raw) →
    ∃ w, Check.Tests false s.seed s.e w c 1 s.k
  last [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {t : Seed ℝ}
      {F : Hy ℝ} {k : Hy ℕ} {c : Hy (Catalyst ℝ)} :
    Printed s u → Printed s t → Ev (u.toTicks = t.toTicks) →
    Flat F⁻¹ → Ev (4 ≤ F) → Ev (0 < k) → Ev (Pass F k u c) →
    t.Exact

/-! ## The step -/

def depth (k : ℕ) := ⌊(k : ℝ) / (10*HG*HG)⌋₊

theorem depth_mono : Monotone depth :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by rarith))

theorem depth_high (n : ℕ) : ∃ k, n ≤ depth k :=
  let ⟨k,h⟩ := exists_nat_gt (n * (10*HG*HG))
  ⟨k,Nat.le_floor ((le_div_iff₀ (by rarith)).mpr h.le)⟩

theorem depth_cost {k i : ℕ} (hk : 1000 ≤ depth k) (hi : i ≤ depth k) :
    1 < (k : ℝ)/(5*HG) - i*HG := by
  have cost (n : ℕ) (hn : n ≤ depth k) :
      (n : ℝ)*HG ≤ k/(5*HG) / 2 := by
    have h : (n : ℝ) ≤ k / (10*HG*HG) :=
      (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
    rarith [h]
  have h := cost _ hk
  rw [Nat.cast_ofNat] at h
  rarith [h,cost _ hi]

theorem height_pos {k : ℕ} (hk : 1000 ≤ depth k) : 0 < k := by
  by_contra! h
  simp [depth, Nat.eq_zero_of_le_zero h] at hk

structure Ticket (Pass : Test) (F : ℝ) (k : ℕ) (u : Seed ℝ) (c : Catalyst ℝ) : Prop where
  page : Page F u
  stock : c.GoodR F
  ok : Pass F k u c

/-- Claim relative to a storage allowance d and fineness n. -/
def Step (Pass : Test) (S : Set (Seed ℝ)) (k k' : ℕ) (F d : ℝ) (n : ℕ) : Prop :=
  ∀ u c, Ticket Pass F k u c → u ∈ S → Pack d u → c.FineR n F u.slack →
    ∀ c' : Catalyst ℝ, c'.GoodR (F^HG) →
      ∃ v, Ticket Pass (F^HG) k' v c' ∧ Gap (depth k) F⁻¹ u v

/-- The assumed continuation law from `Established`, for large enough heights. -/
def Continues (S : Set (Seed ℝ)) (k₀ : ℕ) :=
  ∀ [Zoom] (s : Stage), s.Good → Ev (s.raw ∈ S) → k₀ ≤ s.k → s.Advance

variable {Pass : Test} {S : Set (Seed ℝ)} {k₀ k k' : ℕ}

theorem Gap.symm {n : ℕ} {d : ℝ} {u v : Seed ℝ} (h : Gap n d u v) : Gap n d v u where
  ticks := h.ticks.symm
  charge := (dist_comm ..).trans_le h.charge
  wall := h.wall.symm
  T := h.T.symm
  boost := h.boost.symm
  freq := h.freq.symm
  ink := h.ink.symm
  cloth := h.cloth.symm
  send := h.send.symm
  recv := h.recv.symm
  pot := h.pot.symm
  face := h.face.symm
  loft := h.loft.symm

section AtZoom

variable [Zoom] [FilterTheory] [TransferTheory] [Catalyst.CodecTheory]

theorem step_ev (law : Law Pass) (hc : Continues S k₀) (h₀ : k₀ ≤ k)
    (hk : 1000 ≤ depth k) (hk' : k ≤ k') (hsucc : k' ≤ k+1)
    {d : Hy ℝ} {n : Hy ℕ} (hd : d ≲[thin] 1) (hn : ∀ i, Ev (i ≤ n)) :
    Ev (Step Pass S k k' (freqR 1) d n) := by
  have next [UIdx] : (freqR 1)^HG = freqR HG := by simp [freqR]
  unfold Step
  simp only [next,ev_forall,ev_imp]
  intro u raw hticket hin hpack hfine raw' hstock'
  -- At the checkpoint.
  obtain ⟨s,hp,hfrugal,hready,hlow⟩ :=
    decode_page hd (hticket.mono (·.page)) hpack
  let stage : Stage := ⟨k,s,u,entering,slip⟩
  have he : entering ∈ Set.Icc 0 (1/2) :=
    ⟨entering_bounds.1.le, entering_bounds.2.le.trans (by norm_num)⟩
  have hg : stage.Good := ⟨hp.good,hp.toTraces,hfrugal,hready,hlow,he,
    slip_pos,slip_le,slip_price⟩
  have hkpos := height_pos hk
  have hstock := hticket.mono (·.stock)
  obtain ⟨c,fit,good⟩ := Catalyst.CodecTheory.decode one_pos hstock
  obtain ⟨w,tests⟩ := law.openPass (s:=stage) hkpos hg rfl fit hstock (hticket.mono (·.ok))
  have sharp : c.Sharp s.slack := by
    refine Catalyst.CodecTheory.sharp one_pos hstock fit (fun i => ?_) hp.dial.slack
    filter_upwards [hn i, hfine, freq_unlimited one_pos 1] with _ hi hf h1
    exact Catalyst.CodecTheory.fine_anti h1.le hi hf
  -- Advance.
  obtain ⟨c',fit',good'⟩ := Catalyst.CodecTheory.decode HG_pos hstock'
  obtain ⟨s',hclose,w',out⟩ := hc stage hg hin h₀ w c good sharp tests k' hk' hsucc c' good'
  have hticks : s'.toTicks = s.toTicks := hclose.ticks
  have hdial : Dial s'.toTicks u.toTicks := hticks.symm ▸ hp.dial
  obtain ⟨v,hp',heq,hpage⟩ := encode_page HG_pos hdial out.ready
  have hroom : Room s'.toTicks HG := by
    rw [hticks]
    exact hfrugal.halo.mono (by rarith)
  have hl : (-1 : K)/4 ≤ entering + slip :=
    le_trans (by norm_num) (add_pos entering_bounds.1 slip_pos).le
  have saved := law.save HG_pos (hkpos.trans_le hk') hroom hp' fit' hstock' hl leaving_lt out
  -- Updates through the desired depth.
  have close : s'.CloseTo s (k/(5*HG)) := hclose
  have hgap := hp'.gap hp out.ready hready heq close
    (show Check.rate true HG ≤ HG by rw [Check.rate,Bool.cond_true]; rarith)
    (by rarith) (fun _ hi => depth_cost hk hi)
  filter_upwards [hpage,hstock',saved,hgap] with _ page stock save gap
  exact ⟨v, ⟨page,stock,save⟩, by simpa [stepR,freqR,Real.rpow_neg Zoom.big_pos.le] using gap.symm⟩

end AtZoom

@[instance_reducible] def zoomAt (F : Hy ℝ) (hp : ∀ [UIdx], 0 < F)
    (h : Near atTop F) : Zoom where
  eps := F⁻¹
  pos := inv_pos.mpr (hp)
  tiny := by
    rintro ⟨C,_,hc⟩
    obtain ⟨i,hc,hgt⟩ := (hc.and (h.ev (eventually_gt_atTop C))).exists_point
    rw [abs_one, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv,
      one_le_div hp] at hc
    exact hgt.not_ge hc

/-- The claim to be scheduled at each height. -/
def Grant (Pass : Test) (S : Set (Seed ℝ)) (k : ℕ) (F d : ℝ) (n : ℕ) : Prop :=
  Step Pass S k k F d n ∧ Step Pass S k (k+1) F d n

theorem index_near : Near atTop UIdx.index := near_atTop.mpr ev_index

theorem index_big (c : ℝ) : Ev (c < (UIdx.index:ℝ)) :=
  let ⟨n,hn⟩ := exists_nat_gt c
  (ev_index n).mono fun h => hn.trans_le (Nat.cast_le.mpr h)

theorem subpower [Zoom] :
    freqR 1 ^ ((UIdx.index:ℝ)+1)⁻¹ ≲[thin] 1 := by
  have h (q : ℝ) (hq : q < 0) : Ev (((UIdx.index:ℝ)+1)⁻¹ < -q) := by
    filter_upwards [index_big (-q)⁻¹] with _ hi
    rw [inv_lt_comm₀ (by positivity) (neg_pos.mpr hq)]
    exact hi.trans (lt_add_one _)
  simp only [freqR,Real.rpow_one]
  suffices Zoom.big ^ ((UIdx.index:ℝ)+1)⁻¹ ≲[thin] stepR 0 by simpa
  refine thin_close fun q hq => Budget.Bound.of_le
    (.of_forall (Real.rpow_nonneg Zoom.big_pos.le _)) ?_
  have hb : Ev (1 < Zoom.big) := by simpa [freqR] using freq_unlimited (r:=1) one_pos 1
  filter_upwards [h q hq, hb] with _ he hb using
    Real.rpow_le_rpow_of_exponent_le hb.le he.le

theorem grant_eventually [FilterTheory] [TransferTheory] [Catalyst.CodecTheory]
    (law : Law Pass) (hc : Continues S k₀) (h₀ : k₀ ≤ k) (hk : 1000 ≤ depth k) :
    ∃ p : ℝ, 0 < p ∧ ∃ n, ∀ᶠ F in atTop, Grant Pass S k F (F^p) n := by
  by_contra! h
  have bad (i : ℕ) : ∃ F : ℝ, i+1 ≤ F ∧ ¬ Grant Pass S k F (F ^ ((i:ℝ)+1)⁻¹) i :=
    frequently_atTop.mp (h _ (by positivity) i) _
  choose f hf hn using bad
  let x : Hy ℝ := f UIdx.index
  have hx : Near atTop x :=
    near_atTop.mpr fun c => (index_big c).mono fun he => he.le.trans
      ((le_add_of_nonneg_right zero_le_one).trans (hf _))
  let := zoomAt x (lt_of_lt_of_le (by positivity) (hf _)) hx
  have hgood : Ev (Grant Pass S k (freqR 1) (freqR 1 ^ ((UIdx.index:ℝ)+1)⁻¹) UIdx.index) :=
    (step_ev law hc h₀ hk le_rfl (Nat.le_succ _) subpower ev_index).and
    (step_ev law hc h₀ hk (Nat.le_succ _) le_rfl subpower ev_index)
  have he [UIdx] : freqR 1 = x := by
    rw [freqR,Real.rpow_one]
    exact inv_inv x
  simp only [he] at hgood
  obtain ⟨_,hg⟩ := hgood.exists_point
  exact hn _ hg

/-! ## Scheduling -/

def Adequate (Pass : Test) (S : Set (Seed ℝ)) (Q F : ℝ) (k n : ℕ) : Prop :=
  ∀ f, F ≤ f →
    Grant Pass S k f Q n ∧
    ∀ s : ℝ, s ≤ 1/100 → ∃ c : Catalyst ℝ, c.GoodR f ∧ c.FineR n f s

theorem Grant.lower {F d Q : ℝ} {n : ℕ} (h : Grant Pass S k F d n) (hle : Q ≤ d) :
    Grant Pass S k F Q n :=
  ⟨fun _ _ ht hi hp => h.1 _ _ ht hi (hp.mono hle),
   fun _ _ ht hi hp => h.2 _ _ ht hi (hp.mono hle)⟩

section
variable [FilterTheory] [TransferTheory] [Catalyst.CodecTheory]
  (law : Law Pass) (hc : Continues S k₀) (h₀ : k₀ ≤ k) (hk : 1000 ≤ depth k)
include law hc h₀ hk

theorem schedule_power :
    ∃ p : ℝ, 0 < p ∧ ∃ n, ∀ᶠ F in atTop, ∀ Q ≤ F ^ p, Adequate Pass S Q F k n := by
  obtain ⟨p,hp,n,hn⟩ := grant_eventually law hc h₀ hk
  refine ⟨p,hp,n,?_⟩
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hn.and (Catalyst.CodecTheory.stock n))
  filter_upwards [eventually_ge_atTop x, eventually_ge_atTop 0] with F hF hF₀
  intro Q hQ f hf
  obtain ⟨hg,hs⟩ := hx _ (hF.trans hf)
  exact ⟨hg.lower (hQ.trans (Real.rpow_le_rpow hF₀ hf hp.le)),hs⟩

theorem eventually_adequate (Q : ℝ) :
    ∀ᶠ F in atTop, ∃ n, Adequate Pass S Q F k n := by
  obtain ⟨p,hp,n,H⟩ := schedule_power law hc h₀ hk
  filter_upwards [H, (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop Q)]
    with F hF hQ using ⟨n,hF Q hQ⟩

end

structure Tube where
  center : Seed ℝ
  N : ℕ
  radius : ℝ
  Q : ℝ

def Tube.Protect (W : Tube) (S : Set (Seed ℝ)) : Prop :=
  ∀ u : Seed ℝ, u.Filed → Gap W.N W.radius W.center u →
    u ∈ S ∧ Pack W.Q u ∧ ¬u.Exact

structure Node where
  u : Seed ℝ
  c : Catalyst ℝ
  k : ℕ
  F : ℝ

structure Admits (Pass : Test) (S : Set (Seed ℝ)) (k₀ : ℕ) (W : Tube) (a : Node) : Prop where
  ticket : Ticket Pass a.F a.k a.u a.c
  near : Gap W.N (W.radius - 2*a.F⁻¹) W.center a.u
  tall : k₀ ≤ a.k
  deep : max 1000 W.N ≤ depth a.k
  big : 4 ≤ a.F
  speed : ∃ n, Adequate Pass S W.Q a.F a.k n ∧ a.c.FineR n a.F a.u.slack

structure Edge (Pass : Test) (S : Set (Seed ℝ)) (W : Tube) (a b : Node) : Prop where
  gap : Gap (depth a.k) a.F⁻¹ a.u b.u
  double : 2*a.F ≤ b.F
  mono : a.k ≤ b.k
  greedy : (∃ n, Adequate Pass S W.Q a.F (a.k+1) n) → a.k < b.k

private theorem half_of_double {x y : ℝ} (hx : 4 ≤ x) (hy : 2*x ≤ y) :
    y⁻¹ ≤ x⁻¹ / 2 := by
  rw [div_eq_mul_inv, ← mul_inv_rev]
  exact inv_anti₀ (by rarith [hx]) hy

theorem extend {W : Tube} {a : Node} (hW : W.Protect S) (ha : Admits Pass S k₀ W a) :
    ∃ b, Admits Pass S k₀ W b ∧ Edge Pass S W a b := by
  obtain ⟨n,had,hfine⟩ := ha.speed
  have hb := ha.big
  have hF : 1 ≤ a.F := by linarith only [hb]
  have hpos : 0 < a.F := zero_lt_one.trans_le hF
  obtain ⟨hin,hpack,_⟩ := hW _ ha.ticket.page.filed (ha.near.mono le_rfl
    (sub_le_self _ (by positivity)))
  let D := a.F ^ HG
  have hD : 2*a.F ≤ D := calc
    _ ≤ a.F ^ (2:ℝ) := by
      rw [Real.rpow_two, sq]
      gcongr
      linarith
    _ ≤ D := Real.rpow_le_rpow_of_exponent_le hF (by rarith)
  have hFD : a.F ≤ D := by linarith only [hD,hpos]
  have grant := (had _ le_rfl).1
  let Ready (j) := ∃ m, Adequate Pass S W.Q a.F j m
  have pick : ∃ j, a.k ≤ j ∧ Ready j ∧ (Ready (a.k+1) → a.k < j) ∧
      Step Pass S a.k j a.F W.Q n := by
    by_cases h : Ready (a.k+1)
    · exact ⟨_, Nat.le_succ _, h, fun _ => Nat.lt_succ_self _, grant.2⟩
    · exact ⟨_, le_rfl, ⟨n,had⟩, fun g => (h g).elim, grant.1⟩
  obtain ⟨j,hj,⟨m,hm⟩,greedy,hstep⟩ := pick
  obtain ⟨c,hc,hcm⟩ := (hm D hFD).2 a.u.slack
    (ha.ticket.page.ticks.slack_le.trans (by norm_num))
  obtain ⟨u,ticket,gap⟩ := hstep _ _ ha.ticket hin hpack hfine c hc
  have hslack : a.u.slack = u.slack := congrArg Ticks.slack gap.ticks
  rw [hslack] at hcm
  have near : Gap W.N (W.radius - 2*D⁻¹) W.center u :=
    ha.near.trans (gap.mono ((le_max_right ..).trans ha.deep) le_rfl)
      (by linarith only [half_of_double hb hD])
  exact ⟨⟨u,c,j,D⟩, ⟨ticket,near,ha.tall.trans hj,ha.deep.trans (depth_mono hj),
      hb.trans hFD,m,(fun _ hf => hm _ (hFD.trans hf)),hcm⟩, gap,hD,hj,greedy⟩

private theorem chain {W : Tube} {a : Node} (hW : W.Protect S) (ha : Admits Pass S k₀ W a) :
    ∃ x : ℕ → Node, (∀ j, Admits Pass S k₀ W (x j)) ∧
      ∀ j, Edge Pass S W (x j) (x (j+1)) := by
  let T := {b // Admits Pass S k₀ W b}
  have step (c : T) : ∃ b : T, Edge Pass S W c.1 b.1 :=
    let ⟨b,hb,e⟩ := extend hW c.2
    ⟨⟨b,hb⟩,e⟩
  choose f hf using step
  let x : ℕ → T := Nat.rec ⟨a,ha⟩ (fun _ => f)
  exact ⟨fun j => (x j).1, fun j => (x j).2, fun j => hf (x j)⟩

section
variable {W : Tube} {x : ℕ → Node} (ha : ∀ j, Admits Pass S k₀ W (x j))
    (he : ∀ j, Edge Pass S W (x j) (x (j+1)))
include ha he

private theorem node_big : Tendsto (fun j => (x j).F) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
  induction j with
  | zero => simpa using (show (0:ℝ) ≤ 4 by norm_num).trans (ha 0).big
  | succ j ih =>
    rw [Nat.cast_succ]
    refine le_trans ?_ (he j).double
    rarith [ih,(ha j).big]

variable [FilterTheory] [TransferTheory] [Catalyst.CodecTheory]

private theorem node_plan (law : Law Pass) (hc : Continues S k₀) :
    Plan (fun j => depth (x j).k) (fun j => (x j).F⁻¹) := by
  have mono := monotone_nat_of_le_succ fun j => (he j).mono
  refine ⟨depth_mono.comp mono, ?_, fun j => half_of_double (ha j).big (he j).double⟩
  suffices ∀ k : ℕ, ∃ j, k ≤ (x j).k from fun n =>
    let ⟨k,hk⟩ := depth_high n
    let ⟨j,hj⟩ := this k
    ⟨j,hk.trans (depth_mono hj)⟩
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    have low := (ha j).tall.trans (Nat.le_succ _)
    have deep := (le_max_left ..).trans ((ha j).deep.trans (depth_mono (Nat.le_succ _)))
    obtain ⟨i,hi,had⟩ := ((eventually_ge_atTop j).and
      ((node_big ha he).eventually (eventually_adequate law hc low deep W.Q))).exists
    have hm : (x j).k ≤ (x i).k := mono hi
    rcases lt_or_eq_of_le hm with h | h
    · exact ⟨i,hj.trans_lt h⟩
    · rw [h] at had
      exact ⟨i+1,(hj.trans hm).trans_lt ((he i).greedy had)⟩

end

/-- Iterate inside the protected tube, through to a smooth limit.
An exact solution there is an immediate contradiction. We use a zoom
(any one) to certify exactness. -/
theorem exclusion [Zoom] [FilterTheory] [TransferTheory] [Catalyst.CodecTheory]
    (law : Law Pass) (hc : Continues S k₀) (W : Tube) (hW : W.Protect S)
    (a : Node) (had : Admits Pass S k₀ W a) : False := by
  obtain ⟨x,ha,he⟩ := chain hW had
  have plan := node_plan ha he law hc
  obtain ⟨t,ht,hlim⟩ := plan.complete (fun j => (ha j).ticket.page.filed) (fun j => (he j).gap)
  have near : Gap W.N W.radius W.center t :=
    (ha 0).near.trans ((hlim 0).mono ((le_max_right ..).trans (ha 0).deep) le_rfl)
      (sub_add_cancel ..).le
  apply (hW _ ht near).2.2
  -- Choose indices far enough out.
  obtain ⟨s,hp⟩ := print_fixed ht
  have hex : Ev (∃ j, UIdx.index ≤ depth (x j).k ∧ 2*(x j).F⁻¹ ≤ stepR UIdx.index) := by
    apply Ev.of_forall
    intro i
    obtain ⟨j,hj⟩ := plan.deep UIdx.index
    obtain ⟨m,hm,hbig⟩ := ((eventually_ge_atTop j).and
      ((node_big ha he).eventually (eventually_ge_atTop (2/stepR UIdx.index)))).exists
    refine ⟨m,hj.trans (plan.mono hm), ?_⟩
    have hpos := lt_of_lt_of_le (show (0:ℝ) < 4 by norm_num) (ha m).big
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    exact (div_le_iff₀' (stepR_pos _)).mp hbig
  obtain ⟨j,hj⟩ := ev_exists.mp hex
  have hsmall (p : ℝ) : Ev (2*(x j).F⁻¹ < stepR p) := by
    have hb : Ev (1 < Zoom.big) := by simpa [freqR] using freq_unlimited (r:=1) one_pos 1
    filter_upwards [hj.right,index_big p,hb] with _ hd hi hb
    exact hd.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hb (neg_lt_neg hi))
  have hg (n : ℕ) : Ev (Gap n (stepR n) t (x j).u) := by
    filter_upwards [hj.left, ev_index n, hsmall n] with _ hd hi hs
    exact (hlim j).symm.mono (hi.trans hd) hs.le
  refine law.last (hp.replace (.of_forall (ha _).ticket.page.filed) hg) hp
    (.of_forall (hlim j).ticks) ?_ (.of_forall (ha j).big)
    (.of_forall (height_pos ((le_max_left ..).trans (ha _).deep)))
    (.of_forall (ha j).ticket.ok)
  refine flat_iff.mpr fun p => ?_
  filter_upwards [hsmall p] with _ hs
  have hpos := inv_pos.mpr (lt_of_lt_of_le (show (0:ℝ) < 4 by norm_num) (ha j).big)
  rw [abs_of_pos hpos]
  exact (lt_mul_of_one_lt_left hpos one_lt_two).trans hs

/-! ## Getting a foothold -/

section
variable [Zoom]

private theorem reserve {r q : ℝ} (hr : q < r) :
    Ev (stepR r ≤ stepR q - 2*(freqR r)⁻¹) := by
  have h : stepR r * 3 ≲[thin] stepR r := (Budget.Bound.refl _).mul_right (.const _)
  filter_upwards [thin_lt h hr] with _ h
  rw [freq_step,stepR_neg,inv_inv]
  linarith only [(le_abs_self _).trans h.le]

private theorem fast {p d r : ℝ} (n : ℕ) (hd : 0 < d) (hr : d < r*p) :
    Ev (freqR d + stepR n ≤ freqR r ^ p) := by
  have h : freqR d + stepR n ≲[thin] stepR (-d) := by
    simp only [freq_step]
    exact (Budget.Bound.refl _).add (stepR_thin_iff.mpr
      ((neg_neg_of_pos hd).le.trans (by positivity)))
  filter_upwards [thin_lt h (neg_lt_neg hr)] with _ h
  rw [freqR, freqR, ← Real.rpow_mul Zoom.big_pos.le]
  simpa only [freqR,stepR,neg_neg] using (le_abs_self _).trans h.le

omit [Zoom] in
private theorem depth_cost' {i : ℕ} {r : ℝ} (hk : 1000 ≤ depth k) (hr : 0 < r)
    (hi : i ≤ depth k) :
    r < r * (k/(5*HG)) - i*r := by
  have h : (i : ℝ) ≤ i*HG := le_mul_of_one_le_right (by positivity) (by rarith)
  rw [mul_comm _ r, ← mul_sub]
  exact lt_mul_of_one_lt_right hr ((depth_cost hk hi).trans_le (by gcongr))

variable [FilterTheory] [TransferTheory] [Catalyst.CodecTheory]

theorem iterate (law : Law Pass) (m : Model) (hm : m.Good) (hprep : m.Prepared)
    (hest : Established m (fun s => s.Advance)) : m.Final := by
  by_contra hbad
  obtain ⟨S,henv,k₀,hc⟩ := hest
  change Continues S k₀ at hc
  have havoid : Envelope m {t | ¬t.Exact} :=
    fun _ ht => ev_not.mpr fun he => hbad ⟨_,ht,he⟩
  -- A forbidden tube around some representatives.
  obtain ⟨u,hu⟩ := first_print hm
  have hprint : Printed m.seed u := ⟨hu.toTraces,hm.ticks⟩
  obtain ⟨w,rate,hready⟩ := hm.ready
  obtain ⟨d,hd,hpack⟩ := hprint.pack hready
  obtain ⟨n,htube⟩ := envelope_tube (henv.inter havoid) hm hu
  let N := max 1000 n
  let W : Hy Tube := ⟨u,N,stepR n,freqR d + stepR n⟩
  have hN : 1000 ≤ N := le_max_left ..
  have hprotect : Ev (W.Protect S) := by
    filter_upwards [htube,hpack] with _ ht hp
    intro v hv hg
    have h := ht _ hv (hg.mono (le_max_right ..) le_rfl)
    exact ⟨h.1,hp.grow hg hN le_rfl,h.2⟩
  -- Choose height first; then allow a sufficiently large frequency relative
  -- to this height and all parameters.
  obtain ⟨j,hj⟩ := depth_high N
  obtain ⟨k,hk,starts⟩ := hprep (max j k₀)
  obtain ⟨hk,hk₀⟩ := max_le_iff.mp hk
  have hdeep := hj.trans (depth_mono hk)
  have hk' := hN.trans hdeep
  obtain ⟨p,hp,l,had⟩ := schedule_power law hc hk₀ hk'
  obtain ⟨z,hz⟩ := exists_price m.seed.halo⁻¹
  obtain ⟨b,hb⟩ := exists_gt (max (max (n : ℝ) rate) (max (d/p) (-z/(σG/1000))))
  obtain ⟨r,hr,raw,c,hstock,hfine,fit,_,s,hclose,w',out⟩ := starts b
  have high := hb.trans_le hr
  simp only [max_lt_iff] at high
  obtain ⟨⟨hn,hrate⟩,hd',hz'⟩ := high
  have hpos := (Nat.cast_nonneg _).trans_lt hn
  have hroom : Room s.toTicks r := by
    rw [hclose.ticks]
    have h : -z < r*(σG/1000) := (div_lt_iff₀ (by rarith)).mp hz'
    exact hz.mono (neg_le.mp h.le)
  -- Ticket within the tube.
  have dial : Dial s.toTicks m.rawTicks := hclose.ticks.symm ▸ ⟨hm.reads,hm.ticks,hm.raw⟩
  obtain ⟨v,hv,heq,hpage⟩ := encode_page hpos dial out.ready
  have saved := law.save hpos (height_pos hk') hroom hv fit hstock le_rfl
    (lt_trans (by norm_num) (iris_bounds hpos).1) out
  have he : Ev (v.toTicks = u.toTicks) := by
    filter_upwards [heq,hu.ticks_eq] with _ h e using h.trans e.symm
  have hgap : Ev (Gap N (stepR r) v u) := by
    refine hv.gap hprint out.ready hready he hclose ?_ hrate.le
      (fun i hi => depth_cost' hk' hpos (hi.trans hdeep))
    rw [Check.rate, Bool.cond_true]
    exact mul_le_of_le_one_right hpos.le (by rarith)
  let a : Hy Node := ⟨v,raw,k,freqR r⟩
  have had' : Ev (Adequate Pass S W.Q (freqR r) k l) := by
    have h : Near atTop (freqR r) :=
      near_atTop.mpr (fun _ => (freq_unlimited hpos _).mono (·.le))
    filter_upwards [h.ev had,fast n hd ((div_lt_iff₀ hp).mp hd')] with _ h g using h _ g
  have hnode : Ev (Admits Pass S k₀ W a) := by
    filter_upwards [hpage,hstock,saved,hgap,reserve hn,freq_unlimited hpos 4,had',hfine l,heq]
      with _ page stock save gap money big ad fine eq
    have hslack : a.u.slack = m.rawTicks.slack := congrArg Ticks.slack eq
    exact ⟨⟨page,stock,save⟩, gap.symm.mono le_rfl money, hk₀, max_le hk' hdeep, big.le,
      l, ad, by rw [hslack]; exact fine⟩
  obtain ⟨_,hW,ha⟩ := (hprotect.and hnode).exists_point
  exact exclusion law hc _ hW _ ha

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
