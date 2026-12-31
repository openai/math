module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Staircase

SB Ra, Rb; PRS I.C.7. Construction with distinguished corners, from:

* a radial family (`Deck`), with its two shot knobs independently
  adjustable in a region covering a diagonal, and
* exceptional-amplitude control on analytic one-parameter scans.

Parameter of one side: width (strictly positive on actual shots)
and amplitude. We work near the diagonal at width zero, up to
criticality (first zero of the limiting first-horizon rate).
Thus rates on both sides can be sent to zero. Use tiny stair steps
and move one side at a time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open Pair

abbrev Knob := ℝ × ℝ
abbrev Settle := Bool → Knob

structure Deck where
  /-- Horizon rate -/
  k : Knob → ℝ
  U : Set Settle
  pair : Settle → Pair
  side : Bool → Knob → Half

namespace Deck

variable (d : Deck)

/-- The range along the diagonal, up to a first zero. -/
def range : Set ℝ := {a | 0 ≤ a ∧ ∀ x ∈ Icc 0 a, 0 < d.k (0,x)}

/-- Settings usable physically. -/
def Use (s : Settle) : Prop :=
  s ∈ d.U ∧ (∀ i, 0 < (s i).1) ∧ ((s false).2 = 0 ↔ (s true).2 = 0)

def diagonal (v a : ℝ) : Settle := fun _ => (v,a)

def scan (v : ℝ) : ℝ → Pair := d.pair ∘ diagonal v

structure Good : Prop where
  cont : ∀ a : ℝ, ContinuousAt d.k (0,a)
  start : 0 < d.k (0,0)
  decay : ∀ ε > 0, ∀ᶠ a in atTop, d.k (0,a) < ε
  isOpen : IsOpen d.U
  diag : ∀ a ∈ d.range, diagonal 0 a ∈ d.U
  valid : ∀ s, d.Use s → (d.pair s).Valid
  live : ∀ s, d.Use s → ((d.pair s).Live ↔ (s false).2 ≠ 0)
  rate : ∀ s, d.Use s → ∀ i, (d.pair s).κ i = d.k (s i)
  half : ∀ s, d.Use s → ∀ i, (d.pair s).half i = d.side i (s i)
  long : ∀ B : ℝ, ∃ δ > 0, ∀ s, d.Use s → ∀ i, (d.pair s).κ i < δ → B ≤ (d.pair s).c i
  smooth : ∀ (f : ℝ → Settle) (x : ℝ), ContDiffAt ℝ ∞ f x → (∀ᶠ t in 𝓝 x, d.Use (f t)) →
    SmoothAt (d.pair ∘ f) x
  arc : ∀ v > 0, ∀ a > 0, (∀ x ∈ Icc 0 a, diagonal v x ∈ d.U) → ∀ i, Arc (d.scan v) i a

end Deck

end
end

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

namespace Deck
open scoped RealArith

open Pair

/-! ## Tiles along the diagonal -/

structure Tile (d : Deck) where
  a : ℝ
  b : ℝ
  h : ℝ
  pos : 0 < b
  height : 0 < h
  inside : b ∈ d.range
  scan : ∀ v ∈ Ioo 0 h, ∀ x ∈ Icc 0 b, diagonal v x ∈ d.U
  box : ∀ s : Settle, (∀ i, s i ∈ Ioo 0 h ×ˢ Ioo a b) → s ∈ d.U
  rate : ∀ c ∈ Ioo a b, ∀ p ∈ Ioo 0 h ×ˢ Ioo a b,
    d.k p < 2 * d.k (0,c) ∧ |(d.k p)⁻¹ - (d.k (0,c))⁻¹| < 0.001/2

variable {d : Deck} {a b : ℝ}

def Tile.base (T : Tile d) : Set ℝ := Ioo T.a T.b

def Tile.rect (T : Tile d) : Set Knob := Ioo 0 T.h ×ˢ T.base

theorem start (g : d.Good) : 0 ∈ d.range :=
  ⟨le_rfl,fun _ ha => le_antisymm ha.2 ha.1 ▸ g.start⟩

theorem below (ha : a ∈ d.range) (hb : b ∈ Icc 0 a) : b ∈ d.range :=
  ⟨hb.1,fun _ hx => ha.2 _ ⟨hx.1,hx.2.trans hb.2⟩⟩

theorem above (g : d.Good) (ha : a ∈ d.range) : ∃ b ∈ d.range, a < b := by
  have hp := ha.2 a ⟨ha.1,le_rfl⟩
  have ev : ∀ᶠ x in 𝓝 a, 0 < d.k (0,x) :=
    ((g.cont a).comp (continuousAt_const.prodMk continuousAt_id)).eventually (lt_mem_nhds hp)
  obtain ⟨b,hb,h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds ev)
  refine ⟨b, ⟨ha.1.trans hb.le, fun x hx => ?_⟩, hb⟩
  exact (le_total x a).elim (fun hxa => ha.2 _ ⟨hx.1,hxa⟩) (fun hxa => h ⟨hxa,hx.2⟩)

theorem scan_cover (g : d.Good) (ha : a ∈ d.range) :
    ∃ h > 0, ∀ v ∈ Ioo 0 h, ∀ x ∈ Icc 0 a, diagonal v x ∈ d.U := by
  let f := Function.uncurry diagonal
  have c : Continuous f := continuous_pi fun _ => continuous_id
  have sub : {0} ×ˢ Icc 0 a ⊆ f ⁻¹' d.U := by
    rintro ⟨v,x⟩ ⟨hv,hx⟩; obtain rfl := mem_singleton_iff.mp hv
    exact g.diag x (below ha hx)
  obtain ⟨_,_,h,_,hu,hv,hsub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc (g.isOpen.preimage c) sub
  obtain ⟨b,hb,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (h.mem_nhds (hu rfl)))
  exact ⟨b,hb,fun w hw x hx => @hsub (w,x) ⟨h' hw,hv hx⟩⟩

theorem cover (g : d.Good) (ha : a ∈ d.range) : ∃ T : Tile d, a ∈ T.base := by
  obtain ⟨b,hr,hab⟩ := above g ha
  obtain ⟨u,hu,hscan⟩ := scan_cover g hr
  obtain ⟨v,hv,hbox⟩ := Metric.isOpen_iff.mp g.isOpen _ (g.diag _ ha)
  have hp := ha.2 a ⟨ha.1,le_rfl⟩
  have ev : ∀ᶠ z : Knob × ℝ in 𝓝 ((0,a),a),
      d.k z.1 < 2 * d.k (0,z.2) ∧ |(d.k z.1)⁻¹ - (d.k (0,z.2))⁻¹| < 0.001/2 := by
    have l : ContinuousAt (fun z : Knob × ℝ => d.k z.1) ((0,a),a) :=
      (g.cont a).comp_of_eq continuousAt_fst rfl
    have r : ContinuousAt (fun z : Knob × ℝ => d.k (0,z.2)) ((0,a),a) :=
      (g.cont a).comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl
    apply Eventually.and
    · exact l.eventually_lt (continuousAt_const.mul r) (by dsimp; rarith [hp])
    · exact (((l.inv₀ hp.ne').sub (r.inv₀ hp.ne')).abs).eventually_lt
        continuousAt_const (by norm_num)
  obtain ⟨w,hw,hrate⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨ε,hε,e⟩ := exists_between (lt_min (lt_min hu hv) (lt_min hw (sub_pos.mpr hab)))
  simp only [lt_min_iff] at e
  obtain ⟨⟨eu,ev'⟩,ew,eb⟩ := e
  have hb : a+ε ≤ b := by rarith [eb]
  have hp' : 0 < a+ε := add_pos_of_nonneg_of_pos ha.1 hε
  have dist₂ (x : ℝ) (hx : x ∈ Ioo (a-ε) (a+ε)) : dist x a < ε := by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by rarith [hx.1],by rarith [hx.2]⟩
  have dist' (p : Knob) (hp : p ∈ Ioo 0 ε ×ˢ Ioo (a-ε) (a+ε)) : dist p (0,a) < ε := by
    rw [Prod.dist_eq]; dsimp
    rw [Real.dist_eq, sub_zero, abs_of_pos hp.1.1]
    exact max_lt hp.1.2 (dist₂ _ hp.2)
  refine ⟨⟨a-ε,a+ε,ε,hp',hε,below hr ⟨hp'.le,hb⟩,
    fun t ht x hx => hscan _ ⟨ht.1,ht.2.trans eu⟩ _ ⟨hx.1,hx.2.trans hb⟩,
    fun s hs => hbox ((dist_pi_lt_iff hv).mpr fun i => (dist' _ (hs i)).trans ev'),
    fun c hc p hp => hrate (y := (p,c)) ?_⟩, sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩
  rw [Prod.dist_eq]
  exact (max_lt (dist' _ hp) (dist₂ _ hc)).trans ew

def Adjacent (d : Deck) (x y : ℝ) : Prop :=
  ∃ T : Tile d, x ∈ T.base ∧ y ∈ T.base

def Step (d : Deck) (x y : ℝ) : Prop :=
  x < y ∧ d.Adjacent x y ∧
  (x+1 ≤ y ∨ ∀ z, d.Adjacent x z → x+z < y+y)

theorem next (g : d.Good) (x : d.range) : ∃ y : d.range, d.Step x y := by
  have ok {y} (h : d.Adjacent x y) (hy : x.val < y) : y ∈ d.range := by
    obtain ⟨T,_,h⟩ := h
    exact below T.inside ⟨x.prop.1.trans hy.le,h.2.le⟩
  by_cases h : ∃ y, d.Adjacent x y ∧ x.val+1 ≤ y
  · obtain ⟨y,h,hy⟩ := h
    have hxy : x.val < y := by rarith [hy]
    exact ⟨⟨y,ok h hxy⟩,hxy,h,Or.inl hy⟩
  let S := {y | d.Adjacent x y}
  have bd : BddAbove S := ⟨x+1, fun y hy => le_of_not_ge fun e => h ⟨y,hy,e⟩⟩
  obtain ⟨T,hT⟩ := cover g x.prop
  obtain ⟨z,hz,hz'⟩ := exists_between hT.2
  have hzS : z ∈ S := ⟨T,hT,hT.1.trans hz,hz'⟩
  have hl := hz.trans_le (le_csSup bd hzS)
  obtain ⟨y,hy,h⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,hzS⟩)
    (add_div_two_lt_right.mpr hl)
  have hy' := (left_lt_add_div_two.mpr hl).trans h
  have tail (z : ℝ) (hz : d.Adjacent x z) : x.val+z < y+y := by
    rarith [h, le_csSup bd (show z ∈ S from hz)]
  exact ⟨⟨y,ok hy hy'⟩,hy',hy,Or.inr tail⟩

theorem decay (g : d.Good) (x : ℕ → ℝ) (hx : ∀ n, x n ∈ d.range)
    (step : ∀ n, d.Step (x n) (x (n+1))) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, d.k (0,x n) < ε := by
  have mono : Monotone x := monotone_nat_of_le_succ fun n => (step n).1.le
  by_cases bd : BddAbove (Set.range x)
  swap
  · rw [not_bddAbove_iff] at bd
    refine (mono.tendsto_atTop_atTop ?_).eventually (g.decay ε he)
    intro b
    obtain ⟨_,⟨n,rfl⟩,h⟩ := bd b
    exact ⟨n,h.le⟩
  let y := ⨆ n, x n
  have ht : Tendsto x atTop (𝓝 y) := tendsto_atTop_ciSup mono bd
  have le (n) : x n ≤ y := le_ciSup bd n
  suffices d.k (0,y) < ε from
    ((g.cont y).tendsto.comp (tendsto_const_nhds.prodMk_nhds ht)).eventually (gt_mem_nhds this)
  by_contra! h
  have hy : y ∈ d.range := by
    refine ⟨(hx 0).1.trans (le 0), fun z hz => ?_⟩
    rcases hz.2.eq_or_lt with e|lt
    · rw [e]; exact he.trans_le h
    obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds lt)).exists
    exact (hx n).2 z ⟨hz.1,hn.le⟩
  obtain ⟨T,hT⟩ := cover g hy
  obtain ⟨z,hz,hz'⟩ := exists_between hT.2
  have ev₁ : ∀ᶠ n in atTop, x n ∈ T.base :=
    ht.eventually (Ioo_mem_nhds hT.1 hT.2)
  have ev₂ : ∀ᶠ n in atTop, y < x n + 1 :=
    (ht.add_const 1).eventually (lt_mem_nhds (by rarith))
  have ev₃ : ∀ᶠ n in atTop, y+y < x n + z :=
    (ht.add_const z).eventually (lt_mem_nhds (by rarith [hz]))
  obtain ⟨n,hx',h₁,h₂⟩ := (ev₁.and (ev₂.and ev₃)).exists
  rcases (step n).2.2 with hx|hx
  · rarith [hx,h₁,le (n+1)]
  · rarith [hx z ⟨T,hx',hT.1.trans hz,hz'⟩,h₂,le (n+1)]

structure Chain (d : Deck) where
  x : ℕ → ℝ
  T : ℕ → Tile d
  zero : x 0 = 0
  nn : ∀ n, 0 ≤ x n
  mem : ∀ n, x n ∈ (T n).base
  mem' : ∀ n, x (n+1) ∈ (T n).base
  decay : ∀ ε > 0, ∀ᶠ n in atTop, d.k (0,x n) < ε

theorem chain (g : d.Good) : Nonempty (Chain d) := by
  choose f hf using next g
  let x : ℕ → d.range := Nat.rec ⟨0,start g⟩ fun _ => f
  have step (n : ℕ) : d.Step (x n).val (x (n+1)).val := by
    exact hf (x n)
  choose T h h' using fun n => (step n).2.1
  exact ⟨⟨_, T, rfl, fun n => (x n).prop.1, h, h',
    decay g _ (fun n => (x n).prop) step⟩⟩

/-! ## Exceptional amplitudes and distinguished corners -/

variable {G : ℝ → Pair} {i : Bool} {L : ℝ}

theorem analytic (h : Arc G i L) :
    AnalyticOnNhd ℝ (fun a => (G a).b i) (Icc 0 L) := by
  intro a ha
  obtain ⟨r,hr,_,_,_,_,E,good,real⟩ := h.extension a ha
  have hd : DifferentiableOn ℂ E.b (Metric.ball a r) :=
    fun _ hz => (good.b _ hz).differentiableWithinAt
  have han : AnalyticAt ℝ E.b (a : ℂ) :=
    (hd.analyticOnNhd Metric.isOpen_ball _ (Metric.mem_ball_self hr)).restrictScalars
  have hc : AnalyticAt ℝ (fun x : ℝ => (E.b x).re) a :=
    (Complex.reCLM.analyticAt _).comp
      (han.comp (show AnalyticAt ℝ Complex.ofReal a from Complex.ofRealCLM.analyticAt _))
  apply hc.congr
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (Metric.ball_mem_nhds _ hr)]
    with x hx
  rw [(real _ hx).b, Complex.ofReal_re]

theorem finite (h : Arc G i L) (n : ℝ) : {a ∈ Icc 0 L | 2*(G a).b i = n}.Finite := by
  let S := {a ∈ Icc 0 L | 2*(G a).b i = n}
  by_contra h'
  obtain ⟨a,ha,acc⟩ := (show S.Infinite from h').exists_accPt_of_subset_isCompact
    isCompact_Icc (sep_subset _ _)
  have fr : ∃ᶠ x in 𝓝[≠] a, x ∈ S := frequently_iff_neBot.mpr acc
  have eq : EqOn (fun x => 2*(G x).b i) (fun _ => (n : ℝ)) (Icc 0 L) :=
    (analyticOnNhd_const.mul (analytic h)).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const isPreconnected_Icc ha (fr.mono fun _ hx => hx.2)
  have val (x : ℝ) (hx : x ∈ Icc 0 L) : 0 < x ↔ 2 < (n : ℝ) := by
    have e : 2 * (G x).b i = n := eq hx
    rw [← h.live _ hx, (h.valid x hx).live_iff_b i]
    constructor
    · intro h; rarith [e,h]
    · intro h; rarith [e,h]
  exact lt_irrefl _ ((val 0 ⟨le_rfl,h.pos.le⟩).mpr ((val L ⟨h.pos.le,le_rfl⟩).mp h.pos))

/-- The analytic rate is nonconstant on every interval. Thus when
choosing a distinguished pair we may prescribe their rate ordering. -/
theorem split (h : Arc G i L) (ha : a < b) (sub : Ioo a b ⊆ Icc 0 L)
    (j : Bool) :
    ∃ l r : Bool → ℝ,
      (∀ k, l k < r k ∧ Ioo (l k) (r k) ⊆ Ioo a b) ∧
      ∀ z ∈ Ioo (l j) (r j), ∀ w ∈ Ioo (l (!j)) (r (!j)), (G z).b i < (G w).b i := by
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, (G x).b i < (G y).b i := by
    by_contra! h'
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ha
    refine Ioo_infinite ha ((finite h (2*(G x).b i)).subset fun y hy =>
      ⟨sub hy, ?_⟩)
    rw [le_antisymm (h' x hx y hy) (h' y hy x hx)]
  obtain ⟨c,hxc,hcy⟩ := exists_between hxy
  have fc (x) (hx : x ∈ Ioo a b) := (analytic h x (sub hx)).continuousAt
  obtain ⟨u,v,hu,hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) (fc x hx (gt_mem_nhds hxc)))
  obtain ⟨p,q,hp,hP⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hy) (fc y hy (lt_mem_nhds hcy)))
  refine ⟨fun i => if i = j then u else p, fun i => if i = j then v else q, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact ⟨hu.1.trans hu.2, hU.trans inter_subset_left⟩
    · exact ⟨hp.1.trans hp.2, hP.trans inter_subset_left⟩
  · simp only [ite_true, ite_eq_right (Bool.not_ne_self _)]
    exact fun z hz w hw => lt_trans (b := c) (hU hz).2 (hP hw).2

variable {test : Test}

def Weak (test : Test) (p : Pair) (i : Bool) : Prop :=
  ∀ z : ℂ, z.re = 0 → test (p.half i) 0 z

def Strong (test : Test) (p : Pair) (i : Bool) : Prop :=
  p.AxisPass test i ∧ ∀ n : ℕ, 2*p.b i ≠ n

def failed (test : Test) (p : Pair) (i : Bool) : Set ℂ :=
  ⋃ m, {z : ℂ | 0 ≤ z.re ∧ ¬test (p.half i) m z}

theorem pick (sp : Spectrum test) (h : Arc G i L) (ha : a < b)
    (sub : Ioo a b ⊆ Icc 0 L) {S : Set ℂ} (cnt : S.Countable) (hn : ∀ z ∈ S, 0 ≤ z.re) :
    ∃ x ∈ Ioo a b, Strong test (G x) i ∧
      (∀ z ∈ S, ∀ m, test ((G x).half i) m z) ∧ (failed test (G x) i).Countable := by
  have gen := sp _ _ _ h
  have c₁ := countable_iUnion fun m => (gen.axis m).countable
  have c₂ := countable_iUnion fun n : ℕ => (finite h n).countable
  have c₃ := cnt.biUnion fun z hz => countable_iUnion fun m => gen.horizontal m z (hn _ hz)
  have out : ∀ {T : Set ℝ}, T.Countable → ∃ x ∈ Ioo a b, x ∉ T := by
    intro T c
    by_contra! h
    exact ha.not_ge (Cardinal.Real.Ioo_countable_iff.mp (c.mono h))
  obtain ⟨x,hx,ok⟩ := out ((c₁.union c₂).union c₃)
  refine ⟨x,hx,⟨?_,?_⟩,?_,countable_iUnion fun m => gen.vertical m _ (sub hx)⟩
  · intro m z hz
    by_contra h
    exact ok (Or.inl (Or.inl (mem_iUnion.mpr ⟨m,sub hx,z,hz,h⟩)))
  · intro n h
    exact ok (Or.inl (Or.inr (mem_iUnion.mpr ⟨n,sub hx,h⟩)))
  · intro z hz m
    by_contra h
    exact ok (Or.inr (mem_iUnion₂.mpr ⟨z,hz,mem_iUnion.mpr ⟨m,sub hx,h⟩⟩))

theorem initial (sp : Spectrum test) (h : Arc G i L) :
    ∃ r > 0, ∀ a ∈ Icc 0 L, a < r → Weak test (G a) i := by
  have gen := sp _ _ _ h
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (gen.axis 0).isClosed.isOpen_compl 0
    (by rintro ⟨_,z,hz,no⟩; exact no (gen.vacuum 0 z hz.ge))
  refine ⟨r,hr,fun a ha har z hz => ?_⟩
  by_contra no
  have m : a ∈ Metric.ball 0 r := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
  exact h m ⟨ha,z,hz,no⟩

/-- A distinguished setting in one tile, with room also in the tile
on the other side of it. For a tile at zero amplitude we can arrange
to reach such a setting directly from vacuum with radial passing. -/
structure Corner (test : Test) (T S : Tile d) where
  v : ℝ
  amp : Bool → ℝ
  height : v ∈ Ioo 0 T.h
  prev : v ∈ Ioo 0 S.h
  pos : ∀ i, 0 < amp i
  mem : ∀ i, amp i ∈ T.base
  prev_mem : ∀ i, amp i ∈ S.base
  strong : ∀ i, Strong test (d.scan v (amp i)) i
  right : ∀ z : ℂ, 0 ≤ z.re → ∃ i, ∀ m, test ((d.scan v (amp i)).half i) m z

def Corner.param {T S : Tile d} (c : Corner test T S) : Settle :=
  fun i => (c.v,c.amp i)

def Corner.Initial {T S : Tile d} (c : Corner test T S) : Prop :=
  ∀ a ∈ Icc 0 (c.amp false), Weak test (d.scan c.v a) false

theorem corner (g : d.Good) (sp : Spectrum test) {T S : Tile d} {x : ℝ}
    (hT : x ∈ T.base) (hS : x ∈ S.base) (nn : 0 ≤ x) (j : Bool) :
    ∃ c : Corner test T S, (x = 0 → c.Initial) ∧
      (d.k (c.param j))⁻¹ < (d.k (c.param (!j)))⁻¹ := by
  obtain ⟨v,hv,h⟩ := exists_between (lt_min T.height S.height)
  obtain ⟨tv,sv⟩ := lt_min_iff.mp h
  have arc := g.arc v hv _ T.pos (T.scan v ⟨hv,tv⟩)
  obtain ⟨r,hr,weak⟩ := initial sp (arc false)
  obtain ⟨y,hxy,hy⟩ := exists_between (lt_min (lt_min hT.2 hS.2) (lt_add_of_pos_right x hr))
  simp only [lt_min_iff] at hy
  have sub : Ioo x y ⊆ Icc 0 T.b := fun a ha =>
    ⟨nn.trans ha.1.le,(ha.2.trans hy.1.1).le⟩
  obtain ⟨l,r,hbox,hsep⟩ := split (arc false) hxy sub j
  obtain ⟨a,hal,strong,_,cnt⟩ := pick sp (arc false) (hbox false).1
    ((hbox false).2.trans sub) countable_empty (fun _ hz => hz.elim)
  obtain ⟨b,hbl,strong',right,_⟩ := pick sp (arc true) (hbox true).1
    ((hbox true).2.trans sub) cnt (fun z hz => by obtain ⟨_,h,_⟩ := mem_iUnion.mp hz; exact h)
  let amp : Bool → ℝ := fun i => cond i b a
  have hav (i) : amp i ∈ Ioo (l i) (r i) := by cases i; exact hal; exact hbl
  have hm (i) : amp i ∈ Ioo x y := (hbox i).2 (hav i)
  have ha : a ∈ Ioo x y := hm false
  refine ⟨⟨v,amp,⟨hv,tv⟩,⟨hv,sv⟩,fun i => nn.trans_lt (hm i).1,
    fun i => ⟨hT.1.trans (hm i).1,(hm i).2.trans hy.1.1⟩,
    fun i => ⟨hS.1.trans (hm i).1,(hm i).2.trans hy.1.2⟩,
    fun i => by cases i; exact strong; exact strong',
    fun z hz => ?_⟩, fun hx a' h' => ?_, ?_⟩
  · by_cases h : z ∈ failed test (d.scan v a) false
    · exact ⟨true,right z h⟩
    · refine ⟨false,fun m => ?_⟩
      by_contra e; exact h (mem_iUnion.mpr ⟨m,hz,e⟩)
  · exact weak _ ⟨h'.1,h'.2.trans (sub ha).2⟩
      (h'.2.trans_lt (ha.2.trans (by rarith [hy.2,hx])))
  · have use (i) : d.Use (diagonal v (amp i)) :=
      ⟨T.scan v ⟨hv,tv⟩ _ (sub (hm i)), fun _ => hv, Iff.rfl⟩
    have eq (i) : (d.scan v (amp i)).b false = (d.k (v, amp i))⁻¹ :=
      congrArg Inv.inv (g.rate _ (use i) false)
    have h := hsep _ (hav j) _ (hav (!j))
    rw [eq,eq] at h
    exact h

/-! ## Drawing the staircase -/

def front (n : ℕ) : Bool := decide (n % 2 = 1)

structure Plot (d : Deck) (test : Test) where
  chain : Chain d
  c : ∀ n, Corner test (chain.T n) (chain.T (n-1))
  initial : (c 0).Initial
  order (n) : (d.k ((c n).param (front n)))⁻¹ < (d.k ((c n).param (!(front n))))⁻¹

theorem plot (g : d.Good) (sp : Spectrum test) : Nonempty (Plot d test) := by
  obtain ⟨C⟩ := chain g
  have hp (n) : C.x n ∈ (C.T (n-1)).base := by
    cases n with
    | zero => exact C.mem 0
    | succ n => exact C.mem' n
  choose c hi using fun n => corner g sp (C.mem n) (hp n) (C.nn n) (front n)
  exact ⟨⟨C,c,(hi 0).1 C.zero,fun n => (hi n).2⟩⟩

namespace Plot

variable (p : Plot d test)

def first (t : ℝ) : Settle := fun i =>
  ((p.c 0).v, Real.smoothTransition t * (p.c 0).amp i)

def frac (n : ℕ) (t : ℝ) (i : Bool) :=
  Real.smoothTransition (2*(t-(n+1)) - cond i 1 0)

def move (n : ℕ) (t : ℝ) : Settle := fun i =>
  frac n t i • ((p.c (n+1)).param i - (p.c n).param i)

def leg (n : ℕ) (t : ℝ) : Settle := (p.c n).param + p.move n t

def path (t : ℝ) : Settle := p.first t + ∑' n : ℕ, p.move n t

variable {t : ℝ}

theorem move_zero (n : ℕ) (ht : t ≤ n+1) : p.move n t = 0 := by
  funext i
  rw [move,frac,Real.smoothTransition.zero_of_nonpos, zero_smul, Pi.zero_apply]
  cases i <;> simp only [cond] <;> rarith [ht]

theorem path_sum (n : ℕ) (ht : t ≤ n+1) :
    p.path t = p.first t + ∑ i ∈ Finset.range n, p.move i t := by
  unfold path
  rw [tsum_eq_sum (s := Finset.range n)]
  exact fun i hi => p.move_zero i (ht.trans (add_le_add_left
    (Nat.cast_le.mpr (le_of_not_gt (mt Finset.mem_range.mpr hi))) 1))

theorem cd (t : ℝ) : ContDiffAt ℝ ∞ p.path t := by
  have f : ContDiffAt ℝ ∞ p.first t :=
    contDiffAt_pi.mpr fun _ =>
      contDiffAt_const.prodMk (Real.smoothTransition.contDiffAt.mul contDiffAt_const)
  have m (i : ℕ) : ContDiffAt ℝ ∞ (p.move i) t := by
    refine contDiffAt_pi.mpr fun j => ?_
    unfold move frac
    exact (Real.smoothTransition.contDiff.comp_contDiffAt t
      ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).sub contDiffAt_const)).smul
      contDiffAt_const
  obtain ⟨n,hn⟩ := exists_nat_gt t
  apply (f.add (ContDiffAt.sum (s := Finset.range n) fun i _ => m i)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with u hu using p.path_sum n (by rarith [hu])

theorem path_first (ht : t ≤ 1) : p.path t = p.first t := by
  simpa using p.path_sum 0 (by simpa using ht)

theorem path_leg (n : ℕ) (ht : t ∈ Icc (n+1 : ℝ) (n+2)) : p.path t = p.leg n t := by
  rw [p.path_sum (n+1) (by push_cast; rarith [ht.2]),Finset.sum_range_succ]
  have hf : p.first t = (p.c 0).param := by
    funext i
    rw [first,Real.smoothTransition.one_of_one_le
      (by rarith [ht.1,Nat.cast_nonneg (α := ℝ) n]),one_mul]; rfl
  have m : ∀ i ∈ Finset.range n,
      p.move i t = (p.c (i+1)).param - (p.c i).param := by
    intro i hi
    have le : (i : ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    funext j
    rw [move,frac,Real.smoothTransition.one_of_one_le,one_smul,Pi.sub_apply]
    cases j <;> simp only [cond] <;> rarith [le,ht.1]
  rw [hf,Finset.sum_congr rfl m,Finset.sum_range_sub (fun i => (p.c i).param),
    ← add_assoc, add_sub_cancel, leg]

theorem leg_fixed (n : ℕ) (t : ℝ) :
    p.leg n t true = (p.c n).param true ∨
    p.leg n t false = (p.c (n+1)).param false := by
  rcases le_total (2*(t-(n+1))) 1 with h|h
  · left
    rw [leg,Pi.add_apply,move,frac,Real.smoothTransition.zero_of_nonpos
      (by exact sub_nonpos.mpr h),zero_smul,add_zero]
  · right
    rw [leg,Pi.add_apply,move,frac,Real.smoothTransition.one_of_one_le
      (by simpa using h),one_smul,add_sub_cancel]

def idx (t : ℝ) : ℕ := ⌊t-1⌋₊

theorem idx_zero (ht : t ≤ 1) : idx t = 0 :=
  Nat.floor_of_nonpos (sub_nonpos.mpr ht)

theorem idx_path (ht : 1 ≤ t) : p.path t = p.leg (idx t) t := by
  unfold idx
  exact p.path_leg _ ⟨by rarith [Nat.floor_le (sub_nonneg.mpr ht)],
    by rarith [Nat.lt_floor_add_one (t-1)]⟩

theorem node (n : ℕ) : p.path (n+1) = (p.c n).param := by
  rw [p.path_leg n ⟨le_rfl, by rarith⟩,leg,p.move_zero n le_rfl,add_zero]

theorem halt (ht : t ≤ 0) : p.path t = diagonal (p.c 0).v 0 := by
  rw [p.path_first (ht.trans zero_le_one)]
  funext i
  rw [first,Real.smoothTransition.zero_of_nonpos ht, zero_mul]; rfl

theorem first_amp (t : ℝ) (i : Bool) : (p.first t i).2 ∈ Icc 0 ((p.c 0).amp i) :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) ((p.c 0).pos _).le,
   mul_le_of_le_one_left ((p.c 0).pos _).le (Real.smoothTransition.le_one _)⟩

theorem safe (t : ℝ) (i : Bool) :
    p.path t i ∈ (p.chain.T (idx t)).rect ∧ (0 < t → 0 < (p.path t i).2) := by
  rcases le_total t 1 with ht|ht
  · rw [p.path_first ht,idx_zero ht]
    have l := (p.chain.mem 0).1
    rw [p.chain.zero] at l
    exact ⟨⟨(p.c 0).height,l.trans_le (p.first_amp t i).1,
      (p.first_amp t i).2.trans_lt ((p.c 0).mem i).2⟩,
      fun ht => mul_pos (Real.smoothTransition.pos_of_pos ht) ((p.c 0).pos i)⟩
  rw [p.idx_path ht]
  generalize idx t = n
  let T := p.chain.T n
  let W := Ioo 0 T.h ×ˢ (T.base ∩ Ioi 0)
  have cv : Convex ℝ W :=
    (convex_Ioo ..).prod ((convex_Ioo ..).inter (convex_Ioi _))
  have h : p.leg n t i ∈ W := by
    rw [leg,Pi.add_apply,move]
    exact cv.add_smul_sub_mem (x := (p.c n).param i) (y := (p.c (n+1)).param i)
      (t := frac n t i)
      ⟨(p.c n).height,(p.c n).mem i,(p.c n).pos i⟩
      ⟨(p.c (n+1)).prev,(p.c (n+1)).prev_mem i,(p.c (n+1)).pos i⟩
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  exact ⟨⟨h.1,h.2.1⟩, fun _ => h.2.2⟩

theorem zero_iff (t : ℝ) (i : Bool) : (p.path t i).2 = 0 ↔ t ≤ 0 := by
  constructor
  · intro h
    exact le_of_not_gt fun ht => ((p.safe t i).2 ht).ne' h
  · intro ht
    rw [p.halt ht]; rfl

theorem use (t : ℝ) : d.Use (p.path t) :=
  ⟨(p.chain.T (idx t)).box _ (fun i => (p.safe t i).1),
    fun i => (p.safe t i).1.1.1, by rw [p.zero_iff,p.zero_iff]⟩

def run : ℝ → Pair := d.pair ∘ p.path

section

variable (g : d.Good)
include g

theorem valid (t : ℝ) : (p.run t).Valid :=
  g.valid _ (p.use _)

theorem rate (t : ℝ) (i : Bool) : (p.run t).κ i = d.k (p.path t i) :=
  g.rate _ (p.use _) i

theorem small (i : Bool) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in atTop, (p.run t).κ i < δ := by
  have ht : Tendsto idx atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  filter_upwards [ht.eventually (p.chain.decay _ (half_pos hδ))] with t ht
  rw [p.rate g]
  rarith [((p.chain.T _).rate _ (p.chain.mem _) _ (p.safe t i).1).1,ht]

theorem spread (t : ℝ) : |(p.run t).b false - (p.run t).b true| < 0.001 := by
  rw [Pair.b,Pair.b,p.rate g,p.rate g]
  have h (i) := ((p.chain.T _).rate _ (p.chain.mem _) _ (p.safe t i).1).2
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add (h false) ((abs_sub_comm ..).trans_lt (h true))).trans_eq
      (add_halves _))

theorem slow (i : Bool) : Tendsto (fun t => (p.run t).b i) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨y,h⟩ := exists_gt (max x 0)
  obtain ⟨hx,hy⟩ := max_lt_iff.mp h
  filter_upwards [p.small g i (inv_pos.mpr hy)] with t ht
  exact hx.le.trans ((lt_inv_comm₀ hy ((p.valid g t).κ_pos i)).mpr ht).le

theorem compare {v a : ℝ} {i : Bool} (h : p.path t i = (v,a)) :
    (p.run t).half i = (d.scan v a).half i ∧ (p.run t).b i = (d.scan v a).b i := by
  have m := (p.safe t i).1
  rw [h] at m
  have u : d.Use (diagonal v a) :=
    ⟨(p.chain.T _).box _ (fun _ => m), fun _ => m.1.1, Iff.rfl⟩
  unfold run scan Pair.b
  simp only [Function.comp_apply,g.half _ u,g.half _ (p.use t),
    g.rate _ u,g.rate _ (p.use t), h]
  exact ⟨rfl,rfl⟩

theorem take {n : ℕ} {i : Bool} (h : p.path t i = (p.c n).param i) :
    Strong test (p.run t) i := by
  have e := p.compare g (v := (p.c n).v) (a := (p.c n).amp i) h
  rw [Strong,AxisPass,e.1,e.2]
  exact (p.c n).strong i

theorem late (ht : 1 ≤ t) : ∃ i, Strong test (p.run t) i := by
  have h := p.leg_fixed (idx t) t
  rw [← p.idx_path ht] at h
  exact h.elim (fun h => ⟨_,p.take g h⟩) (fun h => ⟨_,p.take g h⟩)

theorem radial (t : ℝ) : ∃ i, Weak test (p.run t) i := by
  rcases le_total 1 t with ht|ht
  · exact (p.late g ht).imp fun _ h => h.1 0
  · have e : p.path t false = ((p.c 0).v,(p.first t false).2) := by
      rw [p.path_first ht]; rfl
    refine ⟨false,?_⟩
    rw [Weak,(p.compare g e).1]
    exact p.initial _ (p.first_amp t false)

theorem distinguished (n : ℕ) : (p.run (n+1)).Distinguished test := by
  have h := congrFun (p.node n)
  refine ⟨fun i => (p.take g (h i)).1, fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := (p.c n).right z hz
  exact ⟨i, by rw [(p.compare g (v := (p.c n).v) (a := (p.c n).amp i) (h i)).1]; exact hi⟩

theorem stair (sp : Spectrum test) : Stair test p.run where
  valid := p.valid g
  smooth t := g.smooth _ t (p.cd t) (Eventually.of_forall p.use)
  early t ht := congrArg d.pair ((p.halt ht).trans (p.halt le_rfl).symm)
  live t := (g.live _ (p.use t)).trans (by rw [Ne,p.zero_iff,not_le])
  spread := p.spread g
  alternate i x := by
    obtain ⟨m,h⟩ := exists_nat_gt x
    obtain ⟨n,hn,rfl⟩ : ∃ n ≥ m, front n = i := by
      cases i
      · exact ⟨2*m, by omega, by simp [front]⟩
      · exact ⟨2*m+1, by omega, by simp [front]⟩
    refine ⟨n+1,h.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)), ?_⟩
    simpa [Pair.b, p.rate g, p.node] using p.order n
  slow := p.slow g
  long i := by
    refine tendsto_atTop.2 fun x => ?_
    obtain ⟨δ,hδ,h⟩ := g.long x
    exact (p.small g i hδ).mono fun _ ht => h _ (p.use _) _ ht
  radial := p.radial g
  late := (eventually_ge_atTop 1).mono fun _ ht => p.late g ht
  start i m z hz := by
    have arc := g.arc _ (p.c 0).height.1 _ (p.chain.T 0).pos
      ((p.chain.T 0).scan _ (p.c 0).height) i
    have e : p.run 0 = d.scan (p.c 0).v 0 := congrArg d.pair (p.halt le_rfl)
    rw [e]
    exact (sp _ _ _ arc).vacuum m z hz
  distinguished x := by
    obtain ⟨n,h⟩ := exists_nat_gt x
    exact ⟨n+1,by rarith [h],p.distinguished g n⟩

end

end Plot

/-- Staircase construction, given the radial family. -/
public theorem Good.shooting (g : d.Good) : Pair.Shooting where
  exists_stair _ sp :=
    let ⟨p⟩ := plot g sp
    ⟨_,p.stair g sp⟩

end Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
