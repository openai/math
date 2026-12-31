module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Route
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

open Filter Metric Set Symp
open scoped ContDiff Topology

variable {n : ℕ}

section

/-- The prescribed patches and boxes, order and accuracy.
This stays fixed throughout the cascade. -/
structure Request where
  G : GateTest 2
  k : ℕ
  ε : ℝ
  pos : 0 < ε
  ball : closedBall 0 ε ⊆ G.A

abbrev Chart := PC 2 ≃ P4

namespace Request

def Returns (R : Request) (C : Chart) (D : Dyn n) : Prop :=
  R.G.Return R.k R.ε (canon Q) D.full C

theorem Returns.contDiff {R : Request} {C : Chart} {D : Dyn n}
    (h : R.Returns C D) : ContDiff ℝ 1 C :=
  let ⟨_, _, hc⟩ := h.1
  hc.contDiff

/-- Hits from the gate with chart `C` and map `F` to the output window. -/
def Hit (R : Request) (C : Chart) (rev : Bool) (δ : ℝ) (F : P4 → P4) : Prop :=
  Hits R.G.D R.ε δ (F ∘ C ∘ R.G.box rev)

variable {R : Request} {C : Chart} {rev : Bool} {δ : ℝ}

theorem Hit.eventually {ι : Type*} {l : Filter ι} {f : ι → P4 → P4} {g : P4 → P4}
    (h : R.Hit C rev δ g) (hc : ContDiff ℝ 1 C)
    (hfg : ∀ x, CConv 1 l x f g) : ∀ᶠ i in l, R.Hit C rev δ (f i) :=
  Hits.eventually h R.G.D_compact fun y hy =>
    (chainConv (chainConv ((R.G.cConv_box rev y ⟨hy.1, R.ball hy.2⟩).of_le (by simp))
      (fixed_cConv hc _)) (hfg _) : _)

/-- Hit with some iterate (of length at least `m`). -/
def Live (R : Request) (C : Chart) (rev : Bool) (f : P4 → P4) (m : ℕ)
    (δ : ℝ) (read : P4 → P4) : Prop :=
  ∃ k : ℕ, m ≤ k ∧ R.Hit C rev δ (read ∘ f^[k])

/-- Criterion to move from one access window to another by an iterate.
`len` is a lower bound on the number of steps moved. -/
def Bridge (f : P4 → P4) (read read' : P4 → P4) (len : ℕ) (δ : ℝ) : Prop :=
  Function.Injective read ∧
  ∃ k : ℕ, len ≤ k ∧ ∃ p q : P4 → Q, Incoming p ∧ Small 1 window (δ/2) q ∧
    ∀ᶠ z in 𝓝ˢ window, ∃ x, read x = (z.1, p z) ∧ read' (f^[k] x) = (z.2, q z)

theorem Live.step {f read read' : P4 → P4} {m : ℕ}
    (h : R.Live C rev f 0 hitTol read) (h' : Bridge f read read' m δ) :
    R.Live C rev f m δ read' := by
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨hi, j, hj, p, q, hp, hq, he⟩ := h'
  refine ⟨j+k, hj.trans (Nat.le_add_right ..), ?_⟩
  let L := read' ∘ f^[j] ∘ Function.invFun read
  have hL : Step δ L := by
    refine ⟨p, q, hp, hq, he.mono fun z ⟨x, hx, hx'⟩ => ?_⟩
    simp only [L, Function.comp_apply, ← hx, Function.leftInverse_invFun hi x]
    exact hx'
  have e : L ∘ read ∘ f^[k] = read' ∘ f^[j+k] := funext fun x => by
    simp only [L, Function.iterate_add, Function.comp_apply,
      Function.leftInverse_invFun hi (f^[k] x)]
  rw [← e]
  exact (Hits.step hk hL : _)

end Request

open Request

/-! ## Access at seed -/

structure Bands (n : ℕ) where
  seed : Bool → ZMod n
  M : ℝ
  H : ℝ

namespace Bands

variable (B : Bands n)

def span (k : ℕ) : Set ℝ :=
  Icc (B.H^(2^k) / B.M^(k+2)) (B.H^(2^k) * B.M^(k+2))

theorem span_zero : B.span 0 = Icc (B.H / B.M^2) (B.H * B.M^2) := by
  unfold span
  rw [pow_zero, pow_one, Nat.zero_add]

theorem compact (k : ℕ) : IsCompact (B.span k) := isCompact_Icc

/-- Scale separation. Constants with wide margins: the powers leave
room to control all the doubly exponential bands; we want normalized
coefficients ≤10^(-6) there to pass step tests. -/
structure Large : Prop where
  big : 1000000000 < B.M
  high : B.M^100 < B.H

/-- Coefficient bounds. -/
structure Light (D : Dyn n) : Prop extends B.Large where
  light (rev : Bool) : D.Light B.M rev (B.seed rev)

variable {B : Bands n} (h : B.Large)
include h

theorem Large.one_lt : 1 < B.M := by est [h.big]

theorem Large.pos : 0 < B.M := lt_trans zero_lt_one h.one_lt

theorem Large.one_lt_H : 1 < B.H :=
  (one_le_pow₀ h.one_lt.le).trans_lt h.high

theorem Large.span_pos {k : ℕ} {W : ℝ} (hW : W ∈ B.span k) : 0 < W :=
  (div_pos (pow_pos (zero_lt_one.trans h.one_lt_H) _) (pow_pos h.pos _)).trans_le hW.1

end Bands

/-- Realization and seed access in a cycle. Strict criterion. The number
of iterates for seed access may vary across the band; the seed site need
only be fixed per direction. -/
structure Success (R : Request) (D : Dyn n) (B : Bands n) (C : Chart) : Prop where
  returns : R.Returns C D
  light : B.Light D
  seed (rev : Bool) (W : ℝ) (hW : W ∈ B.span 0) :
    ∃ k : ℕ, sign rev k = B.seed rev ∧
      R.Hit C rev hitTol
        (square (-1) W ∘ D.arrive rev (B.seed rev) ∘ D.walk rev 0 k)

/-- The internal goal, propagated from target to source for every arrow
between non-staggered stages. -/
def Solved (R : Request) (a : Mode) (n : ℕ) : Prop :=
  ∃ (D : Dyn n) (B : Bands n) (C : Chart), Admissible a D ∧ Success R D B C

theorem solved_free (S : SynthSpec) (R : Request) :
    ∃ n : ℕ, 2 ≤ n ∧ Solved R .free n := by
  obtain ⟨n, D, C, M, H, hn, hg, hz, hr, hM, hH, hs⟩ :=
    S R.G R.k R.ε R.pos R.ball 1000000000 (by est)
  choose l hl hs using hs
  let B : Bands n := ⟨fun rev => sign rev (l rev), M, H⟩
  refine ⟨n, hn, D, B, C, ⟨hg, hz, fun h => (h rfl).elim, by rintro ⟨⟩⟩, hr,
    ⟨⟨hM, hH⟩, hl⟩, fun rev W hW => ⟨l rev, rfl, ?_⟩⟩
  rw [Bands.span_zero] at hW
  exact hs rev W hW

/-! ## Perturbation -/

theorem eventually_all_compact {ι X : Type*} [TopologicalSpace X] {K : Set X}
    {l : Filter ι} {p : ι → X → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) : ∀ᶠ i in l, ∀ x ∈ K, p i x :=
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  h'.curry.mono fun _ hi _ hx => (hi.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

variable {R : Request} {C : Chart} {B : Bands n} {rev : Bool}

theorem Request.Hit.square_eventually
    {ι : Type*} {l : Filter ι} {f : ι → P4 → P4} {g : P4 → P4} {W : ℝ}
    (h : R.Hit C rev hitTol (square (-1) W ∘ g)) (hc : ContDiff ℝ 1 C)
    (hW : 0 < W) (hfg : ∀ x, CConv ω l x f g) :
    ∀ᶠ z in l ×ˢ 𝓝 W, R.Hit C rev hitTol (square (-1) z.2 ∘ f z.1) := by
  refine h.eventually hc fun x => ?_
  have ha := (hfg x).reindex (tendsto_fst (g := 𝓝 W))
  have hw := tendsto_snd (f := l) (g := 𝓝 W)
  exact (((cConv_const (hw.inv₀ hW.ne')).smul ha.fst).sub
    (cConv_const tendsto_const_nhds) |>.prodMk
    ((cConv_const ((hw.pow 2).inv₀ (pow_ne_zero _ hW.ne'))).smul ha.snd)).of_le le_top

variable [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : E → Dyn n} {p : E}

theorem Dyn.Light.eventually {seed : ZMod n} {M : ℝ}
    (h : (D p).Light M rev seed) (hM : 1 ≤ M) (hD : Coeff D p) :
    ∀ᶠ q in 𝓝 p, (D q).Light M rev seed := by
  refine ((hD.c.continuousAt.abs.eventually_lt_const h.1).and ?_)
  let test (q : E) (k : ℕ) :=
    let i := seed + sign rev k
    let t := (D q).t (edge rev i)
    |(D q).A i| < M^(k+1) ∧ |t| < M^(k+1) ∧ |t⁻¹| < M^(k+1)
  have e : ∀ᶠ q in 𝓝 p, ∀ k : Fin n, test q k := by
    refine eventually_all.mpr fun k => ?_
    refine (((hD.A _).continuousAt.abs.eventually_lt_const (h.2 k).1).and ?_)
    refine (((hD.t _).continuousAt.abs.eventually_lt_const (h.2 k).2.1).and ?_)
    exact (((hD.t _).continuousAt.inv₀ (hD.good _)).abs.eventually_lt_const (h.2 k).2.2)
  refine e.mono fun q hq k => ?_
  have he : test q (k%n) := hq ⟨_, Nat.mod_lt k (NeZero.pos n)⟩
  have hm : M^(k%n+1) ≤ M^(k+1) :=
    pow_le_pow_right₀ hM (Nat.succ_le_succ (Nat.mod_le ..))
  unfold test sign at he
  rw [ZMod.natCast_mod] at he
  exact ⟨he.1.trans_le hm, he.2.1.trans_le hm, he.2.2.trans_le hm⟩

theorem Bands.Light.eventually (h : B.Light (D p)) (hD : Coeff D p) :
    ∀ᶠ q in 𝓝 p, B.Light (D q) :=
  (eventually_all.mpr fun _ => (h.light _).eventually h.toLarge.one_lt.le hD).mono
    fun _ hq => ⟨h.toLarge, hq⟩

omit [NeZero n] in
private theorem prod_coeff (hD : Coeff D p) (x : P4) :
    Coeff (fun y => D y.1) (p, x) :=
  hD.comp (f := Prod.fst) contDiffAt_fst

theorem Success.eventually (h : Success R (D p) B C) (hD : Coeff D p) :
    ∀ᶠ q in 𝓝 p, Success R (D q) B C := by
  have hr : ∀ᶠ q in 𝓝 p, R.Returns C (D q) :=
    GateTest.Return.eventually h.returns fun x _ =>
      (cConv_param (((prod_coeff hD x).full contDiffAt_snd).eventually (by simp))
        tendsto_id).of_le le_top
  have he (rev) : ∀ᶠ q in 𝓝 p, ∀ W ∈ B.span 0, ∃ k : ℕ, sign rev k = B.seed rev ∧
      R.Hit C rev hitTol (square (-1) W ∘ (D q).arrive rev (B.seed rev) ∘ (D q).walk rev 0 k) := by
    refine eventually_all_compact (B.compact _) fun W hW => ?_
    obtain ⟨k, hk, hs⟩ := h.seed rev W hW
    have hw := h.light.toLarge.span_pos hW
    exact (hs.square_eventually h.returns.contDiff hw fun x =>
      cConv_param (((prod_coeff hD x).arrive rev _ ((prod_coeff hD x).walk rev 0 k
        contDiffAt_snd)).eventually (by simp)) tendsto_id).mono fun z hz => ⟨k, hk, hz⟩
  exact (hr.and ((h.light.eventually hD).and (eventually_all.mpr he))).mono
    fun _ ⟨hr, hl, he⟩ => ⟨hr, hl, he⟩

/-! ## Recovering success from terminal accesses -/

omit [NeZero n] in
theorem Request.Live.walk {D : Dyn n} {read : P4 → P4} {δ : ℝ}
    (h : R.Live C rev (D.lap rev) 1 δ read) :
    ∃ j : ℕ, n ≤ j ∧ (sign rev j : ZMod n) = 0 ∧
      R.Hit C rev δ (read ∘ D.walk rev 0 j) := by
  obtain ⟨k, hk, hh⟩ := h
  refine ⟨n*k, Nat.le_mul_of_pos_right _ hk, ?_, ?_⟩
  · simp [sign]
  · rw [D.walk_mul]
    exact hh

/-- Final target normalization: a large rectangle or square. -/
def finalRead (rect rev : Bool) (W : ℝ) : P4 → P4 :=
  if rect then recDir rev W else square (-1) W

/-- Terminal conclusion for a stage arrow. Along a sequence of parameters
we have successful returns; for any large enough target of either shape,
also access at that target (and all nearby scales), far enough along the
sequence. -/
def Delivered (R : Request) (a : Mode) (n : ℕ) [NeZero n] : Prop :=
  ∃ (A : ℝ) (p : ℕ → Par n) (C : ℕ → Chart),
    Tendsto p atTop (𝓝 (base n A)) ∧
    (∀ᶠ k in atTop, R.Returns (C k) (a.dyn (p k))) ∧
    ∀ (rect rev : Bool) (δ : ℝ), 0 < δ →
      ∀ᶠ W in atTop, ∀ᶠ z in atTop ×ˢ 𝓝 W,
        let D := a.dyn (p z.1)
        R.Live (C z.1) rev (D.lap rev) 1 δ
          (finalRead rect rev z.2 ∘ D.arrive rev 0)

omit [NeZero n] in
private theorem bands_at_base (a : Mode) (A W₀ : ℝ) :
    ∃ B : Bands n, (∀ rev, B.seed rev = 0) ∧ B.Light (a.dyn (base n A)) ∧
      B.span 0 ⊆ Ici W₀ := by
  obtain ⟨M, hM⟩ := exists_gt (max 1000000000 |A|)
  obtain ⟨H, hH⟩ := exists_gt (max (M^100) (W₀ * M^2))
  rw [max_lt_iff] at hM hH
  have hm : 1 < M := by est [hM.1]
  refine ⟨⟨fun _ => 0, M, H⟩, fun _ => rfl, ⟨⟨hM.1, hH.1⟩, ?_⟩, ?_⟩
  · exact fun _ =>
      ⟨by simpa only [Mode.c_base, abs_zero] using zero_lt_one.trans hm, fun k => by
        have hm' : M ≤ M^(k+1) := le_self_pow₀ hm.le (Nat.succ_ne_zero k)
        simp only [Mode.A_base, Mode.t_base, abs_one, inv_one]
        exact ⟨hM.2.trans_le hm', hm.trans_le hm', hm.trans_le hm'⟩⟩
  · rw [Bands.span_zero]
    exact fun _ h => ((le_div_iff₀ (by est [hm] : 0 < M^2)).mpr hH.2.le).trans h.1

theorem Delivered.solved {a : Mode} (ha : a ≠ .stagger) (h : Delivered R a n) : Solved R a n := by
  obtain ⟨A, p, C, hp, hr, hs⟩ := h
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.1 (eventually_all.mpr
    fun rev => hs false rev hitTol (by unfold hitTol; est))
  obtain ⟨B, hseed, hL, hW⟩ := bands_at_base (n := n) a A W₀
  let D k := a.dyn (p k)
  have e (rev) : ∀ᶠ k in atTop, ∀ W ∈ B.span 0,
      R.Live (C k) rev ((D k).lap rev) 1 hitTol
        (square (-1) W ∘ (D k).arrive rev 0) :=
    eventually_all_compact (B.compact _) fun _ hw => hW₀ _ (hW hw) rev
  obtain ⟨k, he, hr, ha, hl⟩ := ((eventually_all.mpr e).and (hr.and (hp.eventually
    ((admissible_near_base ha A).and (hL.eventually (a.coeff_base A)))))).exists
  refine ⟨D k, B, C k, ha, hr, hl, fun rev W hw => ?_⟩
  rw [hseed]
  obtain ⟨j, _, hj, hj'⟩ := (he rev W hw).walk
  exact ⟨j, hj, hj'⟩

private theorem eq_stagger (p : Par 1) :
    stagger (p.1.1 0) p.2 = Mode.stagger.dyn p := by
  unfold stagger Mode.dyn
  congr 1
  exact funext fun _ => congrArg p.1.1 (Subsingleton.elim ..)

theorem staggered_of_delivered (h : ∀ R, Delivered R .stagger 1) : StaggeredSpec := by
  intro G k ε hε hb δ hδ
  let R : Request := ⟨G, k, ε, hε, hb⟩
  obtain ⟨A, p, C, hp, hr, hs⟩ := h R
  have ha : Tendsto (fun k => |(p k).1.1 0 - A| + |(p k).2|) atTop (𝓝 0) := by
    simpa only [base, sub_self, abs_zero, add_zero] using
      (((tendsto_pi_nhds.mp hp.fst_nhds.fst_nhds 0).sub_const A).abs.add hp.snd_nhds.abs)
  refine ⟨A, ((eventually_gt_atTop 0).and (eventually_all.mpr fun rev =>
    hs true rev δ hδ)).mono fun u ⟨hu, he⟩ => ?_⟩
  obtain ⟨i, hi, hr, ha⟩ := ((eventually_all.mpr fun rev =>
    (tendsto_id.prodMk tendsto_const_nhds).eventually (he rev)).and
    (hr.and (ha.eventually_lt_const (one_div_pos.mpr hu)))).exists
  refine ⟨(p i).1.1 0, (p i).2, C i, ?_⟩
  rw [eq_stagger]
  refine ⟨ha, hr, fun rev => ?_⟩
  obtain ⟨l, hl, _, hh⟩ := (hi rev).walk
  exact ⟨l, hl, hh⟩

/-- It suffices to transfer success back along a single arrow, obtaining
the terminal conclusion `Delivered`. -/
theorem cascade (S : SynthSpec)
    (T : ∀ {R a n b N} [NeZero n] [NeZero N], Arrow a n b N →
      Solved R b N → Delivered R a n) :
    StaggeredSpec := by
  refine staggered_of_delivered fun R => ?_
  obtain ⟨n, hn, hs⟩ := solved_free S R
  induction n, hn using Nat.le_induction with
  | base =>
    have hm := (T Arrow.mirror hs).solved (by decide)
    have hs := (T Arrow.sync hm).solved (by decide)
    exact T Arrow.stagger hs
  | succ n hn ih =>
    have : NeZero n := ⟨by omega⟩
    exact ih ((T (.free n hn) hs).solved (by decide))

end

/-! ## Propagating through bands

A scale argument for `U:scalarpass`. A property P will mean access at some
window, indexed by

* m, the dwell parameter;
* i, a station;
* s, a sign;
* W, a large scale in new-stage units. In these units the window is centered
  at both coordinates equal to sW.

The scale relation for passage to the next window at scale V is
`W² = |t| V` where `t` is the signed link weight. We climb starting with the
seed band; after k steps we can cover a band around `H^(2^k)`, subject to
not exceeding an appropriate cutoff.

The conclusion of `propagate` is that, after sufficiently many steps,
we have P at all fixed positive multiples of `1/ρ^m`. Here the small
parameter for scaling the stage is `r = ρ^(2m)`. More precisely:
choose m so `1/ρ^m` is comparable with `H^(2^k)`; take k large enough
through multiples of the cycle length. This schedule can be used for
both directions of access.

To plug in, it suffices that one step works under scale limits
`W⁻¹ → u` and `rV → 0`, with some coefficients scaled by u small.
-/

/-- Sign of a link weight. -/
def sgn (t : ℝ) := t / |t|

theorem abs_sgn {t : ℝ} (h : t ≠ 0) : |sgn t| = 1 := by
  rw [sgn, abs_div, abs_abs, div_self (abs_ne_zero.mpr h)]

/-- Sign to use at a window after a step. -/
def Dyn.mark (D : Dyn n) (rev : Bool) (i : ZMod n) :=
  -sgn (D.t (edge (!rev) i))

theorem Dyn.Good.mark {D : Dyn n} (h : D.Good) (rev : Bool) (i : ZMod n) :
    |D.mark rev i| = 1 := (abs_neg _).trans (abs_sgn (h _))

namespace Bands

variable {B : Bands n} {D : Dyn n} {ρ : ℝ}

structure SmallCoeff (D : Dyn n) (rev : Bool) (i : ZMod n) (u : ℝ) : Prop where
  A : |u^2 * D.A i| ≤ 0.000001
  c : |u * D.c| ≤ 0.000001
  t : |u * D.t (edge rev i)| ≤ 0.000001

private theorem compact_small (D : Dyn n) (rev : Bool) (i) :
    IsCompact (Icc 0 1 ∩ {u | SmallCoeff D rev i u}) := by
  have eq : {u | SmallCoeff D rev i u} =
      {u | |u^2 * D.A i| ≤ 0.000001} ∩
        ({u | |u * D.c| ≤ 0.000001} ∩ {u | |u * D.t (edge rev i)| ≤ 0.000001}) :=
    ext fun _ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [eq]
  refine isCompact_Icc.inter_right (.inter ?_ (.inter ?_ ?_))
  all_goals exact isClosed_le (by fun_prop) continuous_const

private theorem Large.gap (h : B.Large) {k} {W} (hw : W ∈ B.span k) :
    B.M * B.M^(k+1) ≤ W := by
  refine le_trans ?_ hw.1
  rw [le_div_iff₀ (pow_pos h.pos _), ← pow_succ', ← pow_add]
  refine le_trans ?_ (pow_le_pow_left₀ (pow_pos h.pos _).le h.high.le _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ h.one_lt.le (by have := @Nat.lt_two_pow_self k; omega)

private theorem Light.small (h : B.Light D) (rev) {k} {W} (hw : W ∈ B.span k) :
    W⁻¹ ∈ Icc (0:ℝ) 1 ∩ {u | SmallCoeff D rev (B.seed rev + sign rev k) u} := by
  have hm := h.big
  have hp : B.M ≤ B.M^(k+1) := le_self_pow₀ h.toLarge.one_lt.le (Nat.succ_ne_zero k)
  have hg := h.toLarge.gap hw
  have hw' : 1 ≤ W := by est [hm, hp, hg]
  have tiny {x : ℝ} (hx : |x| ≤ B.M^(k+1)) : |W⁻¹ * x| ≤ 0.000001 := by
    est [hm, hg, hx, hw']
  obtain ⟨ha, ht, _⟩ := (h.light rev).2 k
  refine ⟨⟨by est [hw'], by est [hw']⟩, ?_, tiny ((h.light rev).1.le.trans hp), tiny ht.le⟩
  est [hw', tiny ha.le]

private theorem pull_aux {a b c x t v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a^2 = c*b)
    (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ c) (ht'' : t⁻¹ ≤ c)
    (hv : v ∈ Icc (x^2/b) (x^2 * b)) :
    ∃ w ∈ Icc (x/a) (x*a), w^2 = t*v := by
  have hv' := (div_pos (sq_pos_of_pos hx) hb).trans_le hv.1
  have hs := Real.sq_sqrt (mul_pos ht hv').le
  refine ⟨_, ⟨?_, ?_⟩, hs⟩
  · rw [← sq_le_sq₀ (div_pos hx ha).le (Real.sqrt_nonneg _), hs, div_pow, hab]
    est [hx, ht, ht'', hb, hv.1]
  · rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (mul_pos hx ha).le, hs, mul_pow, hab]
    est [ht, ht', hv.2, hv']

private theorem Light.pull (h : B.Light D) (hg : D.Good) (rev) {k} {V}
    (hv : V ∈ B.span (k+1)) :
    ∃ W ∈ B.span k, W ≤ V ∧ W^2 = |D.t (edge rev (B.seed rev + sign rev k))| * V := by
  let t := D.t (edge rev (B.seed rev + sign rev k))
  have hv' := h.toLarge.span_pos hv
  have hm := pow_pos h.toLarge.pos
  have hc : (B.M^(k+2))^2 = B.M^(k+1) * B.M^(k+1+2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  obtain ⟨_, ht, ht'⟩ := (h.light rev).2 k
  unfold span at hv
  rw [pow_succ (2 : ℕ), pow_mul] at hv
  rw [abs_inv] at ht'
  obtain ⟨W, hw, he⟩ := pull_aux (hm _) (hm _) hc
    (pow_pos (zero_lt_one.trans h.toLarge.one_lt_H) _)
    (abs_pos.mpr (hg _)) ht.le ht'.le hv
  refine ⟨W, hw, ?_, he⟩
  have hs : |W⁻¹ * t| ≤ 0.000001 := (h.small rev hw).2.t
  change W^2 = |t| * V at he
  est [hs, he, h.toLarge.span_pos (k := k) hw, hv']

/-- Dwell schedule, synchronized with the doubly-exponential bands. -/
structure Scheduled (B : Bands n) (ρ : ℝ) (m : ℕ → ℕ) : Prop where
  tends : Tendsto m atTop atTop
  fits {L : ℝ} (hL : 0 < L) : ∀ᶠ k in atTop, L / ρ^(m k) ∈ B.span (n*k)

theorem Large.schedule [NeZero n] (h : B.Large) (hr : 0 < ρ) (hr' : ρ < 1) :
    ∃ m, Scheduled B ρ m := by
  have hlo (k : ℕ) : 1 ≤ B.H^(2^(n*k)) := one_le_pow₀ h.one_lt_H.le
  have hi : 1 < ρ⁻¹ := by est [hr, hr']
  have hn : Tendsto (fun k => n*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (NeZero.pos n)) tendsto_id
  choose m hm hm' using fun k => exists_nat_pow_near (hlo k) hi
  refine ⟨m, ?_, ?_⟩
  · have hh : Tendsto (fun k => B.H^(2^(n*k))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt h.one_lt_H).comp
        ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp hn)
    exact Filter.tendsto_atTop.mpr fun k =>
      (hh.eventually (eventually_ge_atTop (ρ⁻¹ ^ k))).mono fun j hj =>
        Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ hi).mp (lt_of_le_of_lt hj (hm' j)))
  · intro L hL
    have hM : Tendsto (fun k => B.M^(n*k+2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt h.one_lt).comp
        (tendsto_atTop_mono (fun _ => Nat.le_add_right ..) hn)
    filter_upwards [hM.eventually (eventually_ge_atTop L),
      hM.eventually (eventually_ge_atTop (ρ⁻¹/L))] with k hk hk'
    have ha := hm' k
    rw [pow_succ] at ha
    rw [div_eq_mul_inv, ← inv_pow]
    have hp := pow_pos (zero_lt_one.trans hi) (m k)
    exact ⟨by est [hi, hL, hk', ha, hp], by est [hL, hk, hm k, hp]⟩

variable {rev : Bool} {P : ℕ → ZMod n → ℝ → ℝ → Prop}

/-- The inductive step, formulated with scale limits. -/
def Climb (ρ : ℝ) (D : Dyn n) (rev : Bool) (P : ℕ → ZMod n → ℝ → ℝ → Prop) : Prop :=
  ∀ (i : ZMod n) (s : ℝ), |s| = 1 →
    ∀ (m : ℕ → ℕ) (W V : ℕ → ℝ) (u : ℝ),
      (∀ k, 0 < W k) → (∀ k, W k ≤ V k) →
      (∀ k, (W k)^2 = |D.t (edge rev i)| * V k) →
      Tendsto m atTop atTop →
      Tendsto (fun k => (ρ^(m k))^2 * V k) atTop (𝓝 0) →
      Tendsto (fun k => (W k)⁻¹) atTop (𝓝 u) →
      SmallCoeff D rev i u →
      ∀ᶠ k in atTop, P (m k) i s (W k) →
        P (m k) (i + sign rev 1) (-sgn (D.t (edge rev i))) (V k)

private def Steps (D : Dyn n) (rev : Bool)
    (P : ℕ → ZMod n → ℝ → ℝ → Prop) (m : ℕ) (cap : ℝ) (i : ZMod n) (s : ℝ) : Prop :=
  ∀ W V : ℝ, 0 < W → W ≤ V → V ≤ cap → W^2 = |D.t (edge rev i)| * V →
    W⁻¹ ∈ Icc (0:ℝ) 1 ∩ {u | SmallCoeff D rev i u} →
    P m i s W → P m (i + sign rev 1) (-sgn (D.t (edge rev i))) V

private theorem Climb.uniform (h : Climb ρ D rev P) (hr : 0 < ρ) (hr' : ρ < 1) (L : ℝ)
    (i) (s) (hs : |s| = 1) :
    ∀ᶠ m in atTop, Steps D rev P m (L / ρ^m) i s := by
  by_contra hh
  have bad := frequently_atTop.mp (not_eventually.1 hh)
  unfold Steps at bad
  push Not at bad
  choose m hm W V hW hV hc he hK hp hn using bad
  have ht := tendsto_atTop_mono hm tendsto_id
  have hu : Tendsto (fun k => L * ρ^(m k)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp ht).const_mul L
  have hrv : Tendsto (fun k => (ρ^(m k))^2 * V k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun k => ?_) (fun k => ?_)
    · est [hV k, hW k]
    · est [hc k, pow_pos hr (m k)]
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (compact_small ..).tendsto_subseq hK
  obtain ⟨k, hk⟩ := (h i s hs (m ∘ φ) (W ∘ φ) (V ∘ φ) u
    (fun _ => hW _) (fun _ => hV _) (fun _ => he _)
    (ht.comp hφ.tendsto_atTop) (hrv.comp hφ.tendsto_atTop) hlim hu.2).exists
  exact hn _ (hk (hp _))

private theorem Light.iterate (h : B.Light D) (hg : D.Good) (m) (cap)
    (hseed : ∀ W ∈ B.span 0, P m (B.seed rev) (-1) W)
    (hstart : Steps D rev P m cap (B.seed rev) (-1))
    (hstep : ∀ i, Steps D rev P m cap i (D.mark rev i))
    (k : ℕ) (V) (hv : V ∈ B.span k) (hc : V ≤ cap) :
    P m (B.seed rev + sign rev k)
      (if k = 0 then -1 else D.mark rev (B.seed rev + sign rev k)) V := by
  induction k generalizing V with
  | zero => simpa only [sign_zero, add_zero, ite_eq_left] using hseed V hv
  | succ k ih =>
    let i := B.seed rev + sign rev k
    have hs : Steps D rev P m cap i (if k = 0 then -1 else D.mark rev i) := by
      by_cases hk : k = 0
      · simp only [i, hk, sign_zero, add_zero, ite_eq_left]
        exact hstart
      · rw [ite_eq_right hk]
        exact hstep i
    obtain ⟨W, hw, hwv, he⟩ := h.pull hg rev hv
    rw [sign_add, ← add_assoc, ite_eq_right k.succ_ne_zero, Dyn.mark, edge_next]
    exact hs W V (h.toLarge.span_pos hw) hwv hc he (h.small rev hw) (ih W hw (hwv.trans hc))

/-- Band propagation. -/
theorem propagate [NeZero n] (h : B.Light D) (hg : D.Good)
    (hr : 0 < ρ) (hr' : ρ < 1) {m} (hm : Scheduled B ρ m)
    (hseed : ∀ᶠ m in atTop, ∀ W ∈ B.span 0, P m (B.seed rev) (-1) W)
    (hc : Climb ρ D rev P) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ k in atTop, P (m k) (B.seed rev) (D.mark rev (B.seed rev)) (L / ρ^(m k)) := by
  have hstart := hc.uniform hr hr' L (B.seed rev) (-1) (by est)
  have hstep := eventually_all.mpr fun i => hc.uniform hr hr' L i _ (hg.mark rev i)
  filter_upwards [eventually_gt_atTop 0, hm.fits hL, hm.tends.eventually hseed,
    hm.tends.eventually hstart, hm.tends.eventually hstep] with k hk hf hs ha he
  have it := h.iterate hg _ _ hs ha he _ _ hf le_rfl
  have hz : (sign rev (n*k) : ZMod n) = 0 := by simp [sign]
  rwa [hz, add_zero, ite_eq_right (Nat.mul_pos (NeZero.pos n) hk).ne'] at it

end Bands

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
