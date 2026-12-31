module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway.InnerEndSingular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryCausalShort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Rescale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Supplement: signed curvature in all exit diamonds

The reflecting visible-collapse examples too satisfy
the diamond conclusion of Theorem A: positive and negative parts
of Kretschmann have divergent integrals, and more, in the chronological
diamond from any emitter point to any new event chronologically reachable
from the physical spacetime, in any continuous extension.

Rather than full boundary recognition as in the asymptotically flat case,
we use first exits onto the horizon via timelike paths. Exit via the tip is
excluded already. Here we also rule out a timelike exit via conformal infinity
by considering timelike detours of arbitrarily large proper time: they'll
have to fit in a small neighborhood in the extension. Then we apply the
existing flare theory in our witnesses' chambers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway

set_option autoImplicit false

open Lor Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
noncomputable section

namespace Cut
open Cone.Extensions SmoothBranching.Extensions

/-! ## Infinite duration at a timelike wall exit -/

local notation "L" => 𝓝[<] (1 : ℝ)

/-- Near the endpoint take times with small scaled derivative. -/
lemma small {f f' : ℝ → ℝ} {y : ℝ} (hf : Tendsto f L (𝓝 y))
    (hd : ∀ᶠ t in L, HasDerivAt f (f' t) t) :
    ∃ g : ℝ → ℝ, Tendsto g L L ∧ Tendsto (fun t => (g t - 1) * f' (g t)) L (𝓝 0) := by
  let m := fun t : ℝ => (t + 1) / 2
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hd
  have ex (t) (ht : t ∈ Ioo a 1) :
      ∃ c ∈ Ioo t (1 : ℝ), |(c - 1) * f' c| ≤ 2 * |f (m t) - f t| := by
    have tm : t < m t := by unfold m; linarith only [ht.2]
    have m1 : m t < 1 := by unfold m; linarith only [ht.2]
    have d (s) (hs : s ∈ Icc t (m t)) : HasDerivAt f (f' s) s :=
      h ⟨ht.1.trans_le hs.1, hs.2.trans_lt m1⟩
    obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope f f' tm
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => d s (Ioo_subset_Icc_self hs))
    refine ⟨c, ⟨hc.1, hc.2.trans m1⟩, ?_⟩
    rw [← (eq_div_iff (sub_ne_zero.mpr tm.ne')).mp eq, abs_mul, abs_mul,
      abs_of_pos (sub_pos.mpr tm), abs_of_neg (sub_neg.mpr (hc.2.trans m1)),
      mul_comm |f' c|, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold m; linarith only [hc.1]) (abs_nonneg _)
  choose! g hg bound using ex
  have mt : Tendsto m L L := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous m := by unfold m; fun_prop
      simpa [m] using this.continuousAt.continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      change (t + 1) / 2 < 1
      linarith only [ht]
  refine ⟨g, ?_, ?_⟩
  · intro S hS
    obtain ⟨b, hb, hS⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
    change ∀ᶠ t in L, g t ∈ S
    filter_upwards [Ioo_mem_nhdsLT ha, Ioo_mem_nhdsLT hb] with t ht ht'
    exact hS ⟨ht'.1.trans (hg t ht).1, (hg t ht).2⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).mono bound) ?_
    simpa using ((hf.comp mt).sub hf).abs.const_mul 2

variable {M N : Mfd 4} {G : Lor N}

/-- For an ending curve even in a continuous metric, causal and differentiable
on its final segment, its interval-scaled metric speed is frequently small.
Take good times for the derivative of a local time coordinate. -/
lemma weak (hg : G.GoodOn univ) {q : ℝ → N} {v : ℝ → V 4} {x : N} (hx : Tendsto q L (𝓝 x))
    (hq : ∀ᶠ t in L, HasVelAt N q (v t) t ∧ bil (G.mat (q t)) (v t) (v t) ≤ 0) :
    ∃ s : ℝ → ℝ, Tendsto s L L ∧
      Tendsto ((fun t => (t-1)^2 * bil (G.mat (q t)) (v t) (v t)) ∘ s) L (𝓝 0) := by
  obtain ⟨e, he, -, hz, ec, flat⟩ := exists_flatChart isOpen_univ N.reg_one.cdOn
    (mem_univ x) (hg.good x trivial)
  let u (t) := jac N (SmoothBranching.flat 4) e (q t) *ᵥ v t
  let H (t) := (G.inChart e).mat (e (q t))
  have m := hg.coneLimit trivial hx (Eventually.of_forall fun _ => trivial)
  obtain ⟨-, tx, tg⟩ := coneLimit_flat.mp (m.inChart ec he)
  rw [hz, flat] at tg
  have tm : Tendsto H L (𝓝 (eta 4)) := (Cone.minkowski_g 4) ▸ tg.cone_g
  have ev : ∀ᶠ t in L, q t ∈ e.source := hx (e.open_source.mem_nhds he)
  have der : ∀ᶠ t in L, HasDerivAt (fun t => e (q t) 0) (u t 0) t := by
    filter_upwards [hq, ev] with t ht hev
    exact hasDerivAt_pi.mp (ht.1.chart ec hev) _
  obtain ⟨s, ts, hs⟩ := small (tendsto_pi_nhds.mp tx 0) der
  have eq : ∀ᶠ t in L, bil (H t) (u t) (u t) = bil (G.mat (q t)) (v t) (v t) :=
    ev.mono fun _ ht => (G.isoEmb_chart₁ ec).bil ht _ _
  have slow : Tendsto (fun t => (s t-1) • u (s t)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hy : Tendsto (fun t => 2 * |(s t-1) * u (s t) 0|) L (𝓝 0) := by
      simpa using hs.abs.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hy
    apply ts.eventually
      (p := fun t => ‖(t-1) • u t‖ ≤ 2 * |(t-1) * u t 0|)
    filter_upwards [hq, eq, tm.eventually (eventually_eta_speed (show 1 < (2:ℝ) by norm_num))]
      with t ht eq speed
    exact speed _ (by rw [bil_smul_smul, eq]
                      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.2)
  have tt := (tm.comp ts).bil slow slow
  rw [bil_zero_right] at tt
  exact ⟨s, ts, tt.congr' ((ts.eventually eq).mono (fun t ht => by
    rw [Function.comp_apply, bil_smul_smul, ht]; rfl))⟩

variable {W : Wall M} {D U : Set M} {i : M → N}
local notation "J" => Icc (0 : ℝ) 1
local notation "J₀" => Ico (0 : ℝ) 1

/-- A path to the wall ending with a timelike velocity cannot also have
an endpoint in a continuous extension. -/
lemma expensive (h : W.Basic 2 D) (he : W.g.IsoEmb G 0 U univ i) (hg : G.GoodOn univ)
    (sub : U ⊆ interior D)
    (p : ℝ → Tangent M) (ct : ContinuousAt p 1)
    (hp : ∀ t ∈ J, HasVelAt M (fun u => (p u).base) (p t).vec t ∧ W.h.Time (p t))
    (hu : ∀ t ∈ J₀, (p t).base ∈ U)
    (hf : (p 1).base ∈ W.face D)
    (x : N) (hx : Tendsto (fun t => i (p t).base) L (𝓝 x)) : False := by
  let q (t) := (p t).base
  let k (t) := bil (W.h.mat (q t)) (p t).vec (p t).vec
  let v (t) := jac M N i (q t) *ᵥ (p t).vec
  let b (t) := bil (G.mat (i (q t))) (v t) (v t)
  have neg (t) (ht : t ∈ J) : k t < 0 :=
    (h.good (show q t ∈ D by
      rcases ht.2.eq_or_lt with rfl | hl
      · exact hf.1
      exact interior_subset (sub (hu t ⟨ht.1, hl⟩)))).neg (hp t ht).2
  have ev : ∀ᶠ t in L, t ∈ J₀ := Ico_mem_nhdsLT zero_lt_one
  have eq (t) (ht : t ∈ J₀) : b t = (W.Ω (q t) ^ 2)⁻¹ * k t := by
    have ht : q t ∈ U := hu t ht
    have e : W.g.mat (q t) = (W.Ω (q t) ^ 2)⁻¹ • W.h.mat (q t) :=
      congrArg Cone.g (Wall.g_cone (h.pos (sub ht)))
    unfold b v
    rw [he.bil ht, e, smul_bil]
  have good : ∀ᶠ t in L, HasVelAt N (i ∘ q) (v t) t ∧ b t ≤ 0 := by
    filter_upwards [ev] with t ht
    have ht' := Ico_subset_Icc_self ht
    rw [eq t ht]
    exact ⟨((he.cdAt (hu t ht)).hasJacAt (by decide)).comp_hasVelAt t (hp t ht').1,
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg t ht').le⟩
  obtain ⟨s, ts, tb⟩ := weak hg hx good
  change Tendsto ((fun t => (t - 1) ^ 2 * b t) ∘ s) L (𝓝 0) at tb
  have tk : Tendsto k L (𝓝 (k 1)) := by
    have tend := ct.tendsto.mono_left (show L ≤ 𝓝 1 from nhdsWithin_le_nhds)
    have tq := Tangent.continuous_base.continuousAt.tendsto.comp tend
    exact (h.goodOn.coneLimit hf.1 tq (ev.mono fun t ht => interior_subset (sub (hu t ht))))
      |>.tendsto_bil (F := fun t => (p t).vec) (H := fun t => (p t).vec) tend tend
  have h1 : 1 ∈ J := right_mem_Icc.mpr zero_le_one
  have cd := (h.cdNear.cdAt (show q 1 ∈ D from hf.1)).hasJacAt h.one_le
  have step := (hasVelAt_line_iff.mp (cd.comp_hasVelAt 1 (hp _ h1).1)).tendsto_slope
  have t0 := tb.mul (((step.mono_left (nhdsLT_le_nhdsNE _)).comp ts).pow 2)
  rw [zero_mul] at t0
  apply (neg 1 h1).ne
  refine tendsto_nhds_unique (tk.comp ts) (t0.congr' ?_)
  have idn (t) (ht : t ∈ J₀) :
      (t - 1)^2 * b t * slope (W.Ω ∘ q) 1 t ^ 2 = k t := by
    have ho : 0 < W.Ω (q t) := h.pos (sub (hu t ht))
    have hn := sub_ne_zero.mpr ht.2.ne
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      show W.Ω (q 1) = 0 from hf.2, sub_zero, eq t ht]
    field_simp
  exact (ts.eventually ev).mono fun _ ht => idn _ ht

/-! ## Trapping continuous families of causal curves -/

/-- An endpoint set `A` such that a deformation of a causal path,
with endpoints in that set, cannot get out of `K`. -/
structure Box (G : Lor N) (A K : Set N) : Prop where
  compact : IsCompact K
  strong : G.StronglyCausal K
  subset : A ⊆ K
  trap {x y z : N} :
    x ∈ A → y ∈ A → G.Causal K x z → G.Causal K z y → z ∈ interior K

lemma box [LimitAPI] (hg : G.GoodOn univ) (x : N) :
    ∃ A ∈ 𝓝 x, ∃ K, Box G A K := by
  obtain ⟨K, hk, hc, -, -, τ, time⟩ :=
    hg.exists_compact_temporal isOpen_univ.isLocallyClosed (mem_univ x) univ_mem
  rw [nhdsWithin_univ] at hk
  have strong := time.stronglyCausal (hg.mono (subset_univ _))
  obtain ⟨A, ha, trap⟩ :=
    strong (mem_of_mem_nhds hk) _ (interior_mem_nhds.mpr hk)
  exact ⟨A ∩ K, inter_mem ha hk, K, hc, strong, inter_subset_right,
    fun hx hy hxz => trap hx.1 hy.1 hxz⟩

lemma Box.hold {A K : Set N} (B : Box G A K)
    {X : Type} [TopologicalSpace X] {I : Set X} (hI : IsPreconnected I) (c : X → ℝ → N)
    (ct : ∀ t ∈ I, ∀ s ∈ J, Tendsto (fun p => c p.1 p.2)
      (𝓝 t ×ˢ 𝓝 s) (𝓝 (c t s)))
    (data : ∀ t ∈ I, G.CausalOn (c t) J ∧ c t 0 ∈ A ∧ c t 1 ∈ A)
    (start : ∃ t ∈ I, MapsTo (c t) J K) :
    ∀ t ∈ I, MapsTo (c t) J K := by
  obtain ⟨t₀, ht₀, s₀⟩ := start
  intro t ht
  refine (hI.induction₂ (fun u v => MapsTo (c u) J K ↔ MapsTo (c v) J K)
    ?_ (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht₀ ht).mp s₀
  intro u hu
  by_cases h : MapsTo (c u) J K
  · obtain ⟨p, h0, h1⟩ := data u hu
    have ev : ∀ᶠ v in 𝓝[I] u, ∀ s ∈ J, c v s ∈ K := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      refine isCompact_Icc.eventually_all fun s hs => ct _ hu s hs
        (mem_interior_iff_mem_nhds.mp (B.trap h0 h1 ?_ ?_))
      · exact p.causal_of_le h hs.1 (Icc_subset_Icc_right hs.2)
      · exact p.causal_of_le h hs.2 (Icc_subset_Icc_left hs.1)
    exact ev.mono fun _ hv => iff_of_true h (fun _ hs => hv _ hs)
  · obtain ⟨s, hs, n⟩ := not_forall₂.mp h
    have t := (ct u hu s hs).comp (tendsto_id.prodMk tendsto_const_nhds)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (t.eventually (B.compact.isClosed.isOpen_compl.eventually_mem n)).mono
      fun _ hv => iff_of_false h (fun g => hv (g hs))

/-! ## No escape via wall -/

section

variable [GeoAPI] [NormalAPI] [PathTheory]
variable {B V : Set M} {g : Lor M} {H : Tangent M → ℝ}

/-- The timelike chord between a pre-interior point and a pre-closure
point stays in pre-interior until its endpoint. -/
lemma chord (d : W.Basic 2 D) (short : W.Short D) (u : W.Basic 2 U)
    (sub : U ⊆ D) (past : W.h.PastSet D U) (b : Wall.Bowl.Patch W D B V g H)
    {x y : M} (xb : x ∈ B) (yb : y ∈ B) (xu : x ∈ interior U) (yd : y ∈ D)
    (yc : y ∈ closure U) (xy : g.Chron V x y) :
    let c := g.pos V (g.log V x y)
    W.g.CausalOn c J ∧ MapsTo c J₀ (interior U) := by
  intro c
  obtain ⟨ct, cd, c0, c1⟩ := b.chord xb yb (sub (interior_subset xu)) yd xy
  have same : W.g.SameCones W.h := ⟨rfl, W.g_causal⟩
  rw [same.causalOn]
  refine ⟨ct.causalOn (fun _ hs => d.good (cd hs)), ?_⟩
  intro s hs
  rcases hs.1.eq_or_lt with rfl | pos
  · rwa [show c 0 = x from c0]
  rw [u.interior_iff]
  constructor
  · have hc := ct.chron_of_lt cd hs.2 (Icc_subset_Icc_left hs.1)
    rw [c1] at hc
    have fr : ∃ᶠ z in 𝓝[D] y, z ∈ U := frequently_nhdsWithin_iff.mpr
      ((mem_closure_iff_frequently.mp yc).mono fun _ hz => ⟨hz, sub hz⟩)
    obtain ⟨z, zu, hz⟩ := (fr.and_eventually (short.eventually_right hc)).exists
    exact past (hz.causal d.goodOn) zu
  · have hs' := Ico_subset_Icc_self hs
    refine (d.nonneg (cd hs')).lt_of_ne ?_
    intro z
    have l := b.lives (b.subset xb) (b.subset yb) hs'
    have time := l.time b.normal.toRegular
      ((b.normal.chron_iff (b.subset xb) (b.subset yb)).mp xy)
    refine (b.neg l.pos_mem time z.symm).self_of_nhds.not_ge (b.min l ?_)
    exact (eventually_mem_set.mpr (Icc_mem_nhds pos hs.2)).mono fun t ht =>
      z.ge.trans (d.nonneg (cd ht))

variable [LimitAPI]

/-- The timelike detour. Take the chords to points of a connected set,
starting with a point chord. The limiting chord to the wall must then
stay in the box too (as long as defined in the target). -/
lemma detour (d : W.Basic 2 D) (short : W.Short D) (u : W.Basic 2 U)
    (sub : U ⊆ D) (past : W.h.PastSet D U) (b : Wall.Bowl.Patch W D B V g H)
    (he : W.g.IsoEmb G 0 (interior U) univ i) (hg : G.GoodOn univ)
    {A K : Set N} (box : Box G A K)
    {R : Set M} (hr : IsPreconnected R)
    (rb : R ⊆ B) (ru : R ⊆ interior U) (ra : MapsTo i R A)
    {x y : M} (xr : x ∈ R) (reach : ∀ z ∈ R, x = z ∨ g.Chron V x z)
    (yc : y ∈ closure R) (yb : y ∈ B) (xy : g.Chron V x y)
    (yf : y ∈ W.face D) : False := by
  let p z := g.flow V (g.log V x z)
  let c z := g.pos V (g.log V x z)
  have xv := b.subset (rb xr)
  have endpt {z} (zv : z ∈ V) : c z 1 = z := b.normal.exp_log xv zv
  have base : c x = fun _ => x := by
    funext s
    simp only [c, pos, b.normal.log_self xv, b.normal.toRegular.flow_zero_vec xv]
  have rod {z} (zb : z ∈ B) (zd : z ∈ D) (zr : z ∈ closure R) (xz : g.Chron V x z) :=
    chord d short u sub past b (rb xr) zb (ru xr) zd
      (closure_mono (ru.trans interior_subset) zr) xz
  have arc {z} (zr : z ∈ R) : W.g.CausalOn (c z) J ∧ MapsTo (c z) J (interior U) := by
    rcases reach z zr with rfl | xz
    · rw [base]
      exact ⟨causalOn_const, fun _ _ => ru xr⟩
    obtain ⟨ca, mem⟩ := rod (rb zr) (sub (interior_subset (ru zr))) (subset_closure zr) xz
    refine ⟨ca, ?_⟩
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hs'
    · rw [endpt (b.subset (rb zr))]
      exact ru zr
    exact mem ⟨hs.1, hs'⟩
  have cont {z s} (zb : z ∈ B) (sj : s ∈ J) (m : c z s ∈ interior U) :
      Tendsto (fun q : M × ℝ => i (c q.1 q.2)) (𝓝 z ×ˢ 𝓝 s) (𝓝 (i (c z s))) := by
    have t := (b.cont_flow xv (b.subset zb) sj).comp
      ((tendsto_const_nhds.prodMk_nhds tendsto_fst).prodMk_nhds tendsto_snd)
    exact (he.cdAt m).continuousAt.tendsto.comp
      ((Tangent.continuous_base.tendsto _).comp t)
  have hold : ∀ z ∈ R, MapsTo (i ∘ c z) J K := by
    refine box.hold hr _ (fun _ zr _ sj => cont (rb zr) sj ((arc zr).2 sj)) ?_ ⟨x, xr, ?_⟩
    · intro z zr
      refine ⟨he.map_causalOn (arc zr).2 (arc zr).1, ?_, ?_⟩
      · simpa only [Function.comp_apply, c, pos_zero, log_base] using ra xr
      · rw [Function.comp_apply, endpt (b.subset (rb zr))]
        exact ra zr
    · rw [base]
      exact fun _ _ => box.subset (ra xr)
  obtain ⟨ca, mem⟩ := rod yb yf.1 yc xy
  have my : MapsTo (i ∘ c y) J₀ K := by
    intro s hs
    have ty := (cont yb (Ico_subset_Icc_self hs) (mem hs)).comp
      (tendsto_id.prodMk tendsto_const_nhds)
    apply box.compact.isClosed.closure_subset
    exact mem_closure_iff_frequently.mpr (ty.frequently
      ((mem_closure_iff_frequently.mp yc).mono fun _ zr => hold _ zr (Ico_subset_Icc_self hs)))
  have freq : ∃ᶠ t in upperEnd J₀, i (c y t) ∈ K := by
    rw [upperEnd_Ico zero_lt_one]
    exact ((eventually_mem_set.mpr (Ico_mem_nhdsLT zero_lt_one)).mono fun _ ht => my ht).frequently
  obtain ⟨z, -, tz⟩ := box.strong.tendsto_upper
    (he.map_causalOn mem (ca.mono Ico_subset_Icc_self))
    (ordConnected_Ico) my box.compact Subset.rfl freq
  rw [upperEnd_Ico zero_lt_one] at tz
  have yv := b.subset yb
  have reg := b.normal.toRegular
  refine expensive d he hg (interior_mono sub) (p y) ?_ ?_ (fun _ hs => mem hs) ?_ z tz
  · exact ((b.lives xv yv (right_mem_Icc.mpr zero_le_one)).continuousAt_flow reg).comp
      (continuousAt_const.prodMk continuousAt_id)
  · intro s hs
    have l := b.lives xv yv hs
    have t := l.time reg ((b.normal.chron_iff xv yv).mp xy)
    refine ⟨l.hasVelAt_pos reg, ?_⟩
    unfold Time
    rw [← b.conform.time]
    exact t
  · change c y 1 ∈ _
    rwa [endpt yv]

variable [ConformalAPI] [CurvatureAPI] [PushAPI]

/-- A timelike path in pre-interior cannot both acquire an endpoint in
a continuous extension and exit to the conformal wall in the original
geometry (even at the corner). -/
lemma wall (d : W.Local 2 D) (u : W.Basic 2 U)
    (sub : U ⊆ D) (past : W.h.PastSet D U)
    (he : W.g.IsoEmb G 0 (interior U) univ i) (hg : G.GoodOn univ)
    {a : ℝ} (ha : 0 < a) {q : ℝ → M} (qt : W.h.TimelikeOn q (Ico 0 a))
    (qu : MapsTo q (Ico 0 a) (interior U))
    {ζ : N} (tζ : Tendsto (i ∘ q) (𝓝[<] a) (𝓝 ζ))
    {y : M} (ty : Tendsto q (𝓝[<] a) (𝓝 y)) (yf : y ∈ W.face D) : False := by
  obtain ⟨B, V, g, H, yb, b⟩ := d.exists_patch yf
  obtain ⟨A, haζ, K, bk⟩ := box hg ζ
  obtain ⟨s, hs, late⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (((eventually_mem_set.mpr (Ico_mem_nhdsLT ha)).and
      (ty.eventually (b.isOpen.eventually_mem yb))).and
        (tζ.eventually (eventually_mem_set.mpr haζ)))
  let I := Ico s a
  have earlier : I ⊆ Ico 0 a := fun _ ht => (late ht).1.1
  have ti : g.TimelikeOn q I := by rw [b.conform.timelikeOn]; exact qt.mono earlier
  have mb : MapsTo q I B := fun _ ht => (late ht).1.2
  have mv := mb.mono_right b.subset
  have chron {t} (gt : s < t) (lt : t < a) :=
    ti.chron_of_lt mv gt (fun _ hr => ⟨hr.1, hr.2.trans_lt lt⟩)
  have qs : q s ∈ q '' I := mem_image_of_mem q (left_mem_Ico.mpr hs)
  refine detour d.toBasic d.short u sub past b he hg bk
    (isPreconnected_Ico.image q ti.continuousOn) mb.image_subset
    (qu.mono_left earlier).image_subset ?_ qs ?_ ?_ yb ?_ yf
  · rintro _ ⟨t, ht, rfl⟩
    exact (late ht).2
  · rintro _ ⟨t, ht, rfl⟩
    exact ht.1.eq_or_lt.imp (congrArg q) (fun h => chron h ht.2)
  · exact isClosed_closure.mem_of_tendsto ty
      ((eventually_mem_set.mpr (Ico_mem_nhdsLT hs)).mono
        fun _ ht => subset_closure (mem_image_of_mem q ht))
  · obtain ⟨t, gt, lt⟩ := exists_between (show s < a from hs)
    have ca := ti.causalOn fun _ ht => b.normal.good _ (mv ht)
    have lim : Tendsto q (upperEnd I) (𝓝 y) := by rwa [upperEnd_Ico hs]
    exact (b.normal.toRegular.of_le (by decide)).pushUp.left (chron gt lt)
      (ca.causal_upper ordConnected_Ico mv ⟨gt.le, lt⟩ lim (b.subset yb))

end

/-! ## The exit -/

variable [GeoAPI] [NormalAPI] [PathTheory] [LimitAPI]
variable [ConformalAPI] [CurvatureAPI] [PushAPI]
variable {X : Universe} {r : Runaway X} {k : ℕ}

/-- For the first exit along a chronological path, the pre-path
must end on the physical horizon. -/
lemma exit (dev : X.Dev) (f : r.Features k)
    {j : X.M → N} (he : X.g.IsoEmb G 0 X.phys univ j) (hg : G.GoodOn univ)
    {z : N} (hz : z ∈ G.chronFuture univ (j '' X.phys) \ j '' X.phys) :
    ∃ y ∈ r.H.image, ∃ᶠ v in 𝓝 y, v ∈ X.phys ∧ G.Chron univ (j v) z := by
  obtain ⟨⟨_, h0, path, ht, -, rfl, rfl⟩, h1⟩ := hz
  obtain ⟨a, ha, frontier, mem⟩ :=
    firstExit ht.continuousOn zero_le_one he.isOpen_image h0 h1
  let I := Ico (0 : ℝ) a
  have ne : I.Nonempty := nonempty_Ico.mpr ha.1
  have sub : I ⊆ J := fun _ hs => ⟨hs.1, hs.2.le.trans ha.2⟩
  have ev : ∀ᶠ t in 𝓝[<] a, t ∈ I := Ico_mem_nhdsLT ha.1
  let : Nonempty X.M := ⟨X.σ 0⟩
  let q := Function.invFunOn j X.phys ∘ path
  have eq {t} (h : t ∈ I) : j (q t) = path t :=
    he.toOpenPartialHomeomorph.right_inv (mem h)
  have qm : MapsTo q I X.phys := he.invFunOn.mapsTo.comp mem
  have qu := qm.mono_right interior_subset
  have same : X.g.SameCones X.h := ⟨rfl, X.W.g_causal⟩
  have qt : X.h.TimelikeOn q I := by
    rw [← same.timelikeOn]; exact he.invFunOn.map_timelikeOn mem (ht.mono sub)
  have tζ : Tendsto (j ∘ q) (𝓝[<] a) (𝓝 (path a)) :=
    ((ht.continuousOn a ⟨ha.1.le, ha.2⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (ev.mono sub))).congr' (ev.mono fun _ h => (eq h).symm)
  have qc := qt.causalOn fun _ hs => dev.good (qu hs)
  have cases := f.tipEnd.exit ordConnected_Ico ne qc qu
  rw [upperEnd_Ico ha.1] at cases
  obtain ⟨y, loc, ty⟩ := cases.resolve_right (fun tip =>
    map_neBot.ne (le_bot_iff.mp ((f.tipEnd.obstruction he isOpen_univ hg _ trivial)
      (tendsto_map.comp tip) tζ)))
  have yd : y ∈ r.D := loc.elim (fun yu => f.full.subset yu)
    (fun yh => (f.full.frontier_eq.symm.subset yh).1.1)
  have d := f.full.wall.toLocal.of_le le_rfl f.full.wall.low
  have ud := dev.toLocal.of_le le_rfl dev.low
  have yi := (d.dichotomy yd).resolve_right
    (wall d ud.toBasic f.full.subset f.full.past he hg ha.1 qt qm tζ ty)
  have yh : y ∈ r.H.complete := by
    apply loc.resolve_left
    intro yu
    have yp : y ∈ X.phys := ud.interior_iff.mpr ⟨yu, d.pos yi⟩
    rw [he.isOpen_image.frontier_eq] at frontier
    exact frontier.2 ⟨y, yp, tendsto_nhds_unique ((he.cdAt yp).continuousAt.tendsto.comp ty) tζ⟩
  refine ⟨y, f.cylinder_phys.symm.subset ⟨yh, yi⟩, ty.frequently (ev.frequently.mono ?_)⟩
  intro t ht'
  rw [eq ht']
  exact ⟨qm ht', ht.chron_of_lt (mapsTo_univ ..) (ht'.2.trans_le ha.2)
    (Icc_subset_Icc_left ht'.1)⟩

end Cut

open Cau.Plus

variable {M N : Mfd 4} {g : Lor M} {U H : Set M} {G : Lor N}
variable {X : Universe} {r : Runaway X} {k : ℕ}

/-! ## Feeding the diamond -/

/-- We have flares in the physical workspace, to all horizon points,
for the final physical metric. -/
def Bank (g : Lor M) (U H : Set M) (a : Bool → ℝ) (γ : Bool → ℝ → Tangent M) : Prop :=
  ∃ P, g.Regular 2 P ∧ U ⊆ P ∧ g.PastSet P U ∧
    ∃ e, IsChart M 3 e ∧ ∃ S, IsConnected S ∧ IsClosed S ∧ S ⊆ e.source ∩ U ∧
      ∀ y ∈ H, ∀ b, ∀ t ∈ Ioo (a b) 0, ∀ x,
        g.Causal U x (γ b t).base → Flares g U P e S x y

section
variable [PathTheory] [PushAPI]

/-- A path that's causal to v, then timelike onwards:
the vertex belongs to the closed diamond. -/
lemma corner {x v : M} {j : M → N} (he : Extension g U G j) (hg : g.Regular 2 U)
    {z : N} (xv : g.Causal U x v) (vz : G.Chron univ (j v) z) :
    j v ∈ closure (j '' diamond G j U x z) := by
  have t := (he.iso.cdAt xv.right_mem).continuousAt.tendsto
  have ev := t.eventually (vz.eventually_left he.continuous isOpen_univ)
  have fr := (hg.frequent_chron (hg.isOpen.mem_nhds xv.right_mem)).1.and_eventually ev
  refine mem_closure_iff_frequently.mpr (t.frequently (fr.mono fun w hw => ⟨w, ?_, rfl⟩))
  exact ⟨hw.1.right_mem, he.chron ((hg.of_le (by decide)).pushUp.right xv hw.1), hw.2⟩

variable [GeoAPI] [NormalAPI] [LimitAPI] [ConformalAPI] [CurvatureAPI]

lemma conclude (dev : X.Dev) (f : r.Features k) (h : Bank X.g X.phys r.H.image r.a r.γ) :
    Diamonds X.g X.phys r.a r.γ := by
  obtain ⟨P, hg, sub, past, e, ec, S, conn, closed, subset, flare⟩ := h
  refine ⟨e, ec, S, conn, closed, subset, ?_⟩
  intro Y G j he z hz b
  obtain ⟨y, hy, fr⟩ := Cut.exit dev f he.iso he.continuous hz
  have signal p (hp : X.g.Chron P p y) : G.Chron univ (j p) z := by
    obtain ⟨_, ⟨hu, hz⟩, hx⟩ :=
      (fr.and_eventually (hp.eventually_right hg.toGoodOn hg.isOpen)).exists
    exact (he.chron (past.chron hg.toGoodOn hx hu)).trans hz
  let q t := (r.γ b t).base
  have div {t x} (ht : t ∈ Ioo (r.a b) 0) (hx : X.g.Causal X.phys x (q t)) :=
    (flare y hy b t ht x hx).divergence he signal
  have reach {t x} (ht : t ∈ Ioo (r.a b) 0) (hx : X.g.Causal X.phys x (q t)) :
      G.Chron univ (j x) z := by
    have ne : (diamond G j X.phys x z).Nonempty := by
      by_contra! h
      simpa [h, volumeIn] using (div ht hx _ test_re).integral
    obtain ⟨_, -, h₁, h₂⟩ := ne
    exact h₁.trans h₂
  intro t ht x hx
  refine ⟨reach ht hx, fun hc => ?_, div ht hx⟩
  have emit := f.emit b
  have ev : ∀ᶠ s in 𝓝[<] 0, (j ∘ q) s ∈ closure (j '' diamond G j X.phys x z) := by
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    have hs' : s ∈ Ioo (r.a b) 0 := ⟨ht.1.trans hs.1, hs.2⟩
    refine corner he (hg.mono isOpen_interior sub) (hx.trans ?_)
      (reach hs' (Causal.refl (emit.mem s hs')))
    exact (emit.geo.causalOn emit.causal).causal_of_le (fun _ => emit.mem _)
      hs.1.le (Icc_subset_Ioo ht.1 hs.2)
  obtain ⟨z, -, hz⟩ := hc.exists_clusterPt (le_principal_iff.mpr (mem_map.mpr ev))
  exact (hz.mono (tendsto_map.comp (f.approach b))).ne ((f.tipEnd.obstruction he.iso
    isOpen_univ he.continuous z trivial).symm.eq_bot)

end

/-! ## Construction in the witnesses -/

section
variable {c : ℝ}

lemma same (g : Lor M) (hc : 0 < c) : (g.scale c).SameCones g :=
  ⟨rfl, by funext x v; exact propext (g.scale_causal hc)⟩

lemma scale {P S : Set M} {e : OpenPartialHomeomorph M (V 4)} {x y : M}
    (hc : 0 < c) (h : Flares g U P e S x y) :
    Flares (g.scale c) U P e S x y := by
  intro f hf
  obtain ⟨k, hk, ev⟩ := h f hf
  refine ⟨k, hk, ?_⟩
  have pos := pow_pos hc 2
  filter_upwards [(tendsto_id.atTop_mul_const pos).eventually ev]
    with t ⟨J, jm, js, hj, peak⟩
  refine ⟨J, jm, js, ?_, ?_⟩
  · have den (A : Mat 4 4) :
        ENNReal.ofReal (√|(c • A).det|) = ENNReal.ofReal (c^2) * ENNReal.ofReal (√|A.det|) := by
      rw [Matrix.det_smul, Fintype.card_fin, show c^4 = (c^2)^2 by ring, abs_mul,
        abs_of_pos (pow_pos pos _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le,
        ENNReal.ofReal_mul pos.le]
    rw [inChart_scale, Lor.scale_mat]
    simp only [Pi.smul_apply, den]
    rwa [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← mul_assoc, ← ENNReal.ofReal_mul' pos.le]
  · intro u hu p
    obtain ⟨hs, hx, hy, hi⟩ := peak u hu
    rw [(same g hc).chron, End.Rescale.curvaturePair hc.ne', inv_pow,
      hf.smul _ _ (inv_pos.mpr pos), ← div_eq_inv_mul]
    exact ⟨hs, hx, hy, (lt_div_iff₀ pos).mpr hi⟩

end

open World Emitter

variable [PathTheory] [PushAPI] [Slope.API] [Slope.AffAPI] [Signals] [SignAPI] [CylinderAPI]

lemma collect {w : Workspace} {r : ℕ} {gi ge rp : MatField}
    {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
    {p : Profile} (sh : w.ShapeA r gi ge rp G F s)
    (dom : p.D = World.disk) (engine : EngineI p gi true)
    (chat : Chatter gi ge p.P p.x G.toRadGraph)
    {U : Set w.N} {g : Lor w.N} {H : Cylinder w.N} {c : ℝ}
    (phys : U = w.preA G s ∩ w.P)
    (ho : IsOpen U) (hc : 0 < c) (hg : g = w.g.scale c)
    (cyl : H = w.cylinder G s)
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent w.N}
    (emit : ∀ b, g.IsEmitter U true b (a b) (γ b))
    (tr : Obs.TrackerPair w p U γ) :
    Bank g U H.image a γ := by
  subst g U H
  have hw := sh.toFrame
  have pre := sh.sign.pre
  have hi := subset_inter pre.i_subset hw.i_subset
  have eq := same w.g hc
  refine ⟨w.P, hw.regular.scale hc, inter_subset_right, ?_,
    w.ic, hw.ibox.chart.of_le (by decide), w.I, connected hw,
    hw.ibox.closed, subset_inter hw.ibox.source hi, ?_⟩
  · rw [eq.pastSet, hw.same.pastSet]
    exact fun _ _ h hy => ⟨pre.pastSet (h.mono (hw.PD.trans hw.DW)) hy.1, h.left_mem⟩
  · rw [sh.cyl_shape.image]
    intro y hy b t ht x hx
    apply scale hc
    have em := emit b
    rw [eq.causal_rel] at hx
    refine flares hw (hw.regular.mono ho inter_subset_right)
      hi sh.i_match dom engine ?_ em.mem (tr.tracker b).samples ht hx (sh.lateChron chat y hy)
    rw [← eq.causalOn]
    exact em.geo.causalOn em.causal

/-- Exit diamonds also for reflecting visible collapse, on the very
same witnesses of the observation law. -/
@[expose] public def DiamondSupplement : Prop :=
  ∀ {X : Universe} {r : Runaway X} {k : ℕ} {f s w},
    r.IsCollapse k → X.Dev → r.WithWatch f s w → Cau.Plus.Diamonds X.g X.phys r.a r.γ

public theorem diamondSupplement [GeoAPI] [NormalAPI] [LimitAPI]
    [ConformalAPI] [CurvatureAPI] : DiamondSupplement := by
  intro X r k f s w coll dev obs
  obtain ⟨_, -, h⟩ := coll
  apply conclude dev h
  obtain ⟨_, -, _, -, -, provenance⟩ := obs.arrival
  obtain ⟨_, _, pos, eq, _, _, _, _, _, _, _, _, _, _, _, _, pr⟩ := provenance
  obtain ⟨_, _, _, _, _, _, _, _, _, root⟩ := pr
  obtain ⟨_, sh⟩ := root.shape
  exact collect sh root.disk root.red.engine root.chatter
    (root.physical.trans (congrArg (· ∩ _) root.completion))
    isOpen_interior pos eq root.cyl h.emit root.pair

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway
