module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.BarrierAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# One-block evolution for the whole-face repair

Implements `BlockAPI`. See Al2.1 for the forward evolution from seam data.
We use positive widths from the reset. No uniform width or tolerance along
the ancient chain is needed; all the constants in the propagation argument
can depend on the particular block.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Setup

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter World PDE PDE.Ein
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

local notation "Field" => V 4 → Mat 4 4

variable {s : Setup} {I J : Set ℝ} {g g' : Field} {p : V 4}
variable {m n : ℕ} {a b l u δ ε R : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : V 4 → E}

lemma full_cd (h : HFull m I u R) (hI : IsOpen I) (hn : n + 6 ≤ m) (hp : p ∈ slab I) :
    ContDiffAt ℝ n u p :=
  (h.cBall hI hn).contDiffAt p hp

lemma full_bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hm : 7 ≤ m) (hI : IsOpen I) (R : ℝ) :
    ∃ B, ∀ {u : V 4 → E}, HFull m I u R → ∀ p ∈ slab I, ‖fderiv ℝ u p‖ ≤ B :=
  ⟨_, fun h _ hp => (h.cBall (k := 1) hI hm).fderiv.norm_le hp⟩

omit [FiniteDimensional ℝ E] in
lemma full_of (hI : IsOpen I) (hJ : IsCompact J) (hsub : J ⊆ I)
    (hp : PerOn I u) (hc : ∀ p ∈ slab I, ContDiffAt ℝ m u p) :
    ∃ R, HFull m J u R := by
  obtain ⟨K, hK, hJ', hK'⟩ := exists_compact_between hJ hI hsub
  have h : PerOn (interior K) u := fun t ht => hp t (hK' (interior_subset ht))
  obtain ⟨r, hr⟩ := h.exists_hFull isOpen_interior hK interior_subset
    (fun p hx => hc p (hK' hx))
  exact ⟨r, hr.restrict hJ'⟩
end

/-! ## Perturbative evolution on ordinary time slabs

First we arrange the solution operator without regard to the protected region.
Existence uses high-norm control around the auxiliary; to get continuity
(pointwise topology on a bounded ball), re-solve around any of the solutions
at lower Sobolev order, on a slightly smaller slab.
-/

structure Sol (s : Setup) (m : ℕ) (I : Set ℝ) (g : Field) (R : ℝ) : Prop where
  full : HFull m I g R
  sliced : ∀ p ∈ slab I, Sliced (g p)
  eq : EqOn (FΛ s.lam s.S g) (FΛ s.lam s.S s.g) (slab I)

lemma Sol.mono (h : s.Sol m I g R) (hn : n ≤ m) (hJ : J ⊆ I) : s.Sol n J g R :=
  ⟨(h.full.lower hn).restrict hJ, fun p hp => h.sliced p (hJ hp),
    h.eq.mono (slab_mono hJ)⟩

lemma nearby [Evolution] {r : ℝ}
    (hm : 11 ≤ m) (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hS : HFull (m + 1) (Icc l u) s.S r)
    (hg : s.Sol (m + 1) (Icc l u) g R) (he : 0 < ε) :
    ∃ δ > 0, ∀ {y : Data}, DataSymm y → DataBall m (y - traceData g a) δ →
      ∃ g' : Field, s.Sol m (Ioo l u) g' (ε + R) ∧ traceData g' a = y ∧
        DataBall m (traceData g' b - traceData g b) ε := by
  obtain _ | m := m
  · omega
  have hI : Ioo l u ⊆ Icc l u := Ioo_subset_Icc_self
  have hg' := hg.mono le_rfl hI
  obtain ⟨d, hd, L, hL, solve⟩ := Evolution.solve_data s.lam (m := m) (by omega)
    ha (hS.restrict hI) hg'.full
    (hg.full.perOn.isCompact_image isCompact_Icc hg.full.continuousOn)
    (by rintro _ ⟨p, hp, rfl⟩; exact hg.sliced p hp)
    (fun p hp => ⟨p, hI hp, rfl⟩)
  let δ := min d (ε / L)
  refine ⟨δ, lt_min hd (div_pos he hL), fun {y} hy hy' => ?_⟩
  obtain ⟨g', hsub, hsl, heq, hd, hv⟩ :=
    solve (d := y.1) (e := y.2) (min_le_left ..) hy'.1 hy'.2
      (fun x => (hy x).1) (fun x => (hy x).2)
  have hsub' := hsub.mono ((le_div_iff₀' hL).mp (min_le_right ..))
  have add := hsub'.add (hg'.full.lower (Nat.le_succ _))
  rw [sub_add_cancel] at add
  refine ⟨g', ⟨add, hsl, heq.trans hg'.eq⟩, Prod.ext hd hv, ?_⟩
  rw [← traceData_sub (fun _ => add.differentiableAt (by omega) hb)
    (fun _ => hg'.full.diffAt (by omega) hb)]
  exact DataBall.trace hsub' (by omega) hb

lemma tendsto_of_ball {ι : Type} {l : Filter ι} {z : ι → V 3 → Mat 4 4} {z₀}
    (hm : 2 ≤ m)
    (h : ∀ ε > 0, ∀ᶠ i in l, HBall m (z i - z₀) ε) :
    Tendsto z l (𝓝 z₀) := by
  refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨r, hr, hlt⟩ := exists_pos_mul_lt he embConst
  filter_upwards [h r hr] with i hi
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (hi.norm_le hm x) hlt

lemma tendsto_of_dataBall {ι : Type} {l : Filter ι} {Y : ι → Data} {y}
    (hm : 3 ≤ m)
    (h : ∀ ε > 0, ∀ᶠ i in l, DataBall m (Y i - y) ε) :
    Tendsto Y l (𝓝 y) := by
  have h1 : Tendsto (fun i => (Y i).1) l (𝓝 y.1) :=
    tendsto_of_ball (m := m) (by omega) fun ε he => (h ε he).mono fun _ hi => hi.1
  have h2 : Tendsto (fun i => (Y i).2) l (𝓝 y.2) :=
    tendsto_of_ball (m := m - 1) (by omega) fun ε he => (h ε he).mono fun _ hi => hi.2
  exact h1.prodMk_nhds h2

lemma eventual_dataBall {ι : Type} {l : Filter ι} {Y : ι → Data} {y}
    (hm : 4 ≤ m) (hn : n < m)
    (ht : Tendsto Y l (𝓝 y)) (h : ∀ᶠ i in l, DataBall m (Y i) R)
    (he : 0 < ε) :
    ∀ᶠ i in l, DataBall n (Y i - y) ε := by
  have h1 := HBall.tendsto_lower (m := m) (b := R) (by omega)
    (h.mono fun _ hi => hi.1) ht.fst_nhds hn ε he
  have h2 := HBall.tendsto_lower (m := m - 1) (k := n - 1) (b := R) (by omega)
    (h.mono fun _ hi => hi.2) ht.snd_nhds (by omega) ε he
  exact h1.and h2

lemma Sol.trace_eq [Evolution] {r R' : ℝ}
    (hm : 8 ≤ m) (ha : a ∈ Ioo l u) (hb : b ∈ Ioo l u)
    (hS : HFull m (Ioo l u) s.S r)
    (hg : s.Sol m (Ioo l u) g R) (hg' : s.Sol m (Ioo l u) g' R')
    (e : traceData g a = traceData g' a) :
    traceData g b = traceData g' b := by
  have he := Evolution.unique_slab s.lam ordConnected_Ioo ha
    (fun _ => full_cd (n := 2) hS isOpen_Ioo hm)
    (fun _ => full_cd (n := 2) hg.full isOpen_Ioo hm)
    (fun _ => full_cd (n := 2) hg'.full isOpen_Ioo hm)
    hg.sliced hg'.sliced (hg.eq.trans hg'.eq.symm) hg.full.perOn
    (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact traceData_congr fun _ =>
    he.eventuallyEq_of_mem ((isOpen_slab isOpen_Ioo).mem_nhds hb)

/-- The endpoint is continuous on data admitting uniformly bounded evolutions. -/
lemma continuousOn_trace [Evolution] {r : ℝ}
    (hm : 12 ≤ m) (hab : a < b) (hla : l < a) (hbu : b < u)
    (hS : HFull m (Ioo l u) s.S r)
    {U : Set Data} {f : Data → Field}
    (hsym : ∀ y ∈ U, DataSymm y)
    (hsol : ∀ y ∈ U, s.Sol m (Ioo l u) (f y) R)
    (htrace : ∀ y ∈ U, traceData (f y) a = y) :
    ContinuousOn (fun y => traceData (f y) b) U := by
  obtain ⟨l', hl', hla'⟩ := exists_between hla
  obtain ⟨u', hbu', hu'⟩ := exists_between hbu
  have ha : a ∈ Ioo l' u' := ⟨hla', hab.trans hbu'⟩
  have hb : b ∈ Ioo l' u' := ⟨hla'.trans hab, hbu'⟩
  have hc := Icc_subset_Ioo hl' hu'
  have ho : Ioo l' u' ⊆ Ioo l u := Ioo_subset_Icc_self.trans hc
  intro y₀ hy₀
  refine tendsto_of_dataBall (m := 11) (by decide) (fun ε he => ?_)
  obtain ⟨δ, hd, solve⟩ := nearby (m := 11) le_rfl ha hb ((hS.lower hm).restrict hc)
    ((hsol _ hy₀).mono hm hc) he
  rw [htrace _ hy₀] at solve
  have ball : ∀ᶠ y in 𝓝[U] y₀, DataBall m y R := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← htrace y hy]
    exact DataBall.trace (hsol _ hy).full (by omega) (ho ha)
  filter_upwards [self_mem_nhdsWithin, eventual_dataBall (by omega) hm
    (tendsto_id'.mpr nhdsWithin_le_nhds) ball hd] with y hy hy'
  obtain ⟨g', hg', ht, hb'⟩ := solve (hsym _ hy) hy'
  have hmn : 11 ≤ m := Nat.le_of_succ_le hm
  rw [Sol.trace_eq (by decide) ha hb ((hS.lower hmn).restrict ho)
    ((hsol _ hy).mono hmn ho) hg' ((htrace y hy).trans ht.symm)]
  exact hb'

/-! ## Regularity on the evolution slab and auxiliary data -/

variable {t : ℝ} {x : V 3}

lemma Protected.lt_o (h : s.Protected) (ht : t ≤ s.topTime) : t < s.o :=
  lt_of_le_of_lt ht (half_lt_self h.o_pos)

lemma Protected.cS (h : s.Protected) (hp : p 0 < s.o) : ContDiffAt ℝ 2 s.S p :=
  (h.smooth hp).of_le (by decide)

namespace Regular

lemma near (hg : s.Regular g p) : ∀ᶠ q in 𝓝 p, Sliced (g q) :=
  hg.mono fun _ h => h.1

lemma sliced (hg : s.Regular g p) : Sliced (g p) :=
  hg.near.self_of_nhds

lemma eq (hg : s.Regular g p) : FΛ s.lam s.S g =ᶠ[𝓝 p] FΛ s.lam s.S s.g :=
  hg.mono fun _ h => h.2.2

lemma cd3 (hg : s.Regular g p) (h : s.Protected) : ContDiffAt ℝ 3 g p :=
  hg.self_of_nhds.2.1.of_le (Nat.cast_le.mpr (le_trans (by decide) h.k_bound))

lemma cd (hg : s.Regular g p) (h : s.Protected) : ContDiffAt ℝ 2 g p :=
  (hg.cd3 h).of_le (by decide)

lemma metric (hg : s.Regular g p) (h : s.Protected) : Coord.IsMetricAt 2 g p :=
  ⟨hg.cd h, hg.near.mono (fun _ h => h.isSymm), hg.sliced.det_ne⟩

end Regular

lemma Sol.regular (hg : s.Sol s.m I g R) (hI : IsOpen I) (hp : p ∈ slab I) :
    s.Regular g p := by
  filter_upwards [(isOpen_slab hI).eventually_mem hp] with q hq
  exact ⟨hg.sliced q hq, full_cd hg.full hI (Nat.add_le_add_left (by decide) _) hq, hg.eq hq⟩

lemma Protected.regular (h : s.Protected) (hp : p 0 < s.o) : s.Regular s.g p := by
  have hp' : p ∈ slab (Iio s.o) := hp
  filter_upwards [(isOpen_slab isOpen_Iio).eventually_mem hp'] with q hq
  exact ⟨h.temporal hq, (h.cd hq).of_le (Nat.cast_le.mpr (by omega)), rfl⟩

lemma Protected.reference (h : s.Protected) (hI : IsCompact I) (hi : I ⊆ Iio s.o) :
    (∃ R, s.Sol (s.m + 1) I s.g R) ∧ (∃ r, HFull (s.m + 1) I s.S r) := by
  obtain ⟨R, hR⟩ := full_of (m := s.m + 1) isOpen_Iio hI hi
    (fun _ ht => h.periodic_g ht)
    (fun _ hp => (h.cd hp).of_le (Nat.cast_le.mpr (by unfold Setup.m; omega)))
  exact ⟨⟨R, hR, fun _ hp => h.temporal (hi hp), fun _ _ => rfl⟩,
    full_of isOpen_Iio hI hi (fun _ ht => h.periodic_S ht)
      (fun _ hp => (h.smooth hp).of_le (WithTop.coe_le_coe.mpr le_top))⟩

def Vanish (s : Setup) (g : Field) (p : V 4) : Prop :=
  Ein.C s.S g p = 0 ∧ grad (Ein.C s.S g) p = 0

lemma vanish_of_germ (he : Ein.C s.S g =ᶠ[𝓝 p] 0) : s.Vanish g p :=
  ⟨he.eq_of_nhds, (grad_congr he).trans (funext fun _ => pd_zero)⟩

lemma constrained [CauchyAPI] (h : s.Protected) (ht : t < s.o)
    (hg : s.Regular g (tx t x)) (hw : FΛ s.lam s.S g (tx t x) = 0)
    (hv : s.Vanish g (tx t x)) :
    ConstrainedAtΛ s.lam (slice s.S t) (traceData g t).1 (traceData g t).2 x :=
  CauchyAPI.constrainedAtΛ_of_vanish (hg.metric h) hg.sliced ((h.cS ht).of_le (by decide))
    hw hv.1 hv.2

lemma depth_at : s.depth (tx t x) = Repair.depth (s.b t) x := by
  rw [depth, tx_zero, sp_tx]

lemma aux [CauchyAPI] (h : s.Protected) (ht : t < s.o) :
    let y := traceData s.g t
    s.valid t 0 y ∧ DataSymm y ∧ DataTemporal y ∧
      (∃ b, DataBall s.m y b) ∧ (∃ b, HBall s.m (slice s.S t) b) := by
  obtain ⟨⟨R, hR⟩, r, hr⟩ := h.reference isCompact_singleton
    (singleton_subset_iff.mpr (show t ∈ Iio s.o from ht))
  have ht' (x : V 3) : tx t x 0 < s.o := ht
  refine ⟨fun x hx hxr => ?_, DataSymm.trace (fun x => (h.regular (ht' x)).near),
    fun x => h.temporal (ht' x),
    ⟨R, DataBall.trace (hR.full.lower (Nat.le_succ _)) (by unfold Setup.m; omega) rfl⟩,
    r, (hr.lower (Nat.le_succ _)).ball t rfl⟩
  have hr' : rim ≤ rad (sp (tx t x)) := (sp_tx t x).symm ▸ hxr.le
  have hd : s.depth (tx t x) < 0 := depth_at.symm ▸ hx
  exact constrained h ht (h.regular (ht' x))
    (h.wave (ht' x) hr' hd.le).self_of_nhds (vanish_of_germ (h.gauge (ht' x) hr' hd))

lemma unique_tx [Evolution] (h : s.Protected) (ht : t < s.o)
    (hg : s.Regular g (tx t x)) (hg' : s.Regular g' (tx t x))
    (e : ∀ᶠ y in 𝓝 x,
      (traceData g t).1 y = (traceData g' t).1 y ∧
      (traceData g t).2 y = (traceData g' t).2 y) :
    g =ᶠ[𝓝 (tx t x)] g' :=
  Evolution.unique_germ s.lam (h.cS ht) (hg.cd h) (hg'.cd h) hg.near hg'.near
    (hg.eq.trans hg'.eq.symm) (e.mono fun _ hy => hy.1) (e.mono fun _ hy => hy.2)

/-! ## The first dependence argument: agreement through the protected edge

We work on a closed time slab with regularity through the ends. Equality
of the Cauchy pair on the bottom slice in the strict region gives equality
of germs, hence by continuity equality of first jets through the edge.
On the protected region, `BarrierAPI.zero` gives the step geometry with
respect to the auxiliary metric. Thus we can apply uniqueness.
-/

def Along (s : Setup) (a : ℝ) (g : Field) : Prop :=
  ∀ p : V 4, p 0 ∈ Icc a s.topTime → s.Regular g p

def Agrees (s : Setup) (a : ℝ) (g : Field) : Prop :=
  ∀ p ∈ s.K a 0, g p = s.g p ∧ grad g p = grad s.g p

lemma germ_match [Evolution] (h : s.Protected) (ht : t < s.o)
    (hg : s.Regular g (tx t x))
    (hm : Match (s.b t) 0 (traceData g t) (traceData s.g t))
    (hx : x ∈ zone (s.b t) 0) :
    g =ᶠ[𝓝 (tx t x)] s.g :=
  unique_tx h ht hg (h.regular ht)
    (((h.front ht).zone_isOpen le_rfl).eventually_mem hx |>.mono hm)

lemma continuous_jet (hg : ∀ x, ContDiffAt ℝ 2 g (tx t x)) :
    Continuous (fun x => (g (tx t x), grad g (tx t x))) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : Continuous (tx (n := 3) t) := continuous_const.tx continuous_id
  exact ((hg x).continuousAt.comp hc.continuousAt).prodMk (continuousAt_pi.mpr fun i =>
    ((hg x).pd (m := 1) i le_rfl).continuousAt.comp hc.continuousAt)

lemma slice_match [Evolution] (h : s.Protected) (ht : t < s.o)
    (hg : ∀ x, s.Regular g (tx t x))
    (hm : Match (s.b t) 0 (traceData g t) (traceData s.g t))
    (hx : Repair.depth (s.b t) x ≤ 0) :
    g (tx t x) = s.g (tx t x) ∧ grad g (tx t x) = grad s.g (tx t x) := by
  have he : EqOn (fun x => (g (tx t x), grad g (tx t x)))
      (fun x => (s.g (tx t x), grad s.g (tx t x))) (zone (s.b t) 0) := by
    intro y hy
    have he := germ_match h ht (hg y) hm hy
    exact Prod.ext he.eq_of_nhds (grad_congr he)
  have hx' : x ∈ closure (zone (s.b t) 0) := by
    rw [(h.front ht).closure_zone le_rfl]
    exact hx
  exact Prod.mk.inj (he.closure (continuous_jet fun y => (hg y).cd h)
    (continuous_jet fun _ => (h.regular ht).cd h) hx')

lemma agree [Evolution] [Graph.BarrierAPI] (h : s.Protected) (hg : s.Along a g)
    (hm : Match (s.b a) 0 (traceData g a) (traceData s.g a)) :
    s.Agrees a g := by
  obtain ⟨hc, hstep⟩ := BarrierAPI.zero h.toBasic a
  have hdep : Depends s.g (s.K a 0) {p | a = p 0} :=
    Depends.forward hc fun p hp => hp.1.1.lt_or_eq.imp_left (hstep p hp)
  have hbot : ∀ p ∈ s.K a 0 ∩ {p | a = p 0},
      s.g p = g p ∧ grad s.g p = grad g p := by
    rintro p ⟨⟨ht, hd⟩, ha⟩
    change a = p 0 at ha
    subst a
    have he := slice_match (x := sp p) h (h.lt_o ht.2) (fun _ => hg _ ht) hm hd
    rw [tx_sp] at he
    exact ⟨he.1.symm, he.2.symm⟩
  intro p hp
  obtain ⟨he, hd⟩ := Evolution.unique s.lam
    (fun _ hq => h.cS (h.lt_o hq.1.2))
    (fun _ hq => (h.regular (h.lt_o hq.1.2)).cd h)
    (fun _ hq => (hg _ hq.1).cd h)
    (fun _ hq => h.temporal (h.lt_o hq.1.2))
    (fun _ hq => (hg _ hq.1).sliced)
    (fun _ hq => (hg _ hq.1).eq.symm.eq_of_nhds)
    hdep hbot p hp
  exact ⟨he.symm, hd.symm⟩

lemma Agrees.trace (he : s.Agrees a g) (ht : t ∈ Icc a s.topTime) :
    Match (s.b t) 0 (traceData g t) (traceData s.g t) := by
  intro x hx
  have hd : s.depth (tx t x) < 0 := depth_at.symm ▸ hx
  obtain ⟨h1, h2⟩ := he (tx t x) ⟨ht, hd.le⟩
  exact ⟨h1, congrFun h2 0⟩

/-- On the rim, agreement lifts to germs, so gauge vanishes near. -/
lemma rim_gauge [Evolution] (h : s.Protected) (hg : s.Along a g)
    (he : s.Agrees a g) (hp : p 0 ∈ Icc a s.topTime) (hr : rim = rad (sp p)) :
    Ein.C s.S g =ᶠ[𝓝 p] 0 := by
  have ht := h.lt_o hp.2
  have hf := h.front ht
  have hd : s.depth p < 0 :=
    sub_neg.mpr (lt_of_lt_of_le (hr ▸ hf.rim_lt) (hf.lower (rad_angle _)))
  have germ := germ_match (x := sp p) h ht (hg _ hp) (he.trace hp) hd
  rw [tx_sp] at germ
  have eq : Ein.C s.S g =ᶠ[𝓝 p] Ein.C s.S s.g :=
    germ.eventuallyEq_nhds.mono fun _ he => C_congr .rfl he
  exact eq.trans (h.gauge ht hr.le hd)

/-! ## The second dependence argument: constraints through a margin

Here we apply domain of dependence to the gauge quantity itself. `BarrierAPI.wide`
gives the step geometry with respect to the **new** metric, with constants
uniform when first derivatives are bounded (using agreement). We need vanishing
initial 1-jet at the rim (where we have equality of germs and thus inherit the
gauge equation), and at the bottom (where we use constraints on the data).
From vanishing on the dependence region we get vanishing in a neighborhood
of the protected region at interior times. Also, again converting vanishing
1-jet to the constraints, we get data validity through a definite margin.
-/

variable {d : ℝ}

lemma vanish_of_valid [CauchyAPI] (h : s.Protected) (ht : p 0 < s.o) (hd : 0 < d)
    (hg : s.Regular g p) (hw : FΛ s.lam s.S g p = 0)
    (hv : s.valid (p 0) d (traceData g (p 0)))
    (hp : s.depth p < d) (hr : rim < rad (sp p)) :
    s.Vanish g p := by
  have hz := ((h.front ht).zone_isOpen hd.le).eventually_mem
    (show sp p ∈ zone (s.b (p 0)) d from hp)
  have hr' : ∀ᶠ x in 𝓝 (sp p), rim < rad x :=
    continuous_rad.continuousAt.eventually (eventually_gt_nhds hr)
  rw [← tx_sp p] at ht hg hw ⊢
  exact CauchyAPI.vanish_of_constrainedAtΛ (hg.metric h) hg.sliced
    ((h.cS ht).of_le (by decide)) hw ((hz.and hr').mono fun x hx => hv x hx.1 hx.2)

def Bounded (s : Setup) (a R : ℝ) (g : Field) : Prop :=
  ∀ p : V 4, p 0 ∈ Icc a s.topTime → ‖fderiv ℝ g p‖ ≤ R

def Wide (s : Setup) (a d : ℝ) (g : Field) : Prop :=
  ∀ p : V 4, p 0 ∈ Icc a s.topTime → rim ≤ rad (sp p) → s.depth p < d →
    (FΛ s.lam s.S g =ᶠ[𝓝 p] 0) ∧ s.Vanish g p

lemma propagate [Evolution] [CauchyAPI] [Graph.BarrierAPI] (h : s.Protected)
    (a R : ℝ) (hd : 0 < d) :
    ∃ d' > 0, ∀ {g}, s.Along a g → s.Bounded a R g → s.Agrees a g →
      s.valid a d (traceData g a) → s.Wide a d' g := by
  obtain ⟨d', hd', w, _, hw, hc, hf, hstep⟩ := BarrierAPI.wide h.toBasic a R hd
  refine ⟨d', hd', fun {g} hg hb he hv => ?_⟩
  have heq : ∀ p ∈ s.Kr a w, FΛ s.lam s.S g =ᶠ[𝓝 p] 0 :=
    fun p hp => (hg _ hp.1.1).eq.trans (hf p hp)
  have step := hstep g (fun p hp =>
    ⟨(hg _ hp).sliced, ((hg _ hp).cd h).differentiableAt (by decide), hb p hp⟩)
    (fun p hp => (he p hp).1)
  have hdep : Depends g (s.Kr a w) {p | s.Vanish g p} := by
    refine Depends.forward hc fun p hp => ?_
    rcases hp.2.eq_or_lt with hr | hr
    · exact .inr (vanish_of_germ (rim_gauge h hg he hp.1.1 hr))
    rcases hp.1.1.1.lt_or_eq with ht | ht
    · exact .inl (step p hp ht hr)
    rw [ht] at hv
    exact .inr (vanish_of_valid h (h.lt_o hp.1.1.2) hd (hg _ hp.1.1)
      (heq p hp).eq_of_nhds hv (lt_of_le_of_lt hp.1.2 (hw _ hp.1.1).2) hr)
  intro p ht hr hd
  have hp : p ∈ s.Kr a w := ⟨⟨ht, (hd.trans (hw _ ht).1).le⟩, hr⟩
  obtain ⟨h1, h2, _⟩ := Evolution.vanish s.lam
    (fun _ hq => h.cS (h.lt_o hq.1.1.2))
    (fun _ hq => (hg _ hq.1.1).cd3 h)
    (fun _ hq => (hg _ hq.1.1).near)
    heq hdep (fun _ hq => hq.2) p hp
  exact ⟨heq p hp, h1, h2⟩

lemma Wide.valid [CauchyAPI] (hw : s.Wide a d g) (h : s.Protected) (hg : s.Along a g)
    (ht : t ∈ Icc a s.topTime) :
    s.valid t d (traceData g t) := by
  intro x hx hr
  obtain ⟨heq, hv⟩ := hw (tx t x) ht (by rw [sp_tx]; exact hr.le) (depth_at.symm ▸ hx)
  exact constrained h (h.lt_o ht.2) (hg _ ht) heq.eq_of_nhds hv

lemma Wide.vac [Evolution] (hw : s.Wide a d g) (h : s.Protected) (hd : 0 < d)
    (hg : s.Along a g) (he : s.Agrees a g)
    (ht : p 0 ∈ Ioo a s.topTime) (hr : rim ≤ rad (sp p)) (hp : s.depth p ≤ 0) :
    s.Vac g p := by
  have ht' := Ioo_subset_Icc_self ht
  have hd' := lt_of_le_of_lt hp hd
  suffices Ein.C s.S g =ᶠ[𝓝 p] 0 from (hw p ht' hr hd').1.and this
  rcases hr.eq_or_lt with hr | hr
  · exact rim_gauge h hg he ht' hr
  have hr' : ∀ᶠ q in 𝓝 p, rim < rad (sp q) :=
    (continuous_rad.comp continuous_sp).continuousAt.eventually (eventually_gt_nhds hr)
  filter_upwards [hr', h.eventually_depth_lt (h.lt_o ht'.2) hd.le hd',
    (isOpen_slab isOpen_Ioo).eventually_mem ht] with q hr hd ht
  exact (hw q (Ioo_subset_Icc_self ht) hr.le hd).2.1

/-! ## Assembly -/

variable [Evolution] [CauchyAPI] [Graph.BarrierAPI]

lemma isBlock (h : s.Protected) (hb : b ∈ Icc a s.topTime) {f : Data → Field}
    (ht : ∀ y, s.good a δ y → traceData (f y) a = y)
    (ha : ∀ y, s.good a δ y → s.Along a (f y))
    (hR : ∀ y, s.good a δ y → s.Bounded a R (f y))
    (he : ∀ y, s.good a δ y → DataBall s.m (traceData (f y) b - traceData s.g b) ε)
    (hc : ContinuousOn (fun y => traceData (f y) b) {y | s.good a δ y}) :
    s.IsBlock a b δ ε f := by
  have hag y (hy : s.good a δ y) : s.Agrees a (f y) :=
    agree h (ha y hy) (by rw [ht y hy]; exact hy.agrees)
  have wide {d} (hd : 0 < d) : ∃ d' > 0, ∀ y, s.good a δ y → s.valid a d y →
      s.Wide a d' (f y) := by
    obtain ⟨d', hd', hw⟩ := propagate h a R hd
    exact ⟨d', hd', fun y hy hv => hw (ha y hy) (hR y hy) (hag y hy)
      (by rw [ht y hy]; exact hv)⟩
  refine
    { trace := ht _
      regular := fun hy _ hp => ha _ hy _ (Ico_subset_Icc_self hp)
      agrees := fun hy _ hp hd => (hag _ hy _ ⟨Ico_subset_Icc_self hp, hd⟩).1
      good := ?_
      continuousOn := hc
      vac := ?_
      valid := ?_ }
  · intro y hy
    have hreg (x : V 3) := ha y hy (tx b x) hb
    exact ⟨DataSymm.trace (fun x => (hreg x).near), (fun x => (hreg x).sliced),
      he y hy, (hag y hy).trace hb⟩
  · intro y d hy hd hv p
    obtain ⟨d', hd', hw⟩ := wide hd
    exact (hw y hy hv).vac h hd' (ha y hy) (hag y hy)
  · intro d hd
    obtain ⟨d', hd', hw⟩ := wide hd
    exact ⟨d', hd', fun {y} hy hv => (hw y hy hv).valid h (ha y hy) hb⟩

lemma block (h : s.Protected) {cap : ℝ} (hab : a < b) (hb : b < s.topTime)
    (he : 0 < ε) (hc : 0 < cap) :
    ∃ δ ∈ Ioc 0 cap, ∃ f, s.IsBlock a b δ ε f := by
  have hm : 12 ≤ s.m := by unfold Setup.m; omega
  obtain ⟨l, hl⟩ := exists_lt a
  obtain ⟨u, hu, huo⟩ := exists_between (h.lt_o le_rfl)
  have hi := Icc_subset_Ioo hl hu
  have hb' : b ∈ Icc a s.topTime := ⟨hab.le, hb.le⟩
  obtain ⟨⟨R, hR⟩, r, hr⟩ := h.reference (I := Icc l u) isCompact_Icc
    (fun _ ht => lt_of_le_of_lt ht.2 huo)
  obtain ⟨δ₀, hd, solve⟩ := nearby (Nat.le_trans (by decide) hm)
    (show a ∈ Ioo l u from hi ⟨le_rfl, (hab.trans hb).le⟩) (hi hb') hr hR he
  let δ := min δ₀ cap
  have ex y (hy : s.good a δ y) := solve hy.symm (hy.close.mono (min_le_left ..))
  choose! f hf ht he using ex
  obtain ⟨B, hB⟩ := full_bound (Mat 4 4) (m := s.m) (by omega)
    (I := Ioo l u) isOpen_Ioo (ε + R)
  exact ⟨δ, ⟨lt_min hd hc, min_le_right ..⟩, f,
    isBlock (R := B) h hb' ht
      (fun y hy _ hp => (hf y hy).regular isOpen_Ioo (hi hp))
      (fun y hy _ hp => hB (hf y hy).full _ (hi hp)) he
      (continuousOn_trace hm hab hl (hb.trans hu)
        ((hr.lower (Nat.le_succ _)).restrict Ioo_subset_Icc_self)
        (fun _ hy => (show s.good a δ _ from hy).symm) hf ht)⟩

public theorem makeBlockAPI : BlockAPI where
  aux h _ ht := aux h ht
  block h _ _ _ _ hab := block h hab
  unique h := by
    intro g g' p hp hg hg' e
    rw [← tx_sp p] at hg hg' ⊢
    exact unique_tx h (h.lt_o hp.le) hg hg' e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Repair.Setup.makeBlockAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Setup
