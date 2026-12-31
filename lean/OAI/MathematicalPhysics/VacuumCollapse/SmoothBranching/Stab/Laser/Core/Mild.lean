module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserCoreSlice

/-!
# Short-time uniform propagation

Even in a node zone we have energy control on infinitesimal time intervals.
In addition, waves of bounded energy on fixed time intervals satisfy an
integrated decay estimate near the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Set Filter MeasureTheory WJ Gauge Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4

structure Interval (T : ℝ) (a b : Hy ℝ) : Prop where
  lt : Ev (a < b)
  sub : Ev (Icc a b ⊆ Icc 0 T)

variable {T : ℝ} {a b M : Hy ℝ}

namespace Interval

theorem full (p : 0 < T) : Interval T 0 T := ⟨.of_forall p,.of_forall fun h => h⟩

variable (h : Interval T a b)
include h

theorem le : Ev (a ≤ b) := h.lt.mono fun l => l.le

theorem left : Ev (a ∈ Icc a b) := h.le.mono fun l => left_mem_Icc.mpr l

theorem mem {x : Hy X4} (hx : Ev (x ∈ slab4 (Icc a b))) : Ev (x ∈ slab T) :=
  filter_all _ => (¡h.sub) ¡hx

theorem length : b-a ≲ 1 := by
  have e : Ev (|b-a| ≤ T) := by
    filter_upwards [h.le,h.sub] with _ l s
    have p := (s (left_mem_Icc.mpr l)).1
    have q := (s (right_mem_Icc.mpr l)).2
    rw [abs_of_nonneg (sub_nonneg.mpr l)]; linarith
  ugrow [e]

end Interval

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P₀ : X4 → LC I ℝ} {P : Hy (X4 → LC I ℝ)} {u : Hy (X4 → E)}

def Slices (a b : Hy ℝ) (u : Hy (X4 → E)) (M : Hy ℝ) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → slice (j1 u) t ≲g[L2 tvol] M

structure Forced (a b : Hy ℝ) (P : Hy (X4 → LC I ℝ))
    (u : Hy (X4 → E)) (F : Hy (X4 → ℝ)) : Prop where
  field : Ev (TField 2 a b u)
  per : Ev (Per a b F)
  point : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → ‖x‖ ≲ 1 →
    ‖wavePrincipal (principal P x) u x‖ ≲ roughness P x * ‖j1 u x‖ + |F x|

namespace Mild

open Mor

structure Pulse (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (a b : Hy ℝ) (u : Hy (X4 → E)) (F : Hy (X4 → ℝ)) (M : Hy ℝ) : Prop where
  calm : Calm T P₀ P
  interval : Interval T a b
  forced : Forced a b P u F
  slices : Slices a b u M

/-- In addition to bounded source, allow a small term against the
Morawetz gain. -/
def Allowance (a b : Hy ℝ) (K : Set X4) (s : Scale) (f : Hy Mor.Frame)
    (F : Hy (X4 → ℝ)) (M : Hy ℝ) : Prop :=
  ∃ H G : Hy (X4 → ℝ),
    H ≲g[L2 ((bulkμ a b).restrict K)] M ∧
    G ≺₀g[L2 ((bulkμ a b).restrict K)] M ∧
    ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ K) →
      F x ≲ |H x| + |wt (d s) (Frame.rad f s) x| * |G x|

def Wallet (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (a b : Hy ℝ) (F : Hy (X4 → ℝ)) (M : Hy ℝ) : Prop :=
  ∀ p ∈ slab T, ∃ K ∈ 𝓝 p,
    PlainZone T P₀ P K ∧ F ≲g[L2 ((bulkμ a b).restrict K)] M ∨
    ∃ (s : Scale) (f : Hy Mor.Frame) (δ ε : Hy ℝ), NodeZone T P₀ P K s f δ ε ∧
      Allowance a b K s f F M

variable {F : Hy (X4 → ℝ)}

theorem Allowance.of_bulk {K : Set X4} {s : Scale} {f : Hy Mor.Frame}
    (h : F ≲g[L2 ((bulkμ a b).restrict K)] M) :
    Allowance a b K s f F M := by
  exact ⟨_,_,h,GBound.lzero,fun _ _ _ => by ugrow []⟩

theorem Wallet.of_bulk (c : Calm T P₀ P) (per : Ev (Per a b F)) (g : F ≲g[L2 (cyl a b)] M) :
    Wallet T P₀ P a b F M := by
  intro p hp
  obtain ⟨K,k,e⟩ := c.zones p hp
  refine ⟨K,k,?_⟩
  rcases e with n|⟨_,_,_,_,n⟩
  · exact .inl ⟨n,g.lcyl per n.compact⟩
  · exact .inr ⟨_,_,_,_,n, Allowance.of_bulk (g.lcyl per n.compact)⟩

theorem Wallet.mono {L : Hy ℝ} (w : Wallet T P₀ P a b F M) (h : M ≲ L) :
    Wallet T P₀ P a b F L := by
  intro p hp
  obtain ⟨K,k,e⟩ := w p hp
  refine ⟨K,k,?_⟩
  rcases e with ⟨n,g⟩|⟨_,_,_,_,n,H,G,h₁,h₂,g⟩
  · exact .inl ⟨n,g.trans_base h⟩
  · exact .inr ⟨_,_,_,_,n,H,G,h₁.trans_base h,h₂.trans_base h,g⟩

namespace Pulse

variable (h : Pulse T P₀ P a b u F M)
include h

local notation "A" => principal P

theorem jet : Ev (TField 1 a b (j1 u)) :=
  filter_all _ => (¡h.forced.field).jet ¡h.interval.lt (by decide)

theorem bulk : j1 u ≲g[L2 (cyl a b)] M :=
  (cyl_spread h.interval.le (h.jet.mono fun j => j.meas) h.slices).trans_base
    (by ugrow [h.interval.length])

variable {χ : X4 → ℝ} {K : Set X4}

theorem energy (c : Cut χ) : EnergyField a b A (χ • u) :=
  ⟨h.interval.le,h.forced.field.mono fun g => c.test g,
    fun _ hx d => h.calm.energy (h.interval.mem hx)
      (compact_bound c.compact (d.mono fun dx => tsupport_smul_subset_left χ u dx))⟩

theorem localized (c : Cut χ) (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) :
    slice (j1 (χ • u)) t ≲g[L2 volume] M :=
  c.slice_bound h.forced.field h.interval.lt ht (h.slices t ht)

omit h in
def loss (P : X4 → LC I ℝ) (u : X4 → E) (F : X4 → ℝ) (x : X4) :=
  ‖j1 u x‖ + |F x| + roughness P x * ‖u x‖

local notation "μ" => bulkμ a b
local notation "J" => K.indicator (loss P u F)

theorem local_first (c : IsCompact K) {H : Hy (X4 → ℝ)} (g : H ≲g[L2 ((μ).restrict K)] M) :
    (fun x => ‖j1 u x‖ + |H x|) ≲g[L2 ((μ).restrict K)] M :=
  (h.bulk.lcyl (h.jet.mono fun j => j.per) c).lnorm.ladd
    g.lnorm

omit h in
theorem ae_local (c : IsCompact K) :
    Ev (∀ᵐ x ∂(μ).restrict K, x ∈ slab4 (Icc a b) ∧ x ∈ K) :=
  (bulk_ae a b).mono fun h => (ae_restrict_of_ae h).and (ae_restrict_mem c.measurableSet)

theorem loss_plain (z : PlainZone T P₀ P K)
    (g : F ≲g[L2 ((μ).restrict K)] M) : J ≲g[L2 μ] M := by
  apply GBound.lindicator _ (.of_forall z.compact.measurableSet)
  apply (h.local_first z.compact g).ldomOn _ (ae_local z.compact)
  intro x hx
  obtain ⟨hx,d⟩ := ev_and.mp hx
  have q := (z.point x (h.interval.mem hx) d).2
  simp only [Real.norm_eq_abs,loss]
  ugrow [q,j1_sum u x]

variable [FiniteDimensional ℝ E]

theorem loss_node {s : Scale} {f : Hy Mor.Frame} {δ ε : Hy ℝ}
    (z : NodeZone T P₀ P K s f δ ε) {H : Hy (X4 → ℝ)}
    (src : H ≲g[L2 ((μ).restrict K)] M) :
    K.indicator (loss P u H) ≲g[L2 μ] M := by
  have g := hardy_bulk (h.forced.field.mono fun g => g.of_le (by decide))
    h.interval.le h.slices s z.compact (z.smooth.mono fun sm _ hx => (sm _ hx).continuousAt)
  apply GBound.lindicator _ (.of_forall z.compact.measurableSet)
  apply ((h.local_first z.compact src).ladd (g.lnorm.trans_base (by ugrow [h.interval.length]))).ldomOn
    _ (ae_local z.compact)
  intro x hx

  obtain ⟨hx,d⟩ := ev_and.mp hx
  have q := (z.point x (h.interval.mem hx) d).2.2
  unfold lip at q
  simp only [Real.norm_eq_abs,loss,norm_smul]
  ugrow [q,j1_sum u x,z.small]

theorem wave (c : Cut χ) (sub : tsupport χ ⊆ K)
    (x : Hy X4) (hx : Ev (x ∈ slab4 (Icc a b))) (d : Ev (x ∈ tsupport (χ • u))) :
    ‖wavePrincipal (A x) (χ • u) x‖ ≲ roughness P x * ‖grad (χ • u) x‖ + |J x| := by
  have dx : Ev (x ∈ tsupport χ) := d.mono fun e => tsupport_smul_subset_left _ _ e
  have bnd := compact_bound c.compact dx
  have lim := (h.calm.energy (h.interval.mem hx) bnd).limited
  have eqf := h.forced.point x hx bnd
  have cd : Ev (ContDiffAt ℝ 2 u x) := filter_all _ => (¡h.forced.field).cd x ¡hx
  have back := c.jet_back dx (cd.mono fun g => g.differentiableAt (by decide))
  have w : Ev (1 ≤ roughness P x) := .of_forall (rough_ineq P x).1
  have e : Ev (J x = ‖j1 u x‖ + |F x| + roughness P x * ‖u x‖) :=
    dx.mono fun g => indicator_of_mem (sub g) _
  ugrow [e,w,back,(c.bounds dx).1,c.wave dx cd lim,eqf]

omit h [FiniteDimensional ℝ E] in
theorem smaller (sub : tsupport χ ⊆ K) {x : Hy X4} (dx : Ev (x ∈ tsupport (χ • u))) :
    Ev (x ∈ K) :=
  dx.mono fun d => sub (tsupport_smul_subset_left _ _ d)

theorem leakage_plain (c : Cut χ) (sub : tsupport χ ⊆ K)
    (z : PlainZone T P₀ P K) (short : b-a ≺ 1)
    (g : F ≲g[L2 ((μ).restrict K)] M) :
    charge A (χ • u) ≺₀g[L1 μ] M^2 := by
  apply (h.energy c).regular short (h.localized c) (h.loss_plain z g)
  intro x hx dx
  have q := (z.point x (h.interval.mem hx) (smaller sub dx)).2
  have e : Ev (‖grad A x‖ ≤ roughness P x) := .of_forall (rough_ineq P x).2.2
  ugrow [q,e,h.wave c sub x hx dx,j1_sum (χ • u) x]

section

variable {s : Scale} {f : Hy Mor.Frame} {δ ε : Hy ℝ}
  (c : Cut χ) (sub : tsupport χ ⊆ K) (z : NodeZone T P₀ P K s f δ ε)
include c sub z

local notation "r" => Frame.rad f s
local notation "w" => wt (d s) r
local notation "Vj" => Mor.jet r (χ • u)
local notation "ε₁" => δ / d s
local notation "ℓ" => lip s f δ

omit [FiniteDimensional ℝ E] in
theorem patch : Mor.Patch s f a b A (χ • u) ℓ :=
  ⟨h.interval.le,(h.energy c).test,fun x hx dx =>
    (z.point x (h.interval.mem hx) (smaller sub dx)).1⟩

omit h c sub in
theorem small : ε₁ ≺ 1 := by ugrow [d_sub s,z.small]

theorem cost {H G : Hy (X4 → ℝ)}
    (src : ∀ x : Hy X4, Ev (x ∈ slab4 (Icc a b)) → Ev (x ∈ K) →
      F x ≲ |H x| + |w x| * |G x|)
    (x : Hy X4) (hx : Ev (x ∈ slab4 (Icc a b))) (dx : Ev (x ∈ tsupport (χ • u))) :
    Mor.cost A (χ • u) r ℓ x ≲
      ‖Vj x‖ + |K.indicator (loss P u H) x| +
        |w x| * (|ε₁| * ‖w x • Vj x‖ + |K.indicator G x|) := by
  obtain ⟨g,-,q⟩ := z.point x (h.interval.mem hx) (smaller sub dx)
  have l : ℓ x ≲ 1 + |ε₁| * (w x)^2 := by
    unfold lip wt
    ugrow [compare g.frame s,d_pos s,g.frame.r_pos s]
  have e : Ev (‖grad (χ • u) x‖ ≤ ‖Vj x‖) := .of_forall (le_max_left ..)
  have k := smaller sub dx
  have j : J x ≲ |K.indicator (loss P u H) x| + |w x| * |K.indicator G x| := by
    have rgh : Ev (1 ≤ roughness P x) := .of_forall (rough_ineq P x).1
    have eqn (L : Hy (X4 → ℝ)) :
        Ev (K.indicator (loss P u L) x = ‖j1 u x‖ + |L x| + roughness P x * ‖u x‖) :=
      k.mono fun hx => indicator_of_mem hx _
    have eg : Ev (K.indicator G x = G x) := k.mono fun hx => indicator_of_mem hx _
    ugrow [rgh,eqn H,eqn F,eg,src x hx k]
  simp only [Mor.cost,norm_smul,Real.norm_eq_abs]
  ugrow [j,q,l,e,h.wave c sub x hx dx]

variable (src : Allowance a b K s f F M)
include src

theorem gain : (fun x => w x • Vj x) ≲g[L2 μ] M := by
  obtain ⟨_,_,h₁,h₂,g⟩ := src
  exact (h.patch c sub z).gain h.interval.length (h.localized c) (h.loss_node z h₁)
    (h₂.bound.lindicator (.of_forall z.compact.measurableSet)) (small z) (h.cost c sub z g)

theorem leakage_node (short : b-a ≺ 1) : charge A (χ • u) ≺₀g[L1 μ] M^2 := by
  obtain ⟨_,_,h₁,h₂,g⟩ := src
  exact (h.patch c sub z).leakage short (h.localized c) (h.loss_node z h₁)
    (h₂.lindicator (.of_forall z.compact.measurableSet)) (small z) (h.cost c sub z g)

omit h src c sub z [FiniteDimensional ℝ E] in
theorem cut_same {x : X4} (e : χ =ᶠ[𝓝 x] 1) (v : X4 → E) :
    j1 v x = j1 (χ • v) x :=
  j1_congr (e.mono fun y (hy : χ y = 1) => by change _ = χ y • v y; rw [hy,one_smul])

omit c sub in
theorem uncut {D : Set X4} (dK : IsCompact D) (dsub : D ⊆ interior K) :
    (fun x => w x • Mor.jet r u x) ≲g[L2 ((μ).restrict D)] M := by
  obtain ⟨χ,c,d,e⟩ := Cut.make dK isOpen_interior dsub
  apply (h.gain c (d.trans interior_subset) z src).lrestrict.lcongr
  refine .of_forall ((ae_restrict_mem dK.measurableSet).mono fun x hx => ?_)
  have je := cut_same (e _ hx) u
  have val : u x = (χ • u) x := congrArg Prod.fst je
  have der : grad u x = grad (χ • u) x := congrArg Prod.snd je
  simp only [Mor.jet,val,der]

omit c sub in
theorem weighted {D : Set X4} (dK : IsCompact D) (dsub : D ⊆ interior K) :
    (fun x => (√(radius s f.z x))⁻¹ • j1 u x) ≲g[s.sub, L2 ((μ).restrict D)] M := by
  apply ((h.uncut z src dK dsub).mono s.sub.base_le).ldomOn _
    (ae_local dK)
  intro x hx
  obtain ⟨hx,d⟩ := ev_and.mp hx
  have g := (z.point x (h.interval.mem hx) (d.mono fun t => interior_subset (dsub t))).1.frame
  have a : ‖j1 u x‖ ≲ ‖Mor.jet r u x‖ := by
    have v := prod_sum (grad u x) ((r x)⁻¹ • u x)
    simp only [norm_smul,Real.norm_eq_abs] at v
    unfold Mor.jet
    ugrow [j1_sum u x,v,g.r_limited s,g.r_pos s]
  simp only [norm_smul,Real.norm_eq_abs,wt]
  ugrow [compare g s,a,g.r_pos s,d_pos s,d_sub s,radius_pos s f.z x]

end

variable (wallet : Wallet T P₀ P a b F M)
include wallet

theorem leakage (short : b-a ≺ 1) {p : X4} (hp : p ∈ slab T) :
    ∃ D ∈ 𝓝 p, ∀ c : X4 → ℝ, Cut c → tsupport c ⊆ D →
      charge A (c • u) ≺₀g[L1 μ] M^2 := by
  obtain ⟨K,k,e⟩ := wallet p hp
  refine ⟨K,k,fun _ c sub => ?_⟩
  rcases e with ⟨n,g⟩|⟨_,_,_,_,n,g⟩
  · exact h.leakage_plain c sub n short g
  · exact h.leakage_node c sub n g short

theorem endpoint [Gate.StressAPI] (short : b-a ≺ 1)
    (initial : slice (j1 u) a ≺₀g[L2 tvol] M)
    (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) :
    slice (j1 u) t ≺₀g[L2 tvol] M := by
  have comp := isCompact_txProd (isCompact_Icc (a := 0) (b := T))
    (isCompact_Icc (a := (0 : V 3)) (b := 1))
  apply GBound.lcompact comp (tx t)
  · filter_upwards [h.interval.sub,ht] with _ sub ht
    exact (ae_restrict_mem measurableSet_Icc).mono fun _ hy => by simpa [hy] using sub ht
  intro p hp
  obtain ⟨K,k,l⟩ := h.leakage wallet short hp.1
  obtain ⟨r,pos,d⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr k)
  obtain ⟨χ,c,d,e⟩ := Cut.make (isCompact_closedBall ..) isOpen_interior d
  have m : Ev (MeasurableSet (tx t ⁻¹' Metric.closedBall p r)) :=
    .of_forall (measurableSet_closedBall.preimage (meas_tx t))
  have q := ((h.energy c).slices (l χ c (d.trans interior_subset)) h.interval.left ht).mp
    (c.slice_bound h.forced.field h.interval.lt h.interval.left initial)
  refine ⟨_,Metric.closedBall_mem_nhds _ pos,m,?_⟩
  have q' : slice (j1 (χ • u)) t ≺₀g[L2 tvol] M := q.lrestrict
  apply q'.lrestrict.lcongr
  exact m.mono fun m => (ae_restrict_mem m).mono fun _ hy => (cut_same (e _ hy) _).symm

end Pulse
end Mild

namespace Forced

variable {F : Hy (X4 → ℝ)}

theorem slice_wallet [FiniteDimensional ℝ E] [Gate.StressAPI]
    (h : Forced a b P u F) (c : Calm T P₀ P) (i : Interval T a b)
    (short : b-a ≺ 1) (g : Mild.Wallet T P₀ P a b F M) (d : slice (j1 u) a ≲g[L2 tvol] M) :
    Slices a b u M := by
  apply slice_control i.le (filter_all _ =>
    ((¡h.field).jet ¡i.lt (m := 1) (by decide)).bound)
  intro L l j
  have p : Mild.Pulse T P₀ P a b u F L := ⟨c,i,h,j⟩
  exact p.endpoint (g.mono l.bound) short (d.trans_rel (by ugrow [l]))

theorem estimate [FiniteDimensional ℝ E] [Gate.StressAPI]
    (h : Forced a b P u F) (c : Calm T P₀ P) (i : Interval T a b)
    (short : b-a ≺ 1) (g : F ≲g[L2 (cyl a b)] M) (d : slice (j1 u) a ≲g[L2 tvol] M) :
    Slices a b u M :=
  h.slice_wallet c i short (.of_bulk c h.per g) d

theorem preserves [FiniteDimensional ℝ E] [Gate.StressAPI]
    {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [hr : GRel R B]
    (h : Forced a b P u F) (c : Calm T P₀ P) (i : Interval T a b)
    (short : b-a ≺ 1) (g : GBound R (L2 (cyl a b)) F M)
    (d : GBound R (L2 tvol) (slice (j1 u) a) M) {t : Hy ℝ} (ht : Ev (t ∈ Icc a b)) :
    GBound R (L2 tvol) (slice (j1 u) t) M := by
  obtain ⟨N,g,n⟩ := g
  obtain ⟨L,d,l⟩ := d
  have e : slice (j1 u) t ≲g[L2 tvol] |N| + |L| :=
    h.estimate c i short ⟨_,g,by ugrow []⟩ ⟨_,d,by ugrow []⟩ t ht

  apply (e.mono B.base_le).trans_rel
  rcases hr.either with rfl|rfl <;> ugrow [n,l]

end Forced

/-! ## Commuting once -/

section
open SmoothBranching.Extensions

variable {f : X4 → E} {x : X4}

theorem grad_grad (h : ContDiffAt ℝ 2 f x) : grad (grad f) x = hess f x :=
  funext fun _ => funext fun _ =>
    (pd_apply ((h.grad (k := 1) le_rfl).differentiableAt (by decide)) _).symm

theorem j2_le (h : ContDiffAt ℝ 2 f x) :
    ‖j2 f x‖ ≤ ‖j1 f x‖ + ‖j1 (grad f) x‖ := by
  unfold j2 j1
  rw [grad_grad h]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) ((le_max_right ..).trans
    (le_add_of_nonneg_left (norm_nonneg _)))

theorem proj_wave (a : Mat 4 4) (h : ContDiffAt ℝ 3 f x) (i : Fin 4) :
    wavePrincipal a (grad f) x i = wavePrincipal a (pd i f) x := by
  let L : (Fin 4 → E) →L[ℝ] E := ContinuousLinearMap.proj i
  change L (∑ j, ∑ k, a j k • hess (grad f) x j k) =
    ∑ j, ∑ k, a j k • hess (L ∘ grad f) x j k
  rw [hess_clm L (h.grad le_rfl)]
  simp only [map_sum,map_smul]

theorem proj_jet_le (h : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    ‖j1 (pd i f) x‖ ≤ ‖j1 (grad f) x‖ := by
  unfold j1
  rw [grad_grad h]
  refine max_le_max (norm_le_pi_norm (grad f x) i) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)

  exact fun j => (norm_le_pi_norm (hess f x j) i).trans (norm_le_pi_norm _ j)

theorem hess_zero_space (h : ContDiffAt ℝ 2 f x)
    (d : slice (j1 f) (x 0) = 0) (i : Fin 3) (j : Fin 4) :
    hess f x i.succ j = 0 ∧ hess f x j i.succ = 0 := by
  have g : slice (pd j f) (x 0) = 0 :=
    funext fun y => congrArg (fun p : Jet1 E => p.2 j) (congrFun d y)
  have c : DifferentiableAt ℝ (pd j f) (tx (x 0) (sp x)) := by
    rw [tx_sp]
    exact (h.pd j (show 1 + 1 ≤ (2:ℕ∞ω) from le_rfl)).differentiableAt (by decide)
  have z := pd_tx_right c i
  change pd _ (slice (pd j f) _) _ = _ at z
  rw [g,tx_sp] at z
  have e : pd i.succ (pd j f) x = 0 := by rw [← z]; simp [pd]
  exact ⟨e,(pd_comm h _ _).trans e⟩

end

section

local notation "U" => (I → ℝ)

theorem initial_le {P : X4 → LC I ℝ} {v : X4 → U} {x}
    (h : GoodA (P x).a) (c : ContDiffAt ℝ 2 v x) (d : slice (j1 v) (x 0) = 0) :
    ‖j1 (grad v) x‖ ≤ ‖wc P v x‖ := by
  have w (i : Fin 3) := hess_zero_space c d i
  have z : j1 v x = 0 := by simpa [slice] using congrFun d (sp x)
  have e : wc P v x = hess v x 0 0 := by
    simp only [wc,LC.resid,j2,z,boxJet]
    rw [Fin.sum_univ_succ]
    have a i j := (w i j).1
    have b i := (w i 0).2
    simp only [a,smul_zero,Finset.sum_const_zero,add_zero]
    rw [Fin.sum_univ_succ]
    simp [b,h.2,LC.lower]
  unfold j1
  rw [grad_grad c]
  have g : grad v x = 0 := congrArg Prod.snd z
  refine max_le (by simp [g]) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  change ‖hess v x i j‖ ≤ _
  cases i using Fin.cases with
  | succ i => simp [(w i j).1]
  | zero => cases j using Fin.cases with
    | succ j => simp [(w j 0).2]
    | zero => exact le_of_eq (congrArg _ e.symm)

theorem lc_sizes (p : Hy (LC I ℝ)) :
    ‖p.b‖ ≲ ‖p‖ ∧ ‖p.c‖ ≲ ‖p‖ := by
  have b : Ev (‖p.b‖ ≤ ‖p‖) := .of_forall ((norm_fst_le p.2).trans (norm_snd_le p))
  have c : Ev (‖p.c‖ ≤ ‖p‖) := .of_forall ((norm_snd_le p.2).trans (norm_snd_le p))
  ugrow [b,c]

theorem wave_wc (P : Hy (X4 → LC I ℝ)) (v : Hy (X4 → U)) (x : Hy X4) :
    ‖wavePrincipal (principal P x) v x‖ ≲ roughness P x * ‖j1 v x‖ + ‖wc P v x‖ := by
  unfold principal roughness
  ugrow [lc_sizes (P x),j1_sum v x,wavePrincipal_est P v x]

theorem wc_size (P : Hy (X4 → LC I ℝ)) (v : Hy (X4 → U)) (x : Hy X4) :
    ‖wc P v x‖ ≲ ‖(P x).a‖ * ‖hess v x‖ + ‖P x‖ * ‖j1 v x‖ := by
  have l := lower_est (P x) (j1 v x)
  have s : ‖(j1 v x).1‖ + ‖(j1 v x).2‖ ≐ ‖j1 v x‖ := (prod_sum _ _).symm
  change ‖-(boxJetL U (P x).a (hess v x) + (P x).lower (j1 v x))‖ ≲ _
  vgrow [s,l,lc_sizes (P x)]

variable {v : Hy (X4 → I → ℝ)} {x : Hy X4}

theorem wc_diffP (hp : Ev (DifferentiableAt ℝ P x)) (hv : Ev (ContDiffAt ℝ 2 v x))
    (i : Fin 4) :
    ‖wc (pd i P) v x‖ ≲
      roughness P x * ‖j1 (grad v) x‖ + ‖grad P x‖ * ‖j1 v x‖ := by
  have a : Ev (‖(pd i P x).a‖ ≤ ‖grad (principal P) x‖) := by
    filter_upwards [hp] with _ hp
    have e : grad (principal P) x i = (pd i P x).a :=
      pd_clm_comp (ContinuousLinearMap.fst ℝ _ _ : LC I ℝ →L[ℝ] Mat 4 4) hp (i := i)
    rw [← e]
    exact norm_le_pi_norm _ _
  have b : Ev (‖pd i P x‖ ≤ ‖grad P x‖) := .of_forall (norm_le_pi_norm (grad P x) i)
  have d : Ev (‖hess v x‖ ≤ ‖j1 (grad v) x‖) := hv.mono fun h => by
    rw [← grad_grad h]; exact le_max_right ..
  unfold roughness
  ugrow [wc_size (pd i P) v x,a,b,d]

def error₁ (P : X4 → LC I ℝ) (v : X4 → U) (x : X4) :=
  ‖grad P x‖ * ‖j1 v x‖ + ‖grad (wc P v) x‖

theorem wave_grad (hp : Ev (DifferentiableAt ℝ P x)) (hv : Ev (ContDiffAt ℝ 3 v x)) :
    ‖wavePrincipal (principal P x) (grad v) x‖ ≲
      roughness P x * ‖j1 (grad v) x‖ + |error₁ P v x| := by
  apply pi_est
  intro i
  have c := hv.mono fun h => h.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)

  have w : Ev (‖wc P (pd i v) x‖ ≤ ‖grad (wc P v) x‖ + ‖wc (pd i P) v x‖) := by
    filter_upwards [hp,hv] with _ hp hv
    have e : wc P (pd i v) x = grad (wc P v) x i - wc (pd i P) v x :=
      (sub_eq_of_eq_add' (pd_wc hp hv i)).symm
    rw [e]; apply (norm_sub_le _ _).trans
    exact add_le_add (norm_le_pi_norm (grad (wc P v) x) i) le_rfl
  have j : Ev (‖j1 (pd i v) x‖ ≤ ‖j1 (grad v) x‖) := c.mono fun h => proj_jet_le h _
  have e : Ev (‖wavePrincipal (principal P x) (grad v) x i‖ =
      ‖wavePrincipal (principal P x) (pd i v) x‖) :=
    hv.mono fun h => congrArg _ (proj_wave _ h _)
  have pos : Ev (1 ≤ roughness P x) := .of_forall (rough_ineq _ _).1
  unfold error₁
  ugrow [w,e,pos,j,wave_wc P (pd i v) x,wc_diffP hp c i]

theorem TField.mono {n a b a' b'} {f : X4 → E} (h : TField n a b f)
    (sub : Icc a' b' ⊆ Icc a b) : TField n a' b' f :=
  ⟨fun x hx => h.cd x (sub hx),fun t ht => h.per t (sub ht)⟩

theorem wc_field {a b} {m n : ℕ∞ω} {P : X4 → LC I ℝ} {v : X4 → U}
    (hp : TField m a b P) (hv : TField n a b v) (hab : a < b) (l : m + 2 ≤ n) :
    TField m a b (wc P v) :=
  ⟨fun x hx => wc_cd (hp.cd x hx) (hv.cd x hx) l,
    fun t ht => (hp.per t ht).map₂ ((hv.jet2 hab l).per t ht) LC.resid⟩

theorem error_per {a b} {P : X4 → LC I ℝ} {v : X4 → U}
    (hp : TField 1 a b P) (hv : TField 3 a b v) (hab : a < b) :
    Per a b (error₁ P v) :=
  let f := wc_field hp hv hab (by decide)
  let g := (hp.grad' hab (m := 0) (by decide)).pair
    ((hv.jet hab (by decide)).pair (f.grad' hab (by decide)))
  fun t ht => (g.per t ht).map (fun q => ‖q.1‖ * ‖q.2.1‖ + ‖q.2.2‖)

theorem forced_grad (hp : Ev (TField 1 a b P)) (hv : Ev (TField 3 a b v)) (hab : Ev (a < b)) :
    Forced a b P (grad v) (error₁ P v) where
  field := filter_all _ => (¡hv).grad' ¡hab (by decide)
  per := filter_all _ => error_per ¡hp ¡hv ¡hab

  point x hx _ := wave_grad
    (filter_all _ => ((¡hp).cd x ¡hx).differentiableAt (by decide))
    (filter_all _ => (¡hv).cd x ¡hx)

theorem j2_poly [Gate.StressAPI] (c : Calm T P₀ P) (i : Interval T a b) (short : b-a ≺ 1)
    {s : Scale} (p : Poly s T P)
    (hv : Ev (TField 3 a b v)) (d : Ev (slice (j1 v) a = 0))
    (g : Slices a b v 1)
    (f : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) →
      slice (j1 (wc P v)) t ≲g[s.poly, L2 tvol] 1) :
    j2 v ≲g[s.poly, L2 (cyl a b)] 1 := by
  have hp : Ev (TField 1 a b P) := filter_all _ => (¡c.actual').field.mono ¡i.sub
  have w : Ev (TField 1 a b (wc P v)) :=
    filter_all _ => wc_field ¡hp ¡hv ¡i.lt (by decide)
  have fv : j1 (wc P v) ≲g[s.poly,L2 (cyl a b)] 1 :=
    (cyl_spread i.le (filter_all _ => ((¡w).jet ¡i.lt (m := 0) (by decide)).meas) f).trans_base
      (by ugrow [i.length])
  have j : j1 v ≲g[L2 (cyl a b)] 1 :=
    (cyl_spread i.le (filter_all _ => ((¡hv).jet ¡i.lt (m := 0) (by decide)).meas) g).trans_base
      (by ugrow [i.length])

  have err : error₁ P v ≲g[s.poly,L2 (cyl a b)] 1 := by
    apply (((j.mono s.poly.base_le).lnorm).ladd fv.lnorm).ldomOn _ (cyl_ae ..)
    intro x hx
    simp only [error₁, Real.norm_eq_abs]
    ugrow [p x (i.mem hx),j1_sum P x,j1_sum (wc P v) x]
  have ini : slice (j1 (grad v)) a ≲g[s.poly,L2 tvol] 1 := by
    apply (f a i.left).lle
    filter_upwards [hv,d,i.left,i.sub,c.actual] with _ hv d ht sub hp y
    have h : tx a y ∈ slab4 (Icc a b) := by simpa using ht
    exact (initial_le (hp.good _ (sub h)) ((hv.cd _ h).of_le (by decide))
      (by simpa)).trans (le_max_left ..)
  have dg := forced_grad hp hv i.lt
  have jg : j1 (grad v) ≲g[s.poly,L2 (cyl a b)] 1 :=
    (cyl_spread i.le (filter_all _ => ((¡dg.field).jet ¡i.lt (m := 0) (by decide)).meas)
      fun _ ht => dg.preserves c i short err ini ht).trans_base (by ugrow [i.length])
  apply ((j.mono s.poly.base_le).lnorm.ladd jg.lnorm).lle_ae
  filter_upwards [hv,cyl_ae a b] with _ h e
  exact e.mono fun x hx => (j2_le ((h.cd x hx).of_le (by decide))).trans (le_abs_self _)

end

section

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {x : Hy X4}
theorem grad_i (u : Hy (X4 → E)) (x : Hy X4) (i : Fin 4) :
    Ev (‖grad u x i‖ ≤ ‖grad u x‖) := .of_forall (norm_le_pi_norm _ _)

theorem jet_clm (L : E →L[ℝ] F) (h : Ev (DifferentiableAt ℝ u x)) :
    ‖j1 (L ∘ u) x‖ ≲ ‖j1 u x‖ := by
  have g : ‖grad (L ∘ u) x‖ ≲ ‖grad u x‖ := by
    apply pi_est
    intro i
    have e : Ev (grad (L ∘ u) x i = L (grad u x i)) :=
      h.mono fun d => pd_clm_comp _ d
    vgrow [e,grad_i u x i]
  have f : ‖(L ∘ u) x‖ ≲ ‖u x‖ := by simp only [Function.comp_apply]; vgrow []
  ugrow [g,f,j1_sum u x,j1_sum (L ∘ u) x]

theorem jet_apply {v : Hy (X4 → E →L[ℝ] F)}
    (hv : Ev (DifferentiableAt ℝ v x)) (hu : Ev (DifferentiableAt ℝ u x)) :
    ‖j1 (fun y => v y (u y)) x‖ ≲ ‖j1 v x‖ * ‖j1 u x‖ := by
  have g : ‖grad (fun y => v y (u y)) x‖ ≲
      ‖grad v x‖ * ‖u x‖ + ‖v x‖ * ‖grad u x‖ := by
    apply pi_est
    intro i
    have e : Ev (grad (fun y => v y (u y)) x i =
        grad v x i (u x) + v x (grad u x i)) :=
      filter_all _ => pd_clm_apply ¡hv ¡hu
    vgrow [e,grad_i u x i,grad_i v x i]
  vgrow [g,j1_sum u x,j1_sum v x,j1_sum (fun y => v y (u y)) x]

theorem jet_bilinear {v : Hy (X4 → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hu : Ev (DifferentiableAt ℝ u x)) (hv : Ev (DifferentiableAt ℝ v x)) :
    ‖j1 (fun y => L (u y) (v y)) x‖ ≲ ‖j1 u x‖ * ‖j1 v x‖ :=
  (jet_apply (v := L ∘ u) (hu.mono fun d => L.differentiableAt.comp _ d) hv).trans
    (by ugrow [jet_clm L hu])

theorem jet_congr_slab {f g : X4 → E} {a b : ℝ} {x : X4}
    (hab : a < b) (e : EqOn f g (slab4 (Icc a b))) (hx : x ∈ slab4 (Icc a b))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    j1 f x = j1 g x := by
  have w := (uniqueDiff_slab hab x hx).eq hf.hasFDerivAt.hasFDerivWithinAt
    (hg.hasFDerivAt.hasFDerivWithinAt.congr e (e hx))
  unfold j1 grad pd
  rw [e hx,w]

end

/-! ## Removing the initial data -/

variable {u v w : Hy (X4 → I → ℝ)}
local notation "U" => I → ℝ
local notation "PDEOp" => X4 → LC I ℝ

structure Free (a b : ℝ) (P : PDEOp) (u : X4 → U) : Prop where
  field : TField 3 a b u
  eq : ∀ x ∈ slab4 (Icc a b), wc P u x = 0

theorem free_forced (h : Ev (Free a b P u)) : Forced a b P u 0 where
  field := h.mono fun h => h.field.of_le (by decide)
  per := .of_forall fun _ _ => TPer.zero
  point x hx _ := by
    have z : Ev (‖wc P u x‖ = 0) := filter_all _ => norm_eq_zero.mpr ((¡h).eq x ¡hx)
    simp only [Pi.zero_apply, abs_zero, add_zero]
    ugrow [z,wave_wc P u x]

theorem mild_preserves [Gate.StressAPI] (c : Calm T P₀ P) (i : Interval T a b)
    (short : b-a ≺ 1) (h : Ev (Free a b P u))
    {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    (d : GBound R (L2 tvol) (slice (j1 u) a) M) {t : Hy ℝ} (ht : Ev (t ∈ Icc a b)) :
    GBound R (L2 tvol) (slice (j1 u) t) M :=
  (free_forced h).preserves c i short GBound.lzero d ht

def baseL : LC I ℝ →L[ℝ] LC I ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.a,p.b,0)
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext rfl (smul_zero _).symm) }

def background (P : PDEOp) : PDEOp := baseL ∘ P

theorem Regular.background' {n} (h : Regular n T P₀) : Regular n T (background P₀) :=
  let g := h.field.comp baseL
  ⟨g.cd,g.per,h.good⟩

def potL : LC I ℝ →L[ℝ] (U) →L[ℝ] (U) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => LinearMap.toContinuousLinearMap (Matrix.mulVecLin p.c)
      map_add' := fun p q => ContinuousLinearMap.ext (fun _ => Matrix.add_mulVec p.c q.c _)
      map_smul' := fun r p => ContinuousLinearMap.ext
        (fun x => show (r • p.c) *ᵥ x = r • _ from Matrix.smul_mulVec _ _ _) }

def pot (P : PDEOp) (u : X4 → U) (x : X4) : U := potL (P x) (u x)

theorem wc_background (P : PDEOp) (u : X4 → U) (x : X4) :
    wc (background P) u x = wc P u x + pot P u x := by
  have e : background P x = ((P x).a,(P x).b,0) := rfl
  change _ = _ + (P x).c *ᵥ u x
  unfold wc LC.resid LC.lower
  rw [e]
  simp [LC.a,LC.b,LC.c,j2,j1]
  abel

theorem pot_est (P : Hy (PDEOp)) (u : Hy (X4 → U)) (x : Hy X4) :
    ‖pot P u x‖ ≲ ‖(P x).c‖ * ‖u x‖ :=
  mv_est _ _

structure Full (s : Scale) (T : ℝ) (P₀ : PDEOp) (P : Hy (PDEOp)) : Prop where
  positive : 0 < T
  limit : Regular 1 T P₀
  actual : Ev (Regular 100000 T P)
  poly : Poly s T P
  shock : ShockB s (slab T) P₀ P
  cover : Covered s T P₀ P

variable {s : Scale}

theorem Full.actual' (h : Full s T P₀ P) (i : Interval T a b) :
    Ev (TField 1 a b P) :=
  filter_all _ => (((¡h.actual).of_le (m := 1) (by decide)).field.mono ¡i.sub)

theorem Full.calm (h : Full s T P₀ P) :
    Calm T (background P₀) (background P) := by
  have e (x : Hy X4) : Ev (‖(background P x).2 - (background P₀ x).2‖ =
      ‖(P x).b - (P₀ x).b‖) := .of_forall (by
    intro
    change ‖((P x).b - (P₀ x).b, (0 : Matrix I I ℝ) - 0)‖ = _
    simp [Prod.norm_def])
  apply Calm.shock h.positive h.limit.background' (h.actual.mono fun g => g.background') (s := s)
  intro p
  rcases h.shock p with ⟨D,hD,g⟩|⟨z,n,g⟩
  · refine .inl ⟨D,hD,fun x hx d => ⟨(g x hx d).1,(g x hx d).2.1,?_⟩⟩
    ugrow [e x,(g x hx d).2.2]
  · refine .inr ⟨z,n,fun x hx d => ⟨(g x hx d).1,(g x hx d).2.1,?_⟩⟩
    ugrow [e x,(g x hx d).2.2]

theorem Full.poly' (h : Full s T P₀ P) : Poly s T (background P) := by
  intro x hx
  have d : Ev (DifferentiableAt ℝ P x) :=
    filter_all _ => (((¡h.actual).of_le (m := 1) (by decide)).cd x ¡hx).differentiableAt (by decide)
  unfold background
  exact (s.poly.of_bound (jet_clm (baseL (I := I)) (x := x) (u := P) d)).trans (h.poly x hx)

theorem Full.c (h : Full s T P₀ P) {x : Hy X4} (hx : Ev (x ∈ slab T)) :
    ‖(P x).c‖ ≲[s.poly] 1 := by ugrow [lc_sizes (P x),j1_sum P x,h.poly x hx]

structure Pair (s : Scale) (T : ℝ) (P₀ : PDEOp) (P : Hy (PDEOp))
    (a b : Hy ℝ) (u v : Hy (X4 → U)) : Prop where
  full : Full s T P₀ P
  interval : Interval T a b
  short : b-a ≺ 1
  wave : Ev (Free a b P u)
  slices : Slices a b u 1
  tiny : slice (j1 u) a ≺₀g[s.poly,L2 tvol] 1
  base : Ev (Free a b (background P) v)
  eq : Ev (slice (j1 u) a = slice (j1 v) a)

structure Prepared (s : Scale) (T : ℝ) (P₀ : PDEOp) (P : Hy (PDEOp))
    (a b : Hy ℝ) (w : Hy (X4 → U)) : Prop where
  full : Full s T P₀ P
  interval : Interval T a b
  short : b-a ≺ 1
  field : Ev (TField 2 a b w)
  initial : Ev (slice (j1 w) a = 0)
  jet : j1 w ≲g[L2 (cyl a b)] 1
  poly : j2 w ≲g[s.poly,L2 (cyl a b)] 1
  error : wc P w ≺₀g[s.poly,L2 (cyl a b)] 1

namespace Pair

variable (h : Pair s T P₀ P a b u v)
include h

local notation "W" => (u-v)

theorem field : Ev (TField 3 a b W) :=
  filter_all _ =>
    ⟨fun x hx => ((¡h.wave).field.cd x hx).sub ((¡h.base).field.cd x hx),
      fun t ht => ((¡h.wave).field.per t ht).sub ((¡h.base).field.per t ht)⟩

variable {t : Hy ℝ}

theorem slice_jet (ht : Ev (t ∈ Icc a b)) :
    Ev (slice (j1 W) t = slice (j1 u) t - slice (j1 v) t) := by
  filter_upwards [h.wave,h.base,ht] with _ hv hg ht
  funext y
  have d : tx t y ∈ slab4 (Icc a b) := by simpa
  exact j1_sub ((hv.field.cd _ d).differentiableAt (by decide))
    ((hg.field.cd _ d).differentiableAt (by decide))

theorem initial : Ev (slice (j1 W) a = 0) := by
  filter_upwards [h.slice_jet h.interval.left,h.eq] with _ e q
  rw [e,q,sub_self]

theorem residual :
    Ev (∀ x ∈ slab4 (Icc a b), wc P W x = pot P v x ∧ wc (background P) W x = pot P u x) := by
  filter_upwards [h.wave,h.base] with _ hu hv x hx
  have du := (hu.field.cd x hx).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have dv := (hv.field.cd x hx).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  rw [wc_sub _ du dv,wc_sub _ du dv,hv.eq x hx,wc_background,hu.eq x hx,zero_add,sub_zero]
  exact ⟨sub_eq_of_eq_add' (by rw [← wc_background,hv.eq x hx]),rfl⟩

theorem poly_source (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) :
    slice (j1 (wc (background P) W)) t ≲g[s.poly,L2 tvol] 1 := by
  have hp := h.full.actual' h.interval
  have cf : Ev (TField 1 a b (wc (background P) W)) :=
    filter_all _ => wc_field ((¡hp).comp baseL) ¡h.field ¡h.interval.lt (by decide)
  apply ((h.slices t ht).mono s.poly.base_le).ldom
  intro y
  let x : Hy X4 := tx t y
  change ‖j1 _ x‖ ≲[s.poly] ‖j1 u x‖
  have hx : Ev (x ∈ slab4 (Icc a b)) := ht.mono fun ht => by simpa [x]
  have dp : Ev (DifferentiableAt ℝ P x) :=
    filter_all _ => ((¡hp).cd _ ¡hx).differentiableAt (by decide)
  have du : Ev (DifferentiableAt ℝ u x) :=
    filter_all _ => ((¡h.wave).field.cd _ ¡hx).differentiableAt (by decide)
  have e : Ev (‖j1 (wc (background P) W) x‖ = ‖j1 (pot P u) x‖) :=
    filter_all _ => congrArg _ (jet_congr_slab ¡h.interval.lt
      (fun p q => ((¡h.residual) p q).2) ¡hx
      (((¡cf).cd _ ¡hx).differentiableAt (by decide))
      (((potL (I := I)).differentiableAt.comp x ¡dp).clm_apply ¡du))
  have g : ‖j1 (pot P u) x‖ ≲ ‖j1 P x‖ * ‖j1 u x‖ :=
    jet_bilinear (potL (I := I)) dp du
  ugrow [e,g,h.full.poly x (h.interval.mem hx)]

variable [Gate.StressAPI]

theorem base_tiny (t : Hy ℝ) (ht : Ev (t ∈ Icc a b)) :
    slice (j1 v) t ≺₀g[s.poly,L2 tvol] 1 :=
  mild_preserves h.full.calm h.interval h.short h.base (h.tiny.congr h.eq) ht

theorem slices_sub : Slices a b W 1 :=
  fun t ht =>
    ((h.slices t ht).lsub ((h.base_tiny t ht).little_mono s.poly.base_le).bound).congr
      ((h.slice_jet ht).mono fun e => e.symm)

theorem base_bulk : j1 v ≺₀g[s.poly,L2 (cyl a b)] 1 :=
  (cyl_spread h.interval.le (filter_all _ =>
    ((¡h.base).field.jet ¡h.interval.lt (m := 1) (by decide)).meas) h.base_tiny).trans_base
    (by ugrow [h.interval.length])

theorem pot_tiny : pot P v ≺₀g[s.poly,L2 (cyl a b)] 1 := by
  apply h.base_bulk.ldomOn _ (cyl_ae ..)
  intro x hx
  ugrow [pot_est P v x,h.full.c (h.interval.mem hx),j1_sum v x]

theorem prepared : Prepared s T P₀ P a b W where
  full := h.full
  interval := h.interval
  short := h.short
  field := h.field.mono fun g => g.of_le (by decide)
  initial := h.initial
  jet := (cyl_spread h.interval.le (filter_all _ =>
    ((¡h.field).jet ¡h.interval.lt (m := 0) (by decide)).meas)
      h.slices_sub).trans_base (by ugrow [h.interval.length])
  poly := j2_poly h.full.calm h.interval h.short h.full.poly' h.field h.initial
    h.slices_sub h.poly_source
  error := h.pot_tiny.lcongr (filter_all _ => (¡(cyl_ae a b)).mono fun x hx =>
    ((¡h.residual) x hx).1.symm)

theorem endpoint (potency : pot P W ≲g[L2 (cyl a b)] 1) :
    slice (j1 u) b ≺₀g[L2 tvol] 1 := by
  have g : pot P u ≲g[L2 (cyl a b)] 1 :=
    (potency.ladd (h.pot_tiny.little_mono s.poly.base_le).bound).congr (.of_forall (by
      intro; funext x
      change potL (P x) (u x - v x) + potL (P x) (v x) = _
      rw [map_sub,sub_add_cancel]; rfl))
  have f : Forced a b (background P) u (fun x => ‖pot P u x‖) := by
    constructor
    · exact h.wave.mono fun g => g.field.of_le (by decide)
    · exact filter_all _ => fun t ht => ((¡(h.full.actual' h.interval)).per t ht).map₂
        ((¡h.wave).field.per t ht) (fun p v => ‖potL p v‖)
    · intro x hx _
      have e : Ev (‖wc (background P) u x‖ = ‖pot P u x‖) := by
        filter_upwards [h.wave,hx] with _ hu hx
        rw [wc_background,hu.eq x hx,zero_add]
      simp only [abs_norm]
      have pos : Ev (1 ≤ roughness (background P) x) := .of_forall (rough_ineq _ _).1
      ugrow [pos,e,wave_wc (background P) u x]
  exact Mild.Pulse.endpoint ⟨h.full.calm,h.interval,f,h.slices⟩
    (.of_bulk h.full.calm f.per g.lnorm) h.short
    (h.tiny.little_mono s.poly.base_le) b (h.interval.le.mono fun l => right_mem_Icc.mpr l)

end Pair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core
