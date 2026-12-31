module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB.Skirmish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateCausal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB

open scoped Names

open_stabilization_methods

/-!
# Propagation criteria

Given a chamber on a compact stage, interpret wave equations on it
and exploit geometry via causal propagation. We set up for:

* shrinking chamber, local equation: forces away from stabilization
  region have no lasting effect;
* expanding chamber, senders only inside stabilization region:
  no long-lived effects outside;
* local equation, finite lifetime: nilpotence.

This includes the passage to solvable machines with actual wave
evolution applied on the whole shop.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.WJ SmoothBranching.WJ
open scoped ContDiff Topology

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {c : Shop} {K : Set (V 3)}
  {l : Machine I} {r : ℝ}

/-! ## Stage -/

def pitch (c : Shop) : Set (V 3) :=
  (cube ∩ closure c.out) \ c.inner 0

structure Theater (c : Shop) : Prop extends Static c (pitch c) where
  sub : pitch c ⊆ interior cube

theorem Static.pitch_sub (h : Static c K) : pitch c ⊆ K :=
  fun _ hx => h.covers ⟨⟨hx.1.2,hx.2⟩,hx.1.1⟩

theorem Static.theater (h : Static c K) (hs : K ⊆ interior cube) : Theater c := by
  obtain ⟨_,ho⟩ := h.shop.inner 0
  exact ⟨⟨h.shop,h.inner,fun _ hx => ⟨⟨hx.2,hx.1.1⟩,hx.1.2⟩,
    fun _ hx => hx.1.2,
    (isCompact_cube.inter_right isClosed_closure).diff ho.torOpen.isOpen,
    fun _ hx => hx.1.1⟩,h.pitch_sub.trans hs⟩

/-! ## Local propagation on a chamber -/

variable {z : V 4} {a b : ℝ} {w : Ground (I → ℝ)}

abbrev Reach (g : V 4 → Mat 4 4) (K : Set (V 3)) (y z : V 4) : Prop :=
  (Lor.ofSlice g).Causal (tube K) y z

def frame (K : Set (V 3)) (a b : ℝ) :=
  tube K ∩ {z | z 0 ∈ Icc a b}

theorem compact_frame (hk : IsCompact K) : IsCompact (frame K a b) := by
  refine (((isCompact_Icc : IsCompact (Icc a b)).prod hk).image (txCLE 3).continuous).of_isClosed_subset
    ((hk.isClosed.preimage continuous_sp).inter (isClosed_Icc.preimage (continuous_apply _))) ?_
  exact fun y hy => ⟨(y 0, sp y),⟨hy.2, hy.1⟩,tx_sp _⟩

theorem frame_step {g} (hz : z ∈ frame K a b) (ht : a < z 0)
    (hp : PDE.PastStep g (tube K) z) : PDE.PastStep g (frame K a b) z := by
  refine hp.inter (fun u hu _ => ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (div_pos (sub_pos.mpr ht) hu))] with t ht ht'
  exact ⟨le_sub_comm.mp ((lt_div_iff₀ hu).mp ht').le,
    (sub_le_self _ (mul_nonneg (le_of_lt ht) hu.le)).trans hz.2.2⟩

namespace Service
open SmoothBranching.Extensions

variable (h : Service l c r)
include h

theorem lc_cloak : Cloak 200009 l.lc :=
  .of_iso (Cake_mem_iso h.lc) (Cake_mem_per h.lc)

theorem lcd : ContDiffAt ℝ 1 l.lc.uncurry z :=
  h.lc_cloak.cd.contDiffAt.of_le (by decide)

theorem gcd : ContDiffAt ℝ 1 l.g z :=
  h.lcd.fst.matrix_inv (h.layout.good _ _).1.det_ne

theorem sliced : Sliced (l.g z) :=
  have g := h.layout.good (z 0) (sp z)
  ⟨g.1.inv, show _ < (0 : ℝ) by rw [Machine.g, uncurry, g.1.inv_inv,g.2]; norm_num⟩

variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

/-- Through a box. The local equation is needed where it can
influence the given point. -/
theorem vanish (hk : IsCompact K) (hz : z ∈ frame K a b)
    (hw : ∀ y ∈ frame K a b, ContDiffAt ℝ 2 w.uncurry y)
    (he : ∀ y ∈ frame K a b, Reach l.g K y z →
      (l.lc.uncurry y).resid (w.j2.uncurry y) = 0)
    (hb : ∀ y ∈ frame K a b, Reach l.g K y z →
      a < y 0 ∧ PDE.PastStep l.g (tube K) y ∨ w.j1.uncurry y = 0) :
    w.j1.uncurry z = 0 := by
  let C y := (Lor.ofSlice l.g).Causal (frame K a b) y z
  have hd : PDE.Depends l.g {y | C y} {y | w.j1.uncurry y = 0} :=
    .causal (compact_frame hk)
      (fun _ _ => h.gcd.continuousAt.continuousWithinAt) (fun _ _ => h.sliced)
      (fun _ hy => (hb _ hy.left_mem (hy.mono inter_subset_left)).imp_left
        (fun g => frame_step hy.left_mem g.1 g.2))
  have e₁ : WJ.j1 (uncurry (0 : Ground (I → ℝ))) = 0 := by
    have hw : (0 : Ground (I → ℝ)).j1 = 0 := by simpa using Ground.j1_smul 0 w
    rw [← uncurry_j1, hw]
    rfl
  have e₂ : WJ.j2 (uncurry (0 : Ground (I → ℝ))) = 0 := by
    have hw : (0 : Ground (I → ℝ)).j2 = 0 := by simpa using Ground.j2_smul 0 w
    rw [← uncurry_j2, hw]
    rfl
  rw [uncurry_j1]
  refine Eq.trans ?_ (congrFun e₁ z)
  refine lc_unique (v := uncurry 0) (l := l.lc.uncurry) hd (fun _ _ => h.layout.good ..)
    (fun _ _ => h.lcd.continuousAt.continuousWithinAt) (fun _ _ => h.gcd)
    (fun _ hy => hw _ (Lor.Causal.left_mem hy)) (fun _ _ => contDiffAt_const)
    ?_ ?_ (show C z from .refl hz)
  · intro y (hy : C y)
    rw [e₂, Pi.zero_apply, ← uncurry_j2,
      he y (Lor.Causal.left_mem hy) (Lor.Causal.mono hy inter_subset_left), ← LC.residL_apply, map_zero]
  · rw [e₁, ← uncurry_j1]
    exact fun _ hy => hy.2

end Service

/-! ## The propagation test for a wave solution

The bottom face is allowed if initial data are zero. At the
inflow, the solution vanishes to first order automatically;
elsewhere, small timelike backward steps are available.
-/

theorem bottom_zero (hw : w.Class 1 (Icc a b)) (hz : z 0 ∈ Icc a b)
    (he : z 0 = a) (hp : w.pair a = 0) : w.j1.uncurry z = 0 := by
  have e : w (z 0) = 0 := he.symm ▸ congrArg Prod.fst hp
  have e' : w.dt (z 0) = 0 := he.symm ▸ congrArg Prod.snd hp
  refine Prod.ext (congrFun e (sp z)) (funext fun i => ?_)
  rw [uncurry, hw.grad hz]
  cases i using Fin.cases with
  | zero => rw [derivSlice_zero,e']; rfl
  | succ i => rw [derivSlice_succ, dx, e]; exact pd_zero

theorem Theater.past (ht : Theater c) (h : Service l c r)
    (hz : sp z ∈ pitch c) (hn : sp z ∉ closure (c.inner 0)) :
    PDE.PastStep l.g (tube (pitch c)) z :=
  have hb := PDE.PastStep.of_mem_nhds (g := l.g)
    (continuous_sp.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (ht.sub hz)))
  have hi := PDE.PastStep.of_mem_nhds (g := l.g)
    (continuous_sp.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hn))
  ((hb.inter (h.fit.out.step z hz.1.2 trivial)).inter hi).mono
    fun _ hy => ⟨hy.1, fun g => hy.2 (subset_closure g)⟩

theorem sender_off (y : V 4)
    (he : ∀ i < l.delay.count, (l.delay.sender i).uncurry y = 0) :
    (l.delay.act w).uncurry y = 0 := by
  unfold uncurry at *
  unfold Delay.act push
  refine Finset.sum_eq_zero fun _ hi => ?_
  rw [he _ (Finset.mem_range.mp hi), smul_zero]

theorem Service.homogeneous (h : Service l c r)
    (hs : ∀ i < l.delay.count, (l.delay.sender i).uncurry z = 0)
    (he : (l.raw w).uncurry z = 0) :
    (l.lc.uncurry z).resid (w.j2.uncurry z) = 0 := by
  unfold uncurry at he
  rw [h.raw] at he
  exact (add_zero _).symm.trans
    ((congrArg (_ + ·) (sender_off z hs).symm).trans he)

section
variable [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

theorem Theater.test (ht : Theater c) (h : Service l c r)
    (hab : a < b) (ha : l.Aligned a)
    {s f} (hw : l.Sol c s (Icc a b) f w)
    (hf : ∀ t, Continuous (f t))
    (hz : z ∈ frame (pitch c) a b)
    (he : ∀ y, Reach l.g (pitch c) y z → y 0 ∈ Icc a b →
      f.uncurry y = 0 ∧
      (∀ i < l.delay.count, (l.delay.sender i).uncurry y = 0) ∧
      (y 0 = a → w.pair a = 0)) :
    w.j1.uncurry z = 0 := by
  refine h.vanish ht.compact hz (fun _ hy => hw.smooth.at hy.2) ?_ ?_
  · intro y hy hr
    exact h.homogeneous (he y hr hy.2).2.1
      ((h.eq_closure (Delay.window_Icc ha) hw.smooth hw.eqn hy.2 (hf _)
        (ht.subset hy.1)).trans (he y hr hy.2).1)
  · intro y hy hr
    rcases hy.2.1.eq_or_lt with e|e
    · exact .inr (bottom_zero hw.class_one hy.2 e.symm ((he y hr hy.2).2.2 e.symm))
    by_cases hi : sp y ∈ closure (c.inner 0)
    · exact .inr (congrArg Prod.fst (ht.jets_zero (.Icc hab) hw.smooth
        (fun _ g => (hw.fits _ g).1.2) hy.2 hi))
    · exact .inl ⟨e,ht.past h hy.1 hi⟩

end

theorem Static.end_zero [StateAPI] (h : Static c K)
    {T t} (hw : w.Class 1 T) (hf : c.FitsOn T w)
    (ht : t ∈ T) (hp : (Phase.gauge 20).mem (w.pair t))
    (he : ∀ x ∈ K, w.j1 t x = 0) : w.pair t = 0 := by
  have hx : (c.state 20 t).mem (w.pair t) := Shop.state_mem.mpr ⟨hf _ ht,hp⟩
  have hy : (c.state 20 t).mem (0 : Phase (I → ℝ)) := Shop.state_valid.zero_mem
  rw [← Shop.cutPair_of_state hx, ← Shop.cutPair_of_state hy,
    StateAPI.cut_congr h.shop hp Phase.gauge_valid.zero_mem]
  obtain ⟨_,h₁,h₂⟩ := hp
  refine ⟨h.eqOn_out (TorBall.per h₁) (fun _ _ => rfl) (hf _ ht).1.2 Shop.safe_zero
      (fun _ hx => congrArg Prod.fst (he _ hx)),
    h.eqOn_out (TorBall.per h₂) (fun _ _ => rfl) (hf _ ht).2.2 Shop.safe_zero (fun x hx => ?_)⟩
  change w.dt _ _ = 0
  rw [← derivSlice_zero, ← hw.grad ht, he x hx]
  rfl

/-! ## Three geometry hypotheses -/

/-- In shrinking, points outside the closed stabilization region
have only finite time to influence the chamber. -/
def Exit (g : V 4 → Mat 4 4) (K : Set (V 3)) (Ω : Set (V 4)) : Prop :=
  ∀ L : Set (V 4), IsCompact L → L ⊆ tube K \ closure Ω →
    ∃ D, ∀ y ∈ L, ∀ z, Reach g K y z → z 0 - y 0 ≤ D

/-- In expansion, such points can see back only a finite time;
they are not influenced by stabilization. -/
def Rise (g : V 4 → Mat 4 4) (K : Set (V 3)) (Ω : Set (V 4)) : Prop :=
  ∀ z ∈ tube K \ closure Ω,
    ∃ D, ∀ y, Reach g K y z → y ∉ Ω ∧ z 0 - y 0 ≤ D

/-- Crossing: the whole chamber has a uniform lifetime. -/
def Lifetime (g : V 4 → Mat 4 4) (K : Set (V 3)) : Prop :=
  ∃ D, ∀ y z, Reach g K y z → z 0 - y 0 ≤ D

def Confined (l : Machine I) (Ω : Set (V 4)) : Prop :=
  ∀ i < l.delay.count, footprint (l.delay.sender i) ⊆ Ω

variable {P : ℝ} {Ω : Set (V 4)}

omit [Fintype I] in
theorem Confined.off (hs : Confined l Ω) (hz : sp z ∈ cube) (hn : z ∉ Ω) :
    ∀ i < l.delay.count, (l.delay.sender i).uncurry z = 0 :=
  fun i hi => by_contradiction fun ne => hn (hs i hi ⟨subset_tsupport _ ne,hz⟩)

variable [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

theorem Rise.evanescent (hr : Rise l.g (pitch c) Ω)
    (ht : Theater c) (h : Service l c r) (hs : Confined l Ω)
    (hp : 0 < P) (ha : l.Aligned P)
    (hz : z 0 ∈ Ioo 0 P) (hk : sp z ∈ pitch c) (hn : z ∉ closure Ω) :
    ∃ n : ℕ, 0 < n ∧
      ∀ w, l.Sol c 32 (Icc (-(n * P)) P) 0 w → w.uncurry z = 0 := by
  obtain ⟨D,hD⟩ := hr z ⟨hk,hn⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (D / P))
  have hn' := (le_max_left ..).trans_lt hn
  have hn'' := (div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hn)
  have h0 := neg_neg_of_pos (mul_pos hn' hp)
  refine ⟨n, by exact_mod_cast hn', fun w hw =>
    congrArg Prod.fst (ht.test h (h0.trans hp) (by simpa using ha.int_mul (-n)) hw
      (fun _ => continuous_const) ⟨hk,(h0.trans hz.1).le,hz.2.le⟩ (fun y hy _ => ?_))⟩
  exact ⟨rfl,hs.off (ht.central (Lor.Causal.left_mem hy)) (hD y hy).1, fun e => by
    linarith only [hz.1,e,(hD y hy).2,hn'']⟩

variable [StateAPI]

theorem Exit.dump (he : Exit l.g (pitch c) Ω)
    (ht : Theater c) (h : Service l c r) (hs : Confined l ∅)
    (hp : 0 < P)
    (f : Ground (I → ℝ)) (hf : Profile 100 f)
    (hz : ∀ t, t ∉ Ioo 0 P → f t = 0) (hd : Disjoint (footprint f) (closure Ω)) :
    ∃ n : ℕ, 1 < n ∧
      ∀ w, l.Sol c 32 (Icc 0 (n * P)) f w → w.pair 0 = 0 → w.pair (n * P) = 0 := by
  obtain ⟨D,hD⟩ := he _ ((compact_frame (a := 0) (b := P) ht.compact).inter_right isClosed_footprint)
    (fun _ g => ⟨g.1.1,disjoint_left.mp hd g.2⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((D+P)/P))
  have hn' := (le_max_left ..).trans_lt hn
  have hn'' := (div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hn)
  have h0 := mul_pos (zero_lt_one.trans hn') hp
  have hm := right_mem_Icc.mpr h0.le
  have hc : f.Class 100 univ := fun _ _ _ => hf.cd.contDiffAt
  refine ⟨n, by exact_mod_cast hn', fun w hw hb =>
    ht.end_zero hw.class_one hw.fits hm (Wave_pair_mem (hw.of_le (by norm_num)).wave hm) (fun x hx => ?_)⟩
  rw [← uncurry_tx w.j1]
  refine ht.test h h0 Machine.aligned_zero hw
    (fun _ => (hc.space trivial).continuous) ⟨by simpa [tube],hm⟩ (fun y hy _ => ?_)
  have hm := Lor.Causal.left_mem hy
  have hc := ht.central hm
  refine ⟨?_,hs.off hc (notMem_empty y), fun _ => hb⟩
  by_cases ho : y 0 ∈ Ioo 0 P
  · by_contra ne
    have g := hD y ⟨⟨hm,Ioo_subset_Icc_self ho⟩,subset_tsupport _ ne,hc⟩ _ hy
    rw [tx_zero] at g
    linarith only [g,hn'',ho.2]
  · exact congrFun (hz _ ho) _

theorem Lifetime.power (hl : Lifetime l.g (pitch c))
    (ht : Theater c) (h : Service l c r) (hs : Confined l ∅)
    (hp : l.Stationary c P) (hr : 32 ≤ r + 1) (α) :
    ∃ C, l.Power c P 32 univ α C := by
  obtain ⟨D,hD⟩ := hl
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (D/P))
  have hn' := (le_max_left ..).trans_lt hn
  have hn'' := (div_lt_iff₀ hp.pos).mp ((le_max_right ..).trans_lt hn)
  refine hp.power_of_nilpotent (h.ready.can (.inl hr)) (by norm_num) (n := n) (fun x hx => ?_) α
  have hx' := Shop.state_mem_of_le hx (show (20:ℝ) ≤ 32 by norm_num)
  have h0 := mul_pos hn' hp.pos
  have hrd := h.ready.mono (subset_univ (Icc 0 (n*P)))
  obtain ⟨w,hw,e⟩ : ∃ w, l.Sol c 20 (Icc 0 (n*P)) 0 w ∧ w.pair 0 = x :=
    ⟨_, hrd.solve h0 Machine.aligned_zero hx' Shop.force_valid.zero_mem⟩
  have eq := hp.cycle_many hx' (show (0:ℤ) < n by exact_mod_cast hn')
  simp only [Int.cast_zero, zero_mul, Int.cast_natCast, sub_zero, Int.toNat_natCast] at eq
  rw [← eq, ← hrd.eq_cycle h0 Machine.aligned_zero hw e]
  have hm := right_mem_Icc.mpr h0.le
  refine ht.end_zero hw.class_one hw.fits hm (Wave_pair_mem hw.wave hm) (fun z hz => ?_)
  rw [← uncurry_tx w.j1]
  refine ht.test h h0 Machine.aligned_zero hw
    (fun _ => continuous_const) ⟨by simpa [tube],hm⟩ (fun y hy _ =>
      ⟨rfl,hs.off (ht.central (Lor.Causal.left_mem hy)) (notMem_empty _), fun e => ?_⟩)
  have g := hD _ _ hy
  rw [tx_zero,e,sub_zero] at g
  exact (not_lt_of_ge g hn'').elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PB
