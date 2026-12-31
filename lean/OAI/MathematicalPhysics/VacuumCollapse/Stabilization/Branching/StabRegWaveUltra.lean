module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Asymptotic wave estimates

Here we give spacetime estimates in WS for
* bilinear operations and smooth composition,
* actual and para-sliced wave operators,
* their difference (with regularizing gain).

Also a bootstrap in time for a linear equation with prescribed right
hand side, on the full torus.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching

open Set Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro SmoothBranching.Gauge Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open scoped FastGround

variable {R R₁ R₂ : Hy ℝ → Hy ℝ → Prop} {b : Budget} {D : Hy Box}
  {A B : Hy ℝ}

/-! ## Helpers for lifting estimates -/

namespace Ultra

/-- Specify how to combine the relations at the inputs of a bilinear estimate. -/
def Fuse (R₁ R₂ R : Hy ℝ → Hy ℝ → Prop) : Prop :=
  ∀ ⦃x y z w : Hy ℝ⦄, R₁ x y → R₂ z w → R (x*z) (y*w)

theorem Fuse.left [GRel R b] : Fuse R b.Bound R :=
  fun _ _ _ _ => GRel.mul_left

theorem Fuse.right [GRel R b] : Fuse b.Bound R R :=
  fun _ _ _ _ => GRel.mul_right

theorem Fuse.bound (b : Budget) : Fuse b.Bound b.Bound b.Bound := .left

theorem GBound.fuse [GRel R b] {E F G : Hy (Type*)}
    {p : [UIdx] → Gauge E} {q : [UIdx] → Gauge F} {r : [UIdx] → Gauge G}
    {x : [UIdx] → E} {y : [UIdx] → F} {z : [UIdx] → G}
    (hx : GBound R₁ p x A) (hy : GBound R₂ q y B) (hr : Fuse R₁ R₂ R)
    (h : ∀ ⦃a c : Hy ℝ⦄, x ≲g[b, p] a → y ≲g[b, q] c → z ≲g[b, r] a*c) :
    GBound R r z (A*B) :=
  let ⟨_, hx, ha⟩ := hx
  let ⟨_, hy, hc⟩ := hy
  (h (.of_ball hx) (.of_ball hy)).trans_rel (hr ha hc)

theorem Budget.PowClosed.merge_box (hD : b.PowClosed D.dim)
    {D' : Hy Box} {k : ℕ} (hk : Ev (D'.dim ≤ k)) :
    b.PowClosed (D.merge D').dim :=
  (hD.add ((Budget.PowClosed.const k).of_le hk)).of_le (.of_forall (Finset.card_union_le ..))

variable {E F G X : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  [SeminormedAddCommGroup X] {S : Hy (Set X)} {k : ℕ}
  {p : Hy (Gauge E)} {q q' : Hy (Gauge F)} {r : Hy (Gauge G)}
  {x : HC E} {y : HC F} {f : HC (X → E)} {g : HC (X → F)}

private theorem GBound.box_map₂_qual
    (hx : x ≲g[b, p.box D] A) (hy : y ≲g[b, q.box D] B)
    (hp : EvValid p) (hq : EvValid q) (hr : EvValid r)
    (hq' : EvValid q') (hy' : Ev (D.At (q'.mem y)))
    (L : Hy (E →ₗ[ℝ] F →ₗ[ℝ] G)) (hD : b.PowClosed D.dim)
    (h : ∀ (v : Hy E) (w : Hy F),
      v ≲g[b, p] A → w ≲g[b, q] B → Ev (q'.mem w) → L v w ≲g[b, r] A*B) :
    L x y ≲g[b, r.box D] A*B := by
  refine hr.box_map₂_coeff hD L fun _ _ hs ht _ _ _ hm hn =>
    h _ _ ((hx.box_shift hp hm).coeff hs) ((hy.box_shift hq hn).coeff ht) ?_
  filter_upwards [ht, hn, hq', hy'] with _ ht hn hq' hy'
  obtain ⟨_,hy'⟩ := hq'.box_mem_iff.mpr hy'
  exact ⟨_, box_coeff (hq'.box_shift hy' hn) ht⟩

/-- Slice estimate with auxiliary qualitative regularity on second input. -/
theorem GBound.box_cube_map₂_qual
    (hf : f ≲g[b, (p.cube k S).box D] A) (hg : g ≲g[b, (q.cube k S).box D] B)
    (hp : EvValid p) (hq : EvValid q) (hr : EvValid r)
    (hq' : EvValid q') (hg' : Ev (D.At (∀ t ∈ S, q'.mem (g t))))
    (L : Hy (E →ₗ[ℝ] F →ₗ[ℝ] G)) (hD : b.PowClosed D.dim)
    (h : ∀ (v : Hy E) (w : Hy F),
      v ≲g[b, p] A → w ≲g[b, q] B → Ev (q'.mem w) → L v w ≲g[b, r] A*B) :
    (fun t => L (f t) (g t)) ≲g[b, (r.cube k S).box D] A*B :=
  hr.flatten_iff.mpr fun _ hd hk _ ht hs =>
    (hf.flatten hp hd hk ht hs).box_map₂_qual (hg.flatten hq hd hk ht hs) hp hq hr hq'
      (filter_all _i => fun _ _ => Box.crop_at ¡hg' _ (Box.crop_at ¡hs))
      L (hD.merge_box hk) h

theorem GBound.box_cube_sub_map₂_qual
    (hf : f ≲g[b, (p.cube k S).box D] A) (hg : g ≲g[b, (q.cube k S).box D] B)
    (hp : EvValid p) (hq : EvValid q) (hr : EvValid r)
    (hq' : EvValid q') (hg' : Ev (D.At (∀ t ∈ S, q'.mem (g t))))
    (L M : Hy (E →ₗ[ℝ] F →ₗ[ℝ] G)) (hD : b.PowClosed D.dim)
    (h : ∀ (v : Hy E) (w : Hy F),
      v ≲g[b, p] A → w ≲g[b, q] B → Ev (q'.mem w) → L v w - M v w ≲g[b, r] A*B) :
    (fun t => L (f t) (g t) - M (f t) (g t)) ≲g[b, (r.cube k S).box D] A*B :=
  hf.box_cube_map₂_qual hg hp hq hr hq' hg' (L-M) hD h

end Ultra

variable {r s t : ℝ} {j : ℕ} {T : Hy (Set ℝ)}

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

attribute [local irreducible] GBound Gauge.box

/-! ## Pointwise operations -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {u : Hy (Ground E)} {v : Hy (Ground F)}
  {f : HC (Ground E)} {g : HC (Ground F)}

section
variable [TorBoxAPI] [rel : GRel R b]
include rel

theorem box_ws_bilin (hf : GBound R ((WS r j T).box D) f A)
    (hg : g ≲g[b, (WS s j T).box D] B)
    (L : E →L[ℝ] F →L[ℝ] G)
    (h : SobProd 3 r s t) (hD : b.PowClosed D.dim) :
    GBound R ((WS t j T).box D) (fun t x => L (f t x) (g t x)) (A*B) :=
  (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hs =>
    (hf.flatten (torGauge_evValid _) hd hk ht hs).box_tor_bilin
      (hg.flatten (torGauge_evValid _) hd hk ht hs) L h (hD.merge_box hk)

theorem ws_bilin (hu : GBound R (WS r j T) u A) (hv : v ≲g[b, WS s j T] B)
    (L : E →L[ℝ] F →L[ℝ] G) (h : SobProd 3 r s t) :
    GBound R (WS t j T) (fun t x => L (u t x) (v t x)) (A*B) :=
  ((hu.const_box WS_evValid (Box.unit ∅)).box_ws_bilin
    (hv.const_box WS_evValid _) L h (.const _)).of_const_box

end

variable [MoserAPI] {d : ℕ}

/-- Tame composition, allowing explicit periodic spatial dependence. -/
theorem box_ws_comp_growth
    (hf : f ≲g[b, (WS r j T).box D] 1)
    (hf' : f ≲g[b, (WS s j T).box D] A)
    (hr : 5/2 < r) (hs : r ≤ s) (hA : 1 ≲[b] A)
    (hD : Ev (D.dim ≤ d))
    {L : Hy (V 3 × E → F)} (h : TorGrowth b (⌈s⌉₊ + (d+j)) L) :
    (fun t x => L (x,f t x)) ≲g[b, (WS s j T).box D] A :=
  (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hs' =>
    (hf.flatten (torGauge_evValid _) hd hk ht hs').box_tor_comp
      (hf'.flatten (torGauge_evValid _) hd hk ht hs') (by norm_num; linarith) hs hA
      (filter_all _i => (Finset.card_union_le ..).trans (Nat.add_le_add ¡hD ¡hk)) h

/-- Autonomous tame composition, on compact ranges. -/
theorem box_ws_comp_tame
    (hf : f ≲g[b, (WS r j T).box D] 1)
    (hf' : f ≲g[b, (WS s j T).box D] A)
    (hr : 5/2 < r) (hs : r ≤ s) (hA : 1 ≲[b] A)
    (hD : Ev (D.dim ≤ d)) {K : Set E} (hK : IsCompact K)
    (hfK : Ev (D.At (∀ t ∈ T, ∀ x, f t x ∈ K)))
    {L : E → F} (h : ∀ x ∈ K, ContDiffAt ℝ (⌈s⌉₊ + (d+j) : ℕ) L x) :
    (fun t x => L (f t x)) ≲g[b, (WS s j T).box D] A :=
  (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hs' =>
    (hf.flatten (torGauge_evValid _) hd hk ht hs').box_tor_comp_compact (G := L ∘ Prod.snd)
      (hf'.flatten (torGauge_evValid _) hd hk ht hs') (by norm_num; linarith) hs hA
      (filter_all _i => (Finset.card_union_le ..).trans (Nat.add_le_add ¡hD ¡hk))
      (fun _ _ _ => rfl) hK (fun _ _ hx => (h _ hx).comp _ contDiffAt_snd)
      (filter_all _i => fun _ _ => Box.crop_at ¡hfK _ (Box.crop_at ¡hs'))

theorem box_ws_comp (hf : f ≲g[b, (WS s j T).box D] 1) (hs : 5/2 < s)
    (hD : Ev (D.dim ≤ d)) {K : Set E} (hK : IsCompact K)
    (hfK : Ev (D.At (∀ t ∈ T, ∀ x, f t x ∈ K)))
    {L : E → F} (h : ∀ x ∈ K, ContDiffAt ℝ (⌈s⌉₊ + (d+j) : ℕ) L x) :
    (fun t x => L (f t x)) ≲g[b, (WS s j T).box D] 1 :=
  hf.box_ws_comp_tame hf hs le_rfl .rfl hD hK hfK h

theorem ws_comp (hu : u ≲g[b, WS s j T] 1) (hs : 5/2 < s)
    {K : Set E} (hK : IsCompact K) (huK : Ev (∀ t ∈ T, ∀ x, u t x ∈ K))
    {L : E → F} (h : ∀ x ∈ K, ContDiffAt ℝ (⌈s⌉₊ + j : ℕ) L x) :
    (fun t x => L (u t x)) ≲g[b, WS s j T] 1 :=
  ((hu.const_box WS_evValid (Box.unit ∅)).box_ws_comp hs
    (d := 0) (.of_forall le_rfl) hK (filter_all _i => fun _ _ => ¡huK)
    (by simpa only [zero_add] using h)).of_const_box

end

/-! ## Sliced wave operators -/

open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice SmoothBranching.Micro.ParaCfg

variable {I K : Type} [Fintype I] [NormedRing K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

section

variable [rel : GRel R b] {c d : Hy (ParaCfg 3)}
  {l : HC (Ground (LC I K))} {z : HC (Ground (Jet2 (I → K)))}
include rel

section
variable [TorBoxAPI]

theorem box_ws_resid_actual
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (h : SobProd 3 r s t) (hD : b.PowClosed D.dim)
    (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D) (fun y x => (l y x).resid (z y x)) (A*B) :=
  hl.fuse hz hr fun {_ _} hl hz => hl.box_ws_bilin hz (LC.residL I K) h hD

theorem box_ws_physAccel_actual
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (h : SobProd 3 r s t) (hD : b.PowClosed D.dim)
    (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D) (fun y => actual.physAccel (l y) (z y)) (A*B) :=
  hl.fuse hz hr fun {_ _} hl hz =>
    ((WS_evValid.box D).neg (hl.box_ws_resid_actual
      (hz.box_ws_clm noTT.toContinuousLinearMap) h hD .left)).congr
      (.of_forall (by intro; funext _ y x; exact (physAccel_actual (l y) (z y) x).symm))

end

variable [WaveRegAPI]

theorem box_ws_physAccel_para_qual
    (hl : GBound R₁ ((WS 6 j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (hq : Ev (D.At (∀ y ∈ T, (torGauge (sob 5)).mem (z y))))
    (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((WS s j T).box D)
      (fun y => (para c d).physAccel (l y) (z y)) (A*B) := by
  refine hl.fuse hz hr fun {_ _} hl hz =>
    hl.box_cube_map₂_qual hz (torGauge_evValid _) (torGauge_evValid _)
      (torGauge_evValid _) (torGauge_evValid _) hq (para c d).physAccel hD ?_
  obtain ⟨st,hc'⟩ := hc.1
  obtain ⟨st',hd'⟩ := hd.1
  obtain ⟨C,_,p,h⟩ := bd_physAccel_para (I := I) (K := K) st st' s
  unfold GBound
  rintro a z ⟨_,ha,ha'⟩ ⟨_,hz,hz'⟩ hq
  exact ⟨_, filter_all _i => h ¡hc' ¡hd' ¡ha ¡hz ¡hq,
    (((b.of_bound (.const C)).mul_left (hc.add_pow hd p)).mul_left ha').mul hz'⟩

theorem box_ws_physAccel_diff_qual
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (hq : Ev (D.At (∀ y ∈ T, (torGauge (sob 5)).mem (z y))))
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D)
      (fun y => actual.physAccel (l y) (z y) - (para c d).physAccel (l y) (z y)) (A*B) := by
  refine hl.fuse hz hr fun {_ _} hl hz =>
    hl.box_cube_sub_map₂_qual hz (torGauge_evValid _) (torGauge_evValid _)
      (torGauge_evValid _) (torGauge_evValid _) hq
      actual.physAccel (para c d).physAccel hD ?_
  obtain ⟨st,hc'⟩ := hc.1
  obtain ⟨st',hd'⟩ := hd.1
  obtain ⟨C,_,p,h⟩ := bd_physAccel_diff (I := I) (K := K) st st' hg
  unfold GBound
  rintro a z ⟨_,ha,ha'⟩ ⟨_,hz,hz'⟩ hq
  exact ⟨_, filter_all _i => h ¡hc' ¡hd' ¡ha ¡hz ¡hq,
    (((b.of_bound (.const C)).mul_left (hc.add_pow hd p)).mul_left ha').mul hz'⟩

omit rel [WaveRegAPI] in
theorem box_ws_qual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HC (Ground E)} (hf : GBound R ((WS s j T).box D) f A) :
    Ev (D.At (∀ y ∈ T, (torGauge (sob s)).mem (f y))) :=
  hf.mem.mono fun ⟨_,h⟩ _ i _ ht => ⟨_, WS_apply (box_at h i) ht⟩

theorem box_ws_physAccel_para
    (hl : GBound R₁ ((WS 6 j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (hs : 5 ≤ s)
    (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((WS s j T).box D)
      (fun y => (para c d).physAccel (l y) (z y)) (A*B) :=
  hl.box_ws_physAccel_para_qual hz
    ((hz.box_ws_of_le hs le_rfl).box_ws_qual) hc hd hD hr

theorem box_ws_physAccel_diff
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (hs : 5 ≤ s)
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D)
      (fun y => actual.physAccel (l y) (z y) - (para c d).physAccel (l y) (z y)) (A*B) :=
  hl.box_ws_physAccel_diff_qual hz
    ((hz.box_ws_of_le hs le_rfl).box_ws_qual) hg hc hd hD hr

end

variable [rel : GRel R b] {c d : Hy (ParaCfg 3)}
include rel

section
variable {l : HC (Ground (LC I K))} {u : HC (Ground (I → K))}

theorem box_ws_op_actual [TorBoxAPI]
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) u.j2 B)
    (h : SobProd 3 r s t) (hD : b.PowClosed D.dim)
    (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D) (actual.op l u) (A*B) :=
  (hl.box_ws_resid_actual hz h hD hr).congr
    (.of_forall (by intro; funext _ _ _; exact (op_actual ..).symm))

variable [WaveRegAPI]

theorem box_ws_op_diff_qual
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) u.j2x B)
    (hq : Ev (D.At (∀ y ∈ T, (torGauge (sob 5)).mem (u.j2x y))))
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D) ((para c d).op l u - actual.op l u) (A*B) :=
  (hl.box_ws_physAccel_diff_qual hz hq hg hc hd hD hr).congr
    (.of_forall (by intro; funext _ _; exact (op_diff_slice ..).symm))

theorem box_ws_op_diff
    (hl : GBound R₁ ((WS r j T).box D) l A)
    (hz : GBound R₂ ((WS s j T).box D) u.j2x B)
    (hs : 5 ≤ s)
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hr : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D) ((para c d).op l u - actual.op l u) (A*B) :=
  hl.box_ws_op_diff_qual hz ((hz.box_ws_of_le hs le_rfl).box_ws_qual) hg hc hd hD hr

theorem box_ws_op_para
    (hl : l ≲g[b, (WS 6 j T).box D] 1)
    (hz : GBound R ((WS s j T).box D) u.j2x B)
    (ht : GBound R ((WS s j T).box D) u.dt.dt B)
    (hn : Ev (D.At (∀ y ∈ T, ∀ x, (l y x).a 0 0 = -1)))
    (hu : Ev (D.At (u.Class 2 T)))
    (hs : 5 ≤ s)
    (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) :
    GBound R ((WS s j T).box D) ((para c d).op l u) B := by
  have h := hl.box_ws_physAccel_para hz hs hc hd hD .right
  simp only [one_mul] at h
  refine ((WS_evValid.box D).sub ht h).box_ws_congr ?_
  filter_upwards [hn, hu] with _ hn hu _ i t ht
  funext x
  change u.dt.dt t x - _ = _
  rw [op_slice, hn i t ht, neg_one_smul, neg_neg, (hu i).hess_tt ht]

end

/-! ## Single-field versions -/

variable {l : Hy (Ground (LC I K))} {z : Hy (Ground (Jet2 (I → K)))}
  {u : Hy (Ground (I → K))}

section
variable [TorBoxAPI]

theorem ws_resid_actual
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) z B)
    (h : SobProd 3 r s t)
    (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T) (fun y x => (l y x).resid (z y x)) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_resid_actual
    (hz.const_box WS_evValid _)
    h (.const _) hr).of_const_box

theorem ws_physAccel_actual
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) z B)
    (h : SobProd 3 r s t)
    (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T) (fun y => actual.physAccel (l y) (z y)) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_physAccel_actual
    (hz.const_box WS_evValid _)
    h (.const _) hr).of_const_box

theorem ws_op_actual
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) u.j2 B)
    (h : SobProd 3 r s t)
    (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T) (actual.op l u) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_op_actual (u := u)
    (hz.const_box WS_evValid _)
    h (.const _) hr).of_const_box

end

variable [WaveRegAPI]

theorem ws_physAccel_para_qual
    (hl : GBound R₁ (WS 6 j T) l A)
    (hz : GBound R₂ (WS s j T) z B)
    (hq : Ev (∀ y ∈ T, (torGauge (sob 5)).mem (z y)))
    (hc : SmallCfg b c) (hd : SmallCfg b d) (hr : Fuse R₁ R₂ R) :
    GBound R (WS s j T)
      (fun y => (para c d).physAccel (l y) (z y)) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_physAccel_para_qual
    (hz.const_box WS_evValid _)
    (filter_all _i => fun _ _ => ¡hq) hc hd (.const _) hr).of_const_box

theorem ws_physAccel_para
    (hl : GBound R₁ (WS 6 j T) l A)
    (hz : GBound R₂ (WS s j T) z B)
    (hs : 5 ≤ s)
    (hc : SmallCfg b c) (hd : SmallCfg b d) (hr : Fuse R₁ R₂ R) :
    GBound R (WS s j T)
      (fun y => (para c d).physAccel (l y) (z y)) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_physAccel_para
    (hz.const_box WS_evValid _)
    hs hc hd (.const _) hr).of_const_box

theorem ws_physAccel_diff_qual
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) z B)
    (hq : Ev (∀ y ∈ T, (torGauge (sob 5)).mem (z y)))
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d) (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T)
      (fun y => actual.physAccel (l y) (z y) - (para c d).physAccel (l y) (z y)) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_physAccel_diff_qual
    (hz.const_box WS_evValid _)
    (filter_all _i => fun _ _ => ¡hq) hg hc hd (.const _) hr).of_const_box

theorem ws_physAccel_diff
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) z B)
    (hs : 5 ≤ s)
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d) (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T)
      (fun y => actual.physAccel (l y) (z y) - (para c d).physAccel (l y) (z y)) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_physAccel_diff
    (hz.const_box WS_evValid _)
    hs hg hc hd (.const _) hr).of_const_box

theorem ws_op_diff_qual
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) u.j2x B)
    (hq : Ev (∀ y ∈ T, (torGauge (sob 5)).mem (u.j2x y)))
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d) (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T) ((para c d).op l u - actual.op l u) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_op_diff_qual (u := u)
    (hz.const_box WS_evValid _)
    (filter_all _i => fun _ _ => ¡hq) hg hc hd (.const _) hr).of_const_box

theorem ws_op_diff
    (hl : GBound R₁ (WS r j T) l A)
    (hz : GBound R₂ (WS s j T) u.j2x B)
    (hs : 5 ≤ s)
    (hg : ParaGain 3 r s t 0) (hc : SmallCfg b c) (hd : SmallCfg b d) (hr : Fuse R₁ R₂ R) :
    GBound R (WS t j T) ((para c d).op l u - actual.op l u) (A*B) :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_op_diff (u := u)
    (hz.const_box WS_evValid _)
    hs hg hc hd (.const _) hr).of_const_box

theorem ws_op_para
    (hl : l ≲g[b, WS 6 j T] 1)
    (hz : GBound R (WS s j T) u.j2x B)
    (ht : GBound R (WS s j T) u.dt.dt B)
    (hn : Ev (∀ y ∈ T, ∀ x, (l y x).a 0 0 = -1))
    (hu : Ev (u.Class 2 T))
    (hs : 5 ≤ s)
    (hc : SmallCfg b c) (hd : SmallCfg b d) :
    GBound R (WS s j T) ((para c d).op l u) B :=
  ((hl.const_box WS_evValid (Box.unit ∅)).box_ws_op_para (u := u)
    (hz.const_box WS_evValid _)
    (ht.const_box WS_evValid _)
    (filter_all _i => fun _ _ => ¡hn)
    (filter_all _i => fun _ _ => ¡hu) hs hc hd (.const _)).of_const_box

end Ultra.GBound

/-! ## Bootstrapping in time

A fixed chamber and box. To control acceleration, suppose the terms in
the equation admit regular representatives (on the whole torus, agreeing on
the chamber). To accommodate damping and nonlinearities, we can assume the
field is controlled through time order i+1 to bound the terms through time
order i (predicate `Charge`).

For a canonically extended field, any representative of the chamber acceleration
with WS control gives WS control on the acceleration itself.
-/

namespace Ground.Boot

attribute [local irreducible] GBound Gauge.box

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Hy (Set (V 3))}

section
variable (R D s j T O)

/-- Field has WS cost A at stage i on the chamber. -/
def Rep (i : ℕ) (A : Hy ℝ) (f : HC (Ground E)) : Prop :=
  ∃ g : HC (Ground E), GBound R ((WS (s-i-2) i T).box D) g A ∧
    Ev (D.At (∀ y ∈ T, EqOn (g y) (f y) O))

/-- Charge boot cost for a term once u has reached each stage. -/
def Charge (A : Hy ℝ) (u f : HC (Ground E)) : Prop :=
  ∀ i ≤ j, GBound R ((Tri s (i+1) T).box D) u A → Rep R D s T O i A f

/-- Starting spatial bounds on field and velocity. -/
structure Seed (A : Hy ℝ) (u : HC (Ground E)) : Prop where
  order : j + 8 ≤ s
  span : Ev (Span T)
  cd : Ev (D.At (u.Class 2 T))
  wave : GBound R ((WS s 0 T).box D) u A
  wave_dt : GBound R ((WS (s-1) 0 T).box D) u.dt A

/-- Starting bounds, plus recovery of acceleration from chamber representative. -/
structure Kit (A : Hy ℝ) (u : HC (Ground E)) : Prop extends Seed R D s j T A u where
  recover : ∀ i ≤ j, Rep R D s T O i A u.dt.dt →
    GBound R ((WS (s-i-2) i T).box D) u.dt.dt A

end

variable {i : ℕ} {u v f g : HC (Ground E)}

theorem rep (hf : GBound R ((WS (s-i-2) i T).box D) f A) :
    Rep R D s T O i A f :=
  ⟨f,hf,.of_forall fun _ _ _ _ _ => rfl⟩

theorem Rep.congr (hf : Rep R D s T O i A f)
    (h : Ev (D.At (∀ y ∈ T, EqOn (f y) (g y) O))) :
    Rep R D s T O i A g :=
  let ⟨_,hf,e⟩ := hf
  ⟨_,hf, filter_all _i => fun _ k _ hy => ((¡e) k _ hy).trans ((¡h) k _ hy)⟩

theorem Charge.of_tri (hf : GBound R ((Tri (s-2) j T).box D) f A) :
    Charge R D s j T O A u f :=
  fun _ hi _ => rep (hf.box_tri_ws (by linarith) hi)

theorem Charge.of_ws (hf : ∀ i ≤ j, GBound R ((Tri s (i+1) T).box D) u A →
    GBound R ((WS (s-i-2) i T).box D) f A) :
    Charge R D s j T O A u f :=
  fun _ hi hu => rep (hf _ hi hu)

theorem Charge.congr (hf : Charge R D s j T O A u f)
    (h : Ev (D.At (∀ y ∈ T, EqOn (f y) (g y) O))) :
    Charge R D s j T O A u g :=
  fun _ hi hu => (hf _ hi hu).congr h

theorem Seed.cd₁ (hu : Seed R D s j T A u) :
    Ev (D.At (u.Class 1 T)) :=
  filter_all _i => fun _ k => ((¡(hu.cd)) k).of_le (by decide)

theorem Seed.univ (hu : Seed R D s j T A u) : Kit R D s j T univ A u where
  toSeed := hu
  recover := fun _ _ ⟨_,hf,h⟩ => hf.box_ws_congr
    (filter_all _i => fun _ k _ hy => funext fun _ => (¡h) k _ hy (mem_univ _))

variable [rel : GRel R b]
include rel

theorem Rep.add (hf : Rep R D s T O i A f) (hg : Rep R D s T O i A g) :
    Rep R D s T O i A (f + g) :=
  let ⟨_,hf,e⟩ := hf
  let ⟨_,hg,d⟩ := hg
  ⟨_, (WS_evValid.box D).add hf hg, filter_all _i => fun _ k _ hy _ hx =>
    congrArg₂ (· + ·) ((¡e) k _ hy hx) ((¡d) k _ hy hx)⟩

theorem Charge.add (hf : Charge R D s j T O A u f)
    (hg : Charge R D s j T O A u g) :
    Charge R D s j T O A u (f + g) :=
  fun _ hi hu => (hf _ hi hu).add (hg _ hi hu)

theorem Rep.sub (hf : Rep R D s T O i A f) (hg : Rep R D s T O i A g) :
    Rep R D s T O i A (f - g) :=
  let ⟨_,hf,e⟩ := hf
  let ⟨_,hg,d⟩ := hg
  ⟨_, (WS_evValid.box D).sub hf hg, filter_all _i => fun _ k _ hy _ hx =>
    congrArg₂ (· - ·) ((¡e) k _ hy hx) ((¡d) k _ hy hx)⟩

theorem Charge.sub (hf : Charge R D s j T O A u f)
    (hg : Charge R D s j T O A u g) :
    Charge R D s j T O A u (f - g) :=
  fun _ hi hu => (hf _ hi hu).sub (hg _ hi hu)

variable [RegAPI]

section
variable [FiniteDimensional ℝ E]

/-- Recovery for canonically extended fields. -/
theorem Seed.canon [ParaPhysAPI] (hu : Seed R D s j T A u)
    (st : Stencil 3) (h : Ev (st.Inward O))
    (he : Ev (D.At (∀ t ∈ T, st.extendPhys O (u t) = u t))) :
    Kit R D s j T O A u := by
  refine ⟨hu, ?_⟩
  have := hu.order
  have h5 := (hu.wave.box_ws_of_le (show 5 ≤ s by linarith) le_rfl).box_ws_qual
  have h5' := (hu.wave_dt.box_ws_of_le (show 5 ≤ s-1 by linarith) le_rfl).box_ws_qual
  rintro i hi ⟨g,hg,hge⟩
  have : (i : ℝ) ≤ j := by exact_mod_cast hi
  have hs : 5 ≤ s-i-2 := by linarith
  have hg5 := (hg.box_ws_of_le hs le_rfl).box_ws_qual
  refine (hg.box_ws_extendPhys st hs (h.mono fun h => h.torOpen.1)).box_ws_congr ?_
  filter_upwards [h,he,hu.span,hu.cd,h5,h5',hg5,hge] with _ h he hT hc m m' mg eg _ k t ht
  exact dt_extendPhys h hT (hc k).dt (m' k) (fun _ ht' =>
    dt_extendPhys h hT ((hc k).of_le (by decide)) (m k) (he k) ht'
      (m' k _ ht') (fun _ _ => rfl))
    ht (mg k _ ht) (eg k _ ht)

/-- Recovery when canonical relative to a template. -/
theorem Seed.canon_sub [ParaPhysAPI] (hu : Seed R D s j T A u)
    (st : Stencil 3) (h : Ev (st.Inward O))
    (hv : GBound R ((Tri s (j+2) T).box D) v A)
    (hc : Ev (D.At (v.Class 2 T)))
    (he : Ev (D.At (∀ t ∈ T, st.extendPhys O (u t - v t) = u t - v t))) :
    Kit R D s j T O A u := by
  have hv' := hv.box_tri_dt (filter_all _i => fun _ k => ((¡hc) k).of_le (by decide)) hu.span
  have hv'' := hv'.box_tri_dt (filter_all _i => fun _ k => ((¡hc) k).dt) hu.span
  have hus : Seed R D s j T A (u-v) := {
    order := hu.order
    span := hu.span
    cd := filter_all _i => fun _ k => ((¡(hu.cd)) k).sub ((¡hc) k)
    wave := (WS_evValid.box D).sub hu.wave hv.box_tri_ws_zero
    wave_dt := ((WS_evValid.box D).sub hu.wave_dt hv'.box_tri_ws_zero).box_ws_congr
      (filter_all _i => fun _ k =>
        (((¡(hu.cd₁)) k).dt_sub (((¡hc) k).of_le (by decide))).symm)
  }
  have ee : Ev (D.At (EqOn (u-v).dt.dt (u.dt.dt-v.dt.dt) T)) :=
    filter_all _i => fun _ k _ ht => funext fun _ =>
      ((¡(hu.cd)) k).onSpace.dtdt_sub ((¡hc) k).onSpace ht (mem_univ _)
  refine ⟨hu, fun i hi hr => ?_⟩
  have hd := hv''.box_tri_ws (s' := s-i-2) (by linarith) hi
  have a := (hus.canon st h he).recover i hi ((hr.sub (rep hd)).congr
    (filter_all _i => fun _ k _ ht _ _ => congrFun ((¡ee) k ht).symm _))
  exact ((WS_evValid.box D).add (a.box_ws_congr ee) hd).box_congr
    (filter_all _i => fun _ _ => sub_add_cancel ..)

/-- Triangular boot. -/
theorem Kit.boot (hu : Kit R D s j T O A u)
    (hd : Charge R D s j T O A u u.dt.dt) :
    GBound R ((Tri s (j+2) T).box D) u A := by
  suffices ∀ i ≤ j+1, GBound R ((Tri s (i+1) T).box D) u A from this _ le_rfl
  intro i hi
  induction i with
  | zero =>
      exact hu.wave.box_tri_of_dt hu.wave_dt.box_ws_tri hu.toSeed.cd₁ hu.span
  | succ i ih =>
      refine hu.wave.box_tri_of_dt
        (hu.wave_dt.box_tri_of_dt (GBound.box_tri_of_ws ?_)
          (filter_all _j => fun _ k => ((¡(hu.cd)) k).dt) hu.span)
        hu.toSeed.cd₁ hu.span
      intro m hm
      have h := (ih (by omega)).box_tri_of_le le_rfl (Nat.succ_le_succ hm)
      exact (hu.recover m (by omega) (hd m (by omega) h)).box_ws_of_le (by linarith) le_rfl

end

open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice SmoothBranching.Micro.ParaCfg

variable {I K : Type} [Fintype I] [NormedRing K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
  {u : HC (Ground (I → K))} {l : HC (Ground (LC I K))}

theorem Kit.boot_op (hu : Kit R D s j T O A u)
    {c : Hy (WaveChoice 3)}
    (hn : Ev (D.At (∀ y ∈ T, ∀ x ∈ O, (l y x).a 0 0 = -1)))
    (hop : Charge R D s j T O A u (c.op l u))
    (h : ∀ i ≤ j,
      GBound R ((WS (s-i-2) i T).box D) u.j2x A →
      GBound R ((WS (s-i-2) i T).box D)
        (fun y => c.physAccel (l y) (u.j2x y)) A) :
    GBound R ((Tri s (j+2) T).box D) u A := by
  have hg : Charge R D s j T O A u (fun y => c.physAccel (l y) (u.j2x y)) :=
    Charge.of_ws fun i hi hu' => h i hi
      ((hu'.box_tri_j2x hu.cd hu.span).box_tri_ws (by linarith) le_rfl)
  refine hu.boot ((hop.add hg).congr ?_)
  filter_upwards [hn, hu.cd] with _ hn hc _ k y hy x hx
  change c.op l u y x + _ = _
  rw [op_slice, sub_add_cancel, hn k y hy x hx, neg_one_smul, neg_neg, (hc k).hess_tt hy]

theorem Kit.boot_actual [TorBoxAPI] (hu : Kit R D s j T O A u)
    (hl : l ≲g[b, (Tri (s-2) j T).box D] 1)
    (hn : Ev (D.At (∀ y ∈ T, ∀ x ∈ O, (l y x).a 0 0 = -1)))
    (hD : b.PowClosed D.dim)
    (hop : Charge R D s j T O A u (actual.op l u)) :
    GBound R ((Tri s (j+2) T).box D) u A := by
  refine hu.boot_op hn hop fun i hi hz => ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hi
  simpa only [one_mul] using
    (hl.box_tri_ws (by linarith) hi).box_ws_physAccel_actual hz
      (SobProd.self (by norm_num; linarith [hu.order])) hD .right

theorem Kit.boot_para [WaveRegAPI] (hu : Kit R D s j T O A u)
    {c d : Hy (ParaCfg 3)}
    (hl : l ≲g[b, (WS 6 j T).box D] 1)
    (hn : Ev (D.At (∀ y ∈ T, ∀ x ∈ O, (l y x).a 0 0 = -1)))
    (hc : SmallCfg b c) (hd : SmallCfg b d) (hD : b.PowClosed D.dim)
    (hop : Charge R D s j T O A u ((para c d).op l u)) :
    GBound R ((Tri s (j+2) T).box D) u A := by
  refine hu.boot_op hn hop fun i hi hz => ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hi
  simpa only [one_mul] using
    (hl.box_ws_of_le le_rfl hi).box_ws_physAccel_para hz
      (by linarith [hu.order]) hc hd hD .right

end Ground.Boot

/-! ## A deterministic corollary -/

open Filter

namespace Ultra

theorem exists_pos_of_near_atTop {p : ℝ → Prop}
    (h : ∀ C : Hy ℝ, Near atTop C → Ev (p C)) :
    ∃ C : ℝ, 0 < C ∧ p C :=
  ((eventually_gt_atTop 0).and (eventually_iff_near.mpr h)).exists

theorem GBound.ev_atTop {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Hy (Gauge E)} {x : Hy E}
    (hx : x ≲g[p] A) (hp : EvValid p) (ha : Ev (0 ≤ A))
    {C : Hy ℝ} (hc : Near atTop C) :
    Ev (p x (C*A)) := by
  obtain ⟨c,_,h⟩ := hp.bound_iff.mp hx
  filter_upwards [hp,h,ha,near_atTop.mp hc c] with _ hp h ha hc
  rw [abs_of_nonneg ha] at h
  exact hp.mono h (mul_le_mul_of_nonneg_right hc ha)

end Ultra

namespace Micro.WaveChoice
open SmoothBranching.Micro.WaveChoice

variable [RegAPI] [TorBoxAPI] {I K : Type} [Fintype I] [NormedRing K]
  [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

private theorem boot_helper (hs : j + 8 ≤ s)
    {u : Hy (Ground (I → K))} {l : Hy (Ground (LC I K))}
    (hT : Ev (Span T)) (hc : Ev (u.Class 2 T))
    (hu : u ≲g[WS s 0 T] A) (hd : u.dt ≲g[WS (s-1) 0 T] A)
    (hl : l ≲g[Tri (s-2) j T] 1)
    (hn : Ev (∀ y ∈ T, ∀ x, (l y x).a 0 0 = -1))
    (hf : actual.op l u ≲g[Tri (s-2) j T] A) :
    u ≲g[Tri s (j+2) T] A :=
  have seed : Boot.Seed Budget.base.Bound (Box.unit ∅) s j T A u :=
    ⟨hs, hT, (filter_all _i => fun _ _ => ¡hc),
      hu.const_box WS_evValid _, hd.const_box WS_evValid _⟩
  (seed.univ.boot_actual (hl.const_box Tri_evValid _)
    (filter_all _i => fun _ _ _ hy _ _ => (¡hn) _ hy _)
    (.const _) (.of_tri (hf.const_box Tri_evValid _))).of_const_box

/-- Linear actual equation on the whole torus. -/
theorem boot_actual (M : ℝ) (hs : j + 8 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : Set ℝ}, Span T →
      ∀ {u : Ground (I → K)} {l : Ground (LC I K)} {f N},
        u.Class 2 T → WS s 0 T u N → WS (s-1) 0 T u.dt N →
        Tri (s-2) j T f N → Tri (s-2) j T l M →
        (∀ y ∈ T, ∀ x, (l y x).a 0 0 = -1) → EqOn (actual.op l u) f T →
        Tri s (j+2) T u (C*N) := by
  refine exists_pos_of_near_atTop fun C hC => ev_forall.mpr fun T => ev_imp.mpr fun hT =>
    ev_forall.mpr fun u => ev_forall.mpr fun l => ev_forall.mpr fun f =>
    ev_forall.mpr fun N => ev_imp.mpr fun hc => ev_imp.mpr fun hu => ev_imp.mpr fun hd =>
    ev_imp.mpr fun hf => ev_imp.mpr fun hl => ev_imp.mpr fun hn => ev_imp.mpr fun he => ?_
  exact (boot_helper hs hT hc (.of_ball hu) (.of_ball hd)
    ⟨M,hl,.const M⟩ hn
    ((GBound.of_ball hf).tri_congr (he.mono fun e => e.symm))).ev_atTop
    Tri_evValid (hu.mono fun h => h.1) hC

end Micro.WaveChoice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
