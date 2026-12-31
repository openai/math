module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Uniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Families of weak distributions

We use this parameterized theory instead of forming distributions
on the combined parameter and space domains. A family differentiates,
multiplies by smooth matrices, and reparameterizes just by applying these
operations at each index. Its limit acts smoothly on tests. This permits
passage between literal operations and identities at distribution level.

All operations preserve uniformity over an arbitrary family index;
there are no uniform convergence rates required over that index.
The product-domain calculus used to prove these results is in `Weak.Uniform`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false
set_option linter.unusedSectionVars false -- standard finite dimensional setting throughout

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology
open Internal -- internal

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {A : Type}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {u v : A → 𝒲 (P × E → V)}
  {s s' : Set P} {D D' : Set E} {p : P} {x : E}

/-! ### Locality -/

theorem PValid.mono (h : PValid s D u) (hs : s' ⊆ s) (hd : D' ⊆ D) :
    PValid s' D' u := /-impl-/ by
  refine ⟨fun a _ z hz => h.smooth a z ⟨hs hz.1, hd hz.2⟩,
    fun a _ hp w => fun t => h.conv a (hs hp) w (t.mono hd),
    fun w => fun t => ?_⟩
  obtain ⟨C, b⟩ := h.bounded w (t.mono hd)
  exact ⟨C, fun a _ p hp => b a p (hs hp)⟩

theorem PValid.pwAt (h : PValid s D u) (hs : s ∈ 𝓝 p) (hd : D ∈ 𝓝 x) : PWAt u p x := /-impl-/
  ⟨s, hs, D, hd, h⟩

theorem PWAt.near (h : PWAt u p x) : ∀ᶠ z in 𝓝 (p, x), PWAt u z.1 z.2 := /-impl-/ by
  obtain ⟨s, hs, D, hd, v⟩ := h
  filter_upwards [continuousAt_fst (eventually_eventually_nhds.mpr hs),
    continuousAt_snd (eventually_eventually_nhds.mpr hd)] with _ hs hd
  exact v.pwAt hs hd

theorem PWAt.smooth (h : PWAt u p x) (a : A) [Tick] : CAt ⊤ (u a) (p, x) := /-impl-/ by
  obtain ⟨s, hs, D, hd, v⟩ := h
  exact v.smooth a _ ⟨mem_of_mem_nhds hs, mem_of_mem_nhds hd⟩

theorem PWAt.pwOn (h : PWAt u p x) :
    ∃ s D, IsOpen s ∧ p ∈ s ∧ IsOpen D ∧ x ∈ D ∧ PWOn u s D := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, j⟩ := mem_nhds_prod_iff'.mp h.near
  exact ⟨s, D, hs, hp, hd, hx, fun q hq y hy => @j (q, y) ⟨hq, hy⟩⟩

theorem PWOn.mono (h : PWOn u s D) (hs : s' ⊆ s) (hd : D' ⊆ D) : PWOn u s' D' := /-impl-/
  fun q hq y hy => h q (hs hq) y (hd hy)

theorem PWOn.pValid (h : PWOn u s D) (hs : IsCompact s) : PValid s D u := /-impl-/
  compact_valid h hs Set.Subset.rfl

theorem PWAt.cut (h : PWAt u p x) (a : A) (w : List κ) :
    WAt (Weak.cut (u a) w p) x := /-impl-/ by
  obtain ⟨s, D, _, hp, hd, hx, g⟩ := h.pwOn
  exact ⟨D, hd.mem_nhds hx, cut_valid g a hp w⟩

theorem PWAt.slice (h : PWAt u p x) (a : A) :
    WAt (fun y => u a (p, y)) x := /-impl-/
  h.cut a []

theorem PWOn.slice (h : PWOn u s D) (a : A) (hp : p ∈ s) :
    Valid D (fun y => u a (p, y)) := /-impl-/
  h.family.valid a hp

theorem PWOn.cut (h : PWOn u s D) (a : A) (hp : p ∈ s) (w : List κ) :
    Valid D (Weak.cut (u a) w p) := /-impl-/
  cut_valid h a hp w

/-- On open boxes: pointwise weak convergence with locally uniform
smoothness estimates on the smooth pairings suffices. -/
theorem pwOn_iff (hs : IsOpen s) (hd : IsOpen D) :
    PWOn u s D ↔
      (∀ (a : A) [Tick], COn ⊤ (u a) (s ×ˢ D)) ∧
      (∀ (a : A), ∀ p ∈ s, Valid D (fun y => u a (p, y))) ∧
      ∀ ⦃φ⦄, Test D φ →
        UniformOn s (fun i : A × ℕ => fun p =>
          probe (fun y => seq (u i.1) i.2 (p, y)) φ) := /-impl-/ by
  constructor
  · exact fun h => ⟨h.family.smooth, fun a _ hp => h.family.valid a hp, fun _ => h.family.uniform⟩
  · rintro ⟨j, k, t⟩ p hp x hx
    have g : Family s D u := ⟨j, fun a _ => k a _, fun b => t b⟩
    exact g.pwAt hs hp (hd.mem_nhds hx)

/-! ### Induced families acting on tests

For the limiting actions on tests (on an open box) use `PWOn.pair_action`;
this gets the `ParamAction` API from `Weak/Action`. Their derivatives
are again given by representatives.
-/

section
set_option linter.unusedVariables false -- assume open boxes throughout these rules

theorem PWOn.probe_action (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D) :
    ParamAction s D (fun i : A × ℕ => fun p =>
      probe (fun y => seq (u i.1) i.2 (p, y))) := /-impl-/
  h.family.probeAction

theorem PWOn.pair_action (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D) :
    ParamAction s D (fun a p => pair (fun y => u a (p, y))) := /-impl-/
  ⟨fun a _ hp => (h.slice a hp).action, fun t => (h.family.limit hs t).1⟩

theorem PWOn.pds_pair (h : PWOn u s D) (hs : IsOpen s) (hd : IsOpen D)
    (a : A) (hp : p ∈ s) {φ} (hφ : Test D φ) (w : List κ) :
    pds w (fun q => pair (fun y => u a (q, y)) φ) p = pair (Weak.cut (u a) w p) φ := /-impl-/
  (wlim_eq ((h.family.limit hs hφ).2 a p hp w)).symm

end

/-! ### Weak equality -/

-- begin internal

private theorem PWAt.box {r : P × E → Prop} (h : PWAt u p x)
    (g : ∀ᶠ z in 𝓝 (p, x), r z) :
    ∃ s D, IsOpen s ∧ p ∈ s ∧ IsOpen D ∧ x ∈ D ∧ PWOn u s D ∧ ∀ z ∈ s ×ˢ D, r z := by
  obtain ⟨s, D, hs, hp, hd, hx, e⟩ := mem_nhds_prod_iff'.mp (h.near.and g)
  exact ⟨s, D, hs, hp, hd, hx, fun q hq y hy => (@e (q, y) ⟨hq, hy⟩).1, fun z hz => (@e z hz).2⟩

-- end internal

theorem PWAt.congr (h : PWAt u p x)
    (hv : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], u a z = v a z) : PWAt v p x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, g, e⟩ := h.box hv
  exact (g.family.congr (v := v) hs hd (fun a => fun hz => e _ hz a)).pwAt hs hp (hd.mem_nhds hx)

theorem PWAt.eq (h : PWAt u p x)
    (hv : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], u a z = v a z) : PWEq u v p x := /-impl-/ by
  refine ⟨h, h.congr hv, ?_⟩
  filter_upwards [h.near, hv.eventually_nhds] with z g e a
  exact (g.slice a).eq (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e).mono
    fun _ hy => hy a)

theorem PWAt.refl (h : PWAt u p x) : PWEq u u p x := /-impl-/
  ⟨h, h, h.near.mono (fun _ g a => (g.slice a).refl)⟩

theorem PWEq.symm (h : PWEq u v p x) : PWEq v u p x := /-impl-/
  ⟨h.right, h.left, h.eq_near.mono (fun _ g a => (g a).symm)⟩

theorem PWEq.trans {w : A → 𝒲 (P × E → V)}
    (h : PWEq u v p x) (j : PWEq v w p x) : PWEq u w p x := /-impl-/
  ⟨h.left, j.right, (h.eq_near.and j.eq_near).mono
    (fun _ e a => (e.1 a).trans (e.2 a))⟩

theorem PWEq.near (h : PWEq u v p x) : ∀ᶠ z in 𝓝 (p, x), PWEq u v z.1 z.2 := /-impl-/
  (h.left.near.and (h.right.near.and h.eq_near.eventually_nhds)).mono
    fun _ g => ⟨g.1, g.2.1, g.2.2⟩

theorem PWEq.slice (h : PWEq u v p x) (a : A) :
    WEq (fun y => u a (p, y)) (fun y => v a (p, y)) x := /-impl-/
  h.eq_near.self_of_nhds a

theorem PWEq.cut (h : PWEq u v p x) (a : A) (w : List κ) :
    WEq (Weak.cut (u a) w p) (Weak.cut (v a) w p) x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, e⟩ := mem_nhds_prod_iff'.mp h.near
  have l : PWOn u s D := fun q hq y hy => (@e (q, y) ⟨hq, hy⟩).left
  have r : PWOn v s D := fun q hq y hy => (@e (q, y) ⟨hq, hy⟩).right
  refine ⟨h.left.cut a w, h.right.cut a w, D, hd.mem_nhds hx, fun φ t => ?_⟩
  rw [← l.pds_pair hs hd a hp t, ← r.pds_pair hs hd a hp t]
  exact pds_congr w (eventually_of_mem (hs.mem_nhds hp) fun q hq =>
    WEqOn.pair_eq (fun y hy => (@e (q, y) ⟨hq, hy⟩).slice a) t)

/-! ### Algebra

For an operation we have a `PWAt` lemma (preservation of validity)
and a `PWEq` lemma (preservation of validity and equivalence). Typically:
first validity on a local box (`Internal.Family`), then use some pairing
rule to check equivalence. When both follow just by composing earlier
operations, we can do the `PWEq` lemma first.
-/

theorem UniformAt.pwAt {f : A → P × E → V} (h : UniformAt f (p, x)) :
    PWAt (fun a => f a) p x := /-impl-/ by
  obtain ⟨S, m, g⟩ := h
  obtain ⟨s, D, hs, hp, hd, hx, e⟩ := mem_nhds_prod_iff'.mp m
  exact (Family.fixed (g.mono e)).pwAt hs hp (hd.mem_nhds hx)

theorem pwAt_fixed {f : P × E → V} (h : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ f z) :
    PWAt (fun _ : A => f) p x := /-impl-/
  UniformAt.pwAt (f := fun _ => f) ⟨_, h, uniform_fixed (fun _ hz => hz)⟩

theorem PWAt.zero : PWAt (fun _ : A => fun _ => (0 : V)) p x := /-impl-/
  pwAt_fixed (Eventually.of_forall fun _ => CAt.const _)

theorem WAt.pwAt {f : 𝒲 (E → V)} (h : WAt f x) (p : P) :
    PWAt (fun _ : A => fun z => f z.2) p x := /-impl-/ by
  obtain ⟨D, hd, g⟩ := h
  exact (Family.of_valid g).pwAt isOpen_univ (Set.mem_univ p) hd

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FDReal W]
variable {u' v' : A → 𝒲 (P × E → V)}

theorem PWAt.add (h : PWAt u p x) (j : PWAt v p x) :
    PWAt (fun a => u a + v a) p x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, l, e⟩ := h.box j.near
  have r : PWOn v s D := fun q hq y hy => e (q, y) ⟨hq, hy⟩
  exact (l.family.add r.family hs).pwAt hs hp (hd.mem_nhds hx)

theorem PWEq.add (h : PWEq u u' p x) (j : PWEq v v' p x) :
    PWEq (fun a => u a + v a)
      (fun a => u' a + v' a) p x := /-impl-/
  ⟨h.left.add j.left, h.right.add j.right,
    (h.eq_near.and j.eq_near).mono (fun _ e a => (e.1 a).add (e.2 a))⟩

theorem PWAt.op (h : PWAt u p x)
    {B : P × E → V →L[ℝ] W} (hB : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ B z) :
    PWAt (fun a => fun z => B z (u a z)) p x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, g, c⟩ := h.box hB
  exact (g.family.op hs c).pwAt hs hp (hd.mem_nhds hx)

theorem PWEq.op (h : PWEq u u' p x)
    {B : P × E → V →L[ℝ] W} (hB : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ B z) :
    PWEq (fun a => fun z => B z (u a z))
      (fun a => fun z => B z (u' a z)) p x := /-impl-/ by
  refine ⟨h.left.op hB, h.right.op hB, ?_⟩
  filter_upwards [h.eq_near, hB.eventually_nhds] with z e c a
  exact (e a).op (A := fun y => B (z.1, y))
    (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually c).mono
      (fun y hy => hy.comp y (contDiffAt_const.prodMk contDiffAt_id)))

theorem PWEq.smul (h : PWEq u u' p x)
    {b : P × E → ℝ} (hb : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ b z) :
    PWEq (fun a => fun z => b z • u a z)
      (fun a => fun z => b z • u' a z) p x := /-impl-/
  h.op (B := fun z => ContinuousLinearMap.lsmul ℝ ℝ (b z))
    (hb.mono fun _ hz => hz.clm _)

theorem PWAt.smul (h : PWAt u p x)
    {b : P × E → ℝ} (hb : ∀ᶠ z in 𝓝 (p, x), CAt ⊤ b z) :
    PWAt (fun a => fun z => b z • u a z) p x := /-impl-/
  (h.refl.smul hb).left

theorem PWEq.clm (h : PWEq u u' p x) (c : V →L[ℝ] W) :
    PWEq (fun a => fun z => c (u a z))
      (fun a => fun z => c (u' a z)) p x := /-impl-/
  h.op (B := fun _ => c) (Eventually.of_forall fun _ => CAt.const c)

theorem PWAt.clm (h : PWAt u p x) (c : V →L[ℝ] W) :
    PWAt (fun a => fun z => c (u a z)) p x := /-impl-/
  (h.refl.clm c).left

theorem PWEq.neg (h : PWEq u u' p x) :
    PWEq (fun a => -u a)
      (fun a => -u' a) p x := /-impl-/
  h.clm (-ContinuousLinearMap.id ℝ V)

theorem PWAt.neg (h : PWAt u p x) :
    PWAt (fun a => -u a) p x := /-impl-/
  h.refl.neg.left

theorem PWEq.sub (h : PWEq u u' p x) (j : PWEq v v' p x) :
    PWEq (fun a => u a - v a)
      (fun a => u' a - v' a) p x := /-impl-/ by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem PWAt.sub (h : PWAt u p x) (j : PWAt v p x) :
    PWAt (fun a => u a - v a) p x := /-impl-/
  (h.refl.sub j.refl).left

theorem PWAt.reindex (h : PWAt u p x) {B : Type} (g : B → A) :
    PWAt (fun a => u (g a)) p x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, j⟩ := h.pwOn
  exact (j.family.reindex g).pwAt hs hp (hd.mem_nhds hx)

theorem PWEq.reindex (h : PWEq u u' p x) {B : Type} (g : B → A) :
    PWEq (fun a => u (g a))
      (fun a => u' (g a)) p x := /-impl-/
  ⟨h.left.reindex g, h.right.reindex g, h.eq_near.mono (fun _ e _ => e _)⟩

theorem PWAt.pd_fst (h : PWAt u p x) (i : κ) :
    PWAt (fun a => fun z => StableAttractors.pd i (fun q => u a (q, z.2)) z.1) p x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, j⟩ := h.pwOn
  exact (j.family.pdFst hs i).pwAt hs hp (hd.mem_nhds hx)

theorem PWEq.pd_fst (h : PWEq u u' p x) (i : κ) :
    PWEq (fun a => fun z => StableAttractors.pd i (fun q => u a (q, z.2)) z.1)
      (fun a => fun z => StableAttractors.pd i (fun q => u' a (q, z.2)) z.1) p x := /-impl-/
  ⟨h.left.pd_fst i, h.right.pd_fst i, h.near.mono (fun _ e a => e.cut a [i])⟩

theorem PWAt.pd_snd (h : PWAt u p x) (i : ι) :
    PWAt (fun a => fun z => StableAttractors.pd i (fun y => u a (z.1, y)) z.2) p x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, j⟩ := h.pwOn
  exact (j.family.pdSnd hs i).pwAt hs hp (hd.mem_nhds hx)

theorem PWEq.pd_snd (h : PWEq u u' p x) (i : ι) :
    PWEq (fun a => fun z => StableAttractors.pd i (fun y => u a (z.1, y)) z.2)
      (fun a => fun z => StableAttractors.pd i (fun y => u' a (z.1, y)) z.2) p x := /-impl-/
  ⟨h.left.pd_snd i, h.right.pd_snd i, h.eq_near.mono (fun _ e a => (e a).pd i)⟩

-- begin internal

private theorem PWEq.transport (h : PWEq u u' p x)
    (l : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], u a z = v a z)
    (r : ∀ᶠ z in 𝓝 (p, x), ∀ (a : A) [Tick], u' a z = v' a z) :
    PWEq v v' p x :=
  (h.left.eq l).symm.trans (h.trans (h.right.eq r))

-- end internal

theorem PWEq.pd (h : PWEq u u' p x) (i : κ ⊕ ι) :
    PWEq (fun a => StableAttractors.pd i (u a))
      (fun a => StableAttractors.pd i (u' a)) p x := /-impl-/ by
  rcases i with i | i
  · exact (h.pd_fst i).transport
      (h.left.near.mono fun _ g a _ => (pd_inl i ((g.smooth a).diff le_top)).symm)
      (h.right.near.mono fun _ g a _ => (pd_inl i ((g.smooth a).diff le_top)).symm)
  · exact (h.pd_snd i).transport
      (h.left.near.mono fun _ g a _ => (pd_inr i ((g.smooth a).diff le_top)).symm)
      (h.right.near.mono fun _ g a _ => (pd_inr i ((g.smooth a).diff le_top)).symm)

theorem PWAt.pd (h : PWAt u p x) (i : κ ⊕ ι) :
    PWAt (fun a => StableAttractors.pd i (u a)) p x := /-impl-/
  (h.refl.pd i).left

theorem PWEq.pds (h : PWEq u u' p x) (w : List (κ ⊕ ι)) :
    PWEq (fun a => StableAttractors.pds w (u a))
      (fun a => StableAttractors.pds w (u' a)) p x := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih.pd i

theorem PWEq.cuts (h : PWEq u u' p x) (w : List κ) :
    PWEq (fun a => fun z => Weak.cut (u a) w z.1 z.2)
      (fun a => fun z => Weak.cut (u' a) w z.1 z.2) p x := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih.pd_fst i

theorem PWAt.pds (h : PWAt u p x) (w : List (κ ⊕ ι)) :
    PWAt (fun a => StableAttractors.pds w (u a)) p x := /-impl-/
  (h.refl.pds w).left

theorem PWAt.cuts (h : PWAt u p x) (w : List κ) :
    PWAt (fun a => fun z => Weak.cut (u a) w z.1 z.2) p x := /-impl-/
  (h.refl.cuts w).left

theorem PWAt.sum {β : Type*} {F : β → A → 𝒲 (P × E → V)} {t : Finset β}
    (h : ∀ i ∈ t, PWAt (F i) p x) :
    PWAt (fun a => fun z => ∑ i ∈ t, F i a z) p x := /-impl-/ by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction F (fun f => PWAt f p x) (fun _ _ => PWAt.add) PWAt.zero h

theorem PWEq.sum {β : Type*} {F G : β → A → 𝒲 (P × E → V)} {t : Finset β}
    (h : ∀ i ∈ t, PWEq (F i) (G i) p x) :
    PWEq (fun a => fun z => ∑ i ∈ t, F i a z)
      (fun a => fun z => ∑ i ∈ t, G i a z) p x := /-impl-/ by
  refine ⟨PWAt.sum (fun i hi => (h i hi).left), PWAt.sum (fun i hi => (h i hi).right), ?_⟩
  filter_upwards [(eventually_all_finset t).mpr (fun i hi => (h i hi).eq_near)] with z e a
  exact WEq.sum (fun i hi => e i hi a)

variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]

theorem PWAt.reparam {f : Q → P} {q : Q} (h : PWAt u (f q) x)
    (hf : ∀ᶠ q' in 𝓝 q, CAt ⊤ f q') :
    PWAt (fun a => fun z => u a (f z.1, z.2)) q x := /-impl-/ by
  obtain ⟨s, D, hs, hp, hd, hx, j⟩ := h.pwOn
  obtain ⟨r, sub, hr, hq⟩ := mem_nhds_iff.mp (inter_mem hf
    (hf.self_of_nhds.continuousAt (hs.mem_nhds hp)))
  exact (j.family.reparam (r := r) (g := f) hs (fun _ hz => (sub hz).1)
    (fun _ hz => (sub hz).2)).pwAt hr hq (hd.mem_nhds hx)

theorem PWEq.reparam {f : Q → P} {q : Q} (h : PWEq u v (f q) x)
    (hf : ∀ᶠ q' in 𝓝 q, CAt ⊤ f q') :
    PWEq (fun a => fun z => u a (f z.1, z.2))
      (fun a => fun z => v a (f z.1, z.2)) q x := /-impl-/ by
  have c : ContinuousAt (fun z : Q × E => (f z.1, z.2)) (q, x) :=
    (hf.self_of_nhds.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  exact ⟨h.left.reparam hf, h.right.reparam hf, c.tendsto.eventually h.eq_near⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
