module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageUnity
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth interpolation near diagonal

Compose a locally finite family of chartwise interpolators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

variable (M)

theorem cover_bumps {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ r : ι → X → ℝ, (∀ i, M.Smooth (Room ℝ) (r i)) ∧
      (LocallyFinite fun i => support (r i)) ∧
      (∀ i, tsupport (r i) ⊆ U i) ∧ ∀ x, ∃ i, r i x = 1 := by
  obtain ⟨a,ha,hau⟩ := M.partition U ho hc
  have hao (i) := (ha.smooth i).continuous.isOpen_support
  have hac (x) : ∃ i, x ∈ support (a i) := by
    obtain ⟨i,h⟩ := ha.pos x
    exact ⟨i,h.ne'⟩
  obtain ⟨b,hb,hba⟩ := M.partition _ hao hac
  choose r hr _ hra he using fun i =>
    M.cutoff (isClosed_tsupport _) (fun _ hx => (hao i).mem_nhds (hba i hx))
  refine ⟨r,hr,ha.finite.subset (fun i => subset_closure.trans (hra i)),
    fun i => (hra i).trans (subset_closure.trans (hau i)), fun x => ?_⟩
  obtain ⟨i,h⟩ := hb.pos x
  exact ⟨i,(he i x (subset_closure h.ne')).self_of_nhds⟩

private structure Interp (u : Set X) (h : ℝ × X × X → X) : Prop where
  zero : ∀ x y, h (0,x,y) = x
  one : ∀ x y, h (1,x,y) = y
  same : ∀ t x, h (t,x,x) = x
  smooth : ∀ t x, x ∈ u → ((Room ℝ).prod (M.prod M)).SmoothAt M h (t,x,x)

variable {M}

private theorem interp_window {f : E → X} (w : (Room E).Window M f) :
    ∃ h, Interp M (range f) h := by
  classical
  let g := invFun f
  let H := fun p : ℝ × X × X =>
    if p.2.1 ∈ range f ∧ p.2.2 ∈ range f then
      f (g p.2.1 + p.1 • (g p.2.2 - g p.2.1))
    else if p.1 = 1 then p.2.2 else p.2.1
  refine ⟨H, ?_,?_,?_,?_⟩
  · intro x y
    dsimp [H]
    split_ifs with h ht
    · simpa using invFun_eq h.1
    · exact (zero_ne_one ht).elim
    · rfl
  · intro x y
    dsimp [H]
    split_ifs with h
    · simpa using invFun_eq h.2
    · rfl
    · contradiction
  · intro t x
    dsimp [H]
    split_ifs with h
    · simpa using invFun_eq h.1
    all_goals rfl
  intro t x hx
  have h := ((Room ℝ).prod (M.prod M)).smooth_id (t,x,x)
  have hx' := h.snd.fst.trans (w.smoothAt_inv hx)
  have hy' := h.snd.snd.trans (w.smoothAt_inv hx)
  refine ((hx'.add (h.fst.smul (hy'.sub hx'))).trans w.smooth.smoothAt).congr ?_
  filter_upwards [h.snd.fst.continuousAt (w.isOpen_range.mem_nhds hx),
    h.snd.snd.continuousAt (w.isOpen_range.mem_nhds hx)] with p hx hy
  exact (_root_.ite_eq_left ⟨hx,hy⟩).symm

variable (M)

private theorem interp_cover [Nonempty X] :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ x, ∃ n, x ∈ U n) ∧
      ∀ n, ∃ h, Interp M (U n) h := by
  have := M.secondCountable
  have loc (x : X) : ∃ s, IsOpen s ∧ x ∈ s ∧ ∃ h, Interp M s h := by
    obtain ⟨f,w,h0,_⟩ := M.exists_window (x := x) univ_mem
    exact ⟨_,w.isOpen_range,⟨_,h0⟩,interp_window w⟩
  choose s so hx sh using loc
  obtain ⟨t,ht,he⟩ := isOpen_iUnion_countable s so
  have cover (x : X) : ∃ i, ∃ _ : i ∈ t, x ∈ s i :=
    mem_iUnion₂.mp (he.symm ▸ (mem_iUnion.mpr ⟨x,hx x⟩ : x ∈ ⋃ i, s i))
  have hne : t.Nonempty := by
    obtain ⟨i,hi,_⟩ := cover (Classical.arbitrary X)
    exact ⟨i,hi⟩
  obtain ⟨a,rfl⟩ := ht.exists_eq_range hne
  refine ⟨fun n => s (a n), fun n => so _, fun x => ?_, fun n => sh _⟩
  obtain ⟨_,⟨n,rfl⟩,hi⟩ := cover x
  exact ⟨n,hi⟩

theorem interpolate :
    ∃ h : ℝ × X × X → X,
      (∀ x y, h (0,x,y) = x) ∧ (∀ x y, h (1,x,y) = y) ∧ (∀ t x, h (t,x,x) = x) ∧
      ∀ t x, ((Room ℝ).prod (M.prod M)).SmoothAt M h (t,x,x) := by
  cases isEmpty_or_nonempty X
  · exact ⟨fun p => p.2.1, isEmptyElim, isEmptyElim,
      fun _ => isEmptyElim, fun _ => isEmptyElim⟩
  obtain ⟨U,ho,hc,hl⟩ := interp_cover M
  choose g hg using hl
  obtain ⟨r,hr,lf,hru,h1⟩ := M.cover_bumps U ho hc
  let D := (Room ℝ).prod (M.prod M)
  let f : ℕ → ℝ × X × X → X := Nat.rec (fun p => p.2.1)
    (fun n a p => g n (p.1 * r n p.2.1,a p,p.2.2))
  have next (n) (p) : f (n+1) p = g n (p.1 * r n p.2.1,f n p,p.2.2) := rfl
  have same (t x n) : f n (t,x,x) = x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [next,ih,(hg n).same]
  have fix (n p) (hz : r n p.2.1 = 0) : f (n+1) p = f n p := by
    rw [next,hz,mul_zero,(hg n).zero]
  have sm (t x n) : D.SmoothAt M (f n) (t,x,x) := by
    have h := ((Room ℝ).prod (M.prod M)).smooth_id (t,x,x)
    induction n with
    | zero => exact h.snd.fst
    | succ n ih =>
      by_cases hx : x ∈ tsupport (r n)
      · have harg := (h.fst.mul (h.snd.fst.trans (hr n x))).prodMk (ih.prodMk h.snd.snd)
        exact harg.trans_of_eq ((hg n).smooth (t * r n x) x (hru n hx)) (by simp [same])
      refine ih.congr ?_
      filter_upwards [h.snd.fst.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hx)] with p hp
      exact (fix n p hp).symm
  have ldiff : LocallyFinite (fun n => {p | f (n+1) p ≠ f n p}) :=
    (lf.preimage_continuous continuous_snd.fst).subset
      (fun n p hp hz => hp (fix n p hz))
  obtain ⟨h,he⟩ := ldiff.exists_forall_eventually_atTop_eventuallyEq
  refine ⟨h,fun x y => ?_,fun x y => ?_,fun t x => ?_,fun t x => ?_⟩
  · obtain ⟨n,en⟩ := (he (0,x,y)).exists
    rw [← en.self_of_nhds]
    clear en
    induction n with
    | zero => rfl
    | succ n ih => rw [next,zero_mul,(hg n).zero,ih]
  · obtain ⟨i,hi⟩ := h1 x
    obtain ⟨n,en,hn⟩ := ((he (1,x,y)).and (eventually_ge_atTop (i+1))).exists
    rw [← en.self_of_nhds]
    clear en
    induction n, hn using Nat.le_induction with
    | base => rw [next,hi,mul_one,(hg i).one]
    | succ n _ ih => rw [next,ih,(hg n).same]
  · obtain ⟨n,en⟩ := (he (t,x,x)).exists
    rw [← en.self_of_nhds,same]
  · obtain ⟨n,en⟩ := (he (t,x,x)).exists
    exact (sm t x n).congr en

open Real in
theorem interpolate_open :
    ∃ (U : Opens (X × X)) (h : ℝ × X × X → X), (∀ x : X, (x,x) ∈ U) ∧
      (∀ x y, h (0,x,y) = x) ∧ (∀ x y, h (1,x,y) = y) ∧ (∀ t x, h (t,x,x) = x) ∧
      ∀ t, ∀ p ∈ U, ((Room ℝ).prod (M.prod M)).SmoothAt M h (t,p) := by
  obtain ⟨g,h0,h1,he,hs⟩ := M.interpolate
  let good := {p | ((Room ℝ).prod (M.prod M)).SmoothAt M g p}
  let u := {p | ∀ t ∈ Icc (0:ℝ) 1, (t,p) ∈ good}
  have og : IsOpen good := isOpen_iff_mem_nhds.mpr fun _ h => SmoothAt.eventually h
  have ou : IsOpen u := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have h : Icc (0:ℝ) 1 ×ˢ {p} ⊆ good := by
      rintro ⟨t,q⟩ ⟨ht,hq⟩
      have : q = p := hq
      subst q
      exact hp t ht
    obtain ⟨_,v,_,hv,hs,hvp,hsV⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton og h
    exact mem_of_superset (hv.mem_nhds (hvp rfl))
      (fun q hq t ht => hsV ⟨hs ht,hq⟩)
  refine ⟨⟨u,ou⟩, fun p => g (smoothTransition p.1,p.2),
    fun x t _ => hs t x, ?_,?_,fun t x => he _ x,?_⟩
  · intro x y; simp only [smoothTransition.zero,h0]
  · intro x y; simp only [smoothTransition.one,h1]
  intro t p hp
  have id := ((Room ℝ).prod (M.prod M)).smooth_id (t,p)
  exact ((id.fst.post smoothTransition.contDiff).prodMk id.snd).trans
    (hp _ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)

include M in
theorem homotopic_proj :
    ∃ U : Opens (X × X), (∀ x : X, (x,x) ∈ U) ∧ ContinuousMap.Homotopic
      (⟨fun p => p.val.1,continuous_subtype_val.fst⟩ : C(U, X))
      ⟨fun p => p.val.2,continuous_subtype_val.snd⟩ := by
  obtain ⟨U,h,hU,h0,h1,_,hs⟩ := M.interpolate_open
  refine ⟨U,hU,⟨⟨⟨fun p => h (p.1.val,p.2.val),?_⟩,
    fun p => h0 p.val.1 p.val.2, fun p => h1 p.val.1 p.val.2⟩⟩⟩
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc : Continuous (fun p : unitInterval × U => (p.1.val,p.2.val)) := by fun_prop
  exact (hs p.1.val p.2.val p.2.property).continuousAt.tendsto.comp hc.continuousAt

end Stage
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
