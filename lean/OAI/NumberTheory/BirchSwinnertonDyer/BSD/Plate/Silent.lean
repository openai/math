module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexDR
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Test

/-!
# Forms vanishing along subsets
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Set Function Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[expose] public section
namespace Stage

variable (A : Stage X) (B : Stage Y)

/-- Tangential vanishing on a set, tested by smooth plots. -/
def Silent (S : Set X) (a : A.Form) : Prop :=
  ∀ ⦃Y : Type⦄ [TopologicalSpace Y] (B : Stage Y) {g : Y → X} {y},
    B.SmoothAt A g y → (∀ᶠ z in 𝓝 y, g z ∈ S) → B.pull A g a y = 0

namespace Silent

variable {A B} {a : A.Form} {S T : Set X} {U : Set Y} {g : Y → X}

theorem mono (h : A.Silent T a) (e : S ⊆ T) : A.Silent S a :=
  fun {_} _ C _ _ k t => h C k (t.mono (fun _ v => e v))

theorem pull (h : A.Silent S a) (k : B.Smooth A g) (e : MapsTo g U S) :
    B.Silent U (B.pull A g a) := by
  intro _ _ C _ _ l t
  rw [l.pull_pull (k _)]
  exact h C (l.trans (k _)) (t.mono (fun _ v => e v))

theorem pull_zero (h : A.Silent S a) (k : B.Smooth A g) (e : ∀ y, g y ∈ S) :
    B.pull A g a = 0 :=
  funext (fun _ => h B (k _) (.of_forall e))

theorem empty : A.Silent ∅ a :=
  fun {_} _ _ _ _ _ h => h.self_of_nhds.elim

theorem union (ha : ∀ x, A.Good a x) (c : IsClosed S)
    (h : A.Silent S a) (k : A.Silent T a) : A.Silent (S ∪ T) a := by
  intro _ _ C g y l t
  by_contra n
  apply n
  refine h C l ?_
  filter_upwards [l.eventually, ((ha _).pull l).eventually_ne_zero n, t.eventually_nhds]
    with z lz nz tz
  by_contra ns
  apply nz
  refine k C lz ?_
  filter_upwards [tz, lz.continuousAt.eventually (c.isOpen_compl.mem_nhds ns)] with w tw nw
  exact tw.resolve_left nw

theorem iUnion (ha : ∀ x, A.Good a x) {ι : Type*} [Finite ι] {V : ι → Set X}
    (c : ∀ i, IsClosed (V i)) (h : ∀ i, A.Silent (V i) a) :
    A.Silent (⋃ i, V i) a := by
  classical
  have f (s : Finset ι) : A.Silent (⋃ i ∈ s, V i) a := by
    induction s using Finset.induction with
    | empty => simpa using (empty (a := a))
    | insert i s _ ih => simpa using union ha (c i) (h i) ih
  let := Fintype.ofFinite ι
  simpa using f Finset.univ

theorem of_pull (k : B.Smooth A g)
    (detect : ∀ {Z : Type} [TopologicalSpace Z] (C : Stage Z) {f : Z → Y} {z},
      C.SmoothAt A (g ∘ f) z → C.SmoothAt B f z)
    (v : B.pull A g a = 0) : A.Silent (range g) a := by
  intro Z _ C f z l t
  have : Nonempty Y := ⟨t.self_of_nhds.choose⟩
  have e : g ∘ (invFun g ∘ f) =ᶠ[𝓝 z] f :=
    t.mono fun _ h => invFun_eq h
  rw [← C.pull_congr A e]
  refine ((detect C (l.congr e.symm)).pull_pull (k _) a).symm.trans ?_
  rw [v, map_zero]
  rfl

theorem sweep (h : A.Silent S a) (ha : ∀ x, A.Good a x)
    {f : ℝ × Y → X} (k : B.tube.Smooth A f)
    (m : ∀ t, MapsTo (fun y => f (t,y)) U S) (r s : ℝ) :
    B.Silent U (B.sweep A f a r s) := by
  intro _ _ C g z l v
  have path : B.PathAt A f r s (g z) := fun _ _ => k _
  rw [path.pull_sweep (fun _ _ => ha _) l, sweep_eq]
  refine (C.thread_congr (β := 0) (fun t _ => ?_)).trans (by rw [thread_zero]; rfl)
  apply h C.tube ((((Room ℝ).smooth_id t).prodMap l).trans (k _))
  exact (continuous_snd.continuousAt.eventually v).mono (fun _ w => m _ w)

end Silent

end Stage

end

public theorem Stage.select_form (A : Stage X)
    {s : ∀ x, Set (Blade (A.Tx x))}
    (hs : ∀ x, Convex ℝ (s x))
    (hl : ∀ x, ∃ a, A.Good a x ∧ ∀ᶠ y in 𝓝 x, a y ∈ s y) :
    ∃ a, (∀ x, A.Good a x) ∧ ∀ x, a x ∈ s x := by
  -- as in Stage.select_convex
  choose a ha hm using hl
  let U := fun x => interior {y | A.Good (a x) y ∧ a x y ∈ s y}
  obtain ⟨r,h,m⟩ := A.partition U (fun _ => isOpen_interior) (fun x =>
    ⟨x, mem_interior_iff_mem_nhds.mpr ((ha x).eventually.and (hm x))⟩)
  let b (i) : A.Form := r i • a i
  have hb (x i) : A.Good (b i) x := A.good_of_supp fun hx =>
    (interior_subset (m i (A.supp_weight _ _ hx).1)).1.weight (h.smooth i x)
  have sub {x i} (e : b i x ≠ 0) : r i x ≠ 0 :=
    fun z => e (by unfold b; rw [Stage.weight_apply, z, zero_smul])
  refine ⟨fun x => ∑ᶠ i, b i x, fun x => ?_, fun x => ?_⟩
  · obtain ⟨t,ht,fin⟩ := h.finite x
    refine (A.good_sum (s := fin.toFinset) (fun i _ => hb x i)).congr ?_
    filter_upwards [ht] with y hy
    rw [Finset.sum_apply]
    exact (finsum_eq_sum_of_support_subset _
      (fun _ e => fin.mem_toFinset.mpr ⟨y, sub e, hy⟩)).symm
  · have fin := h.finite.point_finite x
    beta_reduce
    rw [finsum_eq_sum_of_support_subset _ (fun _ e => fin.mem_toFinset.mpr (sub e))]
    exact (hs x).sum_mem (fun i _ => h.nonneg i x)
      (h.sum_of_active (fun _ e => fin.mem_toFinset.mpr e))
      (fun i hi => (interior_subset (m i (subset_closure (fin.mem_toFinset.mp hi)))).2)

namespace Scene

variable (A : Scene X) (B : Scene Y)

structure Flavor (j : Y → X) (p : ℤ) (a : B.Form) (S : Set (Set X)) (x : X)
    (b : Blade (A.Tx x)) : Prop where
  high : (A.J x).High p b
  lift (y) : j y = x → Blade.pull (B.DTo A j y x) b = a y
  mute ⦃Z : Type⦄ [TopologicalSpace Z] (C : Stage Z) (s) (hs : s ∈ S)
    (ha : B.Silent (j ⁻¹' s) a) {z} (g : Z → X) (e : g z = x)
    (h : C.SmoothAt A g z) (m : ∀ᶠ w in 𝓝 z, g w ∈ s) :
      Blade.pull (C.DTo A g z x) b = 0

variable {A B} {j : Y → X} {p : ℤ} {a : B.Form} {S : Set (Set X)} {x : X}

theorem convex_flavor : Convex ℝ {b | A.Flavor B j p a S x b} := by
  intro b hb c hc t u _ _ e
  refine ⟨((hb.high.smul (t:ℂ)).add (hc.high.smul (u:ℂ))), fun y ey => ?_,
    fun _ _ C s hs ha z g eg h m => ?_⟩
  · rw [map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, hb.lift y ey, hc.lift y ey,
      ← add_smul, e, one_smul]
  · rw [map_add, AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, hb.mute C s hs ha g eg h m,
      hc.mute C s hs ha g eg h m, smul_zero, smul_zero, add_zero]

@[expose] public section

/-- Local holomorphic retractions to T, preserving a family of sets. -/
def Mirrors (A : Scene X) (T : Set X) (S : Set (Set X)) : Prop :=
  ∀ x ∈ T, ∃ r, A.HolAt A r x ∧ ∀ᶠ w in 𝓝 x,
    r w ∈ T ∧ (w ∈ T → r w = w) ∧ ∀ s ∈ S, w ∈ s → r w ∈ s

/-- Extend a high form from a submanifold. If it vanishes tangentially
along any member of S, so does the extension. -/
theorem Mirrors.extend (h : A.Mirrors (range j) S) (hj : IsClosedEmbedding j)
    (k : B.Hol A j) (det : ∀ {r : X → Y} {x}, A.HolAt A (j ∘ r) x → A.HolAt B r x)
    (ga : ∀ y, B.Good a y) (hi : B.High p a) :
    ∃ b, (∀ x, A.Good b x) ∧ A.High p b ∧ B.pull A j b = a ∧
      ∀ s ∈ S, B.Silent (j ⁻¹' s) a → A.Silent s b := by
  refine Exists.elim (A.select_form (s := fun x => {b | A.Flavor B j p a S x b})
    (fun _ => convex_flavor) (fun x => ?_)) (fun b ⟨gb,hb⟩ =>
    ⟨b, gb, A.high_iff_forall.mpr (fun x => (hb x).high),
      funext (fun y => (hb _).lift y rfl), fun s hs ha _ _ C g _ l m =>
        (hb _).mute C s hs ha g rfl l m⟩)
  by_cases hx : x ∈ range j
  · obtain ⟨r,hr,u⟩ := h x hx
    have : Nonempty Y := ⟨hx.choose⟩
    let g := invFun j ∘ r
    have e : r =ᶠ[𝓝 x] j ∘ g := u.mono fun _ t => (invFun_eq t.1).symm
    have hg := det (hr.congr e)
    refine ⟨A.pull B g a, (ga _).pull hg.smooth, ?_⟩
    filter_upwards [hg.eventually, (u.and e).eventually_nhds] with v hv uv
    refine ⟨hv.high_pull (hi.apply _), ?_, ?_⟩
    · rintro y rfl
      have eq : (fun z => g (j z)) =ᶠ[𝓝 y] fun z => z :=
        ((k y).smooth.continuousAt.eventually uv).mono fun z t =>
          hj.injective (t.2.symm.trans (t.1.2.1 ⟨z,rfl⟩))
      rw [← B.pull_DTo _ rfl, (k y).smooth.pull_pull hv.smooth, B.pull_congr _ eq, Stage.pull_id]
    · rintro _ _ C s hs ha z f rfl l m
      rw [← C.pull_DTo _ rfl, l.pull_pull hv.smooth]
      apply ha C (l.trans hv.smooth)
      filter_upwards [l.continuousAt.eventually uv, m] with w t hw
      change (j ∘ g) (f w) ∈ s
      exact t.2 ▸ t.1.2.2 s hs hw
  · refine ⟨0,A.good_zero, ?_⟩
    filter_upwards [hj.isClosed_range.isOpen_compl.mem_nhds hx] with v hv
    exact ⟨(A.J v).leftTint.high_zero p, fun y e => (hv ⟨y,e⟩).elim,
      fun _ _ _ _ _ _ _ _ _ _ _ => map_zero _⟩
end
end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
