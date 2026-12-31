module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Jet bounds subexponential in a time label

API for `SlowCAt`, including a variant (`SlowJet`) at varying points each indexed by
a time. At a fixed order, jet composition is polynomial in two jets (evaluated
at corresponding points), hence preserves subexponential growth. Thus:

* Slow jets compose.
* `SlowCAt` composes, if the inner function converges.

One can bootstrap jet bounds to every order if the derivative is given by
composition with a `SlowCAt` function. Application: `SlowCAt.implicit` gives
slow growth of implicit functions with a nondegenerate low-order limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Extensions

open _root_.Filter
open scoped Topology _root_.ContDiff

variable {I J E F G : Type*} {l : Filter I} {t : I → ℝ}

theorem slow_prod {R : Type*} [SeminormedCommRing R]
    {f : J → I → R} {s : Finset J} (hf : ∀ j ∈ s, Slow l t (f j)) :
    Slow l t (fun i => ∏ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact slow_const _
  | @insert j s hjs ih =>
    simp_rw [Finset.prod_insert hjs]
    exact (hf _ (Finset.mem_insert_self ..)).mul <| ih fun _ hj =>
      hf _ (Finset.mem_insert_of_mem hj)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Slow.clm_apply {f : I → E →L[ℝ] F} {x : I → E}
    (hf : Slow l t f) (hx : Slow l t x) :
    Slow l t (fun i => f i (x i)) :=
  (hf.norm.mul hx.norm).of_le_real <| Eventually.of_forall fun i => (f i).le_opNorm _

/-- A family of germs whose jet of order `n` is of subexponential growth.
Order ∞ requires eventually `ContDiffAt ℝ ∞` (all derivatives at the point
with a derivative-dependent neighborhood); ω additionally requires analyticity.
-/
structure SlowJet (n : ℕ∞ω) (l : Filter I) (t : I → ℝ)
    (f : I → E → F) (x : I → E) : Prop where
  smooth : ∀ᶠ i in l, ContDiffAt ℝ n (f i) (x i)
  jet : ∀ j : ℕ, j ≤ n → Slow l t (fun i => iteratedFDeriv ℝ j (f i) (x i))

variable {n m : ℕ∞ω} {f : I → E → F} {k : Filter J}

section Jet

variable {x : I → E}

theorem SlowJet.of_le (hf : SlowJet n l t f x) (h : m ≤ n) :
    SlowJet m l t f x :=
  ⟨hf.smooth.mono (fun _ hi => hi.of_le h), fun j hj => hf.jet j (hj.trans h)⟩

theorem SlowJet.reindex {a : J → I} (hf : SlowJet n l t f x) (ha : Tendsto a k l) :
    SlowJet n k (fun i => t (a i)) (fun i => f (a i)) (fun i => x (a i)) :=
  ⟨ha.eventually hf.smooth, fun j hj => (hf.jet j hj).comp ha⟩

theorem SlowJet.congr (hf : SlowJet n l t f x) {g : I → E → F}
    (h : ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] g i) : SlowJet n l t g x :=
  ⟨(hf.smooth.and h).mono fun _ hi => hi.1.congr_of_eventuallyEq hi.2.symm,
    fun j hj => (hf.jet j hj).congr (h.mono fun _ hi => (hi.iteratedFDeriv ℝ j).eq_of_nhds)⟩

theorem SlowJet.slow (hf : SlowJet n l t f x) :
    Slow l t (fun i => f i (x i)) :=
  (hf.jet 0 (by simp)).of_le (.of_forall fun _ => norm_iteratedFDeriv_zero.ge)

theorem SlowJet.fderiv_right (hf : SlowJet n l t f x) (h : m + 1 ≤ n) :
    SlowJet m l t (fun i => fderiv ℝ (f i)) x := by
  refine ⟨hf.smooth.mono (fun _ hi => hi.fderiv_right h), fun j hj => ?_⟩
  have le : (j.succ : ℕ∞ω) ≤ n := by
    rw [Nat.cast_succ]; exact (add_le_add_left hj _).trans h
  exact (hf.jet _ le).of_le (.of_forall fun _ => norm_iteratedFDeriv_fderiv.le)

theorem SlowJet.succ
    (sm : ∀ᶠ i in l, ContDiffAt ℝ (n + 1) (f i) (x i))
    (h : Slow l t (fun i => f i (x i)))
    (hd : SlowJet n l t (fun i => fderiv ℝ (f i)) x) :
    SlowJet (n + 1) l t f x := by
  refine ⟨sm, fun j hj => ?_⟩
  cases j with
  | zero => exact h.of_le (.of_forall fun _ => norm_iteratedFDeriv_zero.le)
  | succ j =>
    have hj' : j ≤ n := by
      cases n with
      | top => exact le_top
      | coe n =>
        rw [Nat.cast_succ] at hj
        exact WithTop.coe_le_coe.mpr
          ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (WithTop.coe_le_coe.mp hj))
    exact (hd.jet _ hj').of_le (.of_forall fun _ => norm_iteratedFDeriv_fderiv.ge)

theorem slowJet_const {y : I → F} (hy : Slow l t y) :
    SlowJet n l t (fun i _ => y i) x := by
  refine ⟨.of_forall fun _ => contDiffAt_const, fun j _ => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · exact hy.of_le (.of_forall fun _ => norm_iteratedFDeriv_zero.le)
  · simp only [iteratedFDeriv_const_of_ne hj, Pi.zero_apply]
    exact slow_const _

theorem slowJet_clm {L : I → E →L[ℝ] F} (hL : Slow l t L) (hx : Slow l t x) :
    SlowJet n l t (fun i y => L i y) x :=
  (SlowJet.succ (.of_forall fun i => (L i).contDiff.contDiffAt)
    (hL.clm_apply hx) ((slowJet_const hL).congr (.of_forall fun i =>
      Eventually.of_forall fun _ => (L i).hasFDerivAt.fderiv.symm))).of_le
        (show n ≤ n + 1 from le_self_add)

theorem slowJet_id (hx : Slow l t x) : SlowJet n l t (fun _ y => y) x :=
  slowJet_clm (slow_const (ContinuousLinearMap.id ℝ E)) hx

theorem SlowJet.prodMk {g : I → E → G}
    (hf : SlowJet n l t f x) (hg : SlowJet n l t g x) :
    SlowJet n l t (fun i y => (f i y, g i y)) x := by
  have e := hf.smooth.and hg.smooth
  refine ⟨e.mono fun _ hi => hi.1.prodMk hi.2, fun j hj => ?_⟩
  refine ((hf.jet j hj).prodMk (hg.jet j hj)).of_le (e.mono fun i hi => ?_)
  rw [iteratedFDeriv_prodMk hi.1 hi.2 hj]
  exact (ContinuousMultilinearMap.opNorm_prod ..).le

theorem slow_taylorComp {p : I → FormalMultilinearSeries ℝ E F}
    {q : I → FormalMultilinearSeries ℝ F G} {j : ℕ}
    (hp : ∀ r ≤ j, Slow l t (fun i => p i r))
    (hq : ∀ r ≤ j, Slow l t (fun i => q i r)) :
    Slow l t (fun i => (q i).taylorComp (p i) j) := by
  refine slow_sum (f := fun c i => (q i).compAlongOrderedFinpartition (p i) c)
    (fun c _ => ?_)
  have h : Slow l t (fun i => ∏ k, ‖p i (c.partSize k)‖) :=
    slow_prod (f := fun k i => ‖p i (c.partSize k)‖) fun k _ => (hp _ (c.partSize_le k)).norm
  exact ((hq _ c.length_le).norm.mul h).of_le_real <| .of_forall fun _ =>
    c.norm_compAlongOrderedFinpartition_le ..

@[elab_without_expected_type]
theorem SlowJet.andThen {g : I → F → G}
    (hf : SlowJet n l t f x) (hg : SlowJet n l t g (fun i => f i (x i))) :
    SlowJet n l t (fun i y => g i (f i y)) x := by
  have e := hf.smooth.and hg.smooth
  refine ⟨e.mono fun _ hi => hi.2.comp _ hi.1, fun j hj => ?_⟩
  exact (slow_taylorComp (j := j) (p := fun i => ftaylorSeries ℝ (f i) (x i))
    (q := fun i => ftaylorSeries ℝ (g i) (f i (x i)))
    (fun _ h => hf.jet _ ((Nat.cast_le.mpr h).trans hj))
    (fun _ h => hg.jet _ ((Nat.cast_le.mpr h).trans hj))).congr
    (e.mono fun _ hi => (iteratedFDeriv_comp hi.2 hi.1 hj).symm)

theorem SlowJet.clm (hf : SlowJet n l t f x) (L : F →L[ℝ] G) :
    SlowJet n l t (fun i y => L (f i y)) x :=
  hf.andThen (slowJet_clm (slow_const L) hf.slow)

theorem slowJet_fixed {g : E → F} {a : E} (hx : Tendsto x l (𝓝 a))
    (hg : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ n g y) :
    SlowJet n l t (fun _ => g) x :=
  ⟨hx.eventually hg, fun _ hj => Slow.of_tendsto <|
    (hg.self_of_nhds.continuousAt_iteratedFDeriv hj).tendsto.comp hx⟩

end Jet

section Neighborhood

variable {x : E}

theorem slowCAt_iff_slowJet :
    SlowCAt l t f x ↔
      SlowJet ∞ (l ×ˢ 𝓝 x) (fun p => t p.1) (fun p => f p.1) (fun p => p.2) :=
  ⟨fun h => ⟨h.smooth, fun j _ => h.jet j⟩,
    fun h => ⟨h.smooth, fun j => h.jet j (WithTop.coe_le_coe.mpr le_top)⟩⟩

alias ⟨SlowCAt.slowJet, SlowCAt.of_slowJet⟩ := slowCAt_iff_slowJet

theorem SlowCAt.slow (hf : SlowCAt l t f x) :
    Slow (l ×ˢ 𝓝 x) (fun p => t p.1) (fun p => f p.1 p.2) :=
  hf.slowJet.slow

theorem SlowCAt.fderiv_right (hf : SlowCAt l t f x) :
    SlowCAt l t (fun i => fderiv ℝ (f i)) x :=
  .of_slowJet (hf.slowJet.fderiv_right le_rfl)

theorem SlowCAt.reindex {a : J → I} (hf : SlowCAt l t f x) (ha : Tendsto a k l) :
    SlowCAt k (fun j => t (a j)) (fun j => f (a j)) x :=
  .of_slowJet (hf.slowJet.reindex (ha.prodMap tendsto_id))

theorem SlowCAt.time_le (hf : SlowCAt l t f x) {s : I → ℝ} {A B : ℝ} (hA : 0 < A)
    (hst : ∀ᶠ i in l, |t i| ≤ A * |s i| + B) : SlowCAt l s f x :=
  ⟨hf.smooth, fun j => (hf.jet j).time_le hA (tendsto_fst.eventually hst)⟩

theorem SlowCAt.congr (hf : SlowCAt l t f x) {g : I → E → F}
    (h : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 = g p.1 p.2) : SlowCAt l t g x :=
  .of_slowJet (hf.slowJet.congr h.eventually_snd)

theorem slowCAt_const {c : I → F} (hc : Slow l t c) :
    SlowCAt l t (fun i _ => c i) x :=
  .of_slowJet (slowJet_const (hc.comp tendsto_fst))

theorem slowCAt_fixed {g : E → F} (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    SlowCAt l t (fun _ => g) x :=
  .of_slowJet (slowJet_fixed tendsto_snd hg)

theorem Extensions.ContDiff.slowCAt {g : E → F} (hg : ContDiff ℝ ∞ g) :
    SlowCAt l t (fun _ => g) x :=
  slowCAt_fixed (.of_forall fun _ => hg.contDiffAt)

theorem slowCAt_id : SlowCAt l t (fun _ y => y) x :=
  contDiff_id.slowCAt

theorem Extensions.ContDiffOn.slowCAt {g : E → F} {s : Set E} (hg : ContDiffOn ℝ ∞ g s)
    (hs : s ∈ 𝓝 x) : SlowCAt l t (fun _ => g) x :=
  slowCAt_fixed ((eventually_eventually_nhds.mpr hs).mono fun _ hy => hg.contDiffAt hy)

theorem SlowCAt.prodMk {g : I → E → G}
    (hf : SlowCAt l t f x) (hg : SlowCAt l t g x) :
    SlowCAt l t (fun i y => (f i y, g i y)) x :=
  .of_slowJet (hf.slowJet.prodMk hg.slowJet)

@[elab_without_expected_type]
theorem SlowCAt.andThen {g : I → F → G} {a : F}
    (hf : SlowCAt l t f x)
    (ha : Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 a))
    (hg : SlowCAt l t g a) :
    SlowCAt l t (fun i y => g i (f i y)) x :=
  .of_slowJet (hf.slowJet.andThen (hg.slowJet.reindex (tendsto_fst.prodMk ha)))

theorem SlowCAt.clm (hf : SlowCAt l t f x) (L : F →L[ℝ] G) :
    SlowCAt l t (fun i y => L (f i y)) x :=
  .of_slowJet (hf.slowJet.clm L)

theorem SlowCAt.fst {g : I → E → F × G} (hg : SlowCAt l t g x) :
    SlowCAt l t (fun i y => (g i y).1) x :=
  hg.clm (ContinuousLinearMap.fst ..)

theorem SlowCAt.snd {g : I → E → F × G} (hg : SlowCAt l t g x) :
    SlowCAt l t (fun i y => (g i y).2) x :=
  hg.clm (ContinuousLinearMap.snd ..)

theorem SlowCAt.neg (hf : SlowCAt l t f x) :
    SlowCAt l t (fun i y => -f i y) x :=
  hf.clm (-ContinuousLinearMap.id ..)

theorem SlowCAt.add (hf : SlowCAt l t f x) {g : I → E → F} (hg : SlowCAt l t g x) :
    SlowCAt l t (fun i y => f i y + g i y) x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst .. + ContinuousLinearMap.snd ..)

theorem SlowCAt.sub (hf : SlowCAt l t f x) {g : I → E → F} (hg : SlowCAt l t g x) :
    SlowCAt l t (fun i y => f i y - g i y) x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst .. - ContinuousLinearMap.snd ..)

end Neighborhood

section Implicit

/-- Formula for the derivative of an implicit solution in terms of the derivative
of the residual. -/
noncomputable def implicitD (L : E × F →L[ℝ] G) : E →L[ℝ] F :=
  -(L ∘L .inr ℝ E F).inverse ∘L (L ∘L .inl ℝ E F)

variable [CompleteSpace F] {L : E × F →L[ℝ] G}

theorem contDiffAt_implicitD (h : (L ∘L .inr ℝ E F).IsInvertible) :
    ContDiffAt ℝ n implicitD L := by
  have k : ContDiffAt ℝ n (fun M : E × F →L[ℝ] G => (M ∘L .inr ℝ E F).inverse) L :=
    h.contDiffAt_map_inverse.comp L (contDiffAt_id.clm_comp contDiffAt_const)
  exact k.neg.clm_comp (contDiffAt_id.clm_comp contDiffAt_const)

theorem implicit_reg [CompleteSpace E] [CompleteSpace G] {R : E × F → G}
    {s : E → F} {x : E} (hR : ContDiffAt ℝ n R (x, s x)) (hn : n ≠ 0)
    (hi : (fderiv ℝ R (x, s x) ∘L .inr ℝ E F).IsInvertible)
    (hc : ContinuousAt s x) (he : ∀ᶠ y in 𝓝 x, R (y, s y) = 0) :
    ContDiffAt ℝ n s x ∧ HasFDerivAt s (implicitD (fderiv ℝ R (x, s x))) x := by
  have graph : Tendsto (fun y => (y, s y)) (𝓝 x) (𝓝 (x, s x)) :=
    tendsto_id.prodMk_nhds hc
  have eq : s =ᶠ[𝓝 x] hR.implicitFunction hn hi := by
    filter_upwards [graph.eventually (hR.eventually_apply_eq_iff_implicitFunction hn hi), he]
      with y hy hy'
    exact (hy.mp (hy'.trans he.self_of_nhds.symm)).symm
  exact ⟨(hR.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq eq,
    (hR.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt.congr_of_eventuallyEq eq⟩

theorem eventually_invertible_inr (hi : (L ∘L .inr ℝ E F).IsInvertible) :
    ∀ᶠ M in 𝓝 L, (M ∘L .inr ℝ E F).IsInvertible := by
  have h : ContinuousAt (fun M => M ∘L .inr ℝ E F) L :=
    continuousAt_id.clm_comp continuousAt_const
  exact h (ContinuousLinearEquiv.isOpen.mem_nhds hi)

omit [CompleteSpace F] in
private theorem slowCAt_bootstrap {x : E} {a : F} {Q : I → E × F → E →L[ℝ] F}
    (h : Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 a))
    (sm : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f p.1) p.2)
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, Q p.1 (p.2, f p.1 p.2) = fderiv ℝ (f p.1) p.2)
    (hq : SlowCAt l t Q (x, a)) :
    SlowCAt l t f x := by
  have aux (j : ℕ) : SlowJet j (l ×ˢ 𝓝 x) (fun p => t p.1) (fun p => f p.1) Prod.snd := by
    induction j with
    | zero =>
      rw [Nat.cast_zero]
      refine ⟨sm.mono (fun _ hs => hs.of_le bot_le), fun j hj => ?_⟩
      obtain rfl : j = 0 := by simpa using hj
      exact (Slow.of_tendsto h).of_le (.of_forall fun _ => norm_iteratedFDeriv_zero.le)
    | succ j ih =>
      have hj : j ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
      rw [Nat.cast_succ]
      refine SlowJet.succ (sm.mono fun _ hs => hs.of_le (add_le_add_left hj 1)) (.of_tendsto h) ?_
      have hg := (slowCAt_id.slowJet.of_le hj).prodMk ih
      exact (hg.andThen ((hq.slowJet.of_le hj).reindex (tendsto_fst.prodMk
        (tendsto_snd.prodMk_nhds h)))).congr hd.eventually_snd
  exact ⟨sm, fun j => (aux j).jet j le_rfl⟩

variable [CompleteSpace E] [CompleteSpace G]

/-- Slow growth for an implicit function with low order convergence given. -/
theorem SlowCAt.implicit {x : E} {a : F} {R : I → E × F → G} {R₀ : E × F → G}
    (hR : SlowCAt l t R (x, a))
    (ht : TendsCAt 1 l R R₀ (x, a))
    (hi : (fderiv ℝ (fun y => R₀ (x, y)) a).IsInvertible)
    (hf : Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 a))
    (hc : ∀ᶠ p in l ×ˢ 𝓝 x, ContinuousAt (f p.1) p.2)
    (he : ∀ᶠ p in l ×ˢ 𝓝 x, R p.1 (p.2, f p.1 p.2) = 0) :
    SlowCAt l t f x := by
  let Q i z := implicitD (fderiv ℝ (R i) z)
  have hd := (ht.fderiv_right (m := 0) (by simp)).tendsto
  have slice : fderiv ℝ (fun y => R₀ (x, y)) a = fderiv ℝ R₀ (x, a) ∘L .inr ℝ E F :=
    ((ht.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp a
      ((hasFDerivAt_const (𝕜 := ℝ) x a).prodMk (hasFDerivAt_id _))).fderiv
  rw [slice] at hi
  have op := eventually_invertible_inr hi
  have q : SlowCAt l t Q (x, a) :=
    hR.fderiv_right.andThen hd (slowCAt_fixed (op.mono fun _ hj => contDiffAt_implicitD hj))
  have graph := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds hf)
  have reg : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f p.1) p.2 ∧
      HasFDerivAt (f p.1) (Q p.1 (p.2, f p.1 p.2)) p.2 := by
    filter_upwards [graph.eventually hR.smooth, graph.eventually (hd.eventually op),
      hc, he.eventually_snd] with p h₁ h₂ h₃ h₄
    exact implicit_reg h₁ (by decide) h₂ h₃ h₄
  exact slowCAt_bootstrap hf (reg.mono fun _ h => h.1)
    (reg.mono fun _ h => h.2.fderiv.symm) q

end Implicit

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
