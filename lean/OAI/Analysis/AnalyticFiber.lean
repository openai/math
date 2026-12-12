module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.Analysis.AnalyticLocalInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Local fibers of analytic maps with a differential rank bound -/

set_option autoImplicit false

namespace OAI.Analysis

open Function Filter Set Module Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι]
local notation "V" => (ι → ℂ)

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]

private lemma pivot (s : Submodule ℂ V) :
    ∃ (J : Type) (_ : Fintype J) (proj : V →L[ℂ] J → ℂ),
      (∀ j, ∃ i, ∀ z, proj z j = z i) ∧ Bijective (fun z : s => proj z) := by
  let c : ι → Dual ℂ s := fun i => (LinearMap.proj i).comp s.subtype
  have hs : ⊤ ≤ Submodule.span ℂ (range c) := by
    have hz : (Submodule.span ℂ (range c)).dualCoannihilator = ⊥ := by
      refine le_bot_iff.mp fun v hv => ?_
      exact Subtype.ext <| funext fun i =>
        (Submodule.mem_dualCoannihilator _).mp hv (c i) (Submodule.subset_span (mem_range_self i))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (range c)), hz,
      Submodule.dualAnnihilator_bot]
  obtain ⟨J, b, hb⟩ : ∃ (J : Type) (b : Basis J ℂ (Dual ℂ s)), ∀ j, b j ∈ range c :=
    ⟨_, Basis.ofSpan hs, fun j => Basis.ofSpan_subset hs (mem_range_self j)⟩
  choose a ha using hb
  have := Finite.finite_basis b
  let := Fintype.ofFinite J
  refine ⟨J, inferInstance, .pi fun j => .proj (a j), fun j => ⟨a j, fun _ => rfl⟩, ?_⟩
  convert ((evalEquiv ℂ _).trans (b.constr ℂ).symm).bijective using 1
  funext z j
  change _ = evalEquiv ℂ s z (b j)
  rw [← ha]
  rfl

private lemma stationary_aux [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    (A : E →L[ℂ] F) (L : F →L[ℂ] G)
    (hs : Surjective (L ∘ A)) (hle : finrank ℂ A.toLinearMap.range ≤ finrank ℂ G)
    {v} (h : L (A v) = 0) : A v = 0 := by
  let f := L.toLinearMap.comp A.toLinearMap.range.subtype
  have hf : Surjective f := by
    intro z
    obtain ⟨w, hw⟩ := hs z
    exact ⟨⟨A w, ⟨_, rfl⟩⟩, hw⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hle.antisymm (LinearMap.finrank_le_finrank_of_surjective hf))).mpr hf
  have : (⟨A v, ⟨_, rfl⟩⟩ : A.toLinearMap.range) = 0 := hi (h.trans (map_zero f).symm)
  exact congrArg Subtype.val this

@[expose] public noncomputable def differentialRank (h : E → F) (x : E) : ℕ :=
  finrank ℂ (fderiv ℂ h x).toLinearMap.range

/-- The chart r with some parameters given by independent combinations L ∘ b
has b constant while those parameters are fixed (provided the rank bound). -/
private lemma stationary {J : Type} [NormedAddCommGroup J] [NormedSpace ℂ J]
    [CompleteSpace E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    {u : G} {v : J} {b : E → F} {r : G × J → E}
    (L : F →L[ℂ] G) (hr : AnalyticAt ℂ r (u, v)) (hb : AnalyticAt ℂ b (r (u, v)))
    (hinv : ∀ᶠ p in 𝓝 (u, v), L (b (r p)) = p.1)
    (hle : ∀ᶠ y in 𝓝 (r (u, v)), differentialRank b y ≤ finrank ℂ G) :
    ∀ᶠ w in 𝓝 v, b (r (u, w)) = b (r (u, v)) := by
  have := FiniteDimensional.complete ℂ F
  apply eventuallyEq_const_of_eventually_hasFDerivAt_zero (f := (b ∘ r) ∘ Prod.mk u)
  have hu : Tendsto (Prod.mk u) (𝓝 v) (𝓝 (u, v)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have hru := hr.continuousAt.tendsto.comp hu
  filter_upwards [hu.eventually hr.eventually_analyticAt,
    hu.eventually hinv.eventually_nhds, hru.eventually hb.eventually_analyticAt,
    hru.eventually hle] with w a i bw le
  have db : DifferentiableAt ℂ b (r (u, w)) := bw.differentiableAt
  have dr : DifferentiableAt ℂ r (u, w) := a.differentiableAt
  have d := db.hasFDerivAt.comp (u, w) dr.hasFDerivAt
  let A := fderiv ℂ b (r (u, w))
  let B := fderiv ℂ r (u, w)
  have eq (t : G × J) : L (A (B t)) = t.1 := by
    have D := L.hasFDerivAt.comp (u, w) d
    have D' := (ContinuousLinearMap.fst ℂ G J).hasFDerivAt.congr_of_eventuallyEq
      (f₁ := L ∘ b ∘ r) (x := (u, w)) i
    exact DFunLike.congr_fun (D.unique D') t
  have surj : Surjective (L ∘ A) := fun t => ⟨_, eq (t, 0)⟩
  convert d.comp w ((hasFDerivAt_const (𝕜 := ℂ) u w).prodMk (hasFDerivAt_id w)) using 1
  exact ContinuousLinearMap.ext fun t => (stationary_aux A L surj le (eq (0, t))).symm

private lemma split (A : E →L[ℂ] F) (p : E →L[ℂ] G)
    (L : F →L[ℂ] A.toLinearMap.range) (hL : ∀ w : A.toLinearMap.range, L w = w)
    (hp : Bijective (fun v : A.toLinearMap.ker => p v)) :
    Bijective ((L.comp A).prod p) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hvk : A v = 0 := by
      let w : A.toLinearMap.range := ⟨A v, v, rfl⟩
      have : w = 0 := (hL w).symm.trans (congrArg Prod.fst hv)
      exact congrArg Subtype.val this
    have : (⟨v, hvk⟩ : A.toLinearMap.ker) = 0 :=
      hp.1 ((congrArg Prod.snd hv).trans (map_zero p).symm)
    exact congrArg Subtype.val this
  · rintro ⟨w, z⟩
    obtain ⟨v, hv : A v = _⟩ := w.property
    obtain ⟨a, ha : p _ = _⟩ := hp.2 (z - p v)
    refine ⟨a + v, Prod.ext ?_ ?_⟩
    · change L (A (a + v)) = _
      rw [map_add, show A a = 0 from a.property, zero_add, hv, hL]
    · exact (map_add p _ _).trans <| eq_sub_iff_add_eq.mp ha

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] {x : ι → ℂ} {b : (ι → ℂ) → G}

/-- `b` records all functions, `q` projects to those cutting out the fiber. -/
private lemma split_fiber (hb : AnalyticAt ℂ b x) (q : G →L[ℂ] F)
    (hle : ∀ᶠ y in 𝓝 x, differentialRank b y ≤ differentialRank (q ∘ b) x) :
    ∃ (J : Type) (_ : Fintype J) (p : V →L[ℂ] J → ℂ),
      (∀ j, ∃ i, ∀ z, p z j = z i) ∧
      Injective (fun v : (fderiv ℂ (q ∘ b) x).toLinearMap.ker => p v) ∧
      (∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, q (b z) = q (b y) → p z = p y → z = y) ∧
      ∀ s ∈ 𝓝 x, ∀ᶠ w in 𝓝 (p x), ∃ y ∈ s, b y = b x ∧ p y = w := by
  let f := q ∘ b
  have hf : AnalyticAt ℂ f x := (q.analyticAt _).comp (f := b) hb
  let A := fderiv ℂ f x
  obtain ⟨J, _, p, proj, bij⟩ := pivot A.toLinearMap.ker
  obtain ⟨L', hL⟩ := (LinearMap.id (R := ℂ) (M := A.toLinearMap.range)).exists_extend
  let L := L'.toContinuousLinearMap
  let g (z) := (L (f z), p z)
  have hg : AnalyticAt ℂ g x := ((L.analyticAt _).comp hf).prod (p.analyticAt _)
  have gd : HasFDerivAt g ((L.comp A).prod p) x :=
    (L.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).prodMk p.hasFDerivAt
  have := FiniteDimensional.complete ℂ A.toLinearMap.range
  obtain ⟨r, hr, hl, hri⟩ := exists_analytic_localInverse hg (by
    rw [gd.fderiv]
    exact split A p L (DFunLike.congr_fun hL) bij)
  have rx : r (L (f x), p x) = x := hl.self_of_nhds
  refine ⟨J, inferInstance, p, proj, bij.1, ?_, ?_⟩
  · filter_upwards [hl, hl.eventually_nhds] with y hy he
    filter_upwards [he] with z hz
    intro e h
    have : g z = g y := Prod.ext (congrArg L e) h
    exact hz.symm.trans ((congrArg r this).trans hy)
  · have a := stationary (u := L (f x)) (v := p x) (L.comp q) hr (rx.symm ▸ hb)
      (hri.mono fun _ h => congrArg Prod.fst h) (by rw [rx]; exact hle)
    have t : Tendsto (Prod.mk (L (f x))) (𝓝 (p x)) (𝓝 (g x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have tr := hr.continuousAt.tendsto.comp t
    rw [show r (g x) = x from rx] at tr
    intro s hs
    filter_upwards [a, t.eventually hri, tr hs] with w he hi hm
    rw [rx] at he
    exact ⟨_, hm, he, congrArg Prod.snd hi⟩

public lemma injective_fderiv_of_isolated (hb : AnalyticAt ℂ b x)
    (hle : ∀ᶠ y in 𝓝 x, differentialRank b y ≤ differentialRank b x)
    (h : ∀ᶠ y in 𝓝 x, b y = b x → y = x) :
    Injective (fderiv ℂ b x) := by
  obtain ⟨J, _, p, _, hi, _, he⟩ := split_fiber hb (.id ℂ G) hle
  have : Subsingleton (J → ℂ) := by
    rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    have ev : ∀ᶠ w in 𝓝[≠] (p x), w ≠ p x := self_mem_nhdsWithin
    obtain ⟨w, hne, y, hy, hyb, rfl⟩ := (ev.and ((he _ h).filter_mono nhdsWithin_le_nhds)).exists
    exact hne (congrArg p (hy hyb))
  rw [injective_iff_map_eq_zero]
  intro v hv
  have : (⟨v, hv⟩ : (fderiv ℂ b x).toLinearMap.ker) = 0 :=
    hi (Subsingleton.elim ..)
  exact congrArg Subtype.val this

public lemma frequently_isolated_fiber (hb : AnalyticAt ℂ b x)
    (hle : ∀ᶠ y in 𝓝 x, differentialRank b y ≤ differentialRank b x)
    (q : G →L[ℂ] F)
    (hker : ∀ v, fderiv ℂ (q ∘ b) x v = 0 → fderiv ℂ b x v = 0)
    {s : Set ℂ} (hd : Dense s) :
    ∃ᶠ y in 𝓝 x, b y = b x ∧
      ∀ᶠ z in 𝓝 y, q (b z) = q (b y) → (∀ i, y i ∈ s → z i = y i) → z = y := by
  have bound : differentialRank b x ≤ differentialRank (q ∘ b) x := by
    let f := (fderiv ℂ (q ∘ b) x).toLinearMap
    let g := (fderiv ℂ b x).toLinearMap
    change finrank ℂ g.range ≤ finrank ℂ f.range
    have H : f.ker ≤ g.ker := hker
    exact Nat.le_of_add_le_add_right (by
      rw [f.finrank_range_add_finrank_ker, ← g.finrank_range_add_finrank_ker]
      exact Nat.add_le_add_left (Submodule.finrank_mono H) _)
  obtain ⟨J, _, p, proj, _, inj, mov⟩ := split_fiber hb q (hle.mono fun _ h => h.trans bound)
  intro hn
  have wf : ∃ᶠ w in 𝓝 (p x), w ∈ univ.pi (fun _ => s) :=
    mem_closure_iff_frequently.mp (dense_pi _ (fun _ _ => hd) _)
  obtain ⟨w, hw, y, ⟨injy, ny⟩, e, rfl⟩ := (wf.and_eventually (mov _ (inj.and hn))).exists
  refine ny ⟨e, injy.mono fun z hz eq hp => hz eq (funext fun j => ?_)⟩
  obtain ⟨i, hi⟩ := proj j
  rw [hi, hi]
  exact hp i ((hi y) ▸ hw j trivial)

end OAI.Analysis
