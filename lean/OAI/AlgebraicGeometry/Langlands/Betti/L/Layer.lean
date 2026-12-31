module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Gauge

/-! # Mixing potentials -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open Form Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z] {n : ℕ}

variable (p : X → Y) (r : X → X → ℂ)

structure Layer where
  s : Set Y
  isOpen : IsOpen s
  theta : Form (p ⁻¹' s)
  potential : Potential (p ∘ Subtype.val) (fun x y => r x y) theta
  w : Y → ℂ
  sm : PSmooth w
  zero : ∀ y ∉ s, w =ᶠ[𝓝 y] 0

variable {p r}

namespace Layer

variable (a b : Layer p r)

abbrev Eff (θ : Form X) := Extend a.theta θ (a.w ∘ p)

lemma effect (g : Gauge p r) : ∃ θ, a.Eff θ :=
  extend a.theta (a.isOpen.preimage g.holo.continuous)
    (a.sm.comp g.holo) (fun x h => (a.zero _ h).comp_tendsto (g.holo.continuous.tendsto x))

variable {θ : Form X}

lemma inner (e : a.Eff θ) (g : Gauge p r)
    {j : Z → (p ⁻¹' a.s)} (hj : Holo j) :
    pull (holo_val.comp hj) θ =
      c (a.sm.comp (g.holo.comp (holo_val.comp hj))) * pull hj a.theta :=
  ext fun _ _ _ hp => by
    rw [ev_pull _ _ hp, ev_c_mul, ev_pull _ _ hp]
    exact e.in_ev (hj.plot hp)

lemma vanish (e : a.Eff θ) (g : Gauge p r) {j : Z → X} (hj : Holo j)
    (h : ∀ z, a.w (p (j z)) = 0) : pull hj θ = 0 :=
  ext fun _ _ _ hp => by
    rw [ev_pull _ _ hp]
    exact e.zero_ev (a.isOpen.preimage g.holo.continuous) (hj.plot hp) (h _)

lemma ratio_plot {j k : Z → X} (hj : Holo j) (hk : Holo k)
    (h : p ∘ j = p ∘ k) :
    PSmooth (fun z : (p ∘ j) ⁻¹' a.s => r (j z) (k z)) := by
  let U := (p ∘ j) ⁻¹' a.s
  have jj : Holo (fun z : U => (⟨j z, z.property⟩ : p ⁻¹' a.s)) :=
    holo_subtype_iff.mpr (hj.comp holo_val)
  have kk : Holo (fun z : U => (⟨k z, show (p ∘ k) z ∈ a.s from (congrFun h z) ▸ z.property⟩ : p ⁻¹' a.s)) :=
    holo_subtype_iff.mpr (hk.comp holo_val)
  exact (a.potential.law jj kk (funext fun z => congrFun h z)).smooth

lemma ratio_cd (g : Gauge p r) {j k : Z → X} (hj : Holo j) (hk : Holo k)
    (h : p ∘ j = p ∘ k) {z} (hz : a.w (p (j z)) ≠ 0) :
    PSmoothAt (fun z => r (j z) (k z)) z := by
  rintro m q x rfl hp
  have hx : p (j (q x)) ∈ a.s := by_contra fun e => hz (a.zero _ e).eq_of_nhds
  obtain ⟨q', hq', e⟩ := restrict_plot ((p ∘ j) ⁻¹' a.s) hp
    (((g.holo.comp hj).plot hp).continuousAt (a.isOpen.mem_nhds hx))
  exact ((a.ratio_plot hj hk h).plot hq').congr_of_eventuallyEq
    (e.fun_comp fun z => r (j z) (k z))

lemma weighted (g : Gauge p r) (e : a.Eff θ)
    {j k : Z → X} (hj : Holo j) (hk : Holo k) (h : p ∘ j = p ∘ k)
    (hu : PSmooth (fun z => r (j z) (k z))) {q : V n → Z} {x} (hp : Plot q x) :
    (c hu * (pull hk θ - pull hj θ)).ev q x =
      a.w (p (j (q x))) • (d (c hu)).ev q x := by
  rw [ev_c_mul, ev_sub, ev_pull _ _ hp, ev_pull _ _ hp]
  by_cases hx : p (j (q x)) ∈ a.s
  swap
  · have hv : (p ∘ k) (q x) ∉ a.s := by rwa [← h]
    rw [e.out_ev (hj.plot hp) hx, e.out_ev (hk.plot hp) hv, (a.zero _ hx).eq_of_nhds]
    simp
  let U := (p ∘ j) ⁻¹' a.s
  obtain ⟨q', hp', eq⟩ := restrict_plot U hp
    (((g.holo.comp hj).plot hp).continuousAt (a.isOpen.mem_nhds hx))
  rw [θ.ev_congr (hk.plot hp) (eq.fun_comp k), θ.ev_congr (hj.plot hp) (eq.fun_comp j),
    (d (c hu)).ev_congr hp eq, eq.eq_of_nhds]
  let j' : U → (p ⁻¹' a.s) := fun z => ⟨j z, z.property⟩
  let k' : U → (p ⁻¹' a.s) :=
    fun z => ⟨k z, show (p ∘ k) z ∈ a.s from (congrFun h z) ▸ z.property⟩
  have hj' : Holo j' := holo_subtype_iff.mpr (hj.comp holo_val)
  have hk' : Holo k' := holo_subtype_iff.mpr (hk.comp holo_val)
  have hi : Holo (Subtype.val : U → Z) := holo_val
  have law : c (hu.comp hi) * (pull hk' a.theta - pull hj' a.theta) =
      d (c (hu.comp hi)) :=
    (a.potential.law hj' hk' (funext fun z => congrFun h z)).eq
  change _ • (θ.ev (Subtype.val ∘ k' ∘ q') x - θ.ev (Subtype.val ∘ j' ∘ q') x) = _
  rw [e.in_ev (hk'.plot hp'), e.in_ev (hj'.plot hp'), ← ev_pull hi _ hp',
    pull_d, pull_c, ← law, ev_c_mul, ev_sub, ev_pull _ _ hp', ev_pull _ _ hp']
  have hk : (a.w ∘ p) ((k' ∘ q') x) = (a.w ∘ p) ((j' ∘ q') x) :=
    congrArg a.w (congrFun h _).symm
  rw [hk, ← smul_sub]
  exact smul_comm _ _ _

theorem blend (g : Gauge p r) {t u : Form X}
    (ht : a.Eff t) (hu : b.Eff u) (hs : ∀ y, a.w y + b.w y = 1) :
    Potential p r (t + u) where
  degree := Submodule.add_mem _
    (ht.grade (a.isOpen.preimage g.holo.continuous) a.potential.degree)
    (hu.grade (b.isOpen.preimage g.holo.continuous) b.potential.degree)
  law {Z} _ _ {j k} hj hk h := by
    have sm : PSmooth (fun z => r (j z) (k z)) := by
      intro z
      by_cases hz : a.w (p (j z)) = 0
      · apply b.ratio_cd g hj hk h
        rw [show b.w (p (j z)) = 1 by simpa [hz] using hs (p (j z))]
        exact one_ne_zero
      exact a.ratio_cd g hj hk h hz
    refine ⟨sm, ext fun _ _ _ hp => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, mul_add, ev_add,
      a.weighted g ht hj hk h sm hp, b.weighted g hu hj hk h sm hp,
      ← add_smul, hs, one_smul]

end Layer

end OAI.AlgebraicGeometry.Langlands.Betti.L
