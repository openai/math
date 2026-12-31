module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Regular
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.RegularOn.KLinear


open OAI.Analysis.AsymptoticField SpatialIntegral
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

namespace BiotSavart.NearlyInternal

open Filter Set Metric Function
open scoped Topology FastCol

section
variable [Scale] {P X Y : Type}
variable [NormedAddCommGroup P] [NormedSpace 𝓡 P]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Support control in the space fibers extends to joint derivatives. -/
theorem support_cds_slice {f : P × X → Y} {p : P} {K : Set X} (hk : IsClosed K)
    (h : ∀ᶠ q in 𝓝 p, support (fun x => f (q, x)) ⊆ K)
    (vs : List (P × X)) :
    support (fun x => cds univ vs f (p, x)) ⊆ K := by
  intro x hx
  by_contra hn
  refine hx (cds_zero_near ?_ vs)
  filter_upwards [(continuous_fst.tendsto (p, x)).eventually h,
    continuous_snd.tendsto (p, x) (hk.isOpen_compl.mem_nhds hn)] with r hr hnot
  exact not_ne_iff.mp fun hne => hnot (hr hne)

end

section Operators

variable [Scale]

variable {X Y : Type}

/-- Spatial application of an operator in a parameter-dependent setting. -/
abbrev cSpatial {P : Type} (T : (AsymptoticVector3 → X) → AsymptoticVector3 → Y)
    (f : P × AsymptoticVector3 → X)
    (q : P × AsymptoticVector3) : Y :=
  T (fun y => f (q.1, y)) q.2

variable {E F : ℕ → Type} [Model X E] [Model Y F]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {P : Type} {G : ℕ → Type} [Model P G]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P]

namespace Conv

/-- A test for the spatial operators. -/
structure Test (f : AsymptoticVector3 → X) : Prop where
  reg : Regular f
  supp : BoundedSupport f

structure Family (S : Set P) (f : P × AsymptoticVector3 → X) : Prop where
  isOpen : IsOpen S
  reg : RegularOn f (S ×ˢ univ)
  supp : UniformSupportOn f S

end Conv

open Conv

structure COp (s : ℝ) (T : (AsymptoticVector3 → X) → AsymptoticVector3 → Y) : Prop where
  add' {f g} (hf : Test f) (hg : Test g) : T (f + g) = T f + T g
  smul' (a : 𝓡) {f} (hf : Test f) : T (a • f) = a • T f
  shift' (a) {f} (hf : Test f) (x) : T (fun y => f (a + y)) x = T f (a + x)
  ni {P : Type} {P₀} [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]
      [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P] {S : Set P} {f} (hf : Family S f) :
    NearlyInternalOn (cSpatial T f) (S ×ˢ univ)
  bound {f} (hf : Test f) {D} (hD : 0 < D) {c} (hc : support f ⊆ closedBall c D)
      {A} (hA : ∀ y, ‖f y‖ ≤ A) (x) (hx : s ≤ 3 ∨ c = x) : ‖T f x‖ ≤ D ^ s * A

variable {s : ℝ} {T : (AsymptoticVector3 → X) → AsymptoticVector3 → Y} {S : Set P}

namespace Conv

section
variable {f : P × AsymptoticVector3 → X}

omit E G [NormedAddCommGroup P] [NormedSpace 𝓡 P] [NormedSpace 𝓡 X] in
private theorem radius (hc : UniformSupportOn f S) (x : AsymptoticVector3) :
    ∃ D > 0, ∀ p ∈ S, support (fun y => f (p, y)) ⊆ closedBall x D := by
  obtain ⟨R, h⟩ := hc
  obtain ⟨D, hD, he⟩ := (isBounded_closedBall (x := 0) (r := R)).subset_closedBall_lt 0 x
  exact ⟨D, hD, fun p hp y hy => he (mem_closedBall_zero_iff.mpr
    (le_of_not_gt fun e => hy (h p hp y e)))⟩

theorem Family.test (hf : Family S f) {p} (hp : p ∈ S) : Test (fun y => f (p, y)) :=
  ⟨hf.reg.holdLeft hp, hf.supp.imp fun _ h => h p hp⟩

theorem Family.cds (hf : Family S f) (vs) : Family S (cds univ vs f) := by
  obtain ⟨D, _, h⟩ := radius hf.supp 0
  refine ⟨hf.isOpen, hf.reg.cds_univ (hf.isOpen.prod isOpen_univ) vs,
    D, fun p hp y hy => by_contra fun e => hy.not_ge (mem_closedBall_zero_iff.mp ?_)⟩
  exact support_cds_slice isClosed_closedBall ((hf.isOpen.eventually_mem hp).mono h) vs e

end

variable {f g : AsymptoticVector3 → X}

theorem test_of_support (hf : Regular f) {c D} (hc : support f ⊆ closedBall c D) : Test f :=
  ⟨hf, BoundedSupport.iff_isBounded.mpr (isBounded_closedBall.subset hc)⟩

variable [ModelVectorSpace X E]

theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.reg.add hg.reg, hf.supp.add hg.supp⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.reg.sub hg.reg, hf.supp.sub hg.supp⟩

end Conv

namespace COp

theorem zero (h : COp s T) : T 0 = 0 := by
  simpa using h.smul' 0 (f := fun _ => 0) ⟨RegularOn.const _, .zero⟩

theorem sub' [ModelVectorSpace X E] (h : COp s T) {f g} (hf : Test f) (hg : Test g) :
    T (f - g) = T f - T g := by
  rw [eq_sub_iff_add_eq, ← h.add' (hf.sub hg) hg, sub_add_cancel]

theorem add (h : COp s T) {f g} (hf : Regular f) (hg : Regular g)
    (hcf : BoundedSupport f) (hcg : BoundedSupport g) :
    T (f + g) = T f + T g :=
  h.add' ⟨hf, hcf⟩ ⟨hg, hcg⟩

theorem sub [ModelVectorSpace X E] (h : COp s T) {f g} (hf : Regular f) (hg : Regular g)
    (hcf : BoundedSupport f) (hcg : BoundedSupport g) :
    T (f - g) = T f - T g :=
  h.sub' ⟨hf, hcf⟩ ⟨hg, hcg⟩

theorem smul (h : COp s T) (a : 𝓡) {f} (hf : Regular f) (hc : BoundedSupport f) :
    T (a • f) = a • T f :=
  h.smul' a ⟨hf, hc⟩

theorem shift (h : COp s T) {f} (hf : Regular f) (hc : BoundedSupport f) (a x) :
    T (fun y => f (a + y)) x = T f (a + x) :=
  h.shift' a ⟨hf, hc⟩ x

theorem norm (h : COp s T) {f} (hf : Regular f) {D} (hD : 0 < D) {c}
    (hc : support f ⊆ closedBall c D) {A} (hA : ∀ y, ‖f y‖ ≤ A)
    (x) (hx : s ≤ 3 ∨ c = x) : ‖T f x‖ ≤ D ^ s * A :=
  h.bound (test_of_support hf hc) hD hc hA x hx

theorem contraction (h : COp 0 T) {f} (hf : Regular f) (hc : BoundedSupport f)
    {A} (hA : ∀ y, ‖f y‖ ≤ A) (x) : ‖T f x‖ ≤ A := by
  obtain ⟨_, hd, hs⟩ := hc.isBounded.subset_closedBall_lt 0 x
  simpa only [Real.rpow_zero, one_mul] using h.norm hf hd hs hA x (.inr rfl)

/-! ### Automatic regularity

A Taylor error of the output is just the operator applied to the
Taylor error of the input, by translation equivariance and linearity.
Linearization is uniform on a suitable K-set.
-/

section

variable [ModelVectorSpace P G] [ModelVectorSpace X E] {f : P × AsymptoticVector3 → X}

open scoped FastNormed in
private theorem remainder (h : COp s T) (hf : Family S f)
    (p : P × AsymptoticVector3) (hp : p.1 ∈ S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝[S ×ˢ univ] p,
      ‖cSpatial T f z - cSpatial T f p - cSpatial T
        (dirDerivWithin univ (z - p) f) p‖ ≤ ε * ‖z - p‖ := by
  obtain ⟨D, hD, supp⟩ := radius hf.supp p.2
  obtain ⟨K, hk, hsub⟩ := exists_kSet_superset
    (isBounded_closedBall (x := p.2) (r := D))
  have ho := hf.isOpen.prod (isOpen_univ (X := AsymptoticVector3))
  obtain ⟨δ, hδ, lin⟩ := hf.reg.klinear ho.uniqueDiffOn
    ((kSet_singleton (y := p.1)).prod hk)
    (prod_mono (singleton_subset_iff.mpr hp) (subset_univ _))
    (ε := ε / D ^ s) (by positivity)
  filter_upwards [StarLocal.of_isOpen ho p ⟨hp, trivial⟩, eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (lt_min hδ hD))] with z hz hz' hv
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hv
  let v := z - p
  let g₁ := fun y => f (z.1, v.2 + y)
  let g₂ := fun y => f (p.1, y)
  let g₃ := fun y => dirDerivWithin univ v f (p.1, y)
  have s₁ : support g₁ ⊆ closedBall p.2 D := by
    intro y hy
    have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
    apply (IsUltrametricDist.dist_triangle_max y (v.2 + y) p.2).trans
    refine max_le ?_ (supp _ hz'.1 hy)
    rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
    exact (le_max_right ‖v.1‖ _).trans hv.2.le
  have s₃ : support g₃ ⊆ closedBall p.2 D :=
    support_cds_slice isClosed_closedBall ((hf.isOpen.eventually_mem hp).mono supp) [v]
  have sr : support (g₁ - g₂ - g₃) ⊆ closedBall p.2 D :=
    (support_sub ..).trans (union_subset ((support_sub ..).trans (union_subset s₁ (supp _ hp))) s₃)
  have t₁ : Test g₁ := test_of_support ((hf.test hz'.1).reg.after (by fun_prop)) s₁
  have t₂ : Test g₂ := hf.test hp
  have t₃ : Test g₃ := (hf.cds [v]).test hp
  have hb y : ‖(g₁ - g₂ - g₃) y‖ ≤ ε / D ^ s * ‖v‖ := by
    by_cases hy : (g₁ - g₂ - g₃) y = 0
    · rw [hy, norm_zero]; positivity
    have l := lin (p.1, y) ⟨rfl, hsub (sr hy)⟩ (z.1, v.2 + y)
    -- Spell out coordinates for kernel replay performance.
    rw [dist_eq_norm, show (z.1, v.2 + y) - (p.1, y) = v from
      Prod.ext (Eq.refl (z.1 - p.1)) (add_sub_cancel_right v.2 y)] at l
    have hn := ho.mem_nhds (show (p.1, y) ∈ _ from ⟨hp, trivial⟩)
    rw [fderivWithin_of_mem_nhds hn, ← fderivWithin_univ] at l
    exact l hv.1 (fun t ht => ⟨(hz t ht).1, trivial⟩)
  have eq : T g₁ p.2 = cSpatial T f z := by
    simpa [cSpatial, g₁, v] using h.shift' v.2 (hf.test hz'.1) p.2
  have H := h.bound ((t₁.sub t₂).sub t₃) hD sr hb p.2 (.inr rfl)
  rwa [h.sub' (t₁.sub t₂) t₃, h.sub' t₁ t₂, Pi.sub_apply, Pi.sub_apply, eq, ← mul_assoc,
    mul_div_cancel₀ ε (by positivity : D ^ s ≠ 0)] at H

variable [FiniteDimensional 𝓡 P]

open scoped FastNormed in
private theorem diff (h : COp s T) (hf : Family S f)
    (p) (hp : p ∈ S ×ˢ univ) :
    DifferentiableWithinAt 𝓡 (cSpatial T f) (S ×ˢ univ) p ∧
    ∀ v, dirDerivWithin (S ×ˢ univ) v (cSpatial T f) p = cSpatial T (dirDerivWithin univ v f) p := by
  let g := fun v y => dirDerivWithin univ v f (p.1, y)
  have hg v : Test (g v) := (hf.cds [v]).test hp.1
  let L : P × AsymptoticVector3 →ₗ[𝓡] Y := {
    toFun := fun v => T (g v) p.2
    map_add' := fun v w => by
      rw [show g (v + w) = g v + g w from funext fun _ => map_add _ _ _, h.add' (hg v) (hg w)]
      rfl
    map_smul' := fun a v => by
      rw [show g (a • v) = a • g v from funext fun _ => map_smul _ _ _, h.smul' a (hg v)]
      rfl
  }
  have hL : HasFDerivWithinAt (cSpatial T f) L.toContinuousLinearMap (S ×ˢ univ) p := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    exact fun _ => h.remainder hf p hp.1
  refine ⟨hL.differentiableWithinAt, fun v => ?_⟩
  rw [dirDerivWithin, hL.fderivWithin ((hf.isOpen.prod isOpen_univ).uniqueDiffOn p hp)]
  rfl

private theorem commute_param (h : COp s T) (hf : Family S f) (vs) :
    EqOn (cds (S ×ˢ univ) vs (cSpatial T f)) (cSpatial T (cds univ vs f))
      (S ×ˢ univ) := by
  induction vs with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    intro p hp
    rw [cds, dirDerivWithin, fderivWithin_congr ih (ih hp)]
    exact (h.diff (hf.cds vs) p hp).2 v

variable [ModelVectorSpace Y F]

open scoped FastNormed in
private theorem regular_param (h : COp s T) (hf : Family S f) :
    RegularOn (cSpatial T f) (S ×ˢ univ) := by
  rw [regularOn_iff_cds (hf.isOpen.prod isOpen_univ).uniqueDiffOn]
  intro vs
  have hd : DifferentiableOn 𝓡 (cSpatial T (cds univ vs f)) (S ×ˢ univ) :=
    fun p hp => (h.diff (hf.cds vs) p hp).1
  have he := h.commute_param hf vs
  exact ⟨(h.ni (hf.cds vs)).congr he, hd.congr he⟩

theorem regularOn_open (h : COp s T) (hs : IsOpen S)
    (hf : RegularOn f (S ×ˢ univ)) (hc : UniformSupportOn f S) :
    RegularOn (cSpatial T f) (S ×ˢ univ) :=
  h.regular_param ⟨hs, hf, hc⟩

omit [ModelVectorSpace Y F] in
theorem cds_param_open (h : COp s T) (hs : IsOpen S)
    (hf : RegularOn f (S ×ˢ univ)) (hc : UniformSupportOn f S)
    (vs : List (P × AsymptoticVector3)) {p : P × AsymptoticVector3} (hp : p.1 ∈ S) :
    AsymptoticField.cds univ vs (cSpatial T f) p = cSpatial T (AsymptoticField.cds univ vs f) p := by
  rw [← cds_of_mem_nhds ((hs.prod isOpen_univ).mem_nhds (show p ∈ _ from ⟨hp, trivial⟩))]
  exact h.commute_param ⟨hs, hf, hc⟩ vs ⟨hp, trivial⟩

/-! ### Jet estimates & specializations -/

theorem dirDerivWithin_param (h : COp s T) (hs : IsOpen S)
    (hf : RegularOn f (S ×ˢ univ)) (hc : UniformSupportOn f S)
    {p} (hp : p ∈ S) (v) (x) :
    AsymptoticField.dirDerivWithin univ v (fun q => cSpatial T f (q, x)) p =
      T (fun y => AsymptoticField.dirDerivWithin univ v (fun q => f (q, y)) p) x := by
  have hm (y : AsymptoticVector3) : S ×ˢ univ ∈ 𝓝 (p, y) :=
    (hs.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩
  rw [((h.regularOn_open hs hf hc).regAt (hm x)).dirDerivWithin_left]
  refine (h.cds_param_open hs hf hc [(v, 0)] (p := (p, x)) hp).trans ?_
  exact congrFun (congrArg T (funext fun y => ((hf.regAt (hm y)).dirDerivWithin_left v).symm)) x

/-- Estimate the output jet by input jets. The support radius only
has to hold locally in parameter; the input jet estimate even only at
the parameter. -/
theorem cjet_param_of_support (h : COp s T) (hs : IsOpen S)
    (hf : RegularOn f (S ×ˢ univ)) (hc : UniformSupportOn f S)
    {p} (hp : p ∈ S)
    {R c} (hR : 0 < R)
    (hk : ∀ᶠ q in 𝓝 p, support (fun x => f (q, x)) ⊆ closedBall c R)
    {D A} (hj : ∀ x, JetBound D f (p, x) A)
    (x) (hx : s ≤ 3 ∨ c = x) :
    JetBound D (cSpatial T f) (p, x) (R ^ s * A) := by
  have ho := hs.prod (isOpen_univ (X := AsymptoticVector3))
  refine ⟨(h.regularOn_open hs hf hc).regAt (ho.mem_nhds ⟨hp, trivial⟩), fun vs hvs => ?_⟩
  rw [h.cds_param_open hs hf hc vs (p := (p, x)) hp]
  exact h.norm ((hf.cds_univ ho vs).holdLeft hp)
    hR (support_cds_slice isClosed_closedBall hk vs)
    (fun y => (hj y).bound vs hvs) x hx

theorem cjet_param (h : COp 0 T) (hs : IsOpen S)
    (hf : RegularOn f (S ×ˢ univ)) (hc : UniformSupportOn f S)
    {p} (hp : p ∈ S) {D} {A} (hj : ∀ x, JetBound D f (p, x) A)
    (x) : JetBound D (cSpatial T f) (p, x) A := by
  obtain ⟨D', hd, hd'⟩ := radius hc x
  simpa only [Real.rpow_zero, one_mul] using h.cjet_param_of_support hs hf hc hp hd
    ((hs.eventually_mem hp).mono hd') hj x (.inr rfl)

end

section

variable {f : AsymptoticVector3 → X}

private theorem constant (hf : Regular f) (hc : BoundedSupport f) :
    Family univ (fun p : 𝓡 × AsymptoticVector3 => f p.2) :=
  ⟨isOpen_univ, hf.after (by fun_prop), hc.imp fun _ hr _ _ => hr⟩

variable [ModelVectorSpace X E] [ModelVectorSpace Y F]

theorem reg (h : COp s T) (hf : Regular f) (hc : BoundedSupport f) : Regular (T f) :=
  (h.regular_param (constant hf hc)).holdLeft (mem_univ 0)

theorem cds (h : COp s T) (hf : Regular f) (hc : BoundedSupport f) (vs) :
    cds univ vs (T f) = T (cds univ vs f) := by
  have g := constant hf hc
  have hn (y : AsymptoticVector3) : univ ×ˢ univ ∈ 𝓝 ((0 : 𝓡), y) := by simp
  funext x
  refine (((h.regular_param g).regAt (hn x)).cds_right vs).trans ?_
  rw [h.cds_param_open g.isOpen g.reg g.supp _ trivial]
  exact congrFun (congrArg T (funext fun y => ((g.reg.regAt (hn y)).cds_right vs).symm)) x

theorem cd (h : COp s T) (hf : Regular f) (hc : BoundedSupport f) (v) :
    dirDerivWithin univ v (T f) = T (dirDerivWithin univ v f) :=
  h.cds hf hc [v]

end

/-! ### Combining operators -/

theorem derivative [ModelVectorSpace X E] [ModelVectorSpace Y F] (h : COp s T) (v)
    (hn : ∀ {f}, Regular f → BoundedSupport f → ∀ {A}, (∀ x, ‖f x‖ ≤ A) → ∀ x,
      ‖AsymptoticField.dirDerivWithin univ v (T f) x‖ ≤ A) :
    COp 0 (fun f => AsymptoticField.dirDerivWithin univ v (T f)) := by
  have hr {f} (hf : Test f) (x) : CDR (T f) univ x :=
    (h.reg hf.reg hf.supp).cdr uniqueDiffOn_univ trivial
  constructor
  · intro f g hf hg
    rw [h.add' hf hg]
    exact funext fun x => (hr hf x).dirDerivWithin_add (hr hg x) v
  · intro a f hf
    rw [h.smul' a hf]
    exact funext fun x => (hr hf x).dirDerivWithin_const_smul a v
  · intro a f hf x
    rw [funext (h.shift' a hf), AsymptoticField.dirDerivWithin,
      AsymptoticField.dirDerivWithin, fderivWithin_univ,
      fderivWithin_univ, fderiv_comp_add_left]
  · intro P G _ _ _ _ _ S f hf
    have ho := hf.isOpen.prod (isOpen_univ (X := AsymptoticVector3))
    have hg := h.regular_param hf
    refine (hg.cds_univ ho [(0, v)]).ni.congr fun p hp => ?_
    exact (hg.regAt (ho.mem_nhds hp)).dirDerivWithin_right v
  · intro f hf D _ c _ A hA x _
    rw [Real.rpow_zero, one_mul]
    exact hn hf.reg hf.supp hA x

theorem identity : COp 0 (fun f : AsymptoticVector3 → X => f) where
  add' _ _ := rfl
  smul' _ _ _ := rfl
  shift' _ _ _ _ := rfl
  ni hf := hf.reg.ni
  bound _ _ _ _ _ _ hA x _ := by simpa using hA x

variable {U : (AsymptoticVector3 → X) → AsymptoticVector3 → Y}

theorem plus [ModelVectorSpace Y F] (h : COp s T) (g : COp s U) :
    COp s (fun f x => T f x + U f x) where
  add' hf hg := by rw [h.add' hf hg, g.add' hf hg]; exact funext fun _ => add_add_add_comm ..
  smul' a _ hf := by rw [h.smul' a hf, g.smul' a hf]; exact funext fun _ => (smul_add ..).symm
  shift' a _ hf x := by rw [h.shift' a hf, g.shift' a hf]
  ni hf := (h.ni hf).add (g.ni hf)
  bound hf _ hd _ hc _ hA x hx := by
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact um_add (h.bound hf hd hc hA x hx) (g.bound hf hd hc hA x hx)

theorem minus [ModelVectorSpace Y F] (h : COp s T) (g : COp s U) :
    COp s (fun f x => T f x - U f x) := by
  simp_rw [sub_eq_add_neg]
  refine h.plus ?_
  constructor
  · intro _ _ hf hg; rw [g.add' hf hg]; exact funext fun _ => neg_add ..
  · intro a _ hf; rw [g.smul' a hf]; exact funext fun _ => (smul_neg ..).symm
  · intro a _ hf x; rw [g.shift' a hf]
  · exact fun hf => (g.ni hf).neg
  · intro _ hf _ hd _ hc _ hA x hx; rw [norm_neg]; exact g.bound hf hd hc hA x hx

end COp

variable {ι : Type} [Fintype ι]

theorem Conv.Test.proj {f : AsymptoticVector3 → ι → X} (hf : Test f) (i : ι) :
    Test (fun x => f x i) :=
  ⟨hf.reg.apply i, hf.supp.apply i⟩

theorem COp.proj (h : COp s T) (i : ι) :
    COp s (fun f : AsymptoticVector3 → ι → X => T (fun x => f x i)) where
  add' hf hg := h.add' (hf.proj i) (hg.proj i)
  smul' a _ hf := h.smul' a (hf.proj i)
  shift' a _ hf := h.shift' a (hf.proj i)
  ni hf := h.ni ⟨hf.isOpen, hf.reg.apply i, hf.supp.imp fun _ h p hp y hy =>
    congrFun (h p hp y hy) i⟩
  bound hf _ hd _ hc _ hA x hx := h.bound (hf.proj i) hd
    (fun _ hy => hc fun he => hy (congrFun he i))
    (fun y => (norm_le_pi_norm _ i).trans (hA y)) x hx

theorem COp.pi {T : (AsymptoticVector3 → X) → AsymptoticVector3 → ι → Y}
    (h : ∀ i, COp s (fun f x => T f x i)) :
    COp s T where
  add' hf hg := funext fun x => funext fun i => congrFun ((h i).add' hf hg) x
  smul' a _ hf := funext fun x => funext fun i => congrFun ((h i).smul' a hf) x
  shift' a _ hf x := funext fun i => (h i).shift' a hf x
  ni hf := NearlyInternalOn.pi (fun i => (h i).ni hf)
  bound hf _ hd _ hc _ hA x hx := by
    have ha := (norm_nonneg _).trans (hA 0)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (h i).bound hf hd hc hA x hx

end Operators

/-! ## Concrete kernel API -/

theorem cBs_apply [Scale] {𝕜 : Type} [RCLike 𝕜] (u : AsymptoticVector3 → Fin 3 → Col 𝕜) (x j) :
    cBs u x j = cPDNewton (j + 1) (fun y => u y (j + 2)) x -
      cPDNewton (j + 2) (fun y => u y (j + 1)) x := by
  fin_cases j <;> rfl

def IsCKernel (s : ℝ) (K : R3 → ℝ) : Prop :=
  ∃ C K', RieszBound s C K' ∧ K' 0 = K

namespace KernelAPI

/-- Kernel facts also for differentiated kernels of low or negative order.
Offsite uses any such kernel on the right-hand side. -/
class Scalar [Scale] (s : ℝ) (K : R3 → ℝ) : Prop where
  rep (h : IsCKernel s K)
      {x} (hx : x ≠ 0) {g : RepresentativeSequence R3} (hg : Represents (fun i => (g i).ofLp) x) :
    Represents (fun i => K (g i)) (cKernel K x)
  bound (h : IsCKernel s K) {x} (hx : x ≠ 0) :
    ‖cKernel K x‖ ≤ ‖x‖ ^ (s - 3)
  regOn (h : IsCKernel s K) : RegularOn (cKernel K) {0}ᶜ
  cd (h : IsCKernel s K) (i) {x} (hx : x ≠ 0) :
    dirDerivWithin univ (asymptoticUnitVec i)
      (cKernel K) x = cKernel (VectorCalculus.partialDeriv i K) x
  regular_tail (h : IsCKernel s K)
      {𝕜 : Type} [RCLike 𝕜] {f : AsymptoticVector3 → Col 𝕜}
        (hf : Regular f) {x} (hx : x ∉ tsupport f) :
    Regular (fun y => cKernel K (x - y) • f y)
  conv_off (h : IsCKernel s K) (hs : 0 < s)
      {𝕜 : Type} [RCLike 𝕜] {f : AsymptoticVector3 → Col 𝕜}
        (hf : NearlyInternal f) (hc : BoundedSupport f)
      {x} (hx : x ∉ tsupport f) :
    cKConv K f x = spaceIntegral (fun y => cKernel K (x - y) • f y)
  conv_off_cds (h : IsCKernel s K) (hs : 0 < s)
      {𝕜 : Type} [RCLike 𝕜] {f : AsymptoticVector3 → Col 𝕜} (hf : Regular f) (hc : BoundedSupport f)
      (is : List (Fin 3)) {x} (hx : x ∉ tsupport f) :
    cds univ (is.map asymptoticUnitVec) (cKConv K f) x =
      spaceIntegral (fun y => cKernel (iteratedPartialDeriv is K) (x - y) • f y)

end KernelAPI

namespace Conv

def SpatialRepVec [Scale] {𝕜 : Type} [RCLike 𝕜]
    (g : RepresentativeSequence (R3 → V 3 𝕜)) (f : AsymptoticVector3 → Fin 3 → Col 𝕜) : Prop :=
  RepOn (fun i x => (g i (WithLp.toLp 2 x)).ofLp) f univ

end Conv

namespace KernelAPI

open Conv

section
variable [Scale] (𝕜 : Type) [RCLike 𝕜]
local notation "Vec" => Fin 3 → Col 𝕜

/-- Free-space potentials and Leray projection, with `Conv` correspondence
for transfer back to real spaces. -/
class Newton : Prop where
  cNewton_op : COp 2 (cNewton (𝕜 := 𝕜))
  cPDNewton_op (i) : COp 1 (cPDNewton (𝕜 := 𝕜) i)
  cNewtonDiv_op : COp 1 (cNewtonDiv (𝕜 := 𝕜))
  cBs_op : COp 1 (cBs (𝕜 := 𝕜))
  cLeray_op : COp 0 (cLeray (𝕜 := 𝕜))
  cgrad_cNewtonDiv_op : COp 0 (fun f => cgrad univ (cNewtonDiv (𝕜 := 𝕜) f))
  dirDerivWithin_cBs_op (i) :
    COp 0 (fun f => dirDerivWithin univ (asymptoticUnitVec i) (cBs (𝕜 := 𝕜) f))
  dirDerivWithin_cPDNewton_op (i j) :
    COp 0 (fun f => dirDerivWithin univ (asymptoticUnitVec i) (cPDNewton (𝕜 := 𝕜) j f))

  clap_cNewton {f : AsymptoticVector3 → Col 𝕜} (hf : Regular f) (hc : BoundedSupport f) :
    clap univ (cNewton f) = -f
  cNewton_clap {f : AsymptoticVector3 → Col 𝕜} (hf : Regular f) (hc : BoundedSupport f) :
    cNewton (clap univ f) = -f
  dirDerivWithin_cNewton {f : AsymptoticVector3 → Col 𝕜}
    (hf : Regular f) (hc : BoundedSupport f) (i) :
    dirDerivWithin univ (asymptoticUnitVec i) (cNewton f) = cPDNewton i f
  cNewton_cdiv {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    cNewton (cdiv univ f) = cNewtonDiv f
  cNewton_ccurl {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) (i) :
    cNewton (fun y => ccurl univ f y i) = (fun x => cBs f x i)
  ccurl_cNewton {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    ccurl univ (fun x i => cNewton (fun y => f y i) x) = cBs f
  cdiv_cBs {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    cdiv univ (cBs f) = 0
  ccurl_cBs {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    ccurl univ (cBs f) = cLeray f
  cBs_ccurl {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    cBs (ccurl univ f) = cLeray f
  cdiv_cLeray {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    cdiv univ (cLeray f) = 0
  ccurl_cLeray {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f) :
    ccurl univ (cLeray f) = ccurl univ f
  cLeray_of_cdiv_zero {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f)
      (hd : cdiv univ f = 0) : cLeray f = f
  cLeray_cgrad {f : AsymptoticVector3 → Col 𝕜} (hf : Regular f) (hc : BoundedSupport f) :
    cLeray (cgrad univ f) = 0

  niOn_cBs {P : Type} {P₀} [Model P P₀] {S : Set P}
      {f : P × AsymptoticVector3 → Vec}
        (hf : NearlyInternalOn f (S ×ˢ univ)) (hc : UniformSupportOn f S) :
    NearlyInternalOn (cSpatial cBs f) (S ×ˢ univ)

  cLeray_off {f : AsymptoticVector3 → Vec} (hf : Regular f) (hc : BoundedSupport f)
      {x} (hx : x ∉ tsupport f) (i) :
    cLeray f x i = ∑ j : Fin 3, spaceIntegral
      (fun y => cKernel (partialDeriv i (partialDeriv j (newtonKernel 0))) (x - y) • f y j)
  cLeray_decay {f : AsymptoticVector3 → Vec} (hf : Regular f)
      {D} (hD : 0 < D) {c} (hc : support f ⊆ closedBall c D)
      {A} (hA : ∀ y, ‖f y‖ ≤ A) {x} (hx : D < dist x c) :
    ‖cLeray f x‖ ≤ D ^ 3 * A / (dist x c) ^ 3
  cBs_decay {f : AsymptoticVector3 → Vec} (hf : Regular f)
      {D} (hD : 0 < D) {c} (hc : support f ⊆ closedBall c D)
      {A} (hA : ∀ y, ‖f y‖ ≤ A) {x} (hx : D < dist x c) :
    ‖cBs f x‖ ≤ D ^ 3 * A / (dist x c) ^ 2
  cPDNewton_decay {f : AsymptoticVector3 → Col 𝕜} (hf : Regular f)
      {D} (hD : 0 < D) {c} (hc : support f ⊆ closedBall c D)
      {A} (hA : ∀ y, ‖f y‖ ≤ A) {x} (hx : D < dist x c) (i) :
    ‖cPDNewton i f x‖ ≤ D ^ 3 * A / (dist x c) ^ 2
  cNewtonDiv_decay {f : AsymptoticVector3 → Vec} (hf : Regular f)
      {D} (hD : 0 < D) {c} (hc : support f ⊆ closedBall c D)
      {A} (hA : ∀ y, ‖f y‖ ≤ A) {x} (hx : D < dist x c) :
    ‖cNewtonDiv f x‖ ≤ D ^ 3 * A / (dist x c) ^ 2

  cNewton_rep {g : RepresentativeSequence (R3 → 𝕜)} {f} (hf : SpatialRep g f)
      (hc : PolySupport g) (hg : Ev i, Continuous (g i)) :
    SpatialRep (fun i => newtonianPotential 0 (g i)) (cNewton f)
  cBs_rep {g : RepresentativeSequence (R3 → V 3 𝕜)} {f} (hf : SpatialRepVec g f)
      (hc : PolySupport g) (hg : Ev i, Continuous (g i)) :
    SpatialRepVec (fun i => biotSavart 0 (g i)) (cBs f)
  /-- The curl need not be a representative; only a polynomial bound is needed. -/
  cLeray_rep {g : RepresentativeSequence (R3 → V 3 𝕜)} {f} (hf : Regular f)
      (hrep : SpatialRepVec g f) (hc : PolySupport g)
      (hg : Ev i, ContDiff ℝ 1 (g i))
      (hcurl : ∃ a, Ev i, ∀ x, ‖curl (g i) x‖ ≤ scalePower a i) :
    SpatialRepVec (fun i => biotSavart 0 (curl (g i))) (cLeray f)

end
end KernelAPI

class ColKernelTheory : Prop where
  scalar [Scale] (s K) : KernelAPI.Scalar s K
  newtonianPotential [Scale] (𝕜 : Type) [RCLike 𝕜] : KernelAPI.Newton 𝕜
  newtonianPotential_isCKernel : IsCKernel 2 (newtonKernel 0)
  iteratedPartialDeriv {s K} (h : IsCKernel s K) (is) :
    IsCKernel (s - (is.length : ℝ)) (iteratedPartialDeriv is K)

attribute [instance] ColKernelTheory.scalar ColKernelTheory.newtonianPotential

namespace IsCKernel
export ColKernelTheory (iteratedPartialDeriv)

theorem partialDeriv [ColKernelTheory] {s K} (h : IsCKernel s K)
    (i) : IsCKernel (s - 1) (partialDeriv i K) := by
  simpa [VectorCalculus.iteratedPartialDeriv] using h.iteratedPartialDeriv [i]

export KernelAPI.Scalar (rep bound regOn cd regular_tail conv_off conv_off_cds)
end IsCKernel

export ColKernelTheory (newtonianPotential_isCKernel)
export KernelAPI.Newton (cNewton_op cPDNewton_op cNewtonDiv_op cBs_op cLeray_op
  cgrad_cNewtonDiv_op dirDerivWithin_cBs_op dirDerivWithin_cPDNewton_op
  clap_cNewton cNewton_clap dirDerivWithin_cNewton cNewton_cdiv cNewton_ccurl ccurl_cNewton
  cdiv_cBs ccurl_cBs cBs_ccurl cdiv_cLeray ccurl_cLeray cLeray_of_cdiv_zero cLeray_cgrad
  niOn_cBs cLeray_off cLeray_decay cBs_decay cPDNewton_decay cNewtonDiv_decay
  cNewton_rep cBs_rep cLeray_rep)

/-! ### Sup estimates for the Biot–Savart operator -/

open scoped Matrix.Norms.Elementwise

variable [Scale] [ColKernelTheory] {ω : AsymptoticVector3 → AsymptoticVector3} {B : ℝ}

theorem cBs_le (r : Regular ω) {R : ℝ} (hR : 0 < R) {c}
    (s : Function.support ω ⊆ closedBall c R) (b : ∀ y, ‖ω y‖ ≤ B) (x) :
    ‖cBs ω x‖ ≤ R * B := by
  simpa only [Real.rpow_one] using cBs_op.norm r hR s b x (.inl (by norm_num))

theorem cBs_le_unit (r : Regular ω) {c}
    (s : Function.support ω ⊆ closedBall c 1) (b : ∀ y, ‖ω y‖ ≤ B) (x) :
    ‖cBs ω x‖ ≤ B :=
  (cBs_le r zero_lt_one s b x).trans_eq (one_mul _)

theorem jacobianWithin_cBs_le (r : Regular ω) (s : BoundedSupport ω)
    (b : ∀ y, ‖ω y‖ ≤ B) (x) :
    ‖jacobianWithin univ (cBs ω) x‖ ≤ B := by
  refine (Matrix.norm_le_iff ((norm_nonneg _).trans (b x))).mpr fun i j => ?_
  change ‖dirDerivWithin univ (asymptoticUnitVec j) (cBs ω) x i‖ ≤ B
  exact (norm_le_pi_norm _ i).trans ((dirDerivWithin_cBs_op j).contraction r s b x)

end BiotSavart.NearlyInternal

end

end OAI.Analysis.PotentialTheory
