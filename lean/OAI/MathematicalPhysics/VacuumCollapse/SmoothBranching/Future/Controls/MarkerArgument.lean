module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Controls.Tracking
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.CompactConvergence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Avoidance

/-!
# From packet tests to marker separation

Abstract part of the transversality argument distinguishing local smooth
futures. Compare An2, An3. We use quantitative slopes instead of full
differentiability in controls. Approximate linear modes on the common
experiment produce these slopes via stability of solutions (`Tracking`).
Then a Baire argument gives separation.

Main result: `Controls.Tracking.Observable.attain`. The mode condition
is local in the base solution and marker phase point
(event/velocity/axis): given a target marker increment, get modes giving
exactly that linearized increment and linearized residual tending to
zero. Uniformity to vary the base-point by a little, with an approximate
slope bound in place of the exact increment, comes *out* of this argument,
not from uniformity of the construction of modes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Controls

set_option autoImplicit false

noncomputable section

open Filter Set Topology TopologicalSpace
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Topologizing the controls -/

open SmoothBranching.Extensions

variable {C : Controls E}

public structure Space (C : Controls E) where
  val : V 3 → E
  allowed : C.Allowed val

namespace Space

-- Transport just the algebraic structure, keeping the type distinct
-- because we put a different topology on it.

@[expose] public def asSubmodule (C : Controls E) : Submodule ℝ (V 3 → E) where
  carrier := {x | C.Allowed x}
  zero_mem' := C.allowed C.small_zero
  add_mem' := C.add_allowed
  smul_mem' t _ := C.smul_allowed t

@[expose] public def equiv (C : Controls E) : C.Space ≃ asSubmodule C where
  toFun x := ⟨x.val, x.allowed⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance : AddCommGroup C.Space := (equiv C).addCommGroup
public instance : Module ℝ C.Space := (equiv C).addEquiv.module ℝ

@[simp] public lemma val_zero : (0 : C.Space).val = 0 := rfl

@[simp] public lemma val_sub (x y : C.Space) : (x - y).val = x.val - y.val := rfl

@[simp] public lemma val_add (x y : C.Space) : (x + y).val = x.val + y.val := rfl

@[simp] public lemma val_smul (t : ℝ) (x : C.Space) : (t • x).val = t • x.val := rfl

section Jets

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type} {l : Filter ι} {f : ι → X → E}

def jetsOf {g : X → E} (hg : ContDiff ℝ ∞ g) (k : ℕ) : C(X, X [×k]→L[ℝ] E) :=
  ⟨iteratedFDeriv ℝ k g, hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩

variable [LocallyCompactSpace X]

lemma tendsto_jets (hf : ∀ i, ContDiff ℝ ∞ (f i)) {g : X → E} (hg : ContDiff ℝ ∞ g) :
    Tendsto (fun i => jetsOf (hf i)) l (𝓝 (jetsOf hg)) ↔ TendsCOn ∞ l f g univ := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h x _
    exact ⟨hg.contDiffAt,
      fun hk _ => .of_forall fun z => ((hf z.1).of_le hk).contDiffAt,
      fun k _ => ((h k).comp tendsto_fst).eval tendsto_snd⟩
  · intro h k
    refine ContinuousMap.tendsto_nhds_compactOpen.mpr fun K hK U hU hm => ?_
    have he : ∀ᶠ z in l ×ˢ 𝓝ˢ K, iteratedFDeriv ℝ k (f z.1) z.2 ∈ U :=
      hK.mem_prod_nhdsSet_of_forall fun x hx =>
        (h x trivial).tendsto_jet k (WithTop.coe_le_coe.mpr le_top) (hU.mem_nhds (hm hx))
    exact he.curry.mono fun _ hi _ hx => hi.self_of_nhdsSet _ hx

-- Jet space is closed among tuples of continuous functions.

lemma jets_limit [l.NeBot] (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {p : ∀ k : ℕ, C(X, X [×k]→L[ℝ] E)}
    (ht : Tendsto (fun i => jetsOf (hf i)) l (𝓝 p)) :
    ∃ (g : X → E) (hg : ContDiff ℝ ∞ g), jetsOf hg = p := by
  rw [tendsto_pi_nhds] at ht
  let g (x) := (p 0 x).curry0
  have h : HasFTaylorSeriesUpTo ∞ g (𝕜 := ℝ) (fun x k => p k x) := by
    refine ⟨fun _ => rfl, ?_, fun k _ => (p k).continuous⟩
    intro k hk x
    let cur := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin k.succ => X) E
    let c : C(_, _) := ⟨cur, cur.continuous⟩
    have hc := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((c.continuous_postcomp.tendsto _).comp (ht k.succ))
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun i => jetsOf (hf i) k)
      isOpen_univ hc.tendstoLocallyUniformlyOn
      (fun i y _ => (hf i).ftaylorSeries.fderiv k hk y)
      (fun y _ => (ht k).eval tendsto_const_nhds) (mem_univ x)
  refine ⟨g, h.contDiff, funext fun k => ContinuousMap.ext fun x => ?_⟩
  exact (h.eq_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top) x).symm

end Jets

def jets (x : C.Space) := jetsOf (C.smooth x.allowed)

@[no_expose] public instance : TopologicalSpace C.Space := .induced jets inferInstance

lemma inducing : IsInducing (jets (C := C)) := ⟨rfl⟩

public lemma tendsto_iff {ι : Type} {l : Filter ι} {f : ι → C.Space} {x : C.Space} :
    Tendsto f l (𝓝 x) ↔ TendsCOn ∞ l (fun i => (f i).val) x.val univ :=
  inducing.tendsto_nhds_iff.trans
    (tendsto_jets (fun i => C.smooth (f i).allowed) (C.smooth x.allowed))

lemma closedEmbedding : IsClosedEmbedding (jets (C := C)) := by
  refine ⟨⟨inducing, ?_⟩, isClosed_of_closure_subset ?_⟩
  · rintro x y h
    suffices x.val = y.val by cases x; cases y; congr
    have hz (z : C.Space) (a) : (z.jets 0 a).curry0 = z.val a :=
      (C.smooth z.allowed).ftaylorSeries.zero_eq a
    exact funext fun a => by rw [← hz, ← hz y, h]
  · intro p hp
    let l := comap (jets (C := C)) (𝓝 p)
    have : l.NeBot := by
      refine comap_neBot fun t ht => ?_
      obtain ⟨_, ht', x, rfl⟩ := mem_closure_iff_nhds.mp hp t ht
      exact ⟨x, ht'⟩
    have hj : Tendsto jets l (𝓝 p) := tendsto_comap
    have hf := fun x : C.Space => C.smooth x.allowed
    obtain ⟨g, hg, he⟩ := jets_limit hf hj
    rw [← he] at hj
    have ha := C.closed (.of_forall fun x => x.allowed) ((tendsto_jets hf hg).mp hj)
    exact ⟨⟨g, ha⟩, he⟩

public instance [CompleteSpace E] : IsCompletelyMetrizableSpace C.Space := by
  have (k : ℕ) : IsCompletelyMetrizableSpace C(V 3, V 3 [×k]→L[ℝ] E) :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
      (X := C(V 3, V 3 [×k]→L[ℝ] E))
  exact closedEmbedding.IsCompletelyMetrizableSpace

public instance : ContinuousAdd C.Space := by
  refine ⟨continuous_iff_continuousAt.mpr fun z => tendsto_iff.mpr fun p hp => ?_⟩
  have h₁ := tendsto_iff.mp (continuous_fst.tendsto z) p hp
  have h₂ := tendsto_iff.mp (continuous_snd.tendsto z) p hp
  exact (h₁.prodMk h₂).andThen (contDiffAt_fst.add contDiffAt_snd).tendsCAt

public instance : ContinuousSMul ℝ C.Space := by
  refine ⟨continuous_iff_continuousAt.mpr fun z => tendsto_iff.mpr fun p hp => ?_⟩
  have h := tendsto_iff.mp (continuous_snd.tendsto z) p hp
  exact ((tendsCAt_const (continuous_fst.tendsto z)).prodMk h).andThen
    (contDiffAt_fst.smul contDiffAt_snd).tendsCAt

public instance : IsTopologicalAddGroup C.Space where
  continuous_neg := by
    simpa using (show Continuous (fun x : C.Space => (-1 : ℝ) • x) by fun_prop)

end Space

-- The open set actually used in the Baire argument.

@[expose] public def inner (C : Controls E) : Set C.Space := interior {x | C.Small x.val}

public lemma inner_open : IsOpen C.inner := isOpen_interior

public lemma zero_mem_inner : 0 ∈ C.inner :=
  mem_interior_iff_mem_nhds.mpr (C.eventually_small (.of_forall Space.allowed)
    (Space.tendsto_iff.mp (tendsto_id (x := 𝓝 (0 : C.Space)))))

public lemma inner_nonempty : C.inner.Nonempty := ⟨0, zero_mem_inner⟩

public lemma inner_small {x : C.Space} (hx : x ∈ C.inner) : C.Small x.val :=
  show x ∈ {y : C.Space | C.Small y.val} from interior_subset hx

public lemma near_small {ι : Type} {l : Filter ι} {x : C.Space} (hx : x ∈ C.inner)
    {u : ι → C.Space} (hu : Tendsto u l (𝓝 x)) :
    ∀ᶠ i in l, C.Small (u i).val :=
  (hu.eventually (eventually_mem_set.mpr (inner_open.mem_nhds hx))).mono fun _ => inner_small

namespace Tracking
open Future.Extensions

variable {G B P : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ω : Set (V 4)}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

public lemma tends_g (T : C.Tracking Ω G B) {ι : Type} {l : Filter ι} {x : C.Space}
    (hx : x ∈ C.inner) {u : ι → C.Space} (hu : Tendsto u l (𝓝 x)) :
    TendsCOn ∞ l (fun i => T.g (u i).val) (T.g x.val) Ω :=
  T.continuous_g (inner_small hx) (near_small hx hu) (Space.tendsto_iff.mp hu)

/-! ## Linear approximate modes as tests -/

/-- A perturbation `h` at solution `g x` with linearized residual `r`. -/
public structure Mode (T : C.Tracking Ω G B) (x : V 3 → E) (K : Set (V 4))
    (h : V 4 → G) (r : V 4 → B) : Prop where
  smooth : ContDiffOn ℝ ∞ h Ω
  test : T.Test K h
  slope {ι : Type} {l : Filter ι} {f : ι → V 4 → G} {t : ι → ℝ} :
    TendsCOn ∞ l f (T.g x) Ω →
    Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) →
    TendsCOn ∞ l (fun i => (t i)⁻¹ • (T.R (f i + t i • h) - T.R (f i))) r Ω

/-- Regularity of the marker at a fixed control and phase. -/
public structure Observable (T : C.Tracking Ω G B) (x : C.Space) (p : P)
    (J : (V 4 → G) → P → Y)
    (dJ : (V 4 → G) → Y) : Prop where
  open_region : IsOpen Ω
  reg {ι : Type} {l : Filter ι} {f : ι → V 4 → G} :
    TendsCOn ∞ l f (T.g x.val) Ω →
    TendsCAt 1 l (fun i => J (f i)) (J (T.g x.val)) p
  slope {ι : Type} {l : Filter ι} {f h : ι → V 4 → G}
      {h₀} {q : ι → P} {t : ι → ℝ} :
    TendsCOn ∞ l f (T.g x.val) Ω → TendsCOn ∞ l h h₀ Ω →
    Tendsto q l (𝓝 p) → Tendsto t l (𝓝 0) → (∀ᶠ i in l, t i ≠ 0) →
    Tendsto (fun i => (t i)⁻¹ • (J (f i + t i • h i) (q i) - J (f i) (q i)))
      l (𝓝 (dJ h₀))

variable {T : C.Tracking Ω G B}
  {J : (V 4 → G) → P → Y}
  {dJ : (V 4 → G) → Y}

variable {x : C.Space} {p : P}
variable {κ : Type} {m : Filter κ} {u : κ → C.Space} {q : κ → P} {t : κ → ℝ}
  {K : Set (V 4)}

lemma mode_data (hx : x ∈ C.inner)
    (hu : Tendsto u m (𝓝 x)) (ht : Tendsto t m (𝓝 0)) (hn : ∀ᶠ j in m, t j ≠ 0)
    {h} (hh : T.Test K h) {w : C.Space} (hw : w.val = T.dD (T.g x.val) h) :
    TendsCOn ∞ m
      (fun j => (t j)⁻¹ • (T.D (T.g (u j).val + t j • h) - T.D (T.g (u j).val) -
        ((u j + t j • w).val - (u j).val))) 0 univ := by
  intro z hz
  have hd := T.dD_slope (inner_small hx) (near_small hx hu) (Space.tendsto_iff.mp hu) ht hn hh z hz
  rw [← hw] at hd
  have hsub := (hd.prodMk hd.contDiffAt.tendsCAt).andThen
    (contDiffAt_fst.sub contDiffAt_snd).tendsCAt
  refine hsub.congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually hn]
    rintro ⟨j, a⟩ hj
    dsimp only at hj ⊢
    rw [Space.val_add, Space.val_smul, add_sub_cancel_left,
      smul_sub (t j)⁻¹ _ (t j • w.val), inv_smul_smul₀ hj]
    rfl
  · exact Eventually.of_forall fun _ => sub_self _

/-- Inner limit: probe one mode at a time, starting also at neighboring controls.
Outer limit: mode residual tends to zero. The combined filter then tracks even
though individual modes needn't be exact. -/
public lemma track_modes (ho : IsOpen Ω) (hx : x ∈ C.inner)
    (hu : Tendsto u m (𝓝 x))
    (ht : Tendsto t m (𝓝 0)) (hn : ∀ᶠ j in m, t j ≠ 0)
    {ι : Type} {l : Filter ι} {h : ι → V 4 → G} {r : ι → V 4 → B}
    (hh : ∀ i, T.Mode x.val K (h i) (r i))
    (hr : TendsCOn ∞ l r 0 Ω)
    {w : ι → C.Space} (hw : ∀ i, (w i).val = T.dD (T.g x.val) (h i)) :
    let f (z : ι × κ) := T.g (u z.2).val + t z.2 • h z.1
    let v (z : ι × κ) := u z.2 + t z.2 • w z.1
    Tendsto v (l.curry m) (𝓝 x) ∧
    TendsCOn ∞ (l.curry m) f (T.g x.val) Ω ∧
    TendsCOn ∞ (l.curry m) (fun z => (t z.2)⁻¹ • (T.g (v z).val - f z)) 0 Ω := by
  intro f v
  have hg := T.tends_g hx hu
  have hv : Tendsto v (l.curry m) (𝓝 x) := by
    refine tendsto_const_nhds.curry_nhds (.of_forall fun i => ?_)
    simpa using hu.add (ht.smul_const (w i))
  have hh' (i) : TendsCOn ∞ m (fun _ => h i) (h i) Ω :=
    fun _ hz => ((hh i).smooth.contDiffAt (ho.mem_nhds hz)).tendsCAt
  have hf : TendsCOn ∞ (l.curry m) f (T.g x.val) Ω := by
    have hconst : TendsCOn ∞ l (fun _ => T.g x.val) (T.g x.val) Ω :=
      fun z hz => (hg z hz).contDiffAt.tendsCAt
    refine hconst.curry ho (.of_forall fun i z hz => ?_)
    have hprod := (hg z hz).prodMk ((tendsCAt_const ht).prodMk (hh' i z hz))
    have := hprod.andThen
      (contDiffAt_fst.add (contDiffAt_snd.fst.smul contDiffAt_snd.snd)).tendsCAt
    change TendsCAt _ _ _ (T.g x.val + (0 : ℝ) • h i) _ at this
    rw [zero_smul, add_zero] at this
    exact this
  have hπ : Tendsto Prod.snd (l.curry m) m := tendsto_snd.mono_left curry_le_prod
  -- Track v against f. The data error is o(t) in the inner filter
  -- by construction of v; the residual condition uses both filters.
  have he : TendsCOn ∞ (l.curry m)
      (fun z => (t z.2)⁻¹ • (T.g (v z).val - f z)) 0 Ω := by
    have hu' := hu.comp hπ
    refine T.track (K := K) (inner_small hx) (near_small hx hu') (Space.tendsto_iff.mp hu')
      (near_small hx hv) (Space.tendsto_iff.mp hv)
      (ht.comp hπ) (hπ.eventually hn)
      (.of_forall fun z => ⟨_, (hh z.1).test, rfl⟩)
      hf ?_ ?_
    · exact hr.curry ho (.of_forall fun i => (hh i).slope hg ht hn)
    · have hconst : TendsCOn ∞ l (fun _ => (0 : V 3 → E)) 0 univ :=
        fun _ _ => contDiffAt_const.tendsCAt
      refine hconst.curry isOpen_univ (.of_forall fun i => ?_)
      have hdata := mode_data (w := w i) hx hu ht hn (hh i).test (hw i)
      exact hdata
  exact ⟨hv, hf, he⟩

namespace Observable

variable (M : T.Observable x p J dJ)

include M in
/-- The marker respects smooth `o(t')` errors. -/
lemma respects
    {ι : Type} {l : Filter ι} {f g : ι → V 4 → G} {t' : ι → ℝ} {q' : ι → P}
    (hq : Tendsto q' l (𝓝 p)) (ht : Tendsto t' l (𝓝 0)) (hn : ∀ᶠ i in l, t' i ≠ 0)
    (hf : TendsCOn ∞ l f (T.g x.val) Ω)
    (he : TendsCOn ∞ l (fun i => (t' i)⁻¹ • (g i - f i)) 0 Ω) :
    Tendsto (fun i => (t' i)⁻¹ • (J (g i) (q' i) - J (f i) (q' i))) l (𝓝 0) := by
  have hz : TendsCOn ∞ l (fun _ => (0 : V 4 → G)) 0 Ω :=
    fun _ _ => contDiffAt_const.tendsCAt
  have h := (M.slope hf he hq ht hn).sub
    (M.slope hf hz hq ht hn)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [hn] with i hi
  simp [hi]

include M in
/-- Transfer approximate surjectivity to solution markers. -/
public lemma mode_transfer (hx : x ∈ C.inner)
    (hu : Tendsto u m (𝓝 x)) (hq : Tendsto q m (𝓝 p))
    (ht : Tendsto t m (𝓝 0)) (hn : ∀ᶠ j in m, t j ≠ 0)
    {y : Y} {ι : Type} {l : Filter ι} {h : ι → V 4 → G} {r : ι → V 4 → B}
    (hh : ∀ i, T.Mode x.val K (h i) (r i))
    (hj : ∀ i, dJ (h i) = y)
    (hr : TendsCOn ∞ l r 0 Ω)
    {w : ι → C.Space} (hw : ∀ i, (w i).val = T.dD (T.g x.val) (h i)) :
    Tendsto (fun z => (t z.2)⁻¹ •
      (J (T.g (u z.2 + t z.2 • w z.1).val) (q z.2) - J (T.g (u z.2).val) (q z.2)))
      (l.curry m) (𝓝 y) := by
  let f (z : ι × κ) := T.g (u z.2).val + t z.2 • h z.1
  have hg := T.tends_g hx hu
  obtain ⟨-, hf, he⟩ := track_modes M.open_region hx hu ht hn hh hr hw
  have hh' (i) : TendsCOn ∞ m (fun _ => h i) (h i) Ω :=
    fun _ hz => ((hh i).smooth.contDiffAt (M.open_region.mem_nhds hz)).tendsCAt
  have hπ : Tendsto Prod.snd (l.curry m) m := tendsto_snd.mono_left curry_le_prod
  -- Thus the true solution marker at v agrees with the marker of f
  -- to first order. The latter already has the desired slope, again
  -- in the inner filter.
  have h₁ := M.respects (hq.comp hπ) (ht.comp hπ) (hπ.eventually hn) hf he
  have h₂ : Tendsto (fun z => (t z.2)⁻¹ •
      (J (f z) (q z.2) - J (T.g (u z.2).val) (q z.2))) (l.curry m) (𝓝 y) := by
    refine tendsto_const_nhds.curry_nhds (.of_forall fun i => ?_)
    exact hj i ▸ M.slope hg (hh' i) hq ht hn
  simpa only [f, Function.comp_apply, zero_add, ← smul_add, sub_add_sub_cancel] using h₁.add h₂

include M in
public theorem attain (hx : x ∈ C.inner)
    {y : Y} {ι : Type} {l : Filter ι} [l.NeBot] {h : ι → V 4 → G} {r : ι → V 4 → B}
    (hh : ∀ i, T.Mode x.val K (h i) (r i))
    (hj : ∀ i, dJ (h i) = y)
    (hr : TendsCOn ∞ l r 0 Ω) :
    Attain (vertical C.Space P) (fun z => J (T.g z.1.val) z.2) (x, p) y := by
  let w (i) : C.Space := ⟨_, T.dD_allowed (inner_small hx) (hh i).test⟩
  have hz : Tendsto Prod.fst (𝓝 (x, p) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 (x, p)) := tendsto_fst
  have ht := M.mode_transfer hx hz.fst_nhds hz.snd_nhds
    (tendsto_snd.mono_right nhdsWithin_le_nhds) (tendsto_snd.eventually self_mem_nhdsWithin)
    hh hj hr (w := w) (fun _ => rfl)
  intro U hU
  obtain ⟨i, hi⟩ := (eventually_curry_iff.mp (ht.eventually (eventually_mem_set.mpr hU))).exists
  refine ⟨(w i, 0), rfl, ?_⟩
  simpa using hi

end Observable

public lemma track_small (hzero : T.Test K 0) (hx : x ∈ C.inner)
    {v : κ → C.Space}
    (hu : Tendsto u m (𝓝 x)) (hv : Tendsto v m (𝓝 x))
    (ht : Tendsto t m (𝓝 0)) (hn : ∀ᶠ j in m, t j ≠ 0)
    (hs : Tendsto (fun j => (t j)⁻¹ • (v j - u j)) m (𝓝 0)) :
    TendsCOn ∞ m
      (fun j => (t j)⁻¹ • (T.g (v j).val - T.g (u j).val)) 0 Ω := by
  refine T.track (inner_small hx) (near_small hx hu) (Space.tendsto_iff.mp hu)
    (near_small hx hv) (Space.tendsto_iff.mp hv) ht hn
    (.of_forall fun _ => ⟨_, hzero, by simp⟩) (T.tends_g hx hu) ?_ ?_
  · simp only [sub_self, smul_zero]
    exact fun _ _ => contDiffAt_const.tendsCAt
  · have h : Tendsto (fun j => (t j)⁻¹ • (u j - v j)) m (𝓝 0) := by
      simpa [← smul_neg] using hs.neg
    simpa using Space.tendsto_iff.mp h

public lemma Observable.stable (M : T.Observable x p J dJ) (hzero : T.Test K 0)
    (hx : x ∈ C.inner) :
    StableAt (fun z => J (T.g z.1.val) z.2) (x, p) where
  continuousAt := by
    have h := (M.reg (T.tends_g hx tendsto_id)).tendsto
    rwa [ContinuousAt, nhds_prod_eq]
  sec hu hv ht hn hs := by
    have hf := T.tends_g hx hu.fst_nhds
    have h₁ := M.respects hv.snd_nhds ht hn hf
      (track_small hzero hx hu.fst_nhds hv.fst_nhds ht hn hs.fst_nhds)
    have h₂ := (M.reg hf).tendsto_smul_sub (v := 0) hu.snd_nhds hv.snd_nhds hs.snd_nhds
    rw [map_zero] at h₂
    simpa only [zero_add, ← smul_add, sub_add_sub_cancel] using h₁.add h₂

end Tracking

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Controls
