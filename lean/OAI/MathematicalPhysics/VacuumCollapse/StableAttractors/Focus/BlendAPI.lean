module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusPlotAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyRel
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Interpolation footprints

Linear constraints and their characterization via scalar equations.
Thus differentiation preserves the constraints. Bilinear maps add degrees
by reducing to simple tensors (scalar node arrays satisfying the constraints,
tensored with a fixed vector). This yields product rules for interpolated
series and for plot coefficients. Then **substitution of interpolated plots
preserves interpolation** — see `Dials.bind`.

At end: concrete schemes `one` (for equality of plots through a tick)
and `tripod` (increments).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

namespace Blend
open Filter Topology
open scoped Accelerate FastAdditive

section

variable {ι : Type} [Fintype ι] {B : Blend ι} {t u z : Tick}

/-! ### Linear relations -/

/-- Annihilator of the level with center included. -/
def Equation (B : Blend ι) (t : Tick) (r : ι → ℝ) (s : ℝ) : Prop :=
  ∀ g ∈ B.level t, ∑ i, r i * g i = s * B.avg g

section
variable {E F G : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  {f g : ι → E} {a b : E}

theorem dual_ext {x y : E} (h : ∀ L : E →ₗ[ℝ] ℝ, L x = L y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L; rw [map_sub, h, sub_self]

theorem Rel.map (hf : B.Rel t f a) (L : E →ₗ[ℝ] F) :
    B.Rel t (fun i => L (f i)) (L a) := by
  refine ⟨fun M => hf.has (M.comp L), ?_⟩
  rw [← hf.eq]; simp only [avg, map_sum, map_smul]

theorem Rel.equation (hf : B.Rel t f a) {r : ι → ℝ} {s : ℝ} (e : B.Equation t r s) :
    ∑ i, r i • f i = s • a := by
  apply dual_ext
  intro L
  simp only [map_sum, map_smul, smul_eq_mul, ← (hf.map L).eq]
  exact e _ (hf.has L)

theorem Rel.const (c : E) : B.Rel t (fun _ => c) c :=
  ⟨fun _ => B.const .., by rw [avg, ← Finset.sum_smul, B.sum_wt, one_smul]⟩

theorem Rel.add (hf : B.Rel t f a) (hg : B.Rel t g b) :
    B.Rel t (fun i => f i + g i) (a+b) := by
  constructor
  · intro L
    simp only [map_add]
    exact (B.level t).add_mem (hf.has L) (hg.has L)
  · rw [← hf.eq, ← hg.eq]; simp [avg, smul_add, Finset.sum_add_distrib]

theorem Rel.sum {κ : Type*} {f : κ → ι → E} {a : κ → E} {s : Finset κ}
    (h : ∀ j ∈ s, B.Rel t (f j) (a j)) :
    B.Rel t (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, a j) := by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ Rel.add (.const 0) h

theorem Rel.of_mem {f : ι → ℝ} (h : f ∈ B.level t) : B.Rel t f (B.avg f) := by
  refine ⟨fun L => ?_, rfl⟩
  have he : (fun i => L (f i)) = L 1 • f := by
    ext i; simp
  rw [he]; exact (B.level t).smul_mem _ h

theorem Rel.tensor {f : ι → ℝ} (h : f ∈ B.level t) (v : E) :
    B.Rel t (fun i => f i • v) (B.avg f • v) :=
  (of_mem h).map (.toSpanSingleton _ _ v)

/-! Turn scalar constraints into an explicit decomposition in the desired
level tensored with E: take a projection onto the level on scalar arrays;
its coordinate equations can then be applied to vector-valued arrays. -/

private theorem project (B : Blend ι) (t : Tick) [DecidableEq ι] :
    ∃ c : ι → ι → ℝ, (∀ j, c j ∈ B.level t) ∧
      ∀ i, B.Equation t (fun j => (if j = i then 1 else 0) - c j i) 0 := by
  obtain ⟨L, hL⟩ := (LinearMap.id (R := ℝ) (M := B.level t)).exists_extend
  let e (i : ι) (j : ι) : ℝ := if i = j then 1 else 0
  let P := (B.level t).subtype.comp L
  refine ⟨fun j => P (e j), fun j => (L (e j)).property, fun i g hg => ?_⟩
  have h : P g = g :=
    congrArg Subtype.val (LinearMap.congr_fun hL ⟨g, hg⟩)
  have h' : ∑ j, g j • P (e j) = g := by
    simp only [← map_smul, ← map_sum]
    rwa [show (∑ j, g j • e j) = g by ext; simp [e]]
  have he : ∑ j, P (e j) i * g j = g i := by
    simpa [mul_comm] using congrFun h' i
  simp [sub_mul, Finset.sum_sub_distrib, he]

private theorem decomp
    (h : ∀ r s, B.Equation t r s → ∑ i, r i • f i = s • a) :
    ∃ c : ι → ι → ℝ, (∀ j, c j ∈ B.level t) ∧
      (∀ i, f i = ∑ j, c j i • f j) ∧ a = ∑ j, B.avg (c j) • f j := by
  classical
  obtain ⟨c, hc, he⟩ := project B t
  have hf : ∀ i, f i = ∑ j, c j i • f j := fun i => by
    simpa [sub_smul, Finset.sum_sub_distrib, ite_smul, sub_eq_zero] using h _ _ (he i)
  have ha : B.avg f = a := by
    simpa [avg] using h B.wt 1 (fun g _ => (one_mul (B.avg g)).symm)
  refine ⟨c, hc, hf, ?_⟩
  have r := Rel.sum (s := Finset.univ) (fun j _ => Rel.tensor (hc j) (f j))
  exact ha.symm.trans ((congrArg B.avg (funext hf)).trans r.eq)

theorem Rel.decompose (hf : B.Rel t f a) :
    ∃ c : ι → ι → ℝ, (∀ j, c j ∈ B.level t) ∧
      (∀ i, f i = ∑ j, c j i • f j) ∧ a = ∑ j, B.avg (c j) • f j :=
  decomp fun _ _ => hf.equation

theorem Rel.of_equation
    (h : ∀ r s, B.Equation t r s → ∑ i, r i • f i = s • a) :
    B.Rel t f a := by
  obtain ⟨c, hc, hf, ha⟩ := decomp h
  rw [funext hf, ha]
  exact Rel.sum (fun j _ => Rel.tensor (hc j) (f j))

theorem Rel.bilinear {g : ι → F} {b : F} (hf : B.Rel t f a) (hg : B.Rel u g b)
    (m : Tick.Mix t u z) (hz : z ≤ B.cap) (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    B.Rel z (fun i => L (f i) (g i)) (L a b) := by
  obtain ⟨c, hc, ef, ea⟩ := hf.decompose
  obtain ⟨d, hd, eg, eb⟩ := hg.decompose
  rw [funext ef, funext eg, ea, eb]
  simp only [map_sum L, LinearMap.sum_apply]
  simp only [map_sum]
  refine Rel.sum fun j _ => Rel.sum fun k _ => ?_
  obtain ⟨hm, he⟩ := B.mul m hz (hc j) (hd k)
  change B.avg (c j * d k) = _ at he
  simp only [map_smul L, LinearMap.smul_apply]
  simp only [map_smul, smul_smul]
  have h := Rel.tensor hm (L (f j) (g k))
  rw [he] at h
  exact h

theorem Rel.smul (hf : B.Rel t f a) (r : ℝ) :
    B.Rel t (fun i => r • f i) (r • a) :=
  hf.map (r • LinearMap.id)

theorem Rel.neg (hf : B.Rel t f a) :
    B.Rel t (fun i => -f i) (-a) :=
  hf.map (-LinearMap.id)

theorem Rel.sub (hf : B.Rel t f a) (hg : B.Rel t g b) :
    B.Rel t (fun i => f i - g i) (a-b) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Rel.mono (hf : B.Rel t f a) (hu : t ≤ u) : B.Rel u f a :=
  ⟨fun L => B.mono hu (hf.has L), hf.eq⟩

theorem Rel.base (hf : B.Rel 0 f a) (i : ι) : f i = a := by
  have e (j : ι) : f j = f i := dual_ext fun L => B.eq (hf.has L) j i
  calc
    _ = B.avg (fun _ => f i) := (Rel.const (B := B) (t := 0) _).eq.symm
    _ = _ := (congrArg B.avg (funext e).symm).trans hf.eq

theorem Rel.cap (f : ι → E) : B.Rel B.cap f (B.avg f) :=
  ⟨fun _ => by rw [B.level_cap]; trivial, rfl⟩

theorem Rel.prodMk {g : ι → F} {b : F} (hf : B.Rel t f a) (hg : B.Rel t g b) :
    B.Rel t (fun i => (f i, g i)) (a, b) := by
  simpa using (hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F))

theorem rel_pi {κ : Type*} {V : κ → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    {f : ι → ∀ j, V j} {a : ∀ j, V j} :
    B.Rel t f a ↔ ∀ j, B.Rel t (fun i => f i j) (a j) :=
  ⟨fun h j => h.map (.proj j),
   fun h => Rel.of_equation fun _ _ e =>
     funext fun j => by rw [Finset.sum_apply]; exact (h j).equation e⟩

end

/-! ### Series -/

section
open Rows

variable {R : Type*} [CommRing R] [Algebra ℝ R]

theorem Rel.mul {f g : ι → R} {a b : R}
    (hf : B.Rel t f a) (hg : B.Rel u g b) (m : Tick.Mix t u z) (hz : z ≤ B.cap) :
    B.Rel z (fun i => f i * g i) (a*b) :=
  hf.bilinear hg m hz (LinearMap.mul ℝ R)

variable {f g : ι → Rows R} {a b : Rows R}

theorem RowsTo.const (a : Rows R) : B.RowsTo z (fun _ => a) a :=
  fun _ _ => Rel.const _

theorem RowsTo.add (hf : B.RowsTo z f a) (hg : B.RowsTo z g b) :
    B.RowsTo z (fun i => f i + g i) (a+b) :=
  fun _ hj => (hf _ hj).add (hg _ hj)

theorem RowsTo.mul (hf : B.RowsTo z f a) (hg : B.RowsTo z g b) (hz : z ≤ B.cap) :
    B.RowsTo z (fun i => f i * g i) (a*b) := by
  intro j hj
  simp only [coef_mul]
  refine Rel.sum fun p hp => ?_
  have m := Tone.mem_splits.mp hp
  exact (hf _ (m.le_left.trans hj)).mul (hg _ (m.le_right.trans hj)) m.tick (hj.trans hz)

theorem RowsRel.mul (hf : B.RowsRel f a) (hg : B.RowsRel g b) :
    B.RowsRel (fun i => f i * g i) (a*b) :=
  RowsTo.mul hf hg le_rfl

def RowsTo.poly [Algebra ℚ R] (hz : z ≤ B.cap) :
    ER.PolyRel ι (Rows R) (Rows R) where
  rel _ := B.RowsTo z
  zero _ := RowsTo.const _
  rat _ := RowsTo.const _
  add := RowsTo.add
  mul hf hg := RowsTo.mul hf hg hz

end

/-! ### Differentiation -/

section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ι → E → F} {a : E → F} {x : E}

theorem Rel.fderiv (h : ∀ᶠ y in 𝓝 x, B.Rel t (fun i => f i y) (a y))
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (ha : DifferentiableAt ℝ a x) :
    B.Rel t (fun i => fderiv ℝ (f i) x) (fderiv ℝ a x) := by
  refine Rel.of_equation fun r s e => ?_
  have H : (fun y => ∑ i, r i • f i y) =ᶠ[𝓝 x] (fun y => s • a y) :=
    h.mono fun _ hy => hy.equation e
  exact ((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf i).hasFDerivAt.const_smul (r i)))
    |>.congr_of_eventuallyEq H.symm).unique (ha.hasFDerivAt.const_smul s)

end

local notation "P" => (ℝ × ℝ)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Rel.pd {κ : Type} [Axes E κ] {f : ι → E → F} {a : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, B.Rel t (fun i => f i y) (a y))
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) (ha : DifferentiableAt ℝ a x) (d : κ) :
    B.Rel t (fun i => pd d (f i) x) (pd d a x) :=
  (Rel.fderiv h hf ha).map (ContinuousLinearMap.apply ℝ F (axis E d)).toLinearMap

theorem Rel.clm₂ {f : ι → E} {a : E} {g : ι → F} {b : F}
    (hf : B.Rel t f a) (hg : B.Rel u g b)
    (m : Tick.Mix t u z) (hz : z ≤ B.cap) (L : E →L[ℝ] F →L[ℝ] G) :
    B.Rel z (fun i => L (f i) (g i)) (L a b) :=
  hf.bilinear hg m hz ((ContinuousLinearMap.coeLM ℝ).comp L.toLinearMap)

/-! ### Dials: smooth composition -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.near_diff {g : E → F} {x : E} (h : CAt ⊤ g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  (h.lower (l := (1 : ℕ)) le_top).ev_nat.mono fun _ hy => hy.diff1

namespace Dials
variable {f : ι → P → E} {a : P → E}

theorem base (h : B.Dials z f a) (i : ι) : f i 0 = a 0 := by
  simpa using (h.rel 0 (Tick.zero_le _)).base i

theorem outer_at (h : B.Dials z f a) {g : ι → E → F}
    (hg : ∀ i, CAt ⊤ (g i) (a 0)) (i : ι) : CAt ⊤ (g i) (f i 0) := by
  rw [h.base]; exact hg i

private theorem coeff_chain {d : Tick.Dir} {g : E → F}
    (m : Tick.Mix (Tick.unit d) u t) (ha : CAt ⊤ a 0) (hg : CAt ⊤ g (a 0)) :
    plotCoeff t (fun e => g (a e)) =
      (t.count d : ℝ)⁻¹ • ∑ p ∈ u.splits,
        plotCoeff p.1 (fun e => fderiv ℝ g (a e)) (plotCoeff p.2 (pd d a)) := by
  have e : pd d (fun e => g (a e)) =ᶠ[𝓝 0] fun e => fderiv ℝ g (a e) (pd d a e) := by
    filter_upwards [near_diff ha, ha.continuousAt.eventually (near_diff hg)] with x hx hy
    exact pd_chain d hy hx
  rw [eq_inv_smul_iff₀ m.count_ne, ← plotCoeff_step m (hg.chain ha), plotCoeff_congr _ e]
  exact plotCoeff_bilinear _ (.id ℝ (E →L[ℝ] F))
    ((hg.fderiv_c le_top).chain ha) (ha.pd d le_top)

/-- Compose with outer family carrying level v. In each summand of the chain
rule expansion the inner Taylor degrees add to t, while derivatives of the
outer family evaluated at the common base cost level v, giving level u in
total. Prove by peeling off one derivative of t. -/
private theorem outer_coeff {v : Tick} (h : B.Dials z f a)
    {g : ι → E → F} {b : E → F}
    (hg : ∀ i, CAt ⊤ (g i) (a 0)) (hb : CAt ⊤ b (a 0))
    (hp : ∀ᶠ y in 𝓝 (a 0), B.Rel v (fun i => g i y) (b y))
    (ht : t ≤ z) (m : Tick.Mix v t u) (hu : u ≤ B.cap) :
    B.Rel u (fun i => plotCoeff t (fun e => g i (f i e)))
      (plotCoeff t (fun e => b (a e))) := by
  induction t using WellFoundedLT.induction generalizing F u with
  | ind t ih =>
    by_cases h0 : t = 0
    · subst t
      have := Tick.mix_zero_right.mp m
      subst u
      simpa only [plotCoeff_origin, h.base] using hp.self_of_nhds
    obtain ⟨d, w, hm⟩ := Tick.exists_step h0
    have hp' : ∀ᶠ y in 𝓝 (a 0),
        B.Rel v (fun i => fderiv ℝ (g i) y) (fderiv ℝ b y) := by
      filter_upwards [hp.eventually_nhds, eventually_all.mpr (fun i => near_diff (hg i)),
        near_diff hb] with y hy h1 h2
      exact Rel.fderiv hy h1 h2
    simp only [coeff_chain hm (h.reg _) (h.outer_at hg _), coeff_chain hm h.center hb]
    refine Rel.smul (Rel.sum ?_) _
    intro p hsplit
    have k := Tick.mem_splits.mp hsplit
    have hw := hm.lt_right (Tick.unit_ne d)
    have hleft := k.le_left.trans_lt hw
    have hout := ih _ hleft (fun i => (hg i).fderiv_c le_top) (hb.fderiv_c le_top) hp'
      (hleft.le.trans ht) (m.weaken hleft.le) ((m.weaken_le hleft.le).trans hu)
    have mp := (hm.assoc k.swap).swap
    have mr := hm.weaken k.le_right
    simp only [plotCoeff_step mr (h.reg _), plotCoeff_step mr h.center]
    exact hout.clm₂ ((h.rel _ (mp.le_right.trans ht)).smul _) (m.assoc mp) hu
      (.id ℝ (E →L[ℝ] F))

/-- Common smooth postcomposition. -/
theorem post (h : B.Dials z f a) (hz : z ≤ B.cap)
    {g : E → F} (hg : CAt ⊤ g (a 0)) :
    B.Dials z (fun i e => g (f i e)) (fun e => g (a e)) where
  reg i := CAt.chain (by rw [h.base]; exact hg) (h.reg i)
  center := hg.chain h.center
  rel _ ht := h.outer_coeff (g := fun _ => g) (fun _ => hg) hg
    (.of_forall fun _ => Rel.const _) ht (Tick.mix_zero_left.mpr rfl) (ht.trans hz)

/-- Substitution into parameter-dependent blended plots. -/
theorem bind (h : B.Dials z f a) (hz : z ≤ B.cap)
    {g : ι → E → P → F} {b : E → P → F}
    (hg : ∀ i, CAt ⊤ (Function.uncurry (g i)) (a 0, 0))
    (hb : CAt ⊤ (Function.uncurry b) (a 0, 0))
    (hp : ∀ᶠ y in 𝓝 (a 0), B.Dials z (fun i => g i y) (b y)) :
    B.Dials z (fun i e => g i (f i e) e) (fun e => b (a e) e) := by
  have H (i : ι) : CAt ⊤ (Function.uncurry (g i)) (f i 0, 0) := by rw [h.base]; exact hg i
  refine ⟨fun i => (H i).chain (f := fun e => (f i e, e)) ((h.reg i).prodMk contDiffAt_id),
    hb.chain (f := fun e => (a e, e)) (h.center.prodMk contDiffAt_id), fun t ht => ?_⟩
  have hi (i : ι) : CAt ⊤ (Function.uncurry fun e => g i (f i e)) (0, 0) :=
    (H i).chain (x := (0, 0)) (g := Function.uncurry (g i)) (f := fun p : P × P => (f i p.1, p.2))
      (((h.reg i).chain (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)
  have hc : CAt ⊤ (Function.uncurry fun e => b (a e)) (0, 0) :=
    hb.chain (x := (0, 0)) (g := Function.uncurry b) (f := fun p : P × P => (a p.1, p.2))
      ((h.center.chain (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)
  simp only [plotCoeff_diag t (hi _), plotCoeff_diag t hc]
  refine Rel.sum fun p hp' => ?_
  have m := Tick.mem_splits.mp hp'
  exact h.outer_coeff (g := fun i y => plotCoeff p.2 (g i y))
    (fun i => (hg i).plotCoeff _) (hb.plotCoeff _)
    (hp.mono fun _ hy => hy.rel _ (m.le_right.trans ht))
    (m.le_left.trans ht) m.swap (ht.trans hz)

/-! ### More interpolation rules -/

theorem mono (h : B.Dials z f a) {t : Tick} (ht : t ≤ z) : B.Dials t f a :=
  ⟨h.reg, h.center, fun _ hu => h.rel _ (hu.trans ht)⟩

theorem self (ha : CAt ⊤ a 0) : B.Dials z (fun _ => a) a :=
  ⟨fun _ => ha, ha, fun _ _ => Rel.const _⟩

theorem congr (h : B.Dials z f a) {g : ι → P → E} {b : P → E}
    (he : ∀ i, g i =ᶠ[𝓝 0] f i) (hb : b =ᶠ[𝓝 0] a) : B.Dials z g b := by
  refine ⟨fun i => (h.reg i).congr (he i), h.center.congr hb, fun t ht => ?_⟩
  simp only [plotCoeff_congr t (he _), plotCoeff_congr t hb]
  exact h.rel t ht

theorem prodMk (h : B.Dials z f a) {g : ι → P → F} {b : P → F}
    (k : B.Dials z g b) :
    B.Dials z (fun i e => (f i e, g i e)) (fun e => (a e, b e)) where
  reg i := (h.reg i).prodMk (k.reg i)
  center := h.center.prodMk k.center
  rel t ht := by
    simp only [plotCoeff_prodMk t (h.reg _) (k.reg _), plotCoeff_prodMk t h.center k.center]
    exact (h.rel t ht).prodMk (k.rel t ht)

theorem clm (h : B.Dials z f a) (L : E →L[ℝ] F) :
    B.Dials z (fun i e => L (f i e)) (fun e => L (a e)) where
  reg i := (h.reg i).clm L
  center := h.center.clm L
  rel t ht := by
    simp only [plotCoeff_clm t L (h.reg _), plotCoeff_clm t L h.center]
    exact (h.rel t ht).map L.toLinearMap

theorem add (h : B.Dials z f a) {g : ι → P → E} {b : P → E} (k : B.Dials z g b) :
    B.Dials z (fun i e => f i e + g i e) (fun e => a e + b e) :=
  (h.prodMk k).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

theorem pi_iff {κ : Type} [Fintype κ]
    {f : ι → P → κ → E} {a : P → κ → E} :
    B.Dials z f a ↔ ∀ k, B.Dials z (fun i e => f i e k) (fun e => a e k) := by
  refine ⟨fun h k => h.clm (.proj k), fun h => ?_⟩
  have hf : ∀ i, CAt ⊤ (f i) 0 := fun i => CAt.pi_iff.mpr fun k => (h k).reg i
  have ha : CAt ⊤ a 0 := CAt.pi_iff.mpr fun k => (h k).center
  refine ⟨hf, ha, fun t ht => rel_pi.mpr fun k => ?_⟩
  simp only [plotCoeff_apply t (hf _) k, plotCoeff_apply t ha k]
  exact (h k).rel t ht

theorem pd {κ : Type} [Axes E κ] {f : ι → E → P → F} {a : E → P → F} {x : E}
    (hf : ∀ i, CAt ⊤ (Function.uncurry (f i)) (x, 0))
    (ha : CAt ⊤ (Function.uncurry a) (x, 0))
    (h : ∀ᶠ y in 𝓝 x, B.Dials z (fun i => f i y) (a y))
    (d : κ) :
    B.Dials z (fun i e => pd d (fun y => f i y e) x) (fun e => pd d (fun y => a y e) x) := by
  refine ⟨fun i => plot_pd_cAt d (hf i), plot_pd_cAt d ha, fun t ht => ?_⟩
  simp only [plotCoeff_pd t d (hf _), plotCoeff_pd t d ha]
  exact Rel.pd (f := fun i y => plotCoeff t (f i y))
    (h.mono fun _ hy => hy.rel _ ht)
    (fun i => ((hf i).plotCoeff _).diff le_top) ((ha.plotCoeff _).diff le_top) d

theorem xpow (n : ℕ) (hf : ∀ i, CAt ⊤ (f i) 0) (ha : CAt ⊤ a 0)
    (h : ∀ t ≤ z, t.n+n ≤ z.n → B.Dials t f a) :
    B.Dials z (fun i e => e.1^n • f i e) (fun e => e.1^n • a e) := by
  let v : Tick := ⟨n, false⟩
  have e (p : P) : p.1^n = v.mono p := by simp [Tick.mono, v]
  simp only [e]
  refine ⟨fun i => v.mono_c.contDiffAt.smul (hf i), v.mono_c.contDiffAt.smul ha, fun t ht => ?_⟩
  simp only [plotCoeff_mono_smul t v (hf _), plotCoeff_mono_smul t v ha]
  by_cases hv : v ≤ t
  · simp only [ite_eq_left hv]
    have m := Tick.mix_less hv
    have l : (t.less v).n + n ≤ z.n := m.swap.n.trans_le ht.1
    exact ((h _ (m.le_right.trans ht) l).rel _ le_rfl).mono m.le_right
  · simp only [ite_eq_right hv]
    exact .const _

end Dials

theorem Dials.real_const (r : ℝ) : B.Dials z (fun _ _ => r) (fun _ => r) :=
  Dials.self (CAt.const r)

theorem Dials.mul {f g : ι → P → ℝ} {a b : P → ℝ}
    (hf : B.Dials z f a) (hg : B.Dials z g b) (hz : z ≤ B.cap) :
    B.Dials z (fun i e => f i e * g i e) (fun e => a e * b e) :=
  (hf.prodMk hg).post hz (g := fun p => p.1 * p.2) (contDiffAt_fst.mul contDiffAt_snd)

/-- Pointwise polynomial operations on scalar plots. -/
def Dials.poly (hz : z ≤ B.cap) : ER.PolyRel ι (P → ℝ) (P → ℝ) where
  rel _ := B.Dials z
  zero _ := Dials.real_const 0
  rat q := Dials.real_const (algebraMap ℚ ℝ q)
  add hf hg := Dials.add hf hg
  mul hf hg := Dials.mul hf hg hz

end

/-! ### Singleton node (congruence) -/

variable (z : Tick)

/-- One-node scheme able to reach z (also when z = 0). -/
def one : Blend Unit where
  cap := ⟨z.n+1, true⟩
  pos := lt_of_le_not_ge (Tick.zero_le _) (fun h => Nat.not_succ_le_zero _ h.1)
  wt := fun _ => 1
  sum_wt := by simp
  level := fun _ => ⊤
  const := by simp
  mono := fun _ _ _ => le_rfl
  eq := fun _ _ _ => rfl
  level_cap := rfl
  mul := by simp

theorem one_le_cap : z ≤ (one z).cap :=
  ⟨Nat.le_succ _, le_top⟩

theorem one_rel {E : Type*} [AddCommGroup E] [Module ℝ E] (t : Tick) (f : Unit → E) (a : E) :
    (one z).Rel t f a ↔ f () = a := by
  have e : (one z).avg f = f () := by simp [avg, one]
  exact ⟨fun h => e.symm.trans h.eq, fun h => ⟨fun _ => trivial, e.trans h⟩⟩

theorem one_dials {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ × ℝ → E) :
    (one z).Dials z (fun _ => f) g ↔
    CAt ⊤ f 0 ∧ CAt ⊤ g 0 ∧ ∀ t ≤ z, plotCoeff t f = plotCoeff t g :=
  ⟨fun h => ⟨h.reg (), h.center, fun _ ht => (one_rel ..).mp (h.rel _ ht)⟩,
   fun h => ⟨fun _ => h.1, h.2.1, fun _ ht => (one_rel ..).mpr (h.2.2 _ ht)⟩⟩

/-! ### Three-node scheme (increments) -/

def tripodLevel (t : Tick) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {f | (t < z → f 0 = f 1) ∧ (t = 0 → f 0 = f 2)}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  add_mem' h g :=
    ⟨fun ht => congrArg₂ (· + ·) (h.1 ht) (g.1 ht),
     fun ht => congrArg₂ (· + ·) (h.2 ht) (g.2 ht)⟩
  smul_mem' c _ h :=
    ⟨fun ht => congrArg (c • ·) (h.1 ht), fun ht => congrArg (c • ·) (h.2 ht)⟩

private theorem inc_mul (hz : 0 < z) {x y t : Tick} (hm : Tick.Mix x y t)
    (ht : t ≤ z) {f g : Fin 3 → ℝ} (hf : f ∈ tripodLevel z x)
    (hg : g ∈ tripodLevel z y) :
    f 0 * g 0 - f 1 * g 1 + f 2 * g 2 =
      (f 0 - f 1 + f 2) * (g 0 - g 1 + g 2) := by
  by_cases hx : x = 0
  · subst x; rw [← hf.1 hz, ← hf.2 rfl]; ring
  by_cases hy : y = 0
  · subst y; rw [← hg.1 hz, ← hg.2 rfl]; ring
  rw [hf.1 ((hm.lt_left hy).trans_le ht), hg.1 ((hm.lt_right hx).trans_le ht)]
  ring

/-- Compare increments. Nodes 0,1,2 are new, old, base; center is model.
Order zero is common to all. Before z: new = old and model = base.
At z: new − old = model − base. -/
def tripod (hz : 0 < z) : Blend (Fin 3) where
  cap := z
  pos := hz
  wt i := if i = 1 then -1 else 1
  sum_wt := by simp [Fin.sum_univ_succ]
  level := tripodLevel z
  const _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  mono := fun _ _ h _ hf =>
    ⟨fun ht => hf.1 (h.trans_lt ht), fun ht => hf.2 (Tick.le_zero.mp (h.trans ht.le))⟩
  eq := by
    intro f hf
    have e (i : Fin 3) : f 0 = f i :=
      Fin.cases rfl (fun i => Fin.cases (hf.1 hz)
        (fun i => by rw [Subsingleton.elim i 0]; exact hf.2 rfl) i) i
    exact fun i j => (e i).symm.trans (e j)
  level_cap := top_unique fun _ _ =>
    ⟨fun h => (lt_irrefl z h).elim, fun h => (hz.ne' h).elim⟩
  mul hm ht _ _ hf hg := by
    refine ⟨⟨fun h => congrArg₂ (· * ·) (hf.1 (hm.le_left.trans_lt h))
      (hg.1 (hm.le_right.trans_lt h)),
      fun h => congrArg₂ (· * ·) (hf.2 (Tick.le_zero.mp (hm.le_left.trans h.le)))
        (hg.2 (Tick.le_zero.mp (hm.le_right.trans h.le)))⟩, ?_⟩
    simpa [Fin.sum_univ_succ, ← add_assoc, sub_eq_add_neg] using inc_mul z hz hm ht hf hg

@[simp] theorem tripod_cap (hz : 0 < z) : (tripod z hz).cap = z := rfl

variable (hz : 0 < z) {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem tripod_avg (f : Fin 3 → E) :
    (tripod z hz).avg f = f 0 - f 1 + f 2 := by
  simp [avg, tripod, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

theorem tripod_has (t : Tick) (f : Fin 3 → E) :
    (tripod z hz).Has t f ↔ (t < z → f 0 = f 1) ∧ (t = 0 → f 0 = f 2) :=
  ⟨fun h => ⟨fun ht => dual_ext fun L => (h L).1 ht,
             fun ht => dual_ext fun L => (h L).2 ht⟩,
   fun h L => ⟨fun ht => congrArg L (h.1 ht), fun ht => congrArg L (h.2 ht)⟩⟩

theorem tripod_rel (t : Tick) (f : Fin 3 → E) (a : E) :
    (tripod z hz).Rel t f a ↔
    (t < z → f 0 = f 1) ∧ (t = 0 → f 0 = f 2) ∧ f 0 - f 1 = a - f 2 := by
  rw [← and_assoc, ← tripod_has z hz, eq_sub_iff_add_eq, ← tripod_avg z hz]
  exact ⟨fun h => ⟨h.has, h.eq⟩, fun h => ⟨h.1, h.2⟩⟩

end Blend

theorem plotCoeff_post {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → E} (hf : CAt ⊤ f 0) (hg : CAt ⊤ g 0)
    {z : Tick} (h : ∀ t ≤ z, plotCoeff t f = plotCoeff t g)
    {k : E → F} (hk : CAt ⊤ k (g 0)) :
    plotCoeff z (fun e => k (f e)) = plotCoeff z (fun e => k (g e)) :=
  (Blend.one_rel ..).mp ((((Blend.one_dials z f g).mpr ⟨hf, hg, h⟩).post
    (Blend.one_le_cap z) hk).rel z le_rfl)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
