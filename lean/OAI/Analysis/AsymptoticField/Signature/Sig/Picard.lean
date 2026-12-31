module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
public import OAI.Analysis.AsymptoticField.Signature.Sig.Schedule
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Picard iteration in local boxes

Common infrastructure for continuous time (`SolveAPI`) and discrete
hyperfinite time (for `SymTheory`). We only need three properties of the
integrating functional: preservation of near-internality and discs, and
an estimate for boxes stable under averaging. The fixed point then takes
place in a box of NI paths.

The notation: `I` is the time domain; the RHS only needs to work on
`J ⊆ I`; `δ` is the size of the RHS relative to the box and `d` the size
after integrating, which must be small.

* Common kernel and fixed point.
* `SolveTheory`: continuous time on a unit interval (or similar);
  in particular affine change of time variable and analytic dependence.
* `FlowTheory`: replay a pair of ODEs on a symmetrizing schedule,
  deduce endpoint invariance.
* For the discrete-time application see Iterate.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Signature.Sig

attribute [local instance 5] ModelVectorSpace.complete ModelVectorSpace.ultraDist

open Filter Set
open scoped Topology

variable [Scale]
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-! ## Common Picard iteration -/

@[expose] public section

namespace Picard

abbrev FieldPath (X Y : Type) := 𝓡 → X → Y

abbrev RHS (X Y : Type) := 𝓡 → Op X Y

abbrev Kernel (Y : Type) := 𝓡 → (𝓡 → Y) → Y

variable {K : Kernel Y} {F : RHS X Y} {a : X → Y} {S : Set X} {B : (X → Y) → Prop}
variable {I J : Set 𝓡} {δ d : 𝓡} {u : FieldPath X Y}

def step (K : Kernel Y) (F : RHS X Y) (a : X → Y) (u : FieldPath X Y) : FieldPath X Y :=
  fun t x => a x + K t (fun r => F r (u r) x)

def sol (K : Kernel Y) (F : RHS X Y) (a : X → Y) : FieldPath X Y :=
  fun t x => limUnder atTop (fun n => (step K F a)^[n] 0 t x)

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- The path-space box over a field-space box `B`. -/
structure Good (I : Set 𝓡) (S : Set X) (B : (X → Y) → Prop) (u : FieldPath X Y) : Prop where
  mem : ∀ t ∈ I, B (u t)
  ni : NearlyInternalOn (fun p => u p.1 p.2) (I ×ˢ S)

/-- A path in the box solving the integral equation for a given kernel,
RHS and initial state. -/
structure Fixed (I : Set 𝓡) (S : Set X) (B : (X → Y) → Prop)
    (K : Kernel Y) (F : RHS X Y) (a : X → Y) (u : FieldPath X Y) : Prop
    extends Good I S B u where
  eqn : ∀ t ∈ I, EqOn (u t) (step K F a u t) S

/-- Requirements on the kernel (indefinite integral, partial sum, ...)
with input scale `δ` and output scale `d`. Every hypothesis on the
integrand needs only to hold for times in `J`. -/
structure KernelOK (I J : Set 𝓡) (δ d : 𝓡) (K : Kernel Y) : Prop where
  sub : J ⊆ I
  gain : Gain d
  avg : ∀ ⦃X : Type⦄ ⦃X₀ : ℕ → Type⦄ [Model X X₀] ⦃S : Set X⦄ ⦃B⦄, LocalBox S B →
    ∀ ⦃v : FieldPath X Y⦄, (∀ t ∈ J, B (δ⁻¹ • v t)) →
    NearlyInternalOn (fun p => v p.1 p.2) (J ×ˢ S) →
    ∀ t ∈ I, B (d⁻¹ • (fun x => K t (fun r => v r x)))
  disc : ∀ t ∈ I, ∀ ⦃v : 𝓡 → 𝓡 → Y⦄, (∀ r ∈ J, Disc (fun z => v z r)) →
    (∀ z, ‖z‖ < 1 → NearlyInternalOn (v z) J) → Disc (fun z => K t (v z))
  ni : ∀ ⦃Z : Type⦄ ⦃Z₀ : ℕ → Type⦄ [Model Z Z₀] ⦃D : Set Z⦄
    ⦃t : Z → 𝓡⦄ ⦃v : Z → 𝓡 → Y⦄, MapsTo t D I → NearlyInternalOn t D →
    NearlyInternalOn (fun p => v p.1 p.2) (D ×ˢ J) → NearlyInternalOn (fun z => K (t z) (v z)) D

/-- Requirements on the RHS: preserves NI paths and plots, and takes
the box into `δ` times the box (when `δ` is nonzero). -/
structure RHSOK (J : Set 𝓡) (S : Set X) (B : (X → Y) → Prop)
    (δ : 𝓡) (F : RHS X Y) : Prop where
  box : LocalBox S B
  small : ∀ t ∈ J, ∀ ⦃u⦄, B u → B (δ⁻¹ • F t u)
  ni : ∀ ⦃u : FieldPath X Y⦄, Good J S B u →
    NearlyInternalOn (fun p => F p.1 (u p.1) p.2) (J ×ˢ S)
  plot : ∀ t ∈ J, ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B (u z)) → Plot S u →
    Plot S (fun z => F t (u z))

omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] in
theorem Good.mono (h : Good I S B u) (sub : J ⊆ I) : Good J S B u where
  mem t ht := h.mem t (sub ht)
  ni := h.ni.mono (prod_mono sub Subset.rfl)

private theorem good_const (b : LocalBox S B) (ha : B a) : Good I S B (fun _ => a) where
  mem _ _ := ha
  ni := (b.ni ha).liftRight

variable [ModelVectorSpace Y Y₀]

private def panel (I : Set 𝓡) (S : Set X) : Panel (FieldPath X Y) :=
  Panel.family I (fun _ => Panel.field S Y)

private theorem same {v} :
    (panel I S).same u v ↔ ∀ t ∈ I, EqOn (u t) (v t) S := by
  simp only [panel, Panel.family_same, Panel.field_same]

private theorem plot {v : 𝓡 → FieldPath X Y} :
    (panel I S).plot v ↔ ∀ t ∈ I, Plot S (fun z => v z t) := by
  simp only [panel, Panel.family_plot, Panel.field_plot]

private theorem small {r} :
    (panel I S).small r u ↔ ∀ t ∈ I, ∀ x ∈ S, ‖u t x‖ ≤ r := by
  simp only [panel, Panel.family_small, Panel.field_small]

private theorem bound {r} (b : BoxBound S B r) :
    (panel I S).Bound (Good I S B) r :=
  fun _ h => small.mpr fun t ht => b (h.mem t ht)

private theorem box (b : LocalBox S B) :
    (panel I S).Box (Good I S B) where
  zero := good_const b b.zero
  add _ _ hu hv :=
    ⟨fun t ht => b.add (hu.mem t ht) (hv.mem t ht), hu.ni.add hv.ni⟩
  smul _ _ ha hu :=
    ⟨fun t ht => b.smul ha (hu.mem t ht), (NearlyInternalOn.const _).smul hu.ni⟩
  bound := by
    obtain ⟨_, h⟩ := b.bound
    exact ⟨_, bound h⟩
  closed v u hv l := by
    constructor
    · intro t ht
      exact b.closed (fun n => (hv n).mem t ht)
        (Panel.field_unif.mp (Panel.unif.eval l ht))
    · refine niOn_of_tendstoUniformlyOn (fun n => (hv n).ni)
        (Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
          (l _ (half_pos he)).mono fun n hn p hp => ?_)
      rw [dist_comm, dist_eq_norm]
      exact (small.mp hn _ hp.1 _ hp.2).trans_lt (half_lt_self he)

private theorem step_small (k : KernelOK I J δ d K) (h : RHSOK J S B δ F)
    (hu : Good I S B u) :
    Good I S B (d⁻¹ • (step K F a u - fun _ => a)) := by
  let v t := F t (u t)
  have vj := hu.mono k.sub
  have eq : step K F a u - (fun _ => a) = fun t x => K t (fun r => v r x) := by
    funext t x
    simp only [step, Pi.sub_apply, add_sub_cancel_left, v]
  rw [eq]
  constructor
  · exact k.avg h.box (fun r hr => h.small r hr (vj.mem r hr)) (h.ni vj)
  · refine (NearlyInternalOn.const _).smul (k.ni (v := fun p r => v r p.2)
      (fun _ hp => hp.1) NearlyInternalOn.id.fst ?_)
    exact (h.ni vj).comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
      fun _ hp => ⟨hp.2, hp.1.2⟩

private theorem step_plot (k : KernelOK I J δ d K)
    {B : 𝓡 → (X → Y) → Prop} {F : 𝓡 → RHS X Y} {a : 𝓡 → X → Y}
    (h : ∀ z, ‖z‖ < 1 → RHSOK J S (B z) δ (F z))
    (pa : Plot S a)
    (p : ∀ t ∈ J, ∀ ⦃v⦄, (∀ z, ‖z‖ < 1 → B z (v z)) → Plot S v →
      Plot S (fun z => F z t (v z)))
    {u} (hu : ∀ z, ‖z‖ < 1 → Good I S (B z) (u z)) (pu : (panel I S).plot u) :
    (panel I S).plot (fun z => step K (F z) (a z) (u z)) := by
  refine plot.mpr (fun t ht x hx => (pa x hx).add
    (k.disc t ht (v := fun z r => F z r (u z r) x) ?_ ?_))
  · intro r hr
    exact p r hr (fun z hz => (hu z hz).mem r (k.sub hr))
      (plot.mp pu r (k.sub hr)) x hx
  · intro z hz
    exact ((h z hz).ni ((hu z hz).mono k.sub)).holdRight hx

private theorem strict (k : KernelOK I J δ d K) (h : RHSOK J S B δ F)
    (ha : B a) :
    (panel I S).Strict (Good I S B) ‖d‖ (step K F a) := by
  refine (box h.box).strict_of_gain ?_ k.gain (good_const h.box ha) (fun _ => step_small k h)
  intro u hu pu
  exact step_plot k (a := fun _ => a) (fun _ _ => h) (fun _ _ => Disc.const _) h.plot hu pu

theorem fixed (k : KernelOK I J δ d K) (h : RHSOK J S B δ F) (ha : B a) :
    Fixed I S B K F a (sol K F a) := by
  have g := strict k h ha
  exact ⟨g.fp_mem, same.mp g.fp_eq⟩

theorem unique (k : KernelOK I J δ d K) (h : RHSOK J S B δ F) (ha : B a)
    {v} (hu : Fixed I S B K F a u) (hv : Fixed I S B K F a v) :
    ∀ t ∈ I, EqOn (u t) (v t) S :=
  same.mp ((strict k h ha).unique hu.toGood (same.mpr hu.eqn) hv.toGood (same.mpr hv.eqn))

theorem Fixed.small (k : KernelOK I J δ d K) (h : RHSOK J S B δ F)
    (hu : Fixed I S B K F a u) :
    ∀ t ∈ I, B (d⁻¹ • (u t - a)) := by
  intro t ht
  refine h.box.congr ((step_small k h (a := a) hu.toGood).mem t ht) ?_
  intro x hx
  change d⁻¹ • (step K F a u t x - a x) = d⁻¹ • (u t x - a x)
  rw [hu.eqn t ht hx]

/-- Analytic dependence of solution given analytic RHS and analytic
initial state; domains don't vary, but boxes may vary with the parameter.
No NI hypothesis on this dependence is needed. -/
theorem plot_solution (k : KernelOK I J δ d K)
    {B : 𝓡 → (X → Y) → Prop} {F : 𝓡 → RHS X Y} {a : 𝓡 → X → Y}
    (h : ∀ z, ‖z‖ < 1 → RHSOK J S (B z) δ (F z))
    (ha : ∀ z, ‖z‖ < 1 → B z (a z)) (pa : Plot S a)
    (p : ∀ t ∈ J, ∀ ⦃v⦄, (∀ z, ‖z‖ < 1 → B z (v z)) → Plot S v →
      Plot S (fun z => F z t (v z))) :
    ∀ t ∈ I, Plot S (fun z => sol K (F z) (a z) t) :=
  plot.mp (Panel.plot_fp (fun z hz => strict k (h z hz) (ha z hz))
    (fun _ => step_plot k h pa p))

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {D : Set Z}

def FamilyNI (I : Set 𝓡) (D : Set Z) (S : Z → Set X) (u : Z → FieldPath X Y) : Prop :=
  NearlyInternalOn (fun p => u p.1 p.2.1 p.2.2) {p : Z × 𝓡 × X | p.1 ∈ D ∧ p.2 ∈ I ×ˢ S p.1}

/-- Joint near-internality in a family of problems; here even the
spatial domain of measurement may vary with the parameter. -/
theorem ni_solution (k : KernelOK I J δ d K)
    {S : Z → Set X} {B : Z → (X → Y) → Prop} {F : Z → RHS X Y} {a : Z → X → Y}
    (h : ∀ z ∈ D, RHSOK J (S z) (B z) δ (F z))
    (hb : ∃ C, ∀ z ∈ D, BoxBound (S z) (B z) C)
    (ha : ∀ z ∈ D, B z (a z))
    (na : NearlyInternalOn (fun p => a p.1 p.2) {p : Z × X | p.1 ∈ D ∧ p.2 ∈ S p.1})
    (n : ∀ ⦃u⦄, (∀ z ∈ D, ∀ t ∈ I, B z (u z t)) → FamilyNI I D S u →
      FamilyNI J D S (fun z t => F z t (u z t))) :
    FamilyNI I D S (fun z => sol K (F z) (a z)) := by
  have hs := fun z hz => strict k (h z hz) (ha z hz)
  obtain ⟨C, hc⟩ := hb
  let it (m : ℕ) (z : Z) := (step K (F z) (a z))^[m] 0
  have ok m z hz := (hs z hz).iterate_mem (hs z hz).box.zero m
  have ni (m) : FamilyNI I D S (it m) := by
    induction m with
    | zero => exact NearlyInternalOn.const _
    | succ m ih =>
      have nf := n (fun z hz => (ok m z hz).mem) ih
      unfold FamilyNI at nf ⊢
      simp only [it, Function.iterate_succ_apply', step]
      refine (na.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.snd)
          (fun _ hp => ⟨hp.1, hp.2.2⟩)).add
        (k.ni (v := fun p r => F p.1 r (it m p.1 r) p.2.2)
          (fun _ hp => hp.2.1) NearlyInternalOn.id.snd.fst ?_)
      exact nf.comp (NearlyInternalOn.id.fst.fst.prod
        (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd.snd))
        fun _ hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩
  have l := Panel.unif_fp_family hs (fun z hz => bound (hc z hz))
  refine niOn_of_tendstoUniformlyOn ni (Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
    (l _ (half_pos he)).mono fun m hm p hp => ?_)
  rw [dist_comm, dist_eq_norm]
  exact (small.mp (Panel.family_small.mp hm _ hp.1) _ hp.2.1 _ hp.2.2).trans_lt (half_lt_self he)

end Picard

end

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-! ## Continuous time -/

namespace ContinuousTime
open Picard

section
variable [ModelVectorSpace Y Y₀]
variable {I : Set 𝓡} {S : Set X} {B : (X → Y) → Prop}
variable {δ : 𝓡} {F : RHS X Y} {a : X → Y} {u : FieldPath X Y}

omit [ModelVectorSpace Y Y₀] in
theorem rhs (h : Evo S B I δ F) : RHSOK I S B δ F where
  box := h.box
  small := h.small
  plot := h.plot
  ni _ hu := h.ni (mapsTo_id _) NearlyInternalOn.id hu.mem hu.ni

theorem kernel (i : TimeSet I) (g : Gain δ) : KernelOK I I δ δ (intervalIntegral 0 : Kernel Y) where
  sub := Subset.rfl
  gain := g
  avg := by
    intro X X₀ _ S B b v hv n t ht
    have sub := i.conn.uIcc_subset i.zero ht
    refine b.avg_intervalIntegral (fun r hr => ?_) (n.mono (prod_mono sub Subset.rfl))
    rw [mul_comm, mul_smul]
    exact b.smul (i.norm t ht) (hv _ (sub hr))
  disc := by
    intro t ht _ p n
    have sub := i.conn.uIcc_subset i.zero ht
    exact Disc.ci (fun _ hr => p _ (sub hr)) (fun _ hz => (n _ hz).mono sub)
  ni := by
    intro Z Z₀ _ D t v hm nt nv
    exact NearlyInternalOn.ci (nv.mono fun _ hp => ⟨hp.1, i.conn.uIcc_subset i.zero (hm hp.1) hp.2⟩)
      (NearlyInternalOn.const _) nt

theorem integral_eqn (i : TimeSet I) (hu : Solution S B I F a u) :
    Fixed I S B (intervalIntegral 0) F a u where
  mem := hu.mem
  ni := hu.ni
  eqn := by
    intro t ht x hx
    have sub := i.conn.uIcc_subset i.zero ht
    have n : NearlyInternalOn (fun t => u t x) (uIcc 0 t) := (hu.ni.holdRight hx).mono sub
    rw [step, intervalIntegral_eq_sub n
      (fun r hr => (hu.deriv _ (sub hr) x hx).mono sub), hu.start hx,
      add_sub_cancel]

theorem diff_eqn (h : Evo S B I δ F) (hu : Fixed I S B (intervalIntegral 0) F a u) :
    Solution S B I F a u where
  mem := hu.mem
  ni := hu.ni
  start _ hx := by simpa [step] using hu.eqn 0 h.time.zero hx
  deriv t ht x hx := by
    have n : NearlyInternalOn (fun t => F t (u t) x) I :=
      ((rhs h).ni hu.toGood).holdRight hx
    have d := (hasDerivWithinAt_intervalIntegral h.time.conn n h.time.zero ht).const_add (a x)
    exact d.congr (fun r hr => hu.eqn r hr hx) (hu.eqn t ht hx)

theorem solves (h : Evo S B I δ F) (ha : B a) :
    Solution S B I F a (solve F a) :=
  diff_eqn h (Picard.fixed (kernel h.time h.gain) (rhs h) ha)

theorem uniq (h : Evo S B I δ F) {v}
    (hu : Solution S B I F a u) (hv : Solution S B I F a v) :
    ∀ t ∈ I, EqOn (u t) (v t) S :=
  Picard.unique (kernel h.time h.gain) (rhs h)
    (h.box.congr (hu.mem _ h.time.zero) hu.start)
    (integral_eqn h.time hu) (integral_eqn h.time hv)

theorem plots {S : Set X} {B : 𝓡 → (X → Y) → Prop} {I : Set 𝓡}
    {δ : 𝓡} {F : 𝓡 → 𝓡 → Op X Y} {a}
    (h : ∀ z, ‖z‖ < 1 → Evo S (B z) I δ (F z))
    (ha : ∀ z, ‖z‖ < 1 → B z (a z)) (pa : Plot S a)
    (p : ∀ t ∈ I, ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B z (u z)) → Plot S u →
      Plot S (fun z => F z t (u z))) :
    ∀ t ∈ I, Plot S (fun z => solve (F z) (a z) t) := by
  have h₀ := h 0 (by simp)
  exact Picard.plot_solution (kernel h₀.time h₀.gain) (fun z hz => rhs (h z hz)) ha pa p

theorem affine (h : Evo S B I δ F)
    {J} (hj : TimeSet J) (r d : 𝓡) (hd : ‖d‖ ≤ 1)
    (hm : MapsTo (fun s => r + s * d) J I) :
    Evo S B J δ (fun s v => d • F (r + s * d) v) where
  box := h.box
  time := hj
  gain := h.gain
  small t ht _ hu := by
    rw [smul_comm]
    exact h.box.smul hd (h.small _ (hm ht) hu)
  ni := by
    intro Z Z₀ _ D t u mt nt hu nu
    exact (NearlyInternalOn.const d).smul (h.ni (hm.comp mt)
      ((NearlyInternalOn.const _).add (nt.mul (NearlyInternalOn.const d))) hu nu)
  plot t ht _ hu pu x hx :=
    (Disc.const d).smul (h.plot _ (hm ht) hu pu x hx)

omit [ModelVectorSpace Y Y₀] in
theorem restrict (hu : Solution S B I F a u)
    {J : Set 𝓡} (r d : 𝓡) (hm : MapsTo (fun s => r + s * d) J I) :
    Solution S B J (fun s v => d • F (r + s * d) v) (u r) (fun s => u (r + s * d)) where
  mem _ ht := hu.mem _ (hm ht)
  ni := hu.ni.compLeft ((NearlyInternalOn.const r).add
    (NearlyInternalOn.id.mul (NearlyInternalOn.const d))) hm
  start _ _ := by rw [zero_mul, add_zero]
  deriv t ht x hx :=
    (hu.deriv _ (hm ht) x hx).scomp (h := fun s => r + s * d) t (dc_affine r d t).hasDerivWithinAt hm

theorem time (h : Evo S B I δ F) (ha : B a)
    (t : 𝓡 → 𝓡) (ht : Disc t) (mt : ∀ z, ‖z‖ < 1 → t z ∈ I)
    (p : ∀ r ∈ Icc 0 1, ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B (u z)) → Plot S u →
      Plot S (fun z => F (r * t z) (u z))) :
    Plot S (fun z => solve F a (t z)) := by
  have hu := solves h ha
  have hb := hu.mem _ h.time.zero
  have hm (z) (hz : ‖z‖ < 1) : MapsTo (fun r => 0 + r * t z) (Icc 0 1) I := by
    intro r hr
    simp only [zero_add]
    exact h.time.conn.uIcc_subset h.time.zero (mt z hz) (unit_mul_mem hr _)
  have q := fun z hz => affine h timeSet_unit _ _ (h.time.norm _ (mt z hz)) (hm z hz)
  have h1 : (1 : 𝓡) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  intro x hx
  refine (plots q (fun _ _ => hb) (fun _ _ => Disc.const _) ?_ _ h1 x hx).congr ?_
  · intro r hr v hv pv x hx
    simp only [zero_add]
    exact ht.smul (p r hr hv pv x hx)
  · intro z hz
    simpa only [one_mul, zero_add] using
      uniq (q z hz) (solves (q z hz) hb) (restrict hu _ _ (hm z hz)) _ h1 hx

end

theorem api [ModelVectorSpace Y Y₀] : SolveAPI X Y where
  solve_solution := solves
  solution_unique h hu := uniq h hu
  solution_small h hu :=
    (integral_eqn h.time hu).small (kernel h.time h.gain) (rhs h)
  plot_solve := plots
  ni_solve := by
    intro Z Z₀ _ D S B I δ F a h hb ha na n
    rcases D.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact (NearlyInternalOn.const 0).congr (fun _ hp => (notMem_empty _ hp.1).elim)
    exact Picard.ni_solution (kernel (h z hz).time (h z hz).gain)
      (fun z hz => rhs (h z hz)) hb ha na n
  plot_solve_time := time
  evo_affine := affine
  solution_affine := restrict

end ContinuousTime

omit [Scale] in
public theorem continuous_time : SolveTheory where
  inst _ _ := ContinuousTime.api

/-! ## Replay: Poincaré maps on legs make admissible steps

The first leg duration is fixed; the duration of the second leg will
be the variable argument of the atom. This asymmetry lets us drop
the last second leg by setting its duration to zero, as required
by the replay protocol. -/

namespace Play

variable [ModelVectorSpace Y Y₀]
variable {S : Set X} {B : (X → Y) → Prop} {δ : 𝓡}

abbrev I := Icc (0 : 𝓡) 1

variable {H K : Leg X Y}

lemma top : (1 : 𝓡) ∈ I := ⟨zero_le_one, le_rfl⟩

def rhs (H : Leg X Y) (g : O2) (b : Bool) (d : 𝓡) : 𝓡 → Op X Y :=
  fun t u => d • H g b t u

/-- Atom playing one traversal. -/
def go (H : Leg X Y) : Atom X Y :=
  fun g b d u => solve (rhs H g b d) u 1

lemma evo (h : LegOK S B δ H) (g : O2) (b : Bool) {d} (hd : ‖d‖ ≤ 1) :
    Evo S B I δ (rhs H g b d) where
  time := timeSet_unit
  box := h.box
  gain := h.gain
  small t ht u hu := by
    rw [rhs, smul_comm]
    exact h.box.smul hd (h.small g b t ht hu)
  ni := by
    intro Z Z₀ _ D t u mt nt hu nu
    exact (NearlyInternalOn.const d).smul
      (h.ni (NearlyInternalOn.const g) (NearlyInternalOn.const b) mt nt hu nu)
  plot t ht u hu pu x hx := by
    have p := h.plot g b t ht (Disc.const 0) (by simp) hu pu x hx
    simp only [show O2.proper 0 = 1 from rfl, one_mul] at p
    exact (Disc.const d).smul p

variable [SolveTheory]

lemma match_go (h : LegOK S B δ H) (g : O2) (b : Bool) {d} (hd : ‖d‖ ≤ 1)
    {F a v} (hv : Solution S B I F a v)
    (hF : ∀ t ∈ I, ∀ u, B u → EqOn (F t u) (rhs H g b d t u) S)
    {a'} (e : EqOn a a' S) : EqOn (v 1) (go H g b d a') S := by
  have hw : Solution S B I (rhs H g b d) a' v :=
    { hv with
      start := hv.start.trans e
      deriv := fun t ht x hx => by
        rw [← hF t ht (v t) (hv.mem t ht) hx]
        exact hv.deriv t ht x hx }
  have ha' := h.box.congr (hw.mem 0 timeSet_unit.zero) hw.start
  exact solution_unique (evo h g b hd) hw (solve_solution (evo h g b hd) ha') _ top

lemma periodic (h : LegOK S B δ H) (g : O2) (b : Bool) {d} (hd : ‖d‖ ≤ 1)
    {u u'} (hu : B u) (e : EqOn u u' S) :
    EqOn (go H (O2.proper 1 * g) b d u) (go H g b d u') S :=
  match_go h g b hd (solve_solution (evo h _ b hd) hu)
    (fun t ht _ hv _ hx => congrArg (d • ·) (h.periodic g b t ht hv hx)) e

lemma mem (h : LegOK S B δ H) (g : O2) (b : Bool) {d} (hd : ‖d‖ ≤ 1)
    {u} (hu : B u) : B (go H g b d u) :=
  (solve_solution (evo h g b hd) hu).mem _ top

lemma go_ok (h : LegOK S B δ H) : Admissible S B δ (go H) where
  box := h.box
  gain := h.gain
  small g b _ hd _ hu := by
    unfold go
    exact solution_small (evo h g b hd) (solve_solution (evo h g b hd) hu) _ top
  periodic g b _ hd _ hu := periodic h g b hd hu (eqOn_refl ..)
  plot g b θ q u pt pq pu hu := by
    unfold go
    exact plot_solve (fun z hz => evo h (O2.proper (θ z) * g) b (hu z hz).2.1)
      (fun z hz => (hu z hz).2.2) pu
      (fun t ht _ hv pv x hx => pq.smul (h.plot g b t ht pt
        (fun z hz => (hu z hz).1) hv pv x hx)) _ top
  ni := by
    intro Z Z₀ _ D g b q a ng nb nq na ha
    obtain ⟨C, hC⟩ := h.box.bound
    unfold go
    -- `(:)` to infer without expected type and avoid reducing `solve`.
    refine ((ni_solve (a := a) (fun z hz => evo h (g z) (b z) (ha z hz).1)
      ⟨C, fun _ _ => hC⟩ (fun z hz => (ha z hz).2) na ?_).compRight
      ((NearlyInternalOn.const (1 : 𝓡)).prod NearlyInternalOn.id) (fun _ hp => ⟨top, hp⟩) :)
    intro u hu nu
    have n := h.ni (ng.liftLeft (t := I)) nb.liftLeft
      (fun _ hp => hp.2) NearlyInternalOn.id.snd
      (fun _ hp => hu _ hp.1 _ hp.2) nu.assocLeft
    exact nq.liftLeft.smul n.assocRight

/-- Atom playing a pair of traversals, with variable second duration. -/
def pair (s : Schedule) (H K : Leg X Y) : Atom X Y :=
  fun g b d u => go K g b d (go H g b s.L⁻¹ u)

lemma pair_ok (s : Schedule) (h : LegOK S B δ H) (k : LegOK S B δ K) :
    Admissible S B δ (pair s H K) := by
  have q := s.norm_inv_L.le
  exact {
    box := h.box
    gain := h.gain
    small := by
      intro g b d hd u hu
      have l := h.box.add ((go_ok k).small g b hd (mem h g b q hu))
        ((go_ok h).small g b q hu)
      rwa [← smul_add, sub_add_sub_cancel] at l
    periodic := by
      intro g b d hd u hu
      exact periodic k g b hd (mem h _ _ q hu) ((go_ok h).periodic g b q hu)
    plot := by
      intro g b θ d u pt pd pu hu
      have v := (go_ok h).plot g b pt (Disc.const s.L⁻¹) pu
        (fun z hz => ⟨(hu z hz).1, q, (hu z hz).2.2⟩)
      exact (go_ok k).plot g b pt pd v
        (fun z hz => ⟨(hu z hz).1, (hu z hz).2.1, mem h _ _ q (hu z hz).2.2⟩)
    ni := by
      intro Z Z₀ _ D g b d u ng nb nd nu hu
      have v := (go_ok h).ni ng nb (NearlyInternalOn.const s.L⁻¹) nu
        (fun z hz => ⟨q, (hu z hz).2⟩)
      exact ((go_ok k).ni ng nb nd v (fun z hz => ⟨(hu z hz).1, mem h _ _ q (hu z hz).2⟩) :)
  }

lemma on_leg (h : LegOK S B δ H) (g : O2) (b : Bool) {d} (hd : ‖d‖ ≤ 1)
    {F a v} (hv : Solution S B I F a v)
    (r) (hr : 0 ≤ r) (hd' : 0 ≤ d) (hrd : r + d ≤ 1)
    (hF : d ≠ 0 → ∀ t ∈ I, ∀ ⦃u⦄, B u → EqOn (F (r + t * d) u) (H g b t u) S)
    {a'} (e : EqOn (v r) a' S) : EqOn (v (r + d)) (go H g b d a') S := by
  have hm : MapsTo (fun t => r + t * d) I I := fun _ ht =>
    ⟨add_nonneg hr (mul_nonneg ht.1 hd'),
     (add_le_add le_rfl (mul_le_of_le_one_left hd' ht.2)).trans hrd⟩
  rw [show r + d = r + 1 * d by rw [one_mul]]
  refine match_go h g b hd (solution_affine hv r d hm) ?_ e
  intro t ht u hu x hx
  rcases eq_or_ne d 0 with rfl | ne
  · simp [rhs]
  exact congrArg (d • ·) (hF ne t ht hu hx)

lemma trace {s : Schedule} (h : LegOK S B δ H) (k : LegOK S B δ K)
    {g b F} (r : Replays S B s g b H K F)
    {a u} (hu : Solution S B I F a u) :
    IsTrace S B s.n (s.ops (pair s H K) s.L⁻¹ g b) (fun i => u (s.t i)) where
  mem i hi := hu.mem _ (s.mem_t i hi)
  ni := hu.ni.compLeft s.ni_t (fun _ => s.mem_t _)
  step i hi := by
    have hi₀ := (s.mem_t _ (irange_here hi)).1
    have hi₁ := (s.mem_t _ (irange_succ hi)).2
    have q := s.norm_inv_L.le
    have q' : 0 ≤ s.L⁻¹ := inv_nonneg.mpr s.L_pos.le
    have d := mul_nonneg (s.w_nonneg _ hi) q'
    have nd : ‖s.w i * s.L⁻¹‖ ≤ 1 := by
      rw [norm_mul]; exact ProductBound.le_one (s.norm_w _ hi) (norm_nonneg _) q
    rw [s.t_step i hi] at hi₁ ⊢
    have h₁ := on_leg h _ _ q hu _ hi₀ q' ((le_add_of_nonneg_right d).trans hi₁)
      (fun _ => r.first i hi) (eqOn_refl ..)
    exact on_leg k _ _ nd hu _ (add_nonneg hi₀ q') d hi₁
      (fun ne => r.second i hi (fun e => ne (by rw [e, s.w_last, zero_mul]))) h₁

end Play

omit [Scale] in
public theorem from_replay [SolveTheory] : FlowTheory where
  symmetrize := by
    intro _ s hs X Y _ _ X₀ Y₀ _ _ _ S B δ H K h k hn g b g' b' F F' r r' a u u' hu hu'
    rw [← s.t_end]
    exact hs (Play.pair_ok s h k) hn s.norm_inv_L
      (Play.trace h k r hu) (Play.trace h k r' hu')
      (by rw [s.t_zero]; exact hu.start.trans hu'.start.symm)

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
