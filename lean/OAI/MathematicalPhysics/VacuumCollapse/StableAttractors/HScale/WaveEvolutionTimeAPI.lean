module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall

/-!
# Calculus of paths in a Hilbert scale

API for `Time`.

* Transfer between the ambient definitions (`Lim`, `ContOn`, `Mble`, `Intble`)
  and the bundled versions using `.val`, `.pack`, or choosing representatives.
* Algebra and application of operators, including strongly continuous or
  strongly measurable **families** (`.op_apply`).
* Norm estimates through `Bd` (pointwise), `Mass` (integrated).
* `intv` under `Intble`: read coordinates, commute with operators.
* `Prim` on intervals: the integral formula in ambient space, and the
  relation between the weak primitive and actual differentiation.

The ambient style lets one work with the same path at multiple levels, e.g.,
estimate strongly, pass through an operator losing derivatives, and differentiate
weakly. Even `Prim` is independent of the level.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

set_option autoImplicit false
open scoped FastAdditive

open Filter Set MeasureTheory
open scoped Topology

variable {α β : Type*} {E F : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] {S : HScale E} {T : HScale F}
  {s t r C : ℝ} {x y : E}

section Convergence

variable {f g : α → E} {l : Filter α}

theorem Lim.congr' (h : S.Lim s f l x) (he : f =ᶠ[l] g) (hxy : x = y) : S.Lim s g l y := by
  subst y
  refine ⟨h.has, h.ev.mp (he.mono fun _ e hv => e ▸ hv), ?_⟩
  exact h.tendsto.congr' (he.mono fun _ e => congrArg (fun z => S.norm s (z - x)) e)

theorem lim_val_iff {f : α → S.Space s} {x : S.Space s} :
    S.Lim s (fun i => (f i).val) l x.val ↔ Tendsto f l (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Space.dist_def]
  exact ⟨Lim.tendsto, fun h => ⟨x.property, Eventually.of_forall (fun i => (f i).property), h⟩⟩

theorem Lim.pack (h : S.Lim s f l x) :
    Tendsto (fun i => S.pack s (f i)) l (𝓝 (S.pack s x)) :=
  lim_val_iff.mp (h.congr' (h.ev.mono fun _ hi => hi.pack_val.symm) h.has.pack_val.symm)

theorem lim_of_pack (he : ∀ᶠ i in l, S.Has s (f i)) (hx : S.Has s x)
    (h : Tendsto (fun i => S.pack s (f i)) l (𝓝 (S.pack s x))) : S.Lim s f l x :=
  (lim_val_iff.mpr h).congr' (he.mono fun _ hi => hi.pack_val) hx.pack_val

theorem Has.lim_const (hx : S.Has s x) : S.Lim s (fun _ => x) l x :=
  lim_of_pack (Eventually.of_forall fun _ => hx) hx tendsto_const_nhds

theorem Lim.congr (h : S.Lim s f l x) (he : f =ᶠ[l] g) : S.Lim s g l x :=
  h.congr' he rfl

theorem Lim.comp {k : Filter β} {φ : β → α} (h : S.Lim s f l x)
    (ht : Tendsto φ k l) : S.Lim s (fun i => f (φ i)) k x :=
  ⟨h.has, ht.eventually h.ev, h.tendsto.comp ht⟩

theorem Lim.mono {k : Filter α} (h : S.Lim s f l x) (hle : k ≤ l) :
    S.Lim s f k x :=
  ⟨h.has, h.ev.filter_mono hle, h.tendsto.mono_left hle⟩

theorem Lim.rep (h : S.Lim s f l x) :
    ∃ (u : α → S.Space s) (v : S.Space s),
      f =ᶠ[l] (fun i => (u i).val) ∧ x = v.val ∧ Tendsto u l (𝓝 v) :=
  ⟨_, _, h.ev.mono (fun _ hi => hi.pack_val.symm), h.has.pack_val.symm, h.pack⟩

theorem Lim.norm (h : S.Lim s f l x) :
    Tendsto (fun i => S.norm s (f i)) l (𝓝 (S.norm s x)) := by
  obtain ⟨u, v, e, rfl, hu⟩ := h.rep
  exact hu.norm.congr' (e.symm.fun_comp (S.norm s))

theorem Lim.read (h : S.Lim s f l x) (j : S.Idx) :
    Tendsto (fun i => S.read (f i) j) l (𝓝 (S.read x j)) := by
  obtain ⟨u, v, e, rfl, hu⟩ := h.rep
  exact (((S.coord s j).continuous.tendsto _).comp hu).congr'
    (e.symm.fun_comp fun z => S.read z j)

theorem Lim.unique [NeBot l] (h : S.Lim s f l x) (h' : S.Lim t f l y) : x = y :=
  S.read_injective (funext fun j => tendsto_nhds_unique (h.read j) (h'.read j))

theorem Lim.bd [NeBot l] (h : S.Lim s f l x)
    (hb : ∀ᶠ i in l, S.Bd s (f i) r) : S.Bd s x r :=
  h.has.bd.mono (le_of_tendsto h.norm (hb.mono fun _ hi => hi.norm_le))

theorem Lim.add (h : S.Lim s f l x) (k : S.Lim s g l y) :
    S.Lim s (fun i => f i + g i) l (x+y) := by
  obtain ⟨u, v, e, rfl, hu⟩ := h.rep
  obtain ⟨u', v', e', rfl, ku⟩ := k.rep
  exact (lim_val_iff.mpr (hu.add ku)).congr (e.symm.add e'.symm)

theorem Lim.smul {c : α → ℂ} {z : ℂ} (h : S.Lim s f l x) (hc : Tendsto c l (𝓝 z)) :
    S.Lim s (fun i => c i • f i) l (z • x) := by
  obtain ⟨u, v, e, rfl, hu⟩ := h.rep
  exact (lim_val_iff.mpr (hc.smul hu)).congr (EventuallyEq.rfl.smul e.symm)

theorem Lim.sub (h : S.Lim s f l x) (k : S.Lim s g l y) :
    S.Lim s (fun i => f i - g i) l (x-y) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (k.smul (z := -1) tendsto_const_nhds)

theorem Lim.bar (h : S.Lim s f l x) : S.Lim s (fun i => S.bar (f i)) l (S.bar x) := by
  refine ⟨h.has.bar, h.ev.mono fun _ hi => hi.bar, ?_⟩
  simpa only [← bar_sub, norm_bar] using h.tendsto

theorem lim_zero_of_bd {d : α → ℝ} (hb : ∀ᶠ i in l, S.Bd s (f i) (d i))
    (hd : Tendsto d l (𝓝 0)) : S.Lim s f l 0 := by
  refine ⟨S.has_zero s, hb.mono fun _ hi => hi.has, ?_⟩
  simp only [sub_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => S.norm_nonneg _ _)
    (hb.mono fun _ hi => hi.norm_le) hd

theorem Lim.of_close (h : S.Lim s f l x) {d : α → ℝ}
    (hc : ∀ᶠ i in l, S.Bd s (g i - f i) (d i)) (hd : Tendsto d l (𝓝 0)) :
    S.Lim s g l x := by
  simpa only [sub_add_cancel, zero_add] using (lim_zero_of_bd hc hd).add h

theorem Lim.op_apply (hf : S.Lim s f l x) {K : α → E → F} {y : F}
    (ho : ∀ᶠ i in l, S.Op s T t (K i) C)
    (hk : T.Lim t (fun i => K i x) l y) : T.Lim t (fun i => K i (f i)) l y := by
  refine hk.of_close (d := fun i => C * S.norm s (f i - x)) ?_ ?_
  · filter_upwards [ho, hf.ev] with i hi hfi
    rw [← hi.sub hfi hf.has]
    exact hi.bd (hfi.sub hf.has).bd
  · simpa only [mul_zero] using hf.tendsto.const_mul C

theorem Op.lim {K : E → F} (h : S.Op s T t K C) (hf : S.Lim s f l x) :
    T.Lim t (fun i => K (f i)) l (K x) :=
  hf.op_apply (Eventually.of_forall fun _ => h) (h.has hf.has).lim_const

theorem Lim.lower (h : S.Lim s f l x) (hle : t ≤ s) : S.Lim t f l x :=
  (S.op_lower hle).lim h

end Convergence

section Cont

variable [TopologicalSpace α] {d : Set α} {f g : α → E}

theorem ContOn.has (h : S.ContOn s f d) {i : α} (hi : i ∈ d) : S.Has s (f i) :=
  (h _ hi).has

theorem ContOn.mono {d' : Set α} (h : S.ContOn s f d) (hs : d' ⊆ d) :
    S.ContOn s f d' :=
  fun i hi => (h i (hs hi)).mono (nhdsWithin_mono _ hs)

theorem ContOn.congr (h : S.ContOn s f d) (he : EqOn g f d) :
    S.ContOn s g d :=
  fun i hi => (h i hi).congr' (eventually_nhdsWithin_of_forall he.symm) (he hi).symm

theorem ContOn.lower (h : S.ContOn s f d) (hle : t ≤ s) : S.ContOn t f d :=
  fun i hi => (h i hi).lower hle

theorem contOn_val_iff {f : α → S.Space s} :
    S.ContOn s (fun i => (f i).val) d ↔ ContinuousOn f d :=
  forall_congr' fun _ => forall_congr' fun _ => lim_val_iff

theorem ContOn.pack (h : S.ContOn s f d) :
    ContinuousOn (fun i => S.pack s (f i)) d :=
  fun i hi => (h i hi).pack

theorem ContOn.read (h : S.ContOn s f d) (j : S.Idx) :
    ContinuousOn (fun i => S.read (f i) j) d :=
  fun i hi => (h i hi).read j

theorem ContOn.norm (h : S.ContOn s f d) :
    ContinuousOn (fun i => S.norm s (f i)) d :=
  fun i hi => (h i hi).norm

theorem ContOn.bounded (h : S.ContOn s f d) (hc : IsCompact d) :
    ∃ R, ∀ i ∈ d, S.Bd s (f i) R := by
  obtain ⟨R, hR⟩ := (hc.image_of_continuousOn h.norm).bddAbove
  exact ⟨R, fun i hi => (h.has hi).bd.mono (hR ⟨i, hi, rfl⟩)⟩

theorem ContOn.comp [TopologicalSpace β] {e : Set β} {φ : β → α}
    (h : S.ContOn s f d) (hc : ContinuousOn φ e) (hm : MapsTo φ e d) :
    S.ContOn s (fun i => f (φ i)) e :=
  fun i hi => (h _ (hm hi)).comp ((hc i hi).tendsto_nhdsWithin hm)

theorem Has.contOn_const (hx : S.Has s x) :
    S.ContOn s (fun _ => x) d :=
  fun _ _ => hx.lim_const

theorem ContOn.add (h : S.ContOn s f d) (k : S.ContOn s g d) :
    S.ContOn s (fun i => f i + g i) d :=
  fun i hi => (h i hi).add (k i hi)

theorem ContOn.sub (h : S.ContOn s f d) (k : S.ContOn s g d) :
    S.ContOn s (fun i => f i - g i) d :=
  fun i hi => (h i hi).sub (k i hi)

theorem ContOn.smul {c : α → ℂ} (h : S.ContOn s f d) (hc : ContinuousOn c d) :
    S.ContOn s (fun i => c i • f i) d :=
  fun i hi => (h i hi).smul (hc i hi)

theorem ContOn.bar (h : S.ContOn s f d) :
    S.ContOn s (fun i => S.bar (f i)) d :=
  fun i hi => (h i hi).bar

theorem Op.contOn {K : E → F} (h : S.Op s T t K C) (hf : S.ContOn s f d) :
    T.ContOn t (fun i => K (f i)) d :=
  fun i hi => h.lim (hf i hi)

theorem ContOn.op_apply (hf : S.ContOn s f d) {K : α → E → F}
    (ho : ∀ i ∈ d, S.Op s T t (K i) C)
    (hk : ∀ x, S.Has s x → T.ContOn t (fun i => K i x) d) :
    T.ContOn t (fun i => K i (f i)) d :=
  fun i hi => (hf i hi).op_apply (eventually_nhdsWithin_of_forall ho) (hk _ (hf.has hi) i hi)

end Cont

section Measure

variable [MeasurableSpace α] {μ : Measure α} {f g : α → E}

theorem mble_val_iff {f : α → S.Space s} :
    S.Mble s (fun i => (f i).val) μ ↔ AEStronglyMeasurable f μ := by
  rw [Space.aestronglyMeasurable_iff]
  exact ⟨Mble.meas, fun h => ⟨Eventually.of_forall fun i => (f i).property, h⟩⟩

theorem Mble.congr (h : S.Mble s f μ) (he : f =ᵐ[μ] g) :
    S.Mble s g μ :=
  ⟨h.ae.mp (he.mono fun _ e hi => e ▸ hi),
    fun j => (h.meas j).congr (he.fun_comp fun z => S.read z j)⟩

theorem Mble.mono_measure {ν : Measure α} (h : S.Mble s f μ) (hle : ν ≤ μ) :
    S.Mble s f ν :=
  ⟨ae_mono hle h.ae, fun j => (h.meas j).mono_measure hle⟩

theorem Mble.lower (h : S.Mble s f μ) (hle : t ≤ s) : S.Mble t f μ :=
  ⟨h.ae.mono (fun _ hi => hi.lower hle), h.meas⟩

theorem Mble.pack (h : S.Mble s f μ) :
    AEStronglyMeasurable (fun i => S.pack s (f i)) μ :=
  mble_val_iff.mp (h.congr (h.ae.mono fun _ hi => hi.pack_val.symm))

theorem Mble.norm (h : S.Mble s f μ) :
    AEMeasurable (fun i => S.norm s (f i)) μ :=
  h.pack.norm.aemeasurable.congr (h.ae.mono fun _ hi => hi.pack_norm)

theorem Mble.val_pack (h : S.Mble s f μ) :
    (fun i => (S.pack s (f i)).val) =ᵐ[μ] f :=
  h.ae.mono fun _ hi => hi.pack_val

theorem Mble.add (h : S.Mble s f μ) (k : S.Mble s g μ) :
    S.Mble s (fun i => f i + g i) μ :=
  (mble_val_iff.mpr (h.pack.add k.pack)).congr (h.val_pack.add k.val_pack)

theorem Mble.sub (h : S.Mble s f μ) (k : S.Mble s g μ) :
    S.Mble s (fun i => f i - g i) μ :=
  (mble_val_iff.mpr (h.pack.sub k.pack)).congr (h.val_pack.sub k.val_pack)

theorem Mble.smul {c : α → ℂ} (h : S.Mble s f μ) (hc : AEMeasurable c μ) :
    S.Mble s (fun i => c i • f i) μ :=
  (mble_val_iff.mpr (hc.aestronglyMeasurable.smul h.pack)).congr
    (EventuallyEq.rfl.smul h.val_pack)

theorem Mble.bar (h : S.Mble s f μ) : S.Mble s (fun i => S.bar (f i)) μ := by
  refine ⟨h.ae.mono fun _ hi => hi.bar, fun j => ?_⟩
  simp only [read_bar]
  exact Complex.continuous_conj.measurable.comp_aemeasurable (h.meas (S.flip j))

theorem Op.mble {K : E → F} (h : S.Op s T t K C) (hf : S.Mble s f μ) :
    T.Mble t (fun i => K (f i)) μ :=
  (mble_val_iff.mpr (h.clm.continuous.comp_aestronglyMeasurable hf.pack)).congr
    (hf.val_pack.fun_comp K)

theorem Mble.op_apply (hf : S.Mble s f μ) {K : α → E → F}
    (ho : ∀ᵐ i ∂μ, S.Op s T t (K i) C)
    (hk : ∀ x, S.Has s x → T.Mble t (fun i => K i x) μ) :
    T.Mble t (fun i => K i (f i)) μ := by
  classical
  refine ⟨(ho.and hf.ae).mono fun _ hi => hi.1.has hi.2, fun j => ?_⟩
  -- Carathéodory measurability, applied over the completion of μ.
  let L (x : S.Space s) (i : α) : ℂ :=
    if S.Op s T t (K i) C then T.read (K i x.val) j else 0
  have hm (x : S.Space s) : AEMeasurable (L x) μ :=
    ((hk _ x.property).meas j).congr (ho.mono fun _ hi => (ite_eq_left hi).symm)
  have hc (i : α) : Continuous (fun x => L x i) := by
    unfold L
    split
    · rename_i hi
      exact (T.coord t j).continuous.comp hi.clm.continuous
    · exact continuous_const
  have hL : Measurable (fun p : S.Space s × NullMeasurableSpace α μ => L p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hc (fun x => (hm x).nullMeasurable)
  have hval : Measurable (fun i : NullMeasurableSpace α μ => S.pack s (f i)) :=
    hf.pack.aemeasurable.nullMeasurable
  have hdiag : NullMeasurable (fun i => L (S.pack s (f i)) i) μ :=
    hL.comp (hval.prodMk measurable_id)
  apply hdiag.aemeasurable.congr
  filter_upwards [ho, hf.ae] with i hi hx
  simp only [L, ite_eq_left hi, hx.pack_val]

theorem ContOn.mble [TopologicalSpace α] [OpensMeasurableSpace α] {d : Set α}
    (h : S.ContOn s f d) (hd : MeasurableSet d) : S.Mble s f (μ.restrict d) :=
  ⟨(ae_restrict_mem hd).mono fun _ hi => h.has hi,
    fun j => (h.read j).aemeasurable hd⟩

theorem intble_val_iff {f : α → S.Space s} :
    S.Intble s (fun i => (f i).val) μ ↔ Integrable f μ :=
  ⟨fun h => (integrable_norm_iff (mble_val_iff.mp h.mble)).mp h.int,
    fun h => ⟨mble_val_iff.mpr h.1, h.norm⟩⟩

theorem Intble.congr (h : S.Intble s f μ) (he : f =ᵐ[μ] g) : S.Intble s g μ :=
  ⟨h.mble.congr he, h.int.congr (he.fun_comp (S.norm s))⟩

theorem Intble.pack (h : S.Intble s f μ) :
    Integrable (fun i => S.pack s (f i)) μ :=
  intble_val_iff.mp (h.congr h.mble.val_pack.symm)

theorem Intble.ae (h : S.Intble s f μ) : ∀ᵐ i ∂μ, S.Has s (f i) :=
  h.mble.ae

theorem Intble.read (h : S.Intble s f μ) (j : S.Idx) :
    Integrable (fun i => S.read (f i) j) μ :=
  ((S.coord s j).integrable_comp h.pack).congr
    (h.mble.val_pack.fun_comp fun x => S.read x j)

theorem Intble.mono_measure {ν : Measure α} (h : S.Intble s f μ) (hle : ν ≤ μ) :
    S.Intble s f ν :=
  ⟨h.mble.mono_measure hle, h.int.mono_measure hle⟩

theorem Intble.subset {d e : Set α} (h : S.Intble s f (μ.restrict d)) (he : e ⊆ d) :
    S.Intble s f (μ.restrict e) :=
  h.mono_measure (Measure.restrict_mono he le_rfl)

theorem ContOn.intble [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    [IsFiniteMeasureOnCompacts μ] {d : Set α} (h : S.ContOn s f d) (hc : IsCompact d) :
    S.Intble s f (μ.restrict d) :=
  ⟨h.mble hc.measurableSet, h.norm.integrableOn_compact hc⟩

theorem intble_zero (S : HScale E) (s : ℝ) (μ : Measure α) : S.Intble s 0 μ :=
  (intble_val_iff (f := 0)).mpr (integrable_zero _ _ _)

theorem Intble.add (h : S.Intble s f μ) (k : S.Intble s g μ) :
    S.Intble s (fun i => f i + g i) μ :=
  (intble_val_iff.mpr (h.pack.add k.pack)).congr (h.mble.val_pack.add k.mble.val_pack)

theorem Intble.sub (h : S.Intble s f μ) (k : S.Intble s g μ) :
    S.Intble s (fun i => f i - g i) μ :=
  (intble_val_iff.mpr (h.pack.sub k.pack)).congr (h.mble.val_pack.sub k.mble.val_pack)

theorem Intble.smul (z : ℂ) (h : S.Intble s f μ) :
    S.Intble s (fun i => z • f i) μ :=
  (intble_val_iff.mpr (h.pack.smul z)).congr (EventuallyEq.rfl.smul h.mble.val_pack)

theorem Intble.bar (h : S.Intble s f μ) : S.Intble s (fun i => S.bar (f i)) μ :=
  ⟨h.mble.bar, by simp only [norm_bar]; exact h.int⟩

theorem Op.intble {K : E → F} (h : S.Op s T t K C) (hf : S.Intble s f μ) :
    T.Intble t (fun i => K (f i)) μ :=
  (intble_val_iff.mpr (h.clm.integrable_comp hf.pack)).congr (hf.mble.val_pack.fun_comp K)

theorem Intble.lower (h : S.Intble s f μ) (hle : t ≤ s) : S.Intble t f μ :=
  (S.op_lower hle).intble h

theorem Intble.mass (h : S.Intble s f μ) : S.Mass s f μ (S.lOne s f μ) :=
  ⟨h, le_rfl⟩

theorem Mble.mass (h : S.Mble s f μ) {b : α → ℝ} (hb : Integrable b μ)
    (hle : ∀ᵐ i ∂μ, S.norm s (f i) ≤ b i) : S.Mass s f μ (∫ i, b i ∂μ) := by
  have hi : S.Intble s f μ := by
    refine ⟨h, hb.mono' h.norm.aestronglyMeasurable ?_⟩
    filter_upwards [hle] with i hi
    rwa [Real.norm_eq_abs, abs_of_nonneg (S.norm_nonneg _ _)]
  exact ⟨hi, integral_mono_ae hi.int hb hle⟩

theorem Mass.nonneg (h : S.Mass s f μ r) : 0 ≤ r :=
  le_trans (integral_nonneg fun _ => S.norm_nonneg _ _) h.bound

theorem Mass.mono (h : S.Mass s f μ r) (hle : r ≤ C) : S.Mass s f μ C :=
  ⟨h.intble, h.bound.trans hle⟩

theorem Mass.add (h : S.Mass s f μ r) (k : S.Mass s g μ C) :
    S.Mass s (fun i => f i + g i) μ (r+C) := by
  have hf := h.intble.int
  have hg := k.intble.int
  refine ((h.intble.mble.add k.intble.mble).mass (hf.add hg) ?_).mono ?_
  · filter_upwards [h.intble.ae, k.intble.ae] with _ h₁ h₂ using h₁.norm_add_le h₂
  · rw [integral_add' hf hg]
    exact add_le_add h.bound k.bound

theorem Mass.lower (h : S.Mass s f μ r) (hle : t ≤ s) : S.Mass t f μ r :=
  ((h.intble.mble.lower hle).mass h.intble.int
    (h.intble.ae.mono fun _ hi => hi.norm_mono hle)).mono h.bound

theorem Mass.mono_measure {ν : Measure α} (h : S.Mass s f μ r) (hle : ν ≤ μ) :
    S.Mass s f ν r := by
  refine ⟨h.intble.mono_measure hle, le_trans ?_ h.bound⟩
  exact integral_mono_measure hle (Eventually.of_forall fun _ => S.norm_nonneg _ _) h.intble.int

theorem Mass.subset {d e : Set α} (h : S.Mass s f (μ.restrict d) r) (he : e ⊆ d) :
    S.Mass s f (μ.restrict e) r :=
  h.mono_measure (Measure.restrict_mono he le_rfl)

theorem Mass.op_apply (hf : S.Mass s f μ r) {K : α → E → F} (hC : 0 ≤ C)
    (ho : ∀ᵐ i ∂μ, S.Op s T t (K i) C)
    (hk : ∀ x, S.Has s x → T.Mble t (fun i => K i x) μ) :
    T.Mass t (fun i => K i (f i)) μ (C*r) := by
  refine ((hf.intble.mble.op_apply ho hk).mass (hf.intble.int.const_mul C) ?_).mono ?_
  · filter_upwards [ho, hf.intble.ae] with _ h hx using h.norm_le hx
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hf.bound hC

theorem Intble.op_apply (hf : S.Intble s f μ) {K : α → E → F}
    (ho : ∀ᵐ i ∂μ, S.Op s T t (K i) C)
    (hk : ∀ x, S.Has s x → T.Mble t (fun i => K i x) μ) :
    T.Intble t (fun i => K i (f i)) μ :=
  (hf.mass.op_apply (le_max_left 0 C)
    (ho.mono fun _ hi => hi.mono (le_max_right 0 C)) hk).intble

end Measure

section Time
open Extensions

variable {u v f g : ℝ → E} {a b c : ℝ} {I : Set ℝ}

theorem Mble.mass_const
    (h : S.Mble s f (volume.restrict (uIcc a b)))
    (hb : ∀ᵐ p ∂volume.restrict (uIcc a b), S.norm s (f p) ≤ C) :
    S.Mass s f (volume.restrict (uIcc a b)) (|b-a| * C) := by
  have hm := h.mass (integrableOn_const isCompact_uIcc.measure_lt_top.ne) hb
  rwa [setIntegral_const, Real.volume_real_interval, smul_eq_mul] at hm

private theorem cong {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {v w : ℝ → G}
    (he : v =ᵐ[volume.restrict (uIcc a b)] w) :
    (∫ p in a..b, v p) = ∫ p in a..b, w p :=
  intervalIntegral.integral_congr_ae_restrict
    (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) he)

theorem intv_congr (S : HScale E) (he : f =ᵐ[volume.restrict (uIcc a b)] g) :
    S.intv a b f = S.intv a b g :=
  congrArg S.write (funext fun j => cong (he.fun_comp fun x => S.read x j))

theorem val_intervalIntegral {f : ℝ → S.Space s}
    (hf : IntervalIntegrable f volume a b) :
    (∫ p in a..b, f p).val = S.intv a b (fun p => (f p).val) := by
  refine (Space.property _).write_read.symm.trans ?_
  exact congrArg S.write (funext fun j => ((S.coord s j).intervalIntegral_comp_comm hf).symm)

theorem Intble.intervalIntegrable (h : S.Intble s f (volume.restrict (uIcc a b))) :
    IntervalIntegrable (fun p => S.pack s (f p)) volume a b := by
  rw [intervalIntegrable_iff']
  exact h.pack

theorem Intble.val_intervalIntegral_pack (h : S.Intble s f (volume.restrict (uIcc a b))) :
    (∫ p in a..b, S.pack s (f p)).val = S.intv a b f :=
  (val_intervalIntegral h.intervalIntegrable).trans (S.intv_congr h.mble.val_pack)

theorem Mass.intv_bd (h : S.Mass s f (volume.restrict (uIcc a b)) r) :
    S.Bd s (S.intv a b f) r := by
  rw [← h.intble.val_intervalIntegral_pack]
  refine (Space.bd _).mono ?_
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans (le_trans ?_ h.bound)
  refine le_of_eq (integral_Icc_eq_integral_Ioc.symm.trans ?_)
  exact integral_congr_ae (h.intble.ae.mono fun _ hi => hi.pack_norm)

theorem intv_self (S : HScale E) (a : ℝ) (f : ℝ → E) : S.intv a a f = 0 := by
  simp only [intv, intervalIntegral.integral_same]
  exact S.write_zero

theorem Intble.read_intv (h : S.Intble s f (volume.restrict (uIcc a b))) (j : S.Idx) :
    S.read (S.intv a b f) j = ∫ p in a..b, S.read (f p) j := by
  rw [← h.val_intervalIntegral_pack]
  exact ((S.coord s j).intervalIntegral_comp_comm h.intervalIntegrable).symm.trans
    (cong (h.mble.val_pack.fun_comp fun x => S.read x j))

theorem Op.intv {K : E → F} (h : S.Op s T t K C)
    (hf : S.Intble s f (volume.restrict (uIcc a b))) :
    K (S.intv a b f) = T.intv a b (fun p => K (f p)) := by
  have hi : IntervalIntegrable (fun p => h.clm (S.pack s (f p))) volume a b := by
    rw [intervalIntegrable_iff']
    exact h.clm.integrable_comp hf.pack
  rw [← hf.val_intervalIntegral_pack, ← h.clm_val,
    ← h.clm.intervalIntegral_comp_comm hf.intervalIntegrable, val_intervalIntegral hi]
  exact T.intv_congr (hf.mble.val_pack.fun_comp K)

theorem Intble.intv_has (h : S.Intble s f (volume.restrict (uIcc a b))) :
    S.Has s (S.intv a b f) :=
  h.mass.intv_bd.has

theorem Intble.read_intervalIntegrable (h : S.Intble s f (volume.restrict (uIcc a b)))
    (j : S.Idx) : IntervalIntegrable (fun p => S.read (f p) j) volume a b := by
  rw [intervalIntegrable_iff']
  exact h.read j

theorem Intble.intv_add (h : S.Intble s f (volume.restrict (uIcc a b)))
    (k : S.Intble s g (volume.restrict (uIcc a b))) :
    S.intv a b (fun p => f p + g p) = S.intv a b f + S.intv a b g := by
  apply S.read_injective; funext j
  rw [(h.add k).read_intv, read_add, Pi.add_apply, h.read_intv, k.read_intv,
    ← intervalIntegral.integral_add (h.read_intervalIntegrable j) (k.read_intervalIntegrable j)]
  simp only [read_add, Pi.add_apply]

theorem Intble.intv_split (hf : S.Intble s f (volume.restrict I)) (ho : OrdConnected I)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    S.intv a c f = S.intv a b f + S.intv b c f := by
  have h := hf.subset (ho.uIcc_subset ha hb)
  have k := hf.subset (ho.uIcc_subset hb hc)
  rw [← h.val_intervalIntegral_pack, ← k.val_intervalIntegral_pack,
    ← (hf.subset (ho.uIcc_subset ha hc)).val_intervalIntegral_pack,
    ← intervalIntegral.integral_add_adjacent_intervals h.intervalIntegrable k.intervalIntegrable,
    Space.val_add]

theorem Prim.subset {J : Set ℝ} (h : S.Prim u f I) (hs : J ⊆ I) :
    S.Prim u f J :=
  fun j a ha b hb => h j a (hs ha) b (hs hb)

theorem Prim.congr (h : S.Prim u f I) (ho : OrdConnected I) (he : EqOn v u I)
    (hg : g =ᵐ[volume.restrict I] f) : S.Prim v g I := by
  intro j a ha b hb
  have e : (fun p => S.read (g p) j) =ᵐ[volume.restrict (uIoc a b)]
      fun p => S.read (f p) j :=
    ae_mono (Measure.restrict_mono ((uIoc_subset_uIcc).trans (ho.uIcc_subset ha hb)) le_rfl)
      (hg.fun_comp fun x => S.read x j)
  rw [he ha, he hb, intervalIntegral.integral_congr_ae_restrict e,
    intervalIntegrable_congr_ae e]
  exact h j a ha b hb

theorem prim_const (S : HScale E) (x : E) (I : Set ℝ) :
    S.Prim (fun _ => x) 0 I := by
  intro j a _ b _
  simp only [Pi.zero_apply, read_zero, intervalIntegral.integral_zero, add_zero]
  exact ⟨intervalIntegrable_const, trivial⟩

theorem Prim.add (h : S.Prim u f I) (k : S.Prim v g I) :
    S.Prim (fun p => u p + v p) (fun p => f p + g p) I := by
  intro j a ha b hb
  obtain ⟨hi, he⟩ := h j a ha b hb
  obtain ⟨ki, ke⟩ := k j a ha b hb
  simp only [read_add, Pi.add_apply, intervalIntegral.integral_add hi ki, he, ke]
  exact ⟨hi.add ki, add_add_add_comm ..⟩

theorem Prim.smul (z : ℂ) (h : S.Prim u f I) :
    S.Prim (fun p => z • u p) (fun p => z • f p) I := by
  intro j a ha b hb
  obtain ⟨hi, he⟩ := h j a ha b hb
  simp only [read_smul, Pi.smul_apply, intervalIntegral.integral_smul, he, smul_add]
  exact ⟨hi.smul z, trivial⟩

theorem Prim.sub (h : S.Prim u f I) (k : S.Prim v g I) :
    S.Prim (fun p => u p - v p) (fun p => f p - g p) I := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (k.smul (-1))

theorem Prim.bar (h : S.Prim u f I) :
    S.Prim (fun p => S.bar (u p)) (fun p => S.bar (f p)) I := by
  intro j a ha b hb
  obtain ⟨hi, he⟩ := h (S.flip j) a ha b hb
  simp only [read_bar, he, map_add]
  constructor
  · exact ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hi.1.integrable,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hi.2.integrable⟩
  · simp only [intervalIntegral, integral_conj, map_sub]

theorem Prim.eq (h : S.Prim u f I) (hf : S.Intble s f (volume.restrict I))
    (ho : OrdConnected I) (ha : a ∈ I) (hb : b ∈ I) :
    u b = u a + S.intv a b f := by
  apply S.read_injective; funext j
  rw [read_add, Pi.add_apply, (hf.subset (ho.uIcc_subset ha hb)).read_intv]
  exact (h j a ha b hb).2

theorem prim_of_intv
    (hf : ∀ a ∈ I, ∀ b ∈ I, S.Intble s f (volume.restrict (uIcc a b)))
    (he : ∀ a ∈ I, ∀ b ∈ I, u b = u a + S.intv a b f) :
    S.Prim u f I := by
  intro j a ha b hb
  refine ⟨(hf a ha b hb).read_intervalIntegrable j, ?_⟩
  rw [he a ha b hb, read_add, Pi.add_apply, (hf a ha b hb).read_intv]

theorem Intble.prim_iff (hf : S.Intble s f (volume.restrict I)) (ho : OrdConnected I) :
    S.Prim u f I ↔ ∀ a ∈ I, ∀ b ∈ I, u b = u a + S.intv a b f :=
  ⟨fun h _ ha _ hb => h.eq hf ho ha hb,
    prim_of_intv (fun _ ha _ hb => hf.subset (ho.uIcc_subset ha hb))⟩

theorem Intble.prim (hf : S.Intble s f (volume.restrict I)) (ho : OrdConnected I)
    (ha : a ∈ I) :
    S.Prim (fun p => S.intv a p f) f I :=
  (hf.prim_iff ho).mpr (fun _ hb _ hc => hf.intv_split ho ha hb hc)

theorem Intble.contOn (hf : S.Intble s f (volume.restrict I)) (ho : OrdConnected I)
    (ha : a ∈ I) :
    S.ContOn s (fun p => S.intv a p f) I := by
  have hi := (integrable_indicator_iff ho.measurableSet).mpr hf.pack
  refine (contOn_val_iff.mpr (hi.continuous_primitive a).continuousOn).congr ?_
  intro b hb
  beta_reduce
  rw [← (hf.subset (ho.uIcc_subset ha hb)).val_intervalIntegral_pack]
  exact congrArg Space.val (intervalIntegral.integral_congr fun p hp =>
    (indicator_of_mem (ho.uIcc_subset ha hb hp) (fun i => S.pack s (f i))).symm)

theorem Prim.contOn (h : S.Prim u f I) (hf : S.Intble s f (volume.restrict I))
    (ho : OrdConnected I) (ha : a ∈ I) (hu : S.Has s (u a)) :
    S.ContOn s u I :=
  (hu.contOn_const.add (hf.contOn ho ha)).congr fun _ hb => h.eq hf ho ha hb

theorem Prim.deriv_read (h : S.Prim u f I) (hf : S.ContOn s f I)
    (ho : OrdConnected I) (j : S.Idx) (a : ℝ) (ha : a ∈ I) :
    HasDerivWithinAt (fun z => S.read (u z) j) (S.read (f a) j) I a :=
  (((hf.read j).integral_hasDerivWithinAt ho ha ha).const_add _).congr
    (fun _ hb => (h j a ha _ hb).2) (h j a ha _ ha).2

theorem Prim.deriv (h : S.Prim u f I) (hf : S.ContOn s f I) (ho : OrdConnected I)
    (ha : a ∈ I) (hu : S.Has s (u a)) :
    HasDerivWithinAt (fun p => S.pack s (u p)) (S.pack s (f a)) I a := by
  have he (b) (hb : b ∈ I) :
      S.pack s (u b) = S.pack s (u a) + ∫ p in a..b, S.pack s (f p) := by
    rw [← pack_of_val (_ + _), Space.val_add, hu.pack_val]
    have hi := (hf.mono (ho.uIcc_subset ha hb)).intble (μ := volume) isCompact_uIcc
    rw [hi.val_intervalIntegral_pack]
    exact congrArg _ ((h.subset (ho.uIcc_subset ha hb)).eq hi ordConnected_uIcc
      left_mem_uIcc right_mem_uIcc)
  exact ((hf.pack.integral_hasDerivWithinAt ho ha ha).const_add _).congr he (he a ha)

theorem prim_of_deriv (S : HScale E) (ho : OrdConnected I)
    (hc : ∀ j, ContinuousOn (fun p => S.read (f p) j) I)
    (hd : ∀ j, ∀ p ∈ I,
      HasDerivWithinAt (fun z => S.read (u z) j) (S.read (f p) j) I p) :
    S.Prim u f I := by
  intro j a ha b hb
  have hs := ho.uIcc_subset ha hb
  have hi := ((hc j).mono hs).intervalIntegrable (μ := volume)
  exact ⟨hi, eq_add_of_sub_eq'
    (Ode.ftc_uIcc (fun p hp => (hd j p (hs hp)).mono hs) hi).symm⟩

theorem Op.prim {K : E → F} (h : S.Op s T t K C) (ho : OrdConnected I)
    (hf : S.Intble s f (volume.restrict I)) (hu : ∀ p ∈ I, S.Has s (u p))
    (hp : S.Prim u f I) :
    T.Prim (fun p => K (u p)) (fun p => K (f p)) I := by
  rw [(h.intble hf).prim_iff ho]
  intro a ha b hb
  have hi := hf.subset (ho.uIcc_subset ha hb)
  rw [hp.eq hf ho ha hb, h.add (hu a ha) hi.intv_has, h.intv hi]

end Time

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
