module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftPuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileFog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Env
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Soft profile calculus

For the soft retarded solver in tube continuation we work temporarily
at a shorter scale w^α than the final smooth scale w^q. Sources are
either smooth to this rate, or also have conormal concentration along
one sheet. We will use an iteration that boosts the size estimate for
the singular part while only preserving a fixed estimate for the smooth
remainder. Here we give bookkeeping lemmas for those profiles, including
for the nonlocal slab kernels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll RealArith Ultra.Grow

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

open MeasureTheory

variable [Setup]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {v v' p : ℝ} {f g : HF E}

section OrderZero

private lemma scaleLog :
    Env loss volume (Set.Icc 0 reach) (fun s => (w+s)⁻¹) 1 := by
  have hp [UIdx] {s : ℝ} (hs : s ∈ Set.Icc 0 reach) : 0 < w+s :=
    add_pos_of_pos_of_nonneg wpos hs.1
  have hi [UIdx] : IntegrableOn (fun s => (w+s)⁻¹) (Set.Icc 0 reach) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (continuousOn_const.add continuousOn_id).inv₀ (fun s hs => (hp hs).ne')
  refine ⟨.of_forall (fun _ hs => (inv_pos.mpr (hp hs)).le), .of_forall hi, ?_⟩
  have b : Real.log (1+reach) + Real.log w⁻¹ ≲[loss] 1 :=
    .add (.const _) inv_huge.log_subpow
  refine .trans (.of_le (.of_forall ?_) (.of_forall ?_)) b
  · intro _
    exact setIntegral_nonneg measurableSet_Icc (fun s hs => (inv_pos.mpr (hp hs)).le)
  · intro _
    have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 reach) :
        HasDerivAt (fun t : ℝ => Real.log (w+t)) ((w+s)⁻¹) s := by
      rw [Set.uIcc_of_le reach_pos.le] at hs
      simpa only [one_div] using ((hasDerivAt_id' s).const_add w).log (hp hs).ne'
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le reach_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Icc_of_le reach_pos.le).mpr hi),
      add_zero, Real.log_inv]
    exact add_le_add (Real.log_le_log (add_pos wpos reach_pos)
      (add_le_add Setup.lt.le le_rfl)) le_rfl

variable (W : Wavelet E F) {x : Hy (V 4)}

private lemma size_skim {s : Hy ℝ} (hs : Ev (0 ≤ s)) (hx : Ev (x ∈ slab))
    (hq : Ev (Quiet f)) (hf : Peak slab v f) :
    Size v (W.skim s f x) := by
  obtain ⟨_,hc,hp,h⟩ := Fathom.val_bound (K := loss) (fun _ hy => (hf.val hy).bound)
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => W.skim_sup ¡hs ¡hq ¡hp ¡h ¡hx)) (by vgrow [hc])

private lemma size_send_pd (hp : p ≤ 1) (hx : Ev (x ∈ slab))
    (hq : Ev (Quiet f)) (hf : Spot slab p v f) (i : Fin 4) :
    Size v (W.send (pd i f) x) := by
  unfold Size Wavelet.send
  simp only [Wavelet.run_integral]
  rw [show (fun [UIdx] => w^v) = fun [UIdx] => w^v * 1 by simp]
  refine scaleLog.envelope (.of_forall measurableSet_Icc) (fun s hs => ?_)
  have hs₀ : Ev (0 ≤ s) := hs.mono fun h => h.1
  let a : Hy ℝ := ‖W.skim s (pd i f) x‖
  have h₁ : w * a ≲[loss] w ^ v := by
    have hh := size_skim W hs₀ hx (filter_all _ => (¡hq).pd i) (hf.pd i).peak
    have hw : Size 1 w := by simpa only [Real.rpow_one] using Size.wp 1
    exact Size.real.mp ((hw.product hh.norm).mono (by rarith [hp]))

  have h₂ : s * a ≲[loss] w ^ v := by
    refine .trans (.of_abs_le ?_) (size_skim (W.derived i) hs₀ hx hq hf.peak).bound
    filter_upwards [hs₀,hq] with _ hs hq
    rw [← W.skim_derived hq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs]
  have h : (w+s) * a ≲[loss] w ^ v := by simp only [add_mul]; exact .add h₁ h₂
  have pos : Ev (0 < w+s) := hs₀.mono (add_pos_of_pos_of_nonneg wpos)
  change a ≲[loss] w^v * (w+s)⁻¹
  vgrow [h, pos]

/-- No power loss for the order-zero operator: using the scale cost
min(1/w,1/s) for a derivative gives only a logarithm. -/
lemma Spot.pd_send [CompleteSpace F] (hp : p ≤ 1) (hq : Ev (Quiet f))
    (hf : Spot slab p v f) (i : Fin 4) : Spot slab p v (pd i (W.send f)) := by
  have hs := (hf.send W hq).fine
  refine ⟨filter_all _ => (¡hs).pd i, fun l x hx => ?_⟩
  refine (size_send_pd W hp hx (filter_all _ => (¡hq).pds l) (hf.pds l) i).congr ?_
  filter_upwards [hq,hs] with _ hq hs
  rw [pds_pd_comm (l := l) (f := W.send f) (by rw [← Nat.cast_add_one]; exact hs.low),
    ← W.send_pds hq,
    W.send_pd (hq.pds l)]

end OrderZero

/-! ## Puff calculus -/

variable [Pick] {α : ℝ} {e s : Bool} {j : ℕ}

omit [Pick] in
lemma Quiet.post [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [UIdx] {u : Fld F} {f : Fld E} {L : F → E → G}
    (hl : IsBilinearMap ℝ L) (hu : Fine u) (hf : Quiet f) :
    Quiet (fun x => L (u x) (f x)) :=
  ⟨hu.bi hl hf.toFine, fun x hx => by rw [hf.still x hx]; exact (linearRight hl _).map_zero⟩

namespace Soft
omit [Setup] [Pick]

/-- Exponent for our short scale; gain α − q. -/
structure Short (α : ℝ) : Prop where
  lo : q < α
  hi : α ≤ q + q/4

lemma Short.pos (h : Short α) : 0 < α := (show 0 < q from by norm_num [q]).trans h.lo
lemma Short.one (h : Short α) : α < 1 := h.hi.trans_lt (by norm_num [q])

end Soft

namespace Puff
open Soft

lemma change {g : HF F} {j' : ℕ} (hf : Puff α e s j v f)
    (h : Rod q s j' v' g) (hq : Ev (Quiet g))
    (he : Ev (∀ x ∈ slab, f x = 0 → g x = 0)) :
    Puff α e s j' v' g where
  toRod := h
  quiet := hq
  thin := by
    obtain ⟨C,hC,h⟩ := hf.thin
    exact ⟨C,hC,filter_all _ => fun x hx hn => (¡h) x hx (mt ((¡he) x hx) hn)⟩
  early e := by
    obtain ⟨C,hC,h⟩ := hf.early e
    exact ⟨C,hC,filter_all _ => fun x hx hn => (¡h) x hx (mt ((¡he) x hx) hn)⟩

lemma reweight {j' : ℕ} (hf : Puff α e s j v f) (h : Rod q s j' v' f) :
    Puff α e s j' v' f :=
  hf.change h hf.quiet (.of_forall fun _ _ => id)

lemma congr (hf : Puff α e s j v f) (h : Ev (f = g)) : Puff α e s j v g :=
  hf.change (hf.toRod.congr h) (filter_all _ => ¡h ▸ ¡hf.quiet)
    (filter_all _ => by rw [¡h]; exact fun _ _ => id)

lemma zero : Puff α e s j v (E := E) 0 :=
  ⟨.zero, .of_forall .zero,
   ⟨1, one_pos, .of_forall fun _ _ h => absurd rfl h⟩,
   fun _ => ⟨1, one_pos, .of_forall fun _ _ h => absurd rfl h⟩⟩

variable [Ready]

lemma add (hf : Puff α e s j v f) (hg : Puff α e s j v g) : Puff α e s j v (f+g) where
  toRod := hf.toRod.add hg.toRod
  quiet := filter_all _ => (¡hf.quiet).add ¡hg.quiet
  thin := by
    obtain ⟨C,hC,h⟩ := hf.thin
    obtain ⟨D,_,k⟩ := hg.thin
    refine ⟨max C D, lt_max_of_lt_left hC, ?_⟩
    filter_upwards [h, k] with i h k x hx hn
    by_cases hf : f x = 0
    · rw [Pi.add_apply, hf, zero_add] at hn
      exact tube_mono (mul_le_mul_of_nonneg_right (le_max_right ..) (wppos _).le) (k x hx hn)
    · exact tube_mono (mul_le_mul_of_nonneg_right (le_max_left ..) (wppos _).le) (h x hx hf)
  early e := by
    obtain ⟨C,hC,h⟩ := hf.early e
    obtain ⟨D,_,k⟩ := hg.early e
    refine ⟨max C D, lt_max_of_lt_left hC, ?_⟩
    filter_upwards [h, k] with i h k x hx hn
    by_cases hf : f x = 0
    · rw [Pi.add_apply, hf, zero_add] at hn
      exact (k x hx hn).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_right ..) (wppos _).le))
    · exact (h x hx hf).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_left ..) (wppos _).le))

lemma neg (hf : Puff α e s j v f) : Puff α e s j v (-f) :=
  hf.change hf.toRod.neg (filter_all _ => (¡hf.quiet).neg)
    (.of_forall fun _ _ h => neg_eq_zero.mpr h)

lemma sub (hf : Puff α e s j v f) (hg : Puff α e s j v g) : Puff α e s j v (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mono (hf : Puff α e s j v f) (h : v' ≤ v) : Puff α e s j v' f :=
  hf.reweight (hf.toRod.mono h)

lemma map [FiniteDimensional ℝ E] {L : E → F} (hl : IsLinearMap ℝ L)
    (hf : Puff α e s j v f) : Puff α e s j v (fun x => L (f x)) :=
  hf.change (hf.toRod.map hl) (filter_all _ => (¡hf.quiet).map hl)
    (.of_forall fun x _ h => by rw [h]; exact hl.map_zero)

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {u : HF F}
    {L : F → E → G} (hl : IsBilinearMap ℝ L) (hu : Spot slab q v' u)
    (hf : Puff α e s j v f) :
    Puff α e s j (v+v') (fun x => L (u x) (f x)) :=
  hf.change (hf.toRod.bi_spot (L := fun x y => L y x) (reverse_bi (L := L) hl)
    hu (by norm_num [q₀,q]))
    (filter_all _ => (¡hf.quiet).post hl ¡hu.fine)
    (.of_forall fun x _ h => by rw [h]; exact (linearRight hl _).map_zero)

lemma sharpen (hf : Puff α e s j v f)
    (h : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      ‖f (chart s z)‖ ≲[loss] w^v' * rate q z ^ j) :
    Puff α e s j v' f :=
  hf.reweight (hf.toRod.sharpen (by norm_num [q]) h)

lemma atRay (hf : Puff α e s j v f) (ha : Short α) {z : Hy (V 4)}
    (hz : Ev (z ∈ slab ∩ disc r)) (hn : Ev (f (chart s z) ≠ 0)) :
    Size α (transverse z) := by
  obtain ⟨C,_,h⟩ := hf.thin
  have hc : C * w^α ≺ r := by vgrow [wp_small ha.pos, Setup.r_pos]
  have hpt := RayPt.of_chart s hz
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (show C * w^α ≲[loss] w^α from by vgrow [])
  filter_upwards [hc.lt, h, hn, loaded, hpt.onRay, hpt.slabX] with _ hc h hn L H hx
  have hc' : C * w^α ≤ r :=
    (le_abs_self _).trans (hc.le.trans (abs_of_pos Setup.r_pos).le)
  exact le_of_lt ((H.inTube L hc').mp (h _ hx hn))

/-- Raising depth on a puff improves the size exponent by the short
scale α (as compared with q for a general Rod). -/
lemma raise (hf : Puff α e s j v f) (ha : Short α) :
    Puff α e s (j+1) (v+α) f := by
  refine (hf.reweight hf.toRod.deeper).sharpen fun z hz => ?_
  by_cases hn : Ev (f (chart s z) ≠ 0)
  · have hd := (hf.atRay ha hz hn).bound
    have hg : girth z ≲[loss] w^α :=
      .add (by simpa using wp_bound ha.one.le) hd
    simp only [wp_add, pow_succ]
    vgrow [hf.toRod.val hz, hg, girth_posEv z, inv_girth_rate (z := z) (p := q)]
  · apply Budget.Bound.of_abs_le
    filter_upwards [ev_not.mpr hn] with _ hn
    rw [not_ne_iff.mp hn, norm_zero, abs_zero]
    exact abs_nonneg _

open Filter Topology

omit [Pick] [Ready] in
private lemma support_parts [UIdx] (h : Span) {f : Fld E} (hf : Fine f)
    {K : Set (V 4)} (he : ∀ x ∈ slab, f x ≠ 0 → x ∈ K)
    (x : V 4) (hx : x ∈ slab) (hn : parts f x ≠ 0) : x ∈ closure K := by
  by_contra hk
  have hh : (0 : Fld E) =ᶠ[𝓝[slab] x] f := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hk)] with y hy hn
    exact (not_ne_iff.mp (mt (he y hy) fun h => hn (subset_closure h))).symm
  have hz : HasFDerivWithinAt (𝕜 := ℝ) f 0 slab x :=
    (hasFDerivAt_const (0 : E) x).hasFDerivWithinAt.congr_of_eventuallyEq hh.symm
      (not_ne_iff.mp (mt (he x hx) fun h => hk (subset_closure h)))
  have eq := (h.start.unique x hx).eq (hf.diff x).hasFDerivAt.hasFDerivWithinAt hz
  apply hn
  funext i
  unfold parts SmoothBranching.pd
  rw [eq]
  rfl

protected lemma parts (hf : Puff α e s j v f) : Puff α e s (j+1) v (parts f) where
  toRod := hf.toRod.parts (by norm_num [q₀,q])
  quiet := filter_all _ => (¡hf.quiet).parts
  thin := by
    obtain ⟨C,hC,h⟩ := hf.thin
    refine ⟨C+1, by positivity, ?_⟩
    filter_upwards [h, loaded, hf.fine] with _ h L hf x hx hn
    exact L.closure_tube (mul_lt_mul_of_pos_right (lt_add_one _) (wppos α))
      (support_parts L.toSpan hf h x hx hn)
  early e := by
    obtain ⟨C,hC,h⟩ := hf.early e
    refine ⟨C,hC, ?_⟩
    filter_upwards [h, span, hf.fine] with _ h H hf x hx hn
    let K := {y : V 4 | y 0 ≤ crossing + C * w^q}
    have hc : IsClosed K := isClosed_le (continuous_apply 0) continuous_const
    exact hc.closure_subset (support_parts H hf h x hx hn)

protected lemma pd [FiniteDimensional ℝ E] (hf : Puff α e s j v f) (i : Fin 4) :
    Puff α e s (j+1) v (pd i f) :=
  hf.parts.map (ContinuousLinearMap.proj i).isLinear

end Puff

namespace Soft

/-- A quiet profile, plus smooth remainder with short-scale rate. -/
structure Mist (α : ℝ) (e s : Bool) (j : ℕ) (v : ℝ) (f : HF E) : Prop where
  quiet : Ev (Quiet f)
  split : ∃ g : HF E, Puff α e s j v g ∧ Spot slab α 1.975 (f-g)

namespace Mist

lemma fine (hf : Mist α e s j v f) : Ev (Fine f) :=
  filter_all _ => (¡hf.quiet).toFine

lemma ofPuff (hf : Puff α e s j v f) : Mist α e s j v f :=
  ⟨hf.quiet, f, hf, by simp only [sub_self]; exact .zero⟩

lemma ofSpot (hq : Ev (Quiet f)) (hf : Spot slab α 1.975 f) : Mist α e s j v f :=
  ⟨hq, 0, .zero, by simpa only [sub_zero]⟩

lemma zero : Mist α e s j v (E := E) 0 := ofPuff .zero

lemma congr (hf : Mist α e s j v f) (h : Ev (f = g)) : Mist α e s j v g := by
  obtain ⟨a, ha, hd⟩ := hf.split
  exact ⟨filter_all _ => ¡h ▸ ¡hf.quiet, a,ha,hd.congr (filter_all _ => by rw [¡h])⟩

variable [Ready]

lemma add (hf : Mist α e s j v f) (hg : Mist α e s j v g) : Mist α e s j v (f+g) := by
  obtain ⟨a,ha,hd⟩ := hf.split
  obtain ⟨b,hb,he⟩ := hg.split
  refine ⟨filter_all _ => (¡hf.quiet).add ¡hg.quiet, a+b, ha.add hb,
    (hd.add he).congr (.of_forall ?_)⟩
  intro _; exact (add_sub_add_comm ..).symm

lemma neg (hf : Mist α e s j v f) : Mist α e s j v (-f) := by
  obtain ⟨a,ha,hd⟩ := hf.split
  exact ⟨filter_all _ => (¡hf.quiet).neg, -a, ha.neg, hd.neg.congr (.of_forall (by intro; exact neg_sub' ..))⟩

lemma sub (hf : Mist α e s j v f) (hg : Mist α e s j v g) : Mist α e s j v (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mono (hf : Mist α e s j v f) (h : v' ≤ v) : Mist α e s j v' f := by
  obtain ⟨a,ha,hd⟩ := hf.split
  exact ⟨hf.quiet, a, ha.mono h, hd⟩

lemma raise (ha : Short α) (hf : Mist α e s j v f) : Mist α e s (j+1) (v+α) f := by
  obtain ⟨a,h,hd⟩ := hf.split
  exact ⟨hf.quiet, a, h.raise ha, hd⟩

lemma deeper (ha : Short α) (hf : Mist α e s j v f) : Mist α e s (j+1) v f :=
  (hf.raise ha).mono (le_add_of_nonneg_right ha.pos.le)

lemma sum {ι : Type} {t : Finset ι} {u : Hy (ι → Fld E)}
    (h : ∀ i ∈ t, Mist α e s j v (u i)) : Mist α e s j v (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hw ih =>
    simp only [Finset.sum_insert hw]
    exact (h _ (by simp)).add (ih fun _ hi => h _ (by simp [hi]))

variable [FiniteDimensional ℝ E]

lemma map {L : E → F} (hl : IsLinearMap ℝ L) (hf : Mist α e s j v f) :
    Mist α e s j v (fun x => L (f x)) := by
  obtain ⟨a,h,hd⟩ := hf.split
  exact ⟨filter_all _ => (¡hf.quiet).map hl, _, h.map hl,
    (hd.map hl).congr (.of_forall <| funext (fun _ => hl.map_sub ..))⟩

lemma pi {ι : Type} [Fintype ι] {u : Hy (ι → Fld E)}
    (h : ∀ i, Mist α e s j v (u i)) : Mist α e s j v (fun x i => u i x) := by
  classical
  refine (sum (t := Finset.univ) fun i _ => (h i).map
    (LinearMap.single ℝ (fun _ => E) i).isLinear).congr (.of_forall ?_)
  intro _
  funext x
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single _

variable [FiniteDimensional ℝ F]

lemma bi (ha : Short α) {L : F → E → G} (hl : IsBilinearMap ℝ L)
    {u : HF F} (hu : Spot slab q 0 u) (hf : Mist α e s j v f) :
    Mist α e s j v (fun x => L (u x) (f x)) := by
  obtain ⟨a,h,hd⟩ := hf.split
  refine ⟨filter_all _ => (¡hf.quiet).post hl ¡hu.fine, fun x => L (u x) (a x),
    (h.bi hl hu).mono (by simp), ?_⟩
  refine (((hu.rate ha.lo.le).bi hl hd).mono (by simp)).congr ?_
  exact .of_forall (funext fun _ => (linearRight hl _).map_sub ..)

lemma pair {u : HF F} (hf : Mist α e s j v f) (hu : Mist α e s j v u) :
    Mist α e s j v (fun x => (f x, u x)) :=
  ((hf.map (LinearMap.inl ℝ E F).isLinear).add
    (hu.map (LinearMap.inr ℝ E F).isLinear)).congr
    (.of_forall <| funext fun _ => Prod.ext (add_zero _) (zero_add _))

variable [KernelRodAPI] (W : Wavelet E F)

private lemma sent (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    (hf : Mist α e s (j+1) v f) :
    Mist α e s j v (W.send f) ∧
      ∀ i, Mist α e s (j+1) v (pd i (W.send f)) := by
  obtain ⟨a,h,hd⟩ := hf.split
  have hq : Ev (Quiet (W.send f)) := filter_all _ => W.quiet_send ¡hf.quiet
  have hw : Ev (Quiet (f-a)) := filter_all _ => (¡hf.quiet).sub ¡h.quiet
  have eq : Ev (W.send (f-a) = W.send f - W.send a) :=
    filter_all _ => W.send_sub ¡hf.fine ¡h.fine
  obtain ⟨k,hk,_,hr⟩ := KernelRodAPI.on_puff W ha.lo ha.hi hj h
  have hs : 1.975 ≤ v - 5*α - α := by
    have h := ha.hi
    unfold q at h
    linarith only [hv,h]
  constructor
  · have he := (hd.send W hw).congr eq
    refine ⟨hq, k,hk, (he.add (hr.mono (by rarith [hs, ha.pos]))).congr ?_⟩
    exact .of_forall (sub_add_sub_cancel ..)
  · intro i
    have he := hd.pd_send W ha.one.le hw i
    refine ⟨filter_all _ => (¡hq).pd i, pd i k,hk.pd i,
      (he.add ((hr.pd i).mono hs)).congr ?_⟩
    filter_upwards [hq,h.fine,eq,hk.fine] with _ hq h eq hk
    funext x
    rw [eq, Pi.add_apply, pd_sub (hq.diff x) ((W.fine_send h).diff x),
      pd_sub ((W.fine_send h).diff x) (hk.diff x)]
    exact sub_add_sub_cancel ..

lemma send (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    (hf : Mist α e s (j+1) v f) : Mist α e s j v (W.send f) :=
  (hf.sent W ha hv hj).1

lemma pd_send (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    (hf : Mist α e s (j+1) v f) (i : Fin 4) :
    Mist α e s (j+1) v (pd i (W.send f)) :=
  (hf.sent W ha hv hj).2 i

lemma parts_send (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    (hf : Mist α e s (j+1) v f) :
    Mist α e s (j+1) v (parts (W.send f)) :=
  pi (hf.pd_send W ha hv hj)

end Mist
end Soft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
