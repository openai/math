module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Macro
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Rough synthesis

Mq. Assemble the weight, escape multiplier and frequency correction
from local data (`Music`, see Macro). The cost of differentiating
the correction may be large away from the Hamilton direction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.JGrow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology ContDiff

open SmoothBranching.Ultra.Budget

sb_fix_matrix

open MeasureTheory

section
variable {β : Budget} {A : Hy ℝ} {ι : Type*} {f : Hy (ι → ℝ)} {s : Finset ι}

lemma sum_bound (h : ∀ i ∈ s, f i ≲[β] A) : (∑ i ∈ s, f i) ≲[β] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    ugrow [h.1, ih h.2]

lemma sum_small (ha : Ev (A ≠ 0)) (h : ∀ i ∈ s, f i ≺[β] A) :
    (∑ i ∈ s, f i) ≺[β] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow [ha]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    ugrow [h.1, ih h.2]

lemma ev_each {p : Hy (ι → Prop)} (h : ∀ i ∈ s, Ev (p i)) :
    Ev (∀ i ∈ s, p i) :=
  (eventually_all_finset s).mpr h

end

lemma Plot.pre {E M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    {β : Budget} {A δ : Hy ℝ} {f : Hy (M → N)} {x : Hy E}
    (L : E →L[ℝ] M) (h : Plot β A δ f (L x)) :
    Plot β A δ (fun y => f (L y)) x := by
  have hj : AllJetAt β 1 (fun y => L y) 0 := by
    jgrow [show ‖(0:E)‖ ≲[β] 1 by simp only [norm_zero]; ugrow []]
  unfold Plot
  simp only [map_add, map_smul]
  exact hj.comp_left (h.congr_point (.of_forall (map_zero L).symm))

def tick (i : ℤ) : V 4 →L[ℝ] ℝ :=
  (2 ^ (-i) : ℝ) • ContinuousLinearMap.proj 0

lemma tick_apply (i : ℤ) (x : V 4) : tick i x = 2 ^ (-i) * x 0 := rfl

def gain (s : Tiles) (x : V 4) : ℝ :=
  ∑ i ∈ beats, 2 ^ (-i) * tile i (s i) x

/-- Derivative functional of the primitive contribution. -/
def give (i : ℤ) (s : Profile1) (x : V 4) : V 4 →L[ℝ] ℝ :=
  tile i s x • tick i + prim s (tick i x) • fderiv ℝ (lamp i) x

lemma prim_has {s : Profile1} (hs : Continuous s) (i : ℤ) (x : V 4) :
    HasFDerivAt (fun y => prim s (tick i y)) ((s (tick i x)) • tick i) x := by
  convert! (prim_diff hs (tick i x)).hasFDerivAt.comp x (tick i).hasFDerivAt using 1
  ext
  simp [mul_comm]

lemma give_has {s : Profile1} (hs : Continuous s) (i : ℤ) (x : V 4) :
    HasFDerivAt (tile i (prim s)) (give i s x) x := by
  rw [give, tile, mul_smul]
  exact ((lamp_cd i).contDiffAt.differentiableAt (by simp)).hasFDerivAt.mul (prim_has hs i x)

def award (s : Tiles) (x : V 4) := ∑ i ∈ beats, give i (s i) x

lemma award_has {s : Tiles} (hs : ∀ i ∈ beats, Continuous (s i))
    {x : V 4} (hx : x ∈ ann) :
    ∀ᶠ y in 𝓝 x, HasFDerivAt (mix (prim ∘ s)) (award s y) y := by
  filter_upwards [(mix_germ (prim ∘ s) hx).eventuallyEq_nhds] with y e
  exact (HasFDerivAt.fun_sum (fun i hi => give_has (hs i hi) i y)).congr_of_eventuallyEq e

/-! ## Spike boost -/

lemma pow_tick (i : ℤ) : Ev (0 < (2:ℝ)^i) ∧ (2 ^ i) ≐ 1 := by
  refine ⟨.of_forall (by intro; positivity), ?_⟩
  have e : Ev ((2:ℝ)^i ≠ 0) := .of_forall (by intro; positivity)
  ugrow [e, Ultra.Bound.const ((2:ℝ)^i), Ultra.Bound.const (((2:ℝ)^i)⁻¹)]

section
variable [Zoom] [Depth] {l : ℕ} {s : Hy Tiles} {x y k : Hy (V 4)}

def Ready (l : ℕ) (s : Hy Tiles) : Prop :=
  ∀ i : ℤ, Spurt l (s i)

namespace Ready

variable (h : Ready l s)
include h

lemma nn : Ev (∀ i ∈ beats, ∀ x, 0 ≤ tile i (s i) x) :=
  ev_each (fun i _ => (h i).nn.mono fun hn _ => mul_nonneg (lamp_nonneg ..) (hn _))

lemma one : Ev (∀ x ∈ ann, 1 ≤ weight s x) := by
  filter_upwards [h.nn] with _ hn x hx
  rw [weight, (mix_germ s hx).self_of_nhds]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i hi => hn i hi x))

lemma pos (hx : Ev (x ∈ ann)) : Ev (1 ≤ weight s x) := by
  filter_upwards [hx, h.one] with _ hx h using h _ hx

lemma tile_le {i : ℤ} (hi : i ∈ beats) (hx : Ev (x ∈ ann)) :
    Ev (tile i (s i) x ≤ weight s x) := by
  filter_upwards [hx, h.nn] with _ hx hn
  rw [weight, (mix_germ _ hx).self_of_nhds]
  exact (Finset.single_le_sum (fun i hi => hn i hi x) hi).trans (le_add_of_nonneg_left zero_le_one)

lemma local_cost {i : ℤ} (hi : i ∈ beats) (hx : Ev (x ∈ ann)) :
    lamp i x * (1 + s i (tick i x)) ≲ weight s x := by
  have e := h.tile_le hi hx
  change Ev (lamp i x * s i (tick i x) ≤ _) at e
  have nn : Ev (0 ≤ s i (tick i x)) := (h i).nn.mono fun h => h _
  ugrow [h.pos hx, e, nn, lamp_nn i x, (lamp_jet (β := Budget.base) i hx).val]

lemma gain_nn : Ev (0 ≤ gain s x) :=
  h.nn.mono fun hn => Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hn i hi x))

lemma gain_bound (hx : Ev (x ∈ ann)) :
    weight s x ≲[level l] 1 + gain s x := by
  have ht (i : ℤ) (hi : i ∈ beats) : tile i (s i) x ≲[level l] gain s x := by
    have he : Ev (0 ≤ tile i (s i) x ∧ 2 ^ (-i) * tile i (s i) x ≤ gain s x) :=
      h.nn.mono fun hn =>
        ⟨hn _ hi x, Finset.single_le_sum (fun (i : ℤ) hi =>
          mul_nonneg (show 0 ≤ (2:ℝ)^(-i) by positivity) (hn i hi x)) hi⟩
    ugrow [he, pow_tick (-i)]
  have e := hx.mono fun hx => (mix_germ s hx).self_of_nhds
  have hb := sum_bound (f := fun i => tile i (s i) x) ht
  unfold weight
  ugrow [e, hb, h.gain_nn (x := x)]

lemma choose (hx : Ev (x ∈ ann)) :
    ∃ i ∈ beats, Ev (dy (-i) x ∈ spotBand) ∧
      (1 + s i (tick i x)) ≲[subp] weight s x := by
  have ex : ∃ i ∈ beats, 1 ≲[subp] lamp i x := by
    by_contra! hf
    have v := sum_small (β := subp) (A := 1) (f := fun i => lamp i x)
      (.of_forall one_ne_zero) hf
    exact v (by ugrow [hx.mono partition])
  obtain ⟨i, hi, hl⟩ := ex
  have e : Ev (lamp i x ≠ 0) := by ugrow [hl]
  exact ⟨i, hi, e.mono lamp_hit, by ugrow [hl, h.local_cost hi hx]⟩

lemma award_gain (hx : Ev (x ∈ ann)) {v : Hy (V 4)}
    (hv : ‖v‖ ≲[level l] 1) :
    award s x v - gain s x * v 0 ≺[level l] 1 := by
  unfold award gain
  simp only [sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply sum_small (.of_forall one_ne_zero)
  intro i _
  simp only [give, add_apply, smul_apply, tick_apply, smul_eq_mul]
  have hb := (lamp_jet (β := level l) i hx).fderiv.val
  have he : Ev (‖fderiv ℝ (lamp i) x v‖ ≤ ‖fderiv ℝ (lamp i) x‖ * ‖v‖) :=
    .of_forall (ContinuousLinearMap.le_opNorm ..)
  simp only [← mul_assoc, mul_comm ((2:ℝ)^(-i)) (tile i _ _), add_sub_cancel_left]
  ugrow [he, hb, hv, (h i).prim_small (2 ^ (-i) * x 0)]

lemma prim_small (hx : Ev (x ∈ ann)) :
    mix (prim ∘ s) x ≺[level l] 1 := by
  have ht (i : ℤ) (_ : i ∈ beats) : tile i ((prim ∘ s) i) x ≺[level l] 1 := by
    change lamp i x * prim (s i) (tick i x) ≺[level l] 1
    ugrow [(h i).prim_small (tick i x), (lamp_jet (β := level l) i hx).val]
  have e := hx.mono fun hx => (mix_germ (prim ∘ s) hx).self_of_nhds
  ugrow [sum_small (f := fun i => tile i ((prim ∘ s) i) x)
    (.of_forall one_ne_zero) ht, e]

variable [Early] [Slow]

lemma cost_plus {i : ℤ} (hi : i ∈ beats) (hx : Ev (x ∈ ann)) :
    (lamp i x + r) * (1 + s i (tick i x)) ≲[subp] weight s x := by
  tempoR [h.local_cost hi hx, h.pos hx, (h i).size (tick i x)]

lemma tile_plot {i : ℤ} (hi : i ∈ beats) (hx : Ev (x ∈ ann)) :
    Plot subp (weight s x) r (tile i (s i)) x :=
  ((lamp_plot i hx).mul (Plot.pre (tick i) ((h i).jet _))).mono (h.cost_plus hi hx)

lemma weight_plot (hx : Ev (x ∈ ann)) : Plot subp (weight s x) r (weight s) x := by
  have hm : Plot subp (weight s x) r (mix s) x :=
    Plot.germ (f := fun z => ∑ i ∈ beats, tile i (s i) z)
      (AllJetAt.sum (fun _ hi => h.tile_plot hi hx)) (hx.mono (mix_germ _))
  exact (AllJetAt.const (c := 1) (by ugrow [h.pos hx])).add hm

lemma size (hx : Ev (x ∈ ann)) : r * weight s x ≲[subp] 1 := by
  have hm : (∑ i ∈ beats, tile i (s i) x) ≲[subp] r⁻¹ := by
    apply sum_bound (f := fun i => tile i (s i) x)
    intro i _
    change lamp i x * s i (tick i x) ≲[subp] r⁻¹
    tempoR [(h i).size (tick i x), (lamp_jet (β := subp) i hx).val]
  unfold weight
  tempoR [hm, hx.mono (fun hx => (mix_germ s hx).self_of_nhds)]

lemma tempered (hx : Ev (x ∈ ann)) (hy : Ev (y ∈ ann)) :
    weight s y ≲[subp] weight s x * (1 + ‖x-y‖ / r)^10 := by
  have ht (i : ℤ) (hi : i ∈ beats) :
      tile i (s i) y ≲[subp] weight s x * (1 + ‖x-y‖ / r)^10 := by
    change lamp i y * s i (tick i y) ≲[subp] _
    have he : Ev (|tick i y - tick i x| ≤ (2 ^ (-i) : ℝ) * ‖x-y‖) := by
      refine .of_forall ?_
      intro
      rw [abs_sub_comm, ← map_sub, tick_apply, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^(-i))]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) _) (by positivity)
    have hp : Ev (0 ≤ s i (tick i x)) := (h i).nn.mono fun h => h _
    tempoR [h.local_cost hi hx, h.pos hx, lamp_lip i x y, pow_tick (-i), he, hp,
      (h i).temp (tick i x) (tick i y), (h i).size (tick i y)]
  have e : Ev (weight s y = 1 + ∑ i ∈ beats, tile i (s i) y) :=
    hy.mono fun hy => congrArg (1 + ·) (mix_germ s hy).self_of_nhds
  tempoR [sum_bound (f := fun i => tile i (s i) y) ht, e, h.pos hx]

lemma award_plot (hx : Ev (x ∈ ann)) :
    Plot subp (weight s x) r (award s) x := by
  refine AllJetAt.sum (f := fun i y => give i (s i) (x + r • y)) ?_
  intro i hi
  have tk : Plot subp 1 r (fun _ => tick i) x :=
    .const (subp.bound_one.mpr (subp.const _))
  have pp : Plot subp 1 r (fun z => prim (s i) (tick i z)) x := by
    have pj := Plot.pre (tick i) ((h i).jet (tick i x))
    refine Plot.build (g := fun z => s i (tick i z) • tick i) (pj.smul tk)
      ((h i).cont.mono fun hs => .of_forall (prim_has hs i))
      (by tempoR [(h i).size (tick i x)]) ?_
    ugrow [(h i).prim_small (tick i x)]
  have pl := plot ((lamp_jet (β := subp) i hx).fderiv) (δ := r) (by tempoR [])
  exact (((h.tile_plot hi hx).smul tk).mono (by ugrow [] : weight s x * 1 ≲[subp] weight s x)).add
    ((pp.smul pl).mono (by ugrow [h.pos hx]))

section
variable [EscapeAPI]

omit [Early] [Slow] in
lemma award_der (hx : Ev (x ∈ ann)) :
    Ev (∀ᶠ y in 𝓝 x, HasFDerivAt (boost s) (fderiv ℝ alpha y + award s y) y) := by
  have hc : Ev (∀ i ∈ beats, Continuous (s i)) := ev_each (fun i _ => (h i).cont)
  filter_upwards [hc, hx] with _ hc hx
  filter_upwards [award_has hc hx, isOpen_X.mem_nhds (ann_mem hx)] with y hy ey
  exact ((alpha_universal.smooth _ ey).differentiableAt (by simp)).hasFDerivAt.add hy

lemma boost_plot (hx : Ev (x ∈ ann)) :
    Plot subp 1 r (boost s) x ∧ Plot subp (weight s x) r (grad (boost s)) x := by
  have ja := alpha_jet (β := subp) (ann_norm hx)
  have j : Plot subp (weight s x) r (fun z => fderiv ℝ alpha z + award s z) x :=
    ((plot ja.fderiv (δ := r) (by tempoR [])).mono (by ugrow [h.pos hx])).add (h.award_plot hx)
  refine ⟨Plot.build j (h.award_der hx) (h.size hx) ?_,
    Plot.germ (f := fun z => row (fderiv ℝ alpha z + award s z)) (j.map row) ?_⟩
  · change ‖alpha x + mix (prim ∘ s) x‖ ≲[subp] 1
    ugrow [ja.val, h.prim_small hx]
  · filter_upwards [h.award_der hx] with _ hd
    filter_upwards [hd] with z hz
    exact congrArg row hz.fderiv

end

omit [Early] [Slow] in
lemma cost :
    ∃ w : Hy Profile1,
      Ev (Continuous w ∧ Integrable w ∧ (∀ t, 0 ≤ w t) ∧
        ∀ x ∈ ann, weight s x ≤ w (x 0)) ∧
      (∫ t, w t) ≲[subp] 1 := by
  let z : Hy Tiles := fun i t => s i (2 ^ (-i) * t)
  have hc : Ev (∀ i ∈ beats, Continuous (z i)) :=
    ev_each fun i _ => (h i).cont.mono fun h => h.comp (continuous_const.mul continuous_id')
  have hi : Ev (∀ i ∈ beats, Integrable (z i)) :=
    ev_each fun i _ => (h i).int.mono fun h =>
      (integrable_comp_mul_left_iff _ (by positivity)).mpr h
  have hn : Ev (∀ i ∈ beats, ∀ t, 0 ≤ z i t) :=
    ev_each fun i _ => (h i).nn.mono fun h _ => h _
  refine ⟨fun t => pad t + ∑ i ∈ beats, z i t, ?_, ?_⟩
  · filter_upwards [hc, hi, hn] with _ hc hi hn
    refine ⟨pad_continuous.add (continuous_finsetSum _ hc),
      pad_integrable.add (integrable_finsetSum _ hi),
      fun t => add_nonneg (pad_nonneg _) (Finset.sum_nonneg (fun i hi => hn i hi t)),
      fun x hx => ?_⟩
    rw [pad_ann hx, weight, (mix_germ s hx).self_of_nhds]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
    have hl : lamp i x ≤ 1 :=
      (Finset.single_le_sum (f := fun i => lamp i x) (fun _ _ => lamp_nonneg ..) hi).trans
        (partition hx).le
    exact mul_le_of_le_one_left (hn i hi _) hl
  · have hb : (∑ i ∈ beats, ∫ t, z i t) ≲[subp] 1 := by
      apply sum_bound (f := fun i => ∫ t, z i t)
      intro i _
      simp only [z, Measure.integral_comp_mul_left, smul_eq_mul]
      ugrow [pow_tick (-i), (h i).cost]
    have e : Ev ((∫ t, pad t + ∑ i ∈ beats, z i t) =
        (∫ t, pad t) + ∑ i ∈ beats, ∫ t, z i t) := by
      filter_upwards [hi] with _ hi
      rw [integral_add pad_integrable (integrable_finsetSum _ hi), integral_finsetSum _ hi]
    ugrow [hb, e, Ultra.Bound.const (∫ t, pad t)]

end Ready

end

/-! ## Symbol gluing -/

section
variable {g : Fabric} {f : Symbol} {x k : V 4}

lemma lie_back (i : ℤ)
    (hf : DifferentiableAt ℝ f (dy (-i) x, dy i k)) :
    lie g (F (-i) f) (x, k) =
      (2 ^ (-i) / 2 ^ i) * lie (recenter i g) f (dy (-i) x, dy i k) := by
  let t : ℝ := 2 ^ i
  have ht : t ≠ 0 := by unfold t; positivity
  have e := lie_scale (g := recenter i g) (x := x) (k := k) (-i) ht hf
  rw [re_re, add_neg_cancel, re_zero] at e
  unfold F
  simp only [neg_neg]
  exact e

lemma future_back (i : ℤ) (hn : Future g x k) :
    Future (recenter i g) (dy (-i) x) (dy i k) :=
  (future_scale (-i) (by positivity)).mpr (by rwa [re_re, add_neg_cancel, re_zero])

lemma F_fwd (i : ℤ) (hf : DifferentiableAt ℝ f (x, k)) :
    DifferentiableAt ℝ (F i f) (dy (-i) x, dy i k) := by
  let T := lift i (2 ^ (-i))
  have e : T (dy (-i) x, dy i k) = (x, k) := Prod.ext (dy_dy_neg ..) (dy_neg_dy ..)
  exact (show DifferentiableAt ℝ f (T _) from e.symm ▸ hf).comp _ T.differentiableAt

lemma lie_fwd (i : ℤ) (hf : DifferentiableAt ℝ f (x, k)) :
    lie g f (x, k) = (2 ^ (-i) / 2 ^ i) *
      lie (recenter i g) (F i f) (dy (-i) x, dy i k) := by
  rw [← lie_back i (F_fwd i hf), F_F, add_neg_cancel, F_zero]

lemma lie_tile (i : ℤ) (hf : DifferentiableAt ℝ (F (-i) f) (x, k)) :
    lie g (tileF i f) (x, k) =
      lamp i x * lie g (F (-i) f) (x, k) + F (-i) f (x, k) *
        fderiv ℝ (lamp i) x (H g (x, k)).1 := by
  have h₁ : HasFDerivAt (fun z : Space => lamp i z.1)
      ((fderiv ℝ (lamp i) x).comp (.fst ..)) (x, k) :=
    (show DifferentiableAt ℝ (lamp i) ((x, k).1) from
      (lamp_cd i).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp
        (x, k) (hasFDerivAt_fst)
  unfold lie tileF
  rw [(h₁.fun_mul hf.hasFDerivAt).fderiv]
  rfl

lemma lie_mix {c : Labels} (hx : x ∈ ann)
    (hd : ∀ i ∈ beats, DifferentiableAt ℝ (tileF i (c i)) (x, k)) :
    lie g (mixF c) (x, k) = ∑ i ∈ beats, lie g (tileF i (c i)) (x, k) := by
  unfold lie
  rw [(mixF_germ c (z := (x, k)) hx).fderiv_eq,
    (HasFDerivAt.fun_sum (fun i hi => (hd i hi).hasFDerivAt)).fderiv,
    sum_apply]

end

variable {x k : Hy (V 4)}

lemma norm_dy_tick (i : ℤ) (hx : ‖x‖ ≐ 1) : ‖dy i x‖ ≐ 1 := by
  simp only [dy, norm_smul]
  ugrow [hx, pow_tick i]

lemma SymbolJet.shift {β : Budget} {A δ : Hy ℝ} {c : Hy Symbol} (hk : ‖k‖ ≐ 1) (i : ℤ)
    (h : SymbolJet β A δ c (dy (-i) x) (dy i k)) :
    SymbolJet β A δ (F (-i) c) x k := by
  let T := lift (-i) (2 ^ i)
  have hz : ‖((0:V 4), k)‖ ≲[β] 1 := by simp [Prod.norm_def]; ugrow [hk]
  have j : AllJetAt β 1 (fun z => T z) (0, k) := by jgrow [hz]
  refine (j.comp_left (h.congr_point (y := T (0, k)) ?_)).congr ?_
  · exact .of_forall (Prod.ext (dy_of_zero (-i)).symm rfl)
  · refine .of_forall ?_
    intro
    refine .of_forall (fun z => ?_)
    change c (dy (-i) (x + δ • z.1), dy (- -i) z.2) =
      c (dy (-i) x + δ • dy (-i) z.1, dy i z.2)
    rw [neg_neg]
    simp only [dy, smul_add]
    rw [smul_comm δ]

variable [Zoom] [Depth] {l : ℕ} {g G u : Hy Fabric}
  {f : Hy Symbol} {s : Hy Tiles} {c : Hy Labels}

namespace Music

variable (h : Music l g G u f s c)
include h

lemma ready : Ready l s := fun i => (h.score i).spurt

lemma homo : Ev (DegreeZero (mixF c)) :=
  (ev_forall.mpr (fun i => (h.score i).homo)).mono DegreeZero.mix

section
variable [Early]

lemma shifted (hk : ‖k‖ ≐ 1) (hd : Ev (DifferentiableAt ℝ f (x, k))) (i : ℤ)
    (hx : Ev (dy (-i) x ∈ spotBand)) :
    Mark l g G f (F (-i) (c i)) x k (1 + s i (tick i x)) := by
  have m := (h.score i).mark hx (norm_dy_tick i hk)
  refine ⟨m.jet.shift hk i, ?_, fun hn => ?_⟩
  · simp only [F, neg_neg]; exact m.small
  · have dz := m.jet.cd_one (r_pos.mono fun e => e.ne')
    have e : Ev (lie G f (x, k) - lie g f (x, k) + lie G (F (-i) (c i)) (x, k) =
        (2 ^ (-i) / 2 ^ i) *
        (lie (recenter i G) (F i f) (dy (-i) x, dy i k) -
         lie (recenter i g) (F i f) (dy (-i) x, dy i k) +
         lie (recenter i G) (c i) (dy (-i) x, dy i k))) := by
      filter_upwards [hd, dz] with _ hd dz
      rw [lie_fwd i hd, lie_fwd i hd,
        lie_back i (dz.differentiableAt one_ne_zero)]
      ring
    change _ ≺[level l] 1 + s i ((dy (-i) x) 0)
    ugrow [e, pow_tick i, pow_tick (-i), m.error (hn.mono (future_back i))]

variable [Slow]

lemma one_tile (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1)
    (hd : Ev (DifferentiableAt ℝ f (x, k))) (hz : ‖(H G (x, k)).1‖ ≲[level l] 1)
    (i : ℤ) (hi : i ∈ beats) :
    SymbolJet poly (r * weight s x) r (tileF i (c i)) x k ∧
    tileF i (c i) (x, k) ≺[level l] 1 ∧
    (Ev (Future G x k) →
      lamp i x * (lie G f (x, k) - lie g f (x, k)) +
        lie G (tileF i (c i)) (x, k) ≺[level l] weight s x) := by
  have hp := h.ready.pos hx
  by_cases hb : Ev (dy (-i) x ∈ spotBand)
  · have m := h.shifted hk hd i hb
    have val := (lamp_jet (β := level l) i hx).val
    refine ⟨?_, ?_, fun hn => ?_⟩
    · have hw : ‖((0:V 4), k)‖ ≲[poly] 1 := by
        simp [Prod.norm_def]; ugrow [hk]
      have j : AllJetAt poly 1 (fun z : Space => z.1) (0, k) := by jgrow [hw]
      exact ((j.comp_left (lamp_plot i hx)).mul m.jet).mono
        (by tempoR [h.ready.cost_plus hi hx])
    · change lamp i x * F (-i) (c i) (x, k) ≺[level l] 1
      ugrow [val, m.small]
    · have e := (m.jet.cd_one (r_pos.mono fun e => e.ne')).mono fun hv =>
        lie_tile (g := G) i (hv.differentiableAt one_ne_zero)
      have e' : Ev (lamp i x * (lie G f (x, k) - lie g f (x, k)) +
          lie G (tileF i (c i)) (x, k) =
          lamp i x * (lie G f (x, k) - lie g f (x, k) +
            lie G (F (-i) (c i)) (x, k)) +
          F (-i) (c i) (x, k) * fderiv ℝ (lamp i) x (H G (x, k)).1) := by
        filter_upwards [e] with _ e; rw [e, mul_add, add_assoc]
      have el : Ev (‖fderiv ℝ (lamp i) x (H G (x, k)).1‖ ≤
          ‖fderiv ℝ (lamp i) x‖ * ‖(H G (x, k)).1‖) :=
        .of_forall (ContinuousLinearMap.le_opNorm ..)
      ugrow [el, hz, (lamp_jet (β := level l) i hx).fderiv.val,
        m.small, m.error hn, h.ready.local_cost hi hx, hp, e']
  · have le := (ev_not.mpr hb).mono lamp_off
    have off : Ev (tileF i (c i) =ᶠ[𝓝 (x, k)] 0) := by
      filter_upwards [le] with _ le
      filter_upwards [le.comp_tendsto continuous_fst.continuousAt] with z hz
      change lamp i z.1 = 0 at hz
      rw [tileF, hz, zero_mul]
      rfl
    refine ⟨SymbolJet.germ (f := 0) AllJetAt.zero off, ?_, fun _ => ?_⟩
    · have e : Ev (tileF i (c i) (x, k) = 0) := off.mono fun e => e.self_of_nhds
      ugrow [e]
    · have e : Ev (lamp i x = 0 ∧ lie G (tileF i (c i)) (x, k) = 0) := by
        filter_upwards [off, le] with _ e le
        refine ⟨le.self_of_nhds, ?_⟩
        simp [lie, e.fderiv_eq]
      ugrow [e, hp]

lemma mark (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1)
    (hd : Ev (DifferentiableAt ℝ f (x, k))) (hz : ‖(H G (x, k)).1‖ ≲[level l] 1) :
    Mark l g G f (mixF c) x k (weight s x) := by
  have tiles := h.one_tile hx hk hd hz
  refine ⟨SymbolJet.germ (f := fun z => ∑ i ∈ beats, tileF i (c i) z)
    (AllJetAt.sum (fun i hi => (tiles i hi).1))
    (hx.mono fun hx => mixF_germ _ hx), ?_, fun hn => ?_⟩
  · have e := hx.mono fun hx => (mixF_germ c (z := (x, k)) hx).self_of_nhds
    ugrow [e, sum_small (f := fun i => tileF i (c i) (x, k)) (.of_forall one_ne_zero)
      (fun i hi => (tiles i hi).2.1)]
  · have hp := h.ready.pos hx
    let t : Hy (ℤ → ℝ) := fun i =>
      lamp i x * (lie G f (x, k) - lie g f (x, k)) + lie G (tileF i (c i)) (x, k)
    have e : Ev (lie G f (x, k) - lie g f (x, k) + lie G (mixF c) (x, k) =
        ∑ i ∈ beats, t i) := by
      have eh : Ev (∀ i ∈ beats, DifferentiableAt ℝ (tileF i (c i)) (x, k)) :=
        ev_each fun i hi =>
          ((tiles i hi).1.cd_one (r_pos.mono fun h => h.ne')).mono fun d =>
            d.differentiableAt one_ne_zero
      filter_upwards [hx, eh] with _ hx eh
      unfold t
      rw [lie_mix hx eh, Finset.sum_add_distrib, ← Finset.sum_mul, partition hx, one_mul]
    ugrow [e, sum_small (f := t) (hp.mono fun h => (zero_lt_one.trans_le h).ne')
      (fun i hi => (tiles i hi).2.2 hn)]
end

end Music

lemma ThinAt.back (i : ℤ) {A : Hy ℝ} (h : ThinAt (recenter i u) (dy (-i) x) A) :
    ThinAt u x A := by
  have j : AllJetAt subp 1 (dy (n := 4) (-i)) 0 := by
    unfold dy
    jgrow [pow_tick (-i), show ‖(0:V 4)‖ ≲[subp] 1 by simp only [norm_zero]; ugrow []]
  refine ((j 300).comp_left (JetAt.congr_point h
    (.of_forall (dy_of_zero (-i)).symm)) (.const _)).congr ?_
  refine .of_forall ?_
  intro
  refine .of_forall fun y => ?_
  dsimp only
  rw [recenter_apply, ← dy_smul, ← dy_dy_neg i (x + r • y)]
  simp only [dy, smul_add]

omit [Zoom] [Depth] in
lemma min_bound {β : Budget} {z a b : Hy ℝ} (ha : z ≲[β] a) (hb : z ≲[β] b) :
    z ≲[β] min a b := by
  have e : Ev (min a b = a ∨ min a b = b) :=
    .of_forall (by intro; rcases le_total a b with h|h
                   · exact .inl (min_eq_left h)
                   · exact .inr (min_eq_right h))
  rcases ev_or.mp e with e|e
  · ugrow [ha, e]
  · ugrow [hb, e]

lemma Music.thin_at [Early] (h : Music l g G u f s c) (hx : Ev (x ∈ ann)) :
    ThinAt u x (weight s x) := by
  obtain ⟨i, _, hb, hc⟩ := h.ready.choose hx
  have nn : Ev (0 ≤ s i (tick i x)) := (h.score i).spurt.nn.mono fun h => h _
  refine JetAt.mono (ThinAt.back i ((h.score i).thin hb)) ?_
  change thin b r (1 + s i (tick i x)) ≲[subp] thin b r (weight s x)
  unfold thin
  have le : Ev (0 ≤ thin b r (1 + s i (tick i x)) ∧
      thin b r (1 + s i (tick i x)) ≤ b ^ (0.39:ℝ) ∧
      thin b r (1 + s i (tick i x)) ≤ b ^ (-0.61:ℝ) * r * (1 + s i (tick i x))) := by
    filter_upwards [nn, r_pos, b_pos] with _ nn r b
    unfold thin
    exact ⟨by positivity, min_le_left .., min_le_right ..⟩
  unfold thin at le
  apply min_bound <;> ugrow [le, hc, r_pos, b_pos]

/-! ## Assembly on a recentered annulus -/

variable [EscapeAPI] [Early] [Slow]

lemma Music.pass {g₀ : Hy Fabric} {f₀ : Hy Symbol}
    (h : Music l g G u f s c) (p : Portrait l g f g₀ f₀)
    (hc : ∀ x : Hy (V 4), Ev (x ∈ ann) → ‖G x - g x‖ ≺[level l] 1) :
    Pass poly r G (weight s) (boost s) (f + mixF c) := by
  have w := h.ready
  have sm (x k : Hy (V 4)) (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1) :
      Ev (ContDiffAt ℝ 1 f (x, k)) := by
    simpa using (p.sym_jet (ann_norm hx) hk 1).cd
  have mk (x k : Hy (V 4)) (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1) :=
    h.mark hx hk ((sm _ _ hx hk).mono (fun h => h.differentiableAt one_ne_zero)) (by
      obtain ⟨_, hx', ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [ann_norm hx])
      obtain ⟨_, hk, _⟩ := Color.shadow (l := l) (x := k) (by ugrow [hk])
      exact (((p.hue hx' ex).close (hc x hx)).hz hk).bound_norm)
  have step : ∀ x k : Hy (V 4), Ev (x ∈ ann) → ‖k‖ ≐ 1 → Ev (Future G x k) →
      Ev (Strict G rate (boost s) (f + mixF c) (x, k)) ∧
      weight s x ≲[subp] D G (boost s) (x, k) := by
    intro x k hx hk hn
    refine p.transfer (ann_norm hx) hk (hc x hx) hn w.gain_nn (w.gain_bound hx) ?_ ?_ ?_
    · simp only [boost, Pi.add_apply, add_sub_cancel_left]
      exact w.prim_small hx
    · intro z hz
      have e : Ev (fderiv ℝ (boost s) x z - fderiv ℝ alpha x z = award s x z) := by
        filter_upwards [w.award_der hx] with _ hd
        rw [hd.self_of_nhds.fderiv, add_apply, add_sub_cancel_left]
      have e' := e.mono fun v => congrArg (· - gain s x * z 0) v
      ugrow [e', w.award_gain hx hz]
    · have m := mk x k hx hk
      have e : Ev (lie G (f + mixF c) (x, k) - lie g f (x, k) =
          lie G f (x, k) - lie g f (x, k) + lie G (mixF c) (x, k)) := by
        filter_upwards [sm x k hx hk, m.jet.cd_one (r_pos.mono fun e => e.ne')] with _ df dc
        simp only [lie]
        rw [fderiv_add (df.differentiableAt one_ne_zero) (dc.differentiableAt one_ne_zero),
          add_apply, add_sub_right_comm]
      ugrow [e, m.error hn]
  refine ⟨⟨w.one, w.cost, w.size, w.tempered, ?_, ?_, w.weight_plot,
    fun hx => (w.boost_plot hx).1, fun hx => (w.boost_plot hx).2, ?_, ?_⟩,
    fun hx hk hn => (step _ _ hx hk hn).1⟩
  · intro x k hx hk hn ht
    exact (step x k hx hk (hn.and ht)).2
  · intro x k hx hk
    refine p.exp (ann_norm hx) hk ?_
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact (mk x k hx hk).small
  · intro x k hx hk
    have xn := ann_norm hx
    have j := (p.sym_jet xn hk).mono_budget (p.high.trans subp_poly)
    exact (symbolJet (δ := r) j (by ugrow [xn]) (by ugrow [hk]) (by tempoR []))
      |>.add ((mk x k hx hk).jet.mono (by tempoR [w.size hx]))
  · intro x k hx hk
    have xn := ann_norm hx
    have m := mk x k hx hk
    have j := (p.sym_jet xn hk).mono_budget (p.high.trans subp_poly)
    have jf := symbolJet (δ := r) (jet_gradX j) (by ugrow [xn]) (by ugrow [hk]) (by tempoR [])
    have nr := r_pos.mono fun v => v.ne'
    refine SymbolJet.germ (f := gradX f + gradX (mixF c))
      ((jf.mono (by ugrow [w.pos hx])).add (m.jet.dx nr)) ?_
    filter_upwards [diff_germ (sm x k hx hk), diff_germ (m.jet.cd_one nr)] with _ d1 d2
    filter_upwards [d1, d2] with _ d1 d2 using gradX_add d1 d2

omit [EscapeAPI] [Slow] in
lemma ThinAt.small {A : Hy ℝ} (h : ThinAt u x A) (ha : Ev (1 ≤ A)) :
    ‖u x‖ ≺[subp] 1 := by
  have hh := JetAt.val h
  simp only [smul_zero, add_zero] at hh
  have hs : Ev (0 ≤ thin b r A ∧ thin b r A ≤ b ^ (0.39:ℝ)) := by
    filter_upwards [b_pos, r_pos, ha] with _ bp rp ha
    have : 0 < A := by linarith only [ha]
    unfold thin; exact ⟨by positivity, min_le_left ..⟩
  tempoB [hs, hh]

/-- Rough synthesis. `gap` allows for the sharper reference
in the strong placement (it is r-small in macro norms). -/
lemma Canvas.rough {d : Hy Kit} {base : Hy Fabric}
    (hf : Canvas l d f) (eg : Ev (Echo d.period d.g))
    (eG : Ev (Echo d.period G)) (eb : Ev (Echo d.period base))
    (gap : ∀ (j : Hy ℤ) (x : Hy (V 4)), Ev (x ∈ ann) →
      ‖recenter j base x - recenter j d.g x‖ ≺[subp] 1)
    (make : ∃ s c, Music l d.g G (G - base) f s c) :
    Rough d.period base G := by
  obtain ⟨_, _, h⟩ := make
  have eu : Ev (Echo d.period (G - base)) := by
    filter_upwards [eG, eb] with _ eg eb x
    rw [Pi.sub_apply, eg, eb]; rfl
  obtain ⟨s, c, h, he⟩ := h.periodize eg eG eu hf.periodic
  refine ⟨weight s, boost s, f + mixF c,
    certificate ?_ ?_ ?_ ?_ (r_pos.mono fun v => v.ne') ?_, ?_⟩
  · filter_upwards [he] with _ he
    have e := weight_shift s d.period
    rw [he.1] at e
    exact congrFun e
  · filter_upwards [he] with _ he
    have e := boost_shift s d.period
    rw [he.1] at e
    exact congrFun e
  · filter_upwards [hf.periodic, he] with _ ef he
    apply periodic_of_F
    rw [F_add, ef, mixF_shift, he.2]
  · filter_upwards [hf.homo, h.homo] with _ hf hc using hf.plus hc
  · intro j
    obtain ⟨_, _, p⟩ := hf.portrait j
    simp only [weight_shift, boost_shift, F_add, mixF_shift]
    have hj := h.shift j
    refine hj.pass p ?_
    intro x hx
    have hu := (hj.thin_at hx).small (hj.ready.pos hx)
    change ‖recenter j G x - recenter j base x‖ ≺[subp] 1 at hu
    ugrow [hu, gap j x hx, p.high,
      show Ev (‖recenter j G x - recenter j d.g x‖ ≤
        ‖recenter j G x - recenter j base x‖ +
        ‖recenter j base x - recenter j d.g x‖) from .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)]
  · intro j x hx
    simp only [weight_shift]
    exact (h.shift j).thin_at hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
