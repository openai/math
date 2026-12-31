module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Using the chart push with periodic charts

Wrappers around ordinary compact change of variables and pushforward
regularity, handling the issue of the seam. For each room we use two open
longitude windows of width 1 and an explicit partition of unity between them. In one
period of the longitude it is possible to take an exact difference (telescoping);
for the two windows we split that difference in two.

* `Chart.regular_push`, `Chart.regularOn_push`: regularity preserved, including
  with parameters.
* `Chart.integral_push`: formula for change of variables across the seam.
* Also `spoolIntegral`, and slice lemmas on functions supported in a tube.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Function Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

public theorem jacobianWithin_periodic
    {f : AsymptoticVector3 → AsymptoticVector3} {a} (hp : Periodic f a) :
    Periodic (jacobianWithin univ f) a :=
  fun _ => Matrix.ext fun _ j => congrFun (dirDerivWithin_periodic hp (asymptoticUnitVec j) _) _

/-! ## Integrating on a spool -/

variable {E : Type}

public theorem InTube.slice_off [Zero E] {f : AsymptoticVector3 → E} (hs : InTube f 1)
    (z y) (hy : 1 < ‖y‖) : f (mk3 y z) = 0 := by
  by_contra hn
  apply hy.not_ge
  rw [norm_asymptoticVector2, ← norm_one (α := 𝓡)]
  exact max_le (norm_le_of_abs_le (hs hn).1) (norm_le_of_abs_le (hs hn).2)

section
variable {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Integral in spool coordinates: transverse plane times unit period. -/
@[expose] public def spoolIntegral (f : AsymptoticVector3 → E) : E :=
  intervalIntegral 0 1 (fun z => spaceIntegral fun y => f (mk3 y z))

variable [ModelVectorSpace E E₀] {f : AsymptoticVector3 → E}

omit [ModelVectorSpace E E₀] [NormedSpace 𝓡 E] in
public theorem InTube.spaceable_slice (hs : InTube f 1) (hf : NearlyInternal f) (z) :
    Spaceable (fun y => f (mk3 y z)) :=
  ⟨hf.after (NearlyInternalOn.mk3 NearlyInternalOn.id (.const z)), 1, hs.slice_off z⟩

public theorem InTube.ni_slice (hs : InTube f 1) (hf : NearlyInternal f) :
    NearlyInternal (fun z => spaceIntegral fun y => f (mk3 y z)) :=
  NearlyInternalOn.spaceIntegral
    (hf.after (NearlyInternalOn.mk3 NearlyInternalOn.id.snd NearlyInternalOn.id.fst))
    ⟨1, fun z _ => hs.slice_off z⟩

end

/-! ## Windows and weights -/

/-- Open window of longitude width one, restricted to an open tube. -/
def S (a : 𝓡) : Set AsymptoticVector3 :=
  {p | |p 0| < 17 / 20 ∧ |p 1| < 17 / 20 ∧ p 2 ∈ Ioo a (a + 1)}

/-- Closed sub-window. -/
def K (a : 𝓡) : Set AsymptoticVector3 :=
  {p | p ∈ tube (4 / 5) ∧ p 2 ∈ Icc (a + 1 / 8) (a + 7 / 8)}

variable {a : 𝓡}

theorem KS : K a ⊆ S a := by
  rintro p ⟨⟨h₀, h₁⟩, h₂, h₃⟩
  have h : (4 : 𝓡) / 5 < 17 / 20 := by tiny_linarith
  exact ⟨h₀.trans_lt h, h₁.trans_lt h, by tiny_linarith, by tiny_linarith⟩

theorem ST : S a ⊆ tube (17 / 20) := fun _ h => ⟨h.1.le, h.2.1.le⟩

theorem kc : KSet (K a) := kSet_window ..

theorem op : OpenRep (S a) :=
  have h (i : Fin 3) : NearlyInternal
    (fun p : AsymptoticVector3 => p i) := NearlyInternalOn.id.apply i
  ((OpenRep.Iio _).preimage (h 0).abs).inter
    (((OpenRep.Iio _).preimage (h 1).abs).inter
      ((OpenRep.Ioo _ _).preimage (h 2)))

theorem tube_wide : tube (17 / 20) ⊆ tube (9 / 10) := tube_mono (by tiny_linarith)

def ramp (z : 𝓡) : 𝓡 := cstep (4 * z - 1 / 2)

theorem regular_ramp : Regular ramp := (((RegularOn.const _).mul .id).sub (.const _)).cstep

theorem low {z : 𝓡} (hz : z ≤ 1 / 8) : ramp z = 0 := cstep_zero_of_nonpos (by tiny_linarith)
theorem high {z : 𝓡} (hz : 3 / 8 ≤ z) : ramp z = 1 := cstep_one_of_one_le (by tiny_linarith)

/-- Weight for the window starting at z=a (difference of two translates of `ramp`). -/
def wt (a z : 𝓡) : 𝓡 := ramp (z - a) - ramp (z - (a + 1 / 2))

theorem regular_wt (a) : Regular (wt a) :=
  (regular_ramp.after (.sub .id (.const _))).sub (regular_ramp.after (.sub .id (.const _)))

theorem supp_wt {z : 𝓡} (h : wt a z ≠ 0) : z ∈ Icc (a + 1 / 8) (a + 7 / 8) := by
  constructor <;> by_contra! <;> apply h
  · rw [wt, low (by tiny_linarith), low (by tiny_linarith), sub_self]
  · rw [wt, high (by tiny_linarith), high (by tiny_linarith), sub_self]

theorem wsum (z : 𝓡) : wt 0 z + wt (1 / 2) z = ramp z - ramp (z - 1) := by
  rw [wt, wt, sub_zero, zero_add, sub_add_sub_cancel, add_halves]

theorem part_lo {z : 𝓡} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    wt 0 z + wt (1 / 2) (z + 1) = 1 := by
  rw [wt, wt, sub_zero, add_halves, add_sub_cancel_right]
  rw [low (z := z - (0 + 1 / 2)) (by tiny_linarith), high (z := z + 1 - 1 / 2) (by tiny_linarith),
    sub_zero, add_sub_cancel]

theorem part_hi {z : 𝓡} (hz : 1 / 2 ≤ z) (hz' : z ≤ 1) :
    wt 0 z + wt (1 / 2) z = 1 := by
  rw [wsum, high (by tiny_linarith), low (by tiny_linarith), sub_zero]

variable {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

/-- Injectivity when one of the two points stays off the edge. -/
theorem edge (hY : Chart Y) {b b' p q} (hp : p ∈ tube (17 / 20))
    (hz : p 2 ∈ Icc a (a + 1)) (hq : q ∈ S a)
    (he : Y b p = Y b' q) : b = b' ∧ p = q := by
  obtain ⟨hb, i, hi, e⟩ := hY.inj (tube_wide hp) (tube_wide (ST hq)) he
  have e' : q 2 = p 2 + i := by simp [e, asymptoticUnitVec]
  rcases hz with ⟨hl, hu⟩
  rcases hq.2.2 with ⟨hl', hu'⟩
  have h₀ : i = 0 := cInt_eq_zero hi (abs_lt.mpr ⟨by tiny_linarith, by tiny_linarith⟩)
  exact ⟨hb, by rw [e, h₀, zero_smul, add_zero]⟩

theorem change (hY : Chart Y) (b) (a) : IsChange (S a) (Y b) where
  op := op
  reg := (hY.reg b).mono (subset_univ _)
  inj _ hp _ hq he := (edge hY (ST hp) (Ioo_subset_Icc_self hp.2.2) hq he).2
  det _ hp := hY.det b (tube_wide (ST hp))

variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Multiply by window weight. -/
def paint (a : 𝓡) (f : AsymptoticVector3 → E) (p : AsymptoticVector3) := wt a (p 2) • f p

/-- Peel away from the transverse boundary of each window. -/
def Tucked (f : AsymptoticVector3 → E) : Prop := tube (17 / 20) ∩ support f ⊆ tube (4 / 5)

omit [NormedSpace 𝓡 E] in
theorem tucked {f : AsymptoticVector3 → E}
    (hs : tube (17 / 20) ∩ support f ⊆ tube (3 / 4)) : Tucked f :=
  hs.trans (tube_mono (by tiny_linarith))

theorem paint_k {f : AsymptoticVector3 → E} {p} (hp : f p ≠ 0 → p ∈ tube (4 / 5))
    (hne : paint a f p ≠ 0) : p ∈ K a :=
  have hn : wt a (p 2) • f p ≠ 0 := hne
  ⟨hp (right_ne_zero_of_smul hn), supp_wt (left_ne_zero_of_smul hn)⟩

theorem supp_paint {f : AsymptoticVector3 → E} (hs : InTube f (4 / 5)) : support (paint a f) ⊆ K a :=
  fun _ => paint_k (fun h => hs h)

theorem paint_sub {f : AsymptoticVector3 → E} (hs : Tucked f) : S a ∩ support (paint a f) ⊆ K a :=
  fun _ hp => paint_k (fun h => hs ⟨ST hp.1, h⟩) hp.2

/-- Apply weight and push. -/
def send (a : 𝓡) (Y : Bool → AsymptoticVector3 → AsymptoticVector3)
    (b : Bool) (f : AsymptoticVector3 → E) : AsymptoticVector3 → E :=
  chartPush (S a) (Y b) (paint a f)

theorem send_zero {b x} (hx : x ∉ Y b '' S a) (f : AsymptoticVector3 → E) : send a Y b f x = 0 :=
  indicator_of_notMem hx _

theorem send_at (hY : Chart Y) (b : Bool) {f : AsymptoticVector3 → E} (hs : Tucked f)
    {p} (hp : p ∈ tube (17 / 20)) (hz : p 2 ∈ Icc a (a + 1)) :
    send a Y b f (Y b p) = wt a (p 2) • f p := by
  by_cases h : p ∈ S a
  · exact (change hY b a).chartPush_apply h
  rw [send_zero]
  · exact (not_ne_iff.mp fun hne => h (KS (paint_k (fun hn => hs ⟨hp, hn⟩) hne))).symm
  · rintro ⟨q, hq, he⟩
    exact h ((edge hY hp hz hq he.symm).2 ▸ hq)

/-! ## The periodic push is the sum of ordinary pushes -/

/-- Split longitude into two half-periods; on each half-period even the closed
window can be used to compute send (`send_at`). -/
theorem join (hY : Chart Y) {f : Bool → AsymptoticVector3 → E}
    (hp : ∀ b, ∀ i ∈ cInt, Periodic (f b) (i • asymptoticUnitVec 2)) (hs : ∀ b, Tucked (f b)) (x) :
    Chart.push Y f x = ∑ b, (send 0 Y b (f b) x + send (1 / 2) Y b (f b) x) := by
  by_cases h : x ∈ Chart.image Y (17 / 20)
  · obtain ⟨b, q, hq, rfl⟩ := Chart.mem_image_iff.mp h
    obtain ⟨p, hp', hz, i, hi, rfl⟩ := window_rep hq
    rw [hY.periodic_int b hi, hY.push_at hp b hp',
      Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rcases hz with ⟨hl, hu⟩
      rw [send_at hY b (hs b) hp' ⟨hl, by rwa [zero_add]⟩]
      rcases le_total (p 2) (1 / 2) with lo | hi
      · have e : (p + (1 : 𝓡) • asymptoticUnitVec 2 : AsymptoticVector3) 2 =
          p 2 + 1 := by simp [asymptoticUnitVec]
        rw [← hY.periodic_int b (one_mem _) p,
          send_at hY b (hs b) ((tube_shift _ _).mpr hp') ⟨by tiny_linarith, by tiny_linarith⟩,
          hp b _ (one_mem _), e, ← add_smul, part_lo hl lo, one_smul]
      · rw [send_at hY b (hs b) hp' ⟨hi, by tiny_linarith⟩, ← add_smul, part_hi hi hu, one_smul]
    · intro b' _ hb'
      have hn (a) : Y b p ∉ Y b' '' S a := by
        rintro ⟨_, hq, e⟩
        exact hb' (hY.inj (tube_wide (ST hq)) (tube_wide hp') e).1
      rw [send_zero (hn _), send_zero (hn _), add_zero]
  · rw [Chart.push_zero h]
    refine (Finset.sum_eq_zero ?_).symm
    intro b _
    have hn (a) : x ∉ Y b '' S a := fun hm => h (mem_iUnion.mpr ⟨b, image_mono ST hm⟩)
    rw [send_zero (hn _), send_zero (hn _), add_zero]

/-! ## Regularity via the window sum -/

variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]

/-- Push in families, assuming unique derivative on parameter set (need not be open). -/
public theorem Chart.regularOn_push {P : Type} {P₀} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀]
    {Y : P → Bool → AsymptoticVector3 → AsymptoticVector3} {f : P → Bool → AsymptoticVector3 → E} {D}
    (hu : UniqueDiffOn 𝓡 D) (hY : ∀ p ∈ D, Chart (Y p))
    (hy : ∀ b, RegularOn (fun q => Y q.1 b q.2) (D ×ˢ tube (17 / 20)))
    (hf : ∀ b, RegularOn (fun q => f q.1 b q.2) (D ×ˢ tube (17 / 20)))
    (hp : ∀ p ∈ D, ∀ b, ∀ i ∈ cInt, Periodic (f p b) (i • asymptoticUnitVec 2))
    (hs : ∀ p ∈ D, ∀ b, tube (17 / 20) ∩ support (f p b) ⊆ tube (3 / 4)) :
    RegularOn (fun q => Chart.push (Y q.1) (f q.1) q.2) (D ×ˢ univ) := by
  refine (RegularOn.sum ?_).congr (fun q hq =>
    join (hY _ hq.1) (hp _ hq.1) (fun b => tucked (hs _ hq.1 b)) q.2)
  intro b _
  have single (a) := regularOn_chartPush (g := fun p => paint a (f p b))
    (fun _ hp' => change (hY _ hp') b a) kc KS hu
    ((hy b).mono (prod_mono_right ST))
    (((regular_wt a).after (RegularOn.id.snd.apply 2)).smul ((hf b).mono (prod_mono_right ST)))
    (fun _ hp' => paint_sub (tucked (hs _ hp' b)))
  exact (single 0).add (single (1 / 2))

/-- The parameter-free case. -/
public theorem Chart.regular_push
    (hY : Chart Y) {f : Bool → AsymptoticVector3 → E}
    (hf : ∀ b, RegularOn (f b) (tube (17 / 20)))
    (hp : ∀ b, ∀ i ∈ cInt, Periodic (f b) (i • asymptoticUnitVec 2))
    (hs : ∀ b, tube (17 / 20) ∩ support (f b) ⊆ tube (3 / 4)) :
    Regular (Chart.push Y f) :=
  (Chart.regularOn_push uniqueDiffOn_univ (fun (_ : 𝓡) _ => hY)
    (fun b => (hY.reg b).after RegularOn.id.snd)
    (fun b => (hf b).comp RegularOn.id.snd (fun _ h => h.2))
    (fun _ _ => hp) (fun _ _ => hs)).comp
    ((RegularOn.const 0).prod RegularOn.id) (fun _ _ => ⟨trivial, trivial⟩)

/-! ## Periodic integration -/

/-- Telescope along z. -/
theorem tel {r : 𝓡} (hr : 2 ≤ r) {g : 𝓡 → E} (hg : NearlyInternal g) (hp : Periodic g 1) :
    intervalIntegral (-r) r (fun z => wt 0 z • g z + wt (1 / 2) z • g z) =
      intervalIntegral 0 1 g := by
  let f z := ramp z • g z
  have hf : NearlyInternal f := regular_ramp.ni.smul hg
  have ha {s} := hf.mono (subset_univ s)
  have eq (z) : wt 0 z • g z + wt (1 / 2) z • g z = f z - f (z - 1) := by
    rw [← add_smul, wsum, sub_smul]
    simp only [f, hp.sub_eq]
  rw [funext eq, intervalIntegral_sub ha (hf.after (NearlyInternalOn.id.sub (.const _)))]
  have hshift : intervalIntegral (-r) r (fun z => f (z - 1)) =
    intervalIntegral (-r - 1) (r - 1) f := by
    simpa only [neg_add_eq_sub] using intervalIntegral_comp_add_left (c := -1) (a := -r) (b := r) ha
  have hlow : intervalIntegral (-r - 1) (-r) f = 0 := by
    refine intervalIntegral_eq_zero_of_uIoo ha ?_
    rw [uIoo_of_le (by tiny_linarith)]
    rintro z ⟨_, hu⟩
    exact smul_eq_zero_of_left (low (by tiny_linarith)) _
  rw [hshift, ← intervalIntegral_add_adjacent (b := r - 1) ha ha,
    ← intervalIntegral_add_adjacent (a := -r - 1)
      (b := -r) ha ha, hlow, zero_add, add_sub_cancel_left,
    ← intervalIntegral_period hg hp (r - 1), sub_add_cancel]
  apply intervalIntegral_congr
  rw [uIcc_of_le (by tiny_linarith)]
  rintro z ⟨hl, _⟩
  simp only [f, high (z := z) (by tiny_linarith), one_smul]

omit [ModelVectorSpace E E₀] in
theorem cube_last (r) (f : AsymptoticVector3 → E) :
    cubeIntegral r f = cubeIntegral r (fun y => intervalIntegral (-r) r fun z => f (mk3 y z)) := by
  simp only [cubeIntegral]
  refine intervalIntegral_congr (fun y₁ _ => intervalIntegral_congr
    (fun y₂ _ => intervalIntegral_congr fun z _ => congrArg f ?_))
  rw [mk3, Fin.cons_zero, Fin.cons_one, Fin.cons_zero,
    show (0 : Fin 0 → 𝓡) = ![] from Subsingleton.elim _ _]
  rfl

/-- Unfold the definition of space integral and telescope innermost. -/
theorem space_pair {f : AsymptoticVector3 → E}
    (hf : NearlyInternal f) (hp : Periodic f (asymptoticUnitVec 2))
    (hs : InTube f (4 / 5)) :
    spaceIntegral (fun p => paint 0 f p + paint (1 / 2) f p) = spoolIntegral f := by
  rw [spoolIntegral, ← spaceIntegral_intervalIntegral (f := fun y z => f (mk3 y z))]
  · unfold spaceIntegral limUnder
    refine congrArg lim (Filter.map_congr ?_)
    refine (eventually_ge_atTop 2).mono fun r hr => ?_
    refine (cube_last r _).trans ?_
    refine congrArg (cubeIntegral r) (funext fun y => ?_)
    refine tel hr (hf.after (NearlyInternalOn.mk3 (NearlyInternalOn.const y) .id)) ?_
    intro z
    change f (mk3 y (z + 1)) = _
    rw [← mk3_add_asymptoticUnitVec_two, hp]
  · exact hf.after (NearlyInternalOn.mk3 NearlyInternalOn.id.fst NearlyInternalOn.id.snd)
  · exact ⟨1, fun z _ => (hs.mono (by tiny_linarith)).slice_off z⟩

theorem ni_paint {f : AsymptoticVector3 → E} (hf : NearlyInternal f) : NearlyInternal (paint a f) :=
  ((regular_wt a).ni.after (NearlyInternalOn.id.apply 2)).smul hf

theorem sp_paint {f : AsymptoticVector3 → E} (hf : NearlyInternal f) (hs : InTube f (4 / 5)) (a) :
    Spaceable (paint a f) :=
  IsChange.spaceable_of_support OpenRep.univ kc (subset_univ _) (ni_paint hf) (supp_paint hs)

theorem sp_send (hY : Chart Y) (b) {f : AsymptoticVector3 → E}
    (hf : NearlyInternal f) (hs : InTube f (4 / 5)) (a) :
    Spaceable (send a Y b f) :=
  (change hY b a).spaceable_chartPush kc KS ((ni_paint hf).mono (subset_univ _))
    (inter_subset_right.trans (supp_paint hs))

theorem send_pair (hY : Chart Y) (b) {f : AsymptoticVector3 → E} (hf : NearlyInternal f)
    (hp : Periodic f (asymptoticUnitVec 2)) (hs : InTube f (4 / 5)) :
    spaceIntegral (fun p => send 0 Y b f p + send (1 / 2) Y b f p) =
      spoolIntegral (fun p => |(jacobianWithin univ (Y b) p).det| • f p) := by
  let g p := |(jacobianWithin univ (Y b) p).det| • f p
  have hg : NearlyInternal g := ((hY.reg b).cjac uniqueDiffOn_univ).det.ni.abs.smul hf
  have gp : Periodic g (asymptoticUnitVec 2) := by
    intro p
    simp only [g, hp p, jacobianWithin_periodic (hY.periodic b) p]
  have gs : InTube g (4 / 5) := fun _ h => hs (right_ne_zero_of_smul h)
  have e (a) : spaceIntegral (send a Y b f) = spaceIntegral (paint a g) := by
    rw [send, (change hY b a).spaceIntegral_chartPush kc KS
      ((ni_paint hf).mono (subset_univ _)) (inter_subset_right.trans (supp_paint hs))]
    congr 1
    funext p
    by_cases h : p ∈ S a
    · rw [indicator_of_mem h]
      exact smul_comm _ _ _
    · rw [indicator_of_notMem h]
      exact (not_ne_iff.mp (fun hn => h (KS (supp_paint gs hn)))).symm
  have hsp := sp_send hY b hf hs
  rw [spaceIntegral_add (hsp _) (hsp _), e, e,
    ← spaceIntegral_add (sp_paint hg gs _) (sp_paint hg gs _)]
  exact space_pair hg gp gs

/-- Change of variables by the chart. -/
public theorem Chart.integral_push (hY : Chart Y) {f : Bool → AsymptoticVector3 → E}
    (hf : ∀ b, NearlyInternal (f b))
    (hp : ∀ b, Periodic (f b) (asymptoticUnitVec 2))
    (hs : ∀ b, InTube (f b) (4 / 5)) :
    spaceIntegral (Chart.push Y f) =
      ∑ b, spoolIntegral (fun p => |(jacobianWithin univ (Y b) p).det| • f b p) := by
  rw [funext (join hY (fun b _ hi => periodic_cInt_smul (hf b) (hp b) hi)
    (fun b => fun _ hp => hs b hp.2)), spaceIntegral_sum]
  · exact Finset.sum_congr rfl fun b _ => send_pair hY b (hf b) (hp b) (hs b)
  · intro b _
    have hsp := sp_send hY b (hf b) (hs b)
    exact (hsp _).add (hsp _)

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
