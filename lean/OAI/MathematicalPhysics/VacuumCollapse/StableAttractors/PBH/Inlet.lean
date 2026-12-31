module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Below the cusp

Elementary wedge germs (V H1–2). In the vertical-angular cone,
the `bay` is below the lower graph, and the `inlet` is the filter
there near a particular axis point. Regular representatives agreeing
on the inlet have equal jets at the tip (`Under.jets`).

-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

open scoped ContDiff
open Filter Topology

open Wedge Set

def bay (D : Drum) := {x | D.v x < D.lo (D.θ x)}

def inlet (D : Drum) (t : ℝ) := 𝓝[bay D] (D.axis t)

/-- Equality germ in the *open* region under the lower barrier.
The open region is convenient for transferring equations. -/
def Under {A : Type} (D : Drum) (f g : X 4 → A) : Prop :=
  ∀ t, f =ᶠ[inlet D t] g

variable {D : Drum} {x : X 4} {t : ℝ}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {f g : X 4 → A}

lemma bay_open (hd : D.Sound) : IsOpen (bay D) :=
  isOpen_lt D.v_reg.continuous (hd.lo_reg.continuous.comp D.θ_reg.continuous)

lemma bay_punct : bay D ⊆ D.punct := by
  intro x (hx : D.v x < _) he
  have hv : D.axis (x 0) = x := by rw [Drum.axis, ← he, X.cons_tail]
  rw [← hv] at hx; simp at hx

lemma cove_near (hd : D.Sound) (t) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (D.axis t), x ∈ D.cove r :=
  mem_interior_iff_mem_nhds.mp (hd.axis_interior_cove t hr)

lemma near_core (hd : D.Sound) (t) :
    ∀ᶠ x in 𝓝 (D.axis t), x ∈ D.core ↔ D.v x ≤ D.lo (D.θ x) :=
  (cove_near hd t (mul_pos (by norm_num : (0 : ℝ) < 2) hd.tail_pos)).mono
    fun _ => hd.core_on_cove

lemma near_wedge (hd : D.Sound) (t) :
    ∀ᶠ x in 𝓝 (D.axis t), x ∈ D.wedge ↔ D.v x ≤ D.hi (D.θ x) :=
  (cove_near hd t (mul_pos (by norm_num : (0 : ℝ) < 20) hd.tail_pos)).mono
    fun _ => hd.wedge_on_cove

lemma inlet_nhds : inlet D t ≤ 𝓝 (D.axis t) := nhdsWithin_le_nhds

lemma inlet_lower (hd : D.Sound) : inlet D t ≤ 𝓝[D.core ∩ D.punct] (D.axis t) := by
  apply nhdsWithin_le_iff.mpr
  filter_upwards [nhdsWithin_le_nhds (near_core hd t), self_mem_nhdsWithin] with x hc hb
  exact ⟨hc.mpr (le_of_lt hb), bay_punct hb⟩

lemma inlet_good (hd : D.Sound) (t) : ∀ᶠ x in inlet D t, x ∈ D.wedge ∩ D.punct :=
  eventually_of_mem (inlet_lower hd self_mem_nhdsWithin) fun _ hx =>
    ⟨hd.core_subset_wedge hx.1, hx.2⟩

lemma bay_limit (hx : D.v x ≤ D.lo (D.θ x)) :
    x ∈ closure ({y | y 0 = x 0} ∩ bay D) := by
  let p := fun r => D.pt (x 0) r (D.θ x)
  have hc : Continuous p :=
    X.continuous_cons.comp (continuous_const.prodMk (continuous_const.add
      (X.continuous_cons.comp (continuous_id.prodMk continuous_const))))
  have hh : Tendsto p (𝓝[<] (D.v x)) (𝓝 x) := by
    simpa [p] using (hc.tendsto (D.v x)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r < D.v x)
  simpa [p, bay] using hr.trans_le hx

lemma bay_neBot (hx : D.v x ≤ D.lo (D.θ x)) : (𝓝[bay D] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (closure_mono inter_subset_right (bay_limit hx))

instance inlet_neBot : (inlet D t).NeBot := bay_neBot (by simp)

lemma axis_adhere (hd : D.Sound) (t) :
    D.axis t ∈ closure ({x | x 0 = t} ∩ (D.wedge ∩ D.punct)) := by
  have h : ∃ᶠ x in inlet D t, x 0 = t := by
    have hm := bay_limit (x := D.axis t) (D := D) (by simp)
    rw [show D.axis t 0 = t by simp] at hm
    exact frequently_nhdsWithin_iff.mpr (mem_closure_iff_frequently.mp hm)
  exact mem_closure_iff_frequently.mpr
    ((h.and_eventually (inlet_good hd t)).filter_mono inlet_nhds)

lemma inlet_shift (D : Drum) (t r) :
    Tendsto (fun x => x + X.cons r 0) (inlet D t) (inlet D (t+r)) := by
  have he : D.axis (t+r) = D.axis t + X.cons r 0 := by simp [Drum.axis, ← X.cons_add]
  unfold inlet; rw [he]
  apply ContinuousWithinAt.tendsto_nhdsWithin
    (continuous_id'.add continuous_const).continuousAt.continuousWithinAt
  intro x hx
  simpa [bay, Drum.v, Drum.θ, Drum.rel] using hx

section
variable {B : Type} {u v w : X 4 → B}

lemma Under.germ (he : Under D u v) (hd : D.Sound) (t) :
    ∀ᶠ x in inlet D t, u =ᶠ[𝓝 x] v := by
  unfold inlet
  filter_upwards [eventually_eventually_nhdsWithin.mpr (he t), self_mem_nhdsWithin] with x he hx
  rwa [(bay_open hd).nhdsWithin_eq hx] at he

lemma Under.symm (h : Under D u v) : Under D v u := fun t => (h t).symm

lemma Under.trans (h : Under D u v) (h' : Under D v w) : Under D u w :=
  fun t => (h t).trans (h' t)

lemma Under.of_near (he : ∀ t, u =ᶠ[𝓝 (D.axis t)] v) : Under D u v :=
  fun t => (he t).filter_mono inlet_nhds

end

lemma Under.jets {k : ℕ∞} (he : Under D f g) (hd : D.Sound)
    (hf : CAt k f (D.axis t)) (hg : CAt k g (D.axis t)) :
    JEq (D.axis t) k f g :=
  JEq.of_closure hf hg (mem_closure_of_tendsto (tendsto_id'.mpr inlet_nhds)
    ((he.germ hd t).mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
