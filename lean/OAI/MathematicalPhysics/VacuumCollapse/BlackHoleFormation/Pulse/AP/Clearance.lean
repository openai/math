module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniform
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin

/-!
# Openness of strict top outflow
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def Box.lid (B : Box) := {p ∈ B.set | p.w = B.top p.v}

/-- Strict slope condition on the top of the box. -/
def Clear (l : Pt → ℝ) (u : Pt → State) (B : Box) : Prop :=
  ∀ p ∈ B.set, p.w = B.top p.v → deriv B.top p.v < (u p).speed p.w (l p)

variable {B : Box}

lemma Box.Tidy.deriv_cont (hB : B.Tidy) {v} (hv : v ∈ Icc B.lo B.hi) :
    ContinuousAt (deriv B.top) v :=
  ((hB.cd_top _ hv).self_of_nhds.fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
    continuousAt_const

/-- Uniform clearance, both in location (a collar of the roof,
including a little extra terminal time) and in slope. -/
def Clearance (l : Pt → ℝ) (u : Pt → State) (B : Box) (δ : ℝ) : Prop :=
  ∀ p : Pt, p.v ∈ Icc B.lo (B.hi + δ) →
    p.w ∈ Icc (B.top p.v - δ) (B.top p.v + δ) → p.u ≠ 0 →
    deriv B.top p.v + δ < (u p).speed p.w (l p)

namespace Clearance

variable {l : Pt → ℝ} {u : Pt → State} {δ : ℝ}
  (h : Clearance l u B δ)

include h

lemma shrink {ε} (le : ε ≤ δ) : Clearance l u B ε :=
  fun p v w q => lt_of_le_of_lt (add_le_add le_rfl le)
    (h p (Icc_subset_Icc le_rfl (by gcongr) v) (Icc_subset_Icc (by gcongr) (by gcongr) w) q)

lemma clear_grow (pos : 0 ≤ δ) : Clear l u (B.grow δ) := by
  intro p hp eq
  change deriv (fun v => B.top v + δ) p.v < _
  rw [deriv_add_const]
  refine lt_of_le_of_lt (le_add_of_nonneg_right pos) (h p hp.1 ?_ hp.2.2)
  rw [eq]
  exact ⟨(sub_le_self _ pos).trans (le_add_of_nonneg_right pos), le_rfl⟩

lemma clear (pos : 0 ≤ δ) : Clear l u B := by
  simpa only [Box.grow_zero] using (h.shrink pos).clear_grow le_rfl

end Clearance

variable {Y ι : Type*} [TopologicalSpace Y] {K : Set Y} {f : Filter ι}
  {l : Pt → ℝ} {s : Y → Pt → State} {u : ι → Y → Pt → State}

/-- Persistence with margins in both parameters and boxes, by
compactness and continuity at the lid. -/
lemma clear_varying (hK : IsCompact K) (hB : B.Good)
    {l₀ : Y → Pt → ℝ} {m : ι → Y → Pt → ℝ}
    (spin : ∀ᶠ z in f ×ˢ 𝓝ˢ K, IsInv (m z.1 z.2) ∧ IsEquiv (u z.1 z.2))
    (clear : ∀ y ∈ K, Clear (l₀ y) (s y) B)
    (cont : ∀ x ∈ K ×ˢ B.lid,
      Tendsto (fun z => m z.1 z.2.1 z.2.2) (f ×ˢ 𝓝 x) (𝓝 (l₀ x.1 x.2)) ∧
      (s x.1 x.2).Good x.2.w (l₀ x.1 x.2) ∧
      Tendsto (fun z => u z.1 z.2.1 z.2.2) (f ×ˢ 𝓝 x) (𝓝 (s x.1 x.2))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ z in f ×ˢ 𝓝ˢ K,
      Clearance (m z.1 z.2) (u z.1 z.2) B δ := by
  let T := { B with bot := B.top }
  have t : T.Tidy := ⟨hB.time.le, hB.cd_top, hB.cd_top⟩
  -- Add a small slope allowance to the perturbation parameters.
  let P (i : ℝ × ι) y (p : Pt) := deriv B.top p.v + i.1 < (u i.2 y p).speed p.w (m i.2 y p)
  have localize : ∀ x ∈ K ×ˢ T.set, ∀ᶠ z in (𝓝 0 ×ˢ f) ×ˢ 𝓝 x,
      ∀ r : ℝ, 0 < r → P z.1 z.2.1 (z.2.2.turn r) := by
    intro x hx
    have p : x.2 ∈ B.set := ⟨hx.2.1, Icc_subset_Icc
      (hB.depth _ hx.2.1).le le_rfl hx.2.2.1, hx.2.2.2⟩
    have eq : x.2.w = B.top x.2.v := hx.2.2.1.2.antisymm hx.2.2.1.1
    obtain ⟨cl, g, tu⟩ := cont x ⟨hx.1, p, eq⟩
    have pt : Tendsto (fun z => z.2.2) (f ×ˢ 𝓝 x) (𝓝 x.2) :=
      (continuous_snd.tendsto x).comp tendsto_snd
    have lhs := ((hB.tidy.deriv_cont p.1).comp (f := Pt.v) continuousAt_fst.fst).tendsto.comp pt
    have rhs := (State.continuousAt_speed g).tendsto.comp
      (tu.prodMk_nhds (((continuous_fst.snd.tendsto _).comp pt).prodMk_nhds cl))
    have sp := (tendsto_fst.prodMk
      (((continuous_fst.tendsto x).comp tendsto_snd).mono_right
        (nhds_le_nhdsSet hx.1))).eventually spin
    have pr : Tendsto (fun z => (z.1.2, z.2)) ((𝓝 (0 : ℝ) ×ˢ f) ×ˢ 𝓝 x) (f ×ˢ 𝓝 x) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [((lhs.comp pr).add (tendsto_fst.comp tendsto_fst)).eventually_lt
      (rhs.comp pr) (by rw [add_zero]; exact clear _ hx.1 _ p eq), pr.eventually sp,
      (pt.comp pr).eventually (continuousAt_snd.eventually_ne p.2.2)] with z lt hz nz r hr
    have spin : IsEquiv (u z.1.2 z.2.1) := hz.2
    have inv : IsInv (m z.1.2 z.2.1) := hz.1
    change z.2.2.u ≠ 0 at nz
    unfold P; rw [spin.radialSpin _ nz r hr, inv.radialSpin _ nz r hr]
    exact lt
  -- Uniform fattening first; then use the slope allowance δ also
  -- as the amount of fattening (after reducing δ).
  obtain ⟨ε, pos, h⟩ := (eventually_mem_nhdsWithin.and (t.uniform (P := P) hK localize)).exists
  change 0 < ε at pos
  refine Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [(tendsto_prodAssoc_symm.eventually h).curry, eventually_le_nhds pos]
    with δ h le
  filter_upwards [h] with z hz p v w nz
  exact hz p ⟨Icc_subset_Icc (sub_le_self _ pos.le) (add_le_add le_rfl le) v,
    Icc_subset_Icc (sub_le_sub_left le _) (add_le_add le_rfl le) w, nz⟩

lemma clear_margin (hK : IsCompact K) (hB : B.Good)
    (inv : IsInv l)
    (spin : ∀ᶠ z in f ×ˢ 𝓝ˢ K, IsEquiv (u z.1 z.2))
    (clear : ∀ y ∈ K, Clear l (s y) B)
    (cont : ∀ x ∈ K ×ˢ B.lid, ContinuousAt l x.2 ∧ (s x.1 x.2).Good x.2.w (l x.2) ∧
      Tendsto (fun z => u z.1 z.2.1 z.2.2) (f ×ˢ 𝓝 x) (𝓝 (s x.1 x.2))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ z in f ×ˢ 𝓝ˢ K,
      Clearance l (u z.1 z.2) B δ := by
  refine clear_varying (m := fun _ _ => l) (l₀ := fun _ => l) hK hB
    (spin.mono fun _ h => ⟨inv, h⟩) clear fun x hx => ?_
  obtain ⟨cl, g, tu⟩ := cont x hx
  exact ⟨cl.tendsto.comp ((continuous_snd.tendsto x).comp tendsto_snd), g, tu⟩

lemma Box.Good.top_lower (g : B.Good) (z : B.bot = 0) :
    ∃ b > 0, ∀ v ∈ Icc B.lo B.hi, b ≤ B.top v := by
  obtain ⟨v, hv, min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr g.time.le)
    (fun _ hx => (g.tidy.cont_top hx).continuousWithinAt)
  exact ⟨_, (congrFun z v).symm.trans_lt (g.depth v hv), fun _ hx => min hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
