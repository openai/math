module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Rates
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Measured
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank

/-!
# Rank completeness of restrictions

Cuts in a restriction object are balanced cuts of the diagram.
These are determined by their vertex cuts in generic fibers. For
a Cauchy sequence of cuts, each vertex cut converges. The vertex degrees
have a uniform lower bound (by proportionality 'SD'), so the generic
cuts in the limit are still rational; on tapes they still have
nonnegative degree, hence neutrality. Thus the limit family of cuts
gives a balanced cut, proving completeness.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Table OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Here] {P : GoodSet}

namespace RRack
variable (r : W.RRack P) {σ : SlotV → ℝ}

abbrev generic (i : SlotV) := W.η.comp (r.pt i)

local instance length : r.cat.Length := (generic r (.tape 1)).pullLength

local instance lp : (generic r (.tape 1)).LengthPreserving :=
  (generic r (.tape 1)).pullLength_lengthPreserving

lemma rho (X : r.cat.Ob) : (r.table X).ρ = X.rk :=
  (generic r (.tape 1)).rk_ob (Sheet.Map.Total.all X)

local instance ranked : r.cat.Ranked :=
  Ranked.ofPos fun X h => by
    rw [← rho]
    refine lt_of_le_of_ne (ρ_nonneg _) (Ne.symm fun e => ?_)
    have : X = 0 := r.table_injective (by
      rw [r.table_zero]
      exact (r.property X).ρ_eq_zero_iff.mp e)
    exact h (by simp [this])

lemma measured (i : SlotV) : (r.generic i).Measured (Length.charge W.G) i.scale := by
  apply Sheet.Map.Measured.of_obj
  intro X _
  rw [← r.rho]
  exact (r.property X).rank i

lemma unif (i : SlotV) (X : r.cat.Ob) :
    UniformContinuousOn (r.generic i).cut (Set.Iic X.full) := by
  refine LipschitzOnWith.uniformContinuousOn (K := ⟨i.scale, i.scale_nonneg⟩) ?_
  refine .of_dist_le_mul fun U hu V hv => ?_
  rw [Cut.dist_eq, d1_eq]
  exact le_of_eq (((r.measured i).d1 ((r.generic i).dom_all X) hu hv).trans (mul_comm ..))

lemma deg_ge (s : W.Rates P σ) (i : SlotV) {X : r.cat.Ob} {U} (h : U ≤ X.full) :
    W.Reg ((r.table X).obj i) ((r.generic i).cut U) ∧
    len U * σ i ≤ W.deg ((r.table X).obj i) ((r.generic i).cut U) := by
  refine ⟨((r.property X).bundle i).reg ((r.isCut h).le i), ?_⟩
  have m : (r.pt i).Measured W.charge (σ i) := by
    apply Sheet.Map.Measured.of_obj
    intro A _
    rw [← r.rho]
    exact s.eq (r.property A) i
  rw [← m.cut ((r.pt i).dom_all X) h]
  exact W.charge_le_deg ((r.isCut h).le i) rfl

lemma stable {X : r.cat.Ob} {U} (h : U ≤ X.full) (e) :
    (W.η.arr ((r.table X).arr e)).map ((r.generic (rfNet.src e)).cut U) ≤
      (r.generic (rfNet.tgt e)).cut U := by
  change (W.η.arr ((r.table X).arr e)).map (W.η.cut (r.slice U _)) ≤ W.η.cut _
  rw [← W.η.cut_mapT]
  · exact W.η.cut_mono ((r.isCut h).stable e)
  · rw [(r.valid X e).src]; exact (r.isCut h).le _

lemma complete (s : W.SD P)
    (bal : ∀ {F : W.C.RF} {U}, F.IsRF P → W.Balanced F U → (F.sub U).IsRF P) :
    r.cat.Complete := by
  obtain ⟨σ,s⟩ := Rates.exists_of_SD s
  refine Complete.ofFiber fun X f cf b => ?_
  have ev : ∀ᶠ U in f, U ≤ X.full := le_principal_iff.mp b
  have := cf.1

  have ex (i : SlotV) : ∃ V, Tendsto (r.generic i).cut f (𝓝 V) := by
    have c := cf.map_of_le (r.unif i X) b
    obtain ⟨V,-,h⟩ := Cut.isComplete_Iic ((r.generic i).ob X).full _ c
      (le_principal_iff.mpr (mem_map.mpr (ev.mono fun _ h => (r.generic i).cut_le_fullT h)))
    exact ⟨V,h⟩
  choose V hv using ex
  obtain ⟨z,hz⟩ : ∃ z : ℝ, Tendsto len f (𝓝 z) :=
    cauchy_iff_exists_le_nhds.mp (cf.map Cut.len_lipschitz.uniformContinuous)

  let F := r.table X
  have hf : F.IsRF P := r.property X
  have reg (i) : W.Reg (F.obj i) (V i) ∧ z * σ i ≤ W.deg (F.obj i) (V i) :=
    (Metric.closed (hf.bundle i)).mem_of_tendsto ((hv i).prodMk_nhds (hz.mul_const _))
      (ev.mono fun _ h => r.deg_ge s i h)
  let U i := W.sat (F.obj i) (V i)
  have hu : W.Balanced F U := by
    refine ⟨⟨fun i => (reg i).1.sat_le, ?_⟩, fun i => (reg i).1.saturated, ?_, z, ?_⟩
    · intro e
      apply (reg _).1.map_sat_le (reg _).1 (r.valid X e)
      exact le_of_tendsto_of_tendsto
        ((W.η.arr (F.arr e)).continuous_map.tendsto _ |>.comp (hv _)) (hv _)
        (ev.mono fun _ h => r.stable h e)
    · intro w
      have d := (reg (.tape w)).2
      rw [s.tape, mul_zero] at d
      exact ((reg _).1.clear_of_nonneg (hf.tape.neutral w) d).neutral_pre
    · intro i
      unfold U
      rw [W.r_sub (reg i).1.sat_le, (reg i).1.eta_sat]
      refine tendsto_nhds_unique_of_eventuallyEq
        ((Cut.len_lipschitz.continuous.tendsto _).comp (hv i))
        (hz.mul_const _) (ev.mono fun _ h => ?_)
      exact (r.measured i).cut ((r.generic i).dom_all X) h

  obtain ⟨T,t,e⟩ := r.exists_cut hu.toIsCut (bal hf hu)
  refine ⟨T,t,(show Tendsto id _ _ from tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
  have hl : Tendsto (r.generic (.tape 1)).cut f (𝓝 ((r.generic (.tape 1)).cut T)) := by
    change Tendsto _ _ (𝓝 (W.η.cut (r.slice T (.tape 1))))
    rw [e]
    unfold U
    rw [(reg _).1.eta_sat]
    exact hv _
  exact (tendsto_iff_dist_tendsto_zero.mp hl).congr'
    (ev.mono fun _ h => (r.generic (.tape 1)).dist_cut (Sheet.Map.Total.all X) h t)

public def pack (s : W.SD P)
    (bal : ∀ {F : W.C.RF} {U}, F.IsRF P → W.Balanced F U → (F.sub U).IsRF P) :
    W.RPack P where
  rack := r
  complete := r.complete s bal
  rho := r.rho

end RRack
end OAI.NumberTheory.BSD.RADCOM.Coh
