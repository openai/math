module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfSpool
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfAir
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Coord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge

-- end internal

/-!
# Frequency band for beam estimates

Phase-space cutoffs (`veil`, `visor`) and their interface with symbol estimates:

* `Active` is the symbolic regime (cylinder variables in range and spatial
  frequency of order one in semiclassical units, up to soft factors).
* A `Radius` specifies the actual annular band to retain. Cutoffs to this
  band are themselves symbols and the phase points in it (with cylinder
  variables in range) are active.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open scoped Dominance StableAttractors.Price

open Roll Gauge
open scoped Accelerate
attribute [local instance] Run.curr

lemma visor_one {R : ℝ} (h : 1 ≤ R) {v : X 3} (hv : v ∈ band R) :
    visor R v = 1 := /-impl-/ by
  rcases hv with ⟨hl, hr⟩
  rw [visor, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, one_mul] <;> price

lemma visor_supp {R : ℝ} (h : 1 ≤ R) : tsupport (visor R) ⊆ band (2*R) := /-impl-/ by
  refine closure_minimal ?_ (isClosed_Icc.preimage continuous_len)
  intro v hv
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp (show visor R v ≠ 0 from hv)
  have ht (x : ℝ) (h : Real.smoothTransition x ≠ 0) : 0 < x :=
    lt_of_not_ge fun k => h (Real.smoothTransition.zero_of_nonpos k)
  exact ⟨by price [ht _ hr], by price [ht _ hl]⟩

section
variable [Trial] (n : ℕ) {R : ℝ}

lemma veil_eq (h : 1 ≤ R) (p : Phase) (hp : p.2 ∈ band R) :
    veil n R p = zone n p.1 := /-impl-/ by rw [veil, visor_one h hp, mul_one]

lemma veil_supp (h : 1 ≤ R) (p : Phase) (hp : p ∈ tsupport (veil n R)) :
    p.1 ∈ tsupport (zone n) ∧ p.2 ∈ band (2*R) := /-impl-/ by
  unfold veil at hp
  exact ⟨tsupport_comp_subset_preimage _ continuous_fst (tsupport_mul_subset_left hp),
    visor_supp h (tsupport_comp_subset_preimage _ continuous_snd (tsupport_mul_subset_right hp))⟩

end

/-- Phase-space support region (`Active` along a run). -/
def scene [Trial] (R : ℝ) (p : Phase) : Prop :=
  Region p.1 ∧ p.2 ∈ band R

variable [Run]

/-- Center in the region of cylinder symbol bounds, spatial frequency of magnitude zero
(exponent sense). -/
structure Active (p : ℋ Phase) : Prop where
  large : Ev (Large p.1)
  hard : N.Mag 0 p.2

lemma large_soft {z : ℋ (X 4)} (h : Ev (Large z)) : N.g.Dom z 1 := /-impl-/ by
  have hi := h.mono fun hz => hz.norm_le
  dominance only [hi]

lemma Active.bd {p : ℋ Phase} (h : Active p) : N.g.Dom p 1 := /-impl-/
  (large_soft h.large).prodMk (Scale.Bd.zero_iff.mp h.hard.1)

/-- Soft frequency-band radius. -/
structure Radius (R : ℋ ℝ) : Prop where
  pos : Ev (1 ≤ R)
  bd : N.Bd 0 R

namespace Radius
open scoped Est

variable {R : ℋ ℝ} (h : Radius R)
include h

lemma mul (k : ℝ) (hk : 1 ≤ k) : Radius (k * R) := /-impl-/
  ⟨h.pos.mono fun hr => one_le_mul_of_one_le_of_one_le hk hr, by dominance only [h.bd]⟩

lemma mag : N.Mag 0 R := /-impl-/ by dominance only [h.pos, h.bd]

lemma hard {v : ℋ (X 3)} (hv : Ev (v ∈ band R)) : N.Mag 0 v := /-impl-/ by
  obtain ⟨hl, hr⟩ := Ev.and_iff.mp hv
  apply Scale.Mag.of_len
  dominance only [hl, hr, h.pos, h.mag]

lemma active {p : ℋ Phase} (n : ℕ) (hp : Ev (p ∈ tsupport (veil n R))) : Active p := /-impl-/ by
  have hh := (h.pos.and hp).mono fun hx => veil_supp n hx.1 _ hx.2
  obtain ⟨hz, hv⟩ := Ev.and_iff.mp hh
  refine ⟨?_, (h.mul 2 (by norm_num)).hard hv⟩
  evt [hz, zone_spec n] with hz hs; exact hs.2.1 _ hz

lemma active_scene {p : ℋ Phase} (hp : Ev (scene R p)) : Active p := /-impl-/
  ⟨hp.mono fun h => h.1.large, h.hard (hp.mono fun h => h.2)⟩

lemma visor_sym (v : ℋ (X 3)) : N.g.Sym ⊤ (visor R) v 1 1 := /-impl-/ by
  apply Fresh.of_tsupport
  intro hv
  have a := (h.mul 2 (by norm_num)).hard ((h.pos.and hv).mono fun hp => visor_supp hp.1 hp.2)
  have hl : Fresh v len := by
    apply ((N.g.sym_lenX a.2.ne_zero).mono (Scale.Bd.zero_iff.mp a.len.1)).cost
    intro _
    change N.g.Dom (len v)⁻¹ 1
    dominance only [a.len]
  unfold visor
  est [Fresh.const (x := v) (Scale.Bd.zero_iff.mp h.bd), h.mag.2]

lemma veil_sym (n : ℕ) (p : ℋ Phase) : N.g.Sym ⊤ (veil n R) p 1 1 := /-impl-/ by
  apply Fresh.of_tsupport
  intro hp
  have i := Fresh.id (h.active n hp).bd
  exact (i.fst.thenDo (zone_sym n p.1)).mul (i.snd.thenDo (h.visor_sym p.2))

end Radius

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
