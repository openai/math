module
public import OAI.NumberTheory.EllipticRank.Flux.Noise
public import OAI.NumberTheory.EllipticRank.Flux.Shade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {X : m.C.Obj}

theorem Bare.charge_hull_le (h : Bare X) (W : m.C.Zone X.wire) :
    charge m (X.hull W) ≤ m.ht W := by
  change m.ht (W ⊓ X.num ⊔ X.den) ≤ _
  apply (m.ht_isWeight.sup_le ..).trans
  rw [h.2,add_zero]
  exact (m.ht_isWeight.inf_le ..).trans_eq (by rw [h.1,add_zero])

theorem travel_hull_le (U : X.Sub) (W : m.C.Zone X.wire) :
    (X.hull W).travel U ≤ W.travel U.zone := by
  have s := Zone.travel_sort W X.num U.zone X.num
  have k := Zone.travel_sort (W ⊓ X.num) X.den U.zone X.den
  rw [inf_eq_left.mpr U.hi,Zone.travel_self,add_zero] at s
  rw [sup_eq_left.mpr U.lo,Zone.travel_self,add_zero] at k
  rw [← HX.Obj.Sub.travel_zone]
  exact ((le_add_of_nonneg_left (Zone.travel_nonneg ..)).trans k).trans
    ((le_add_of_nonneg_right (Zone.travel_nonneg ..)).trans s)

variable [z.G.Small z.Ω]

/-- Cost of a cut against rolling noise. -/
def cost (N : z.Ω → X.Sub) (U : X.Sub) :=
  charge m U + m.lip * z.meanRoll (fun i => U.travel (N i))

@[legal] theorem legal_cost : Legal (fun X => cost (z := z) (m := m) (X := X)) := by unfold cost; legal

/-- Quote for cut cost, as in `Stamp.Aware`. -/
structure Approved (N : z.Ω → X.Sub) (v : z.G.R) : Prop where
  upper (U : X.Sub) : v ≤ cost N U + m.δ * charge m U
  lower : ∃ W : X.Sub, cost N W ≤ v

variable {r : Pool z}

/-- Quote via PP recipe. -/
def approval {N : z.Ω → X.Sub} (d : ∀ i, Shade r (N i)) (hd : Legal d := by legal) : z.G.R :=
  noise m (fun i => (d i).val)

@[legal] theorem legal_approval :
    Legal (fun X (N : z.Ω → HX.Obj.Sub X) (d : ∀ i, Shade r (N i)) hd =>
      approval (m := m) d hd) := by unfold approval; legal

/-- Cut cost quotation in a bare carrier: the zone-level winner
  clamps to a cut without increasing charge or travel to noise. -/
theorem approved {N : z.Ω → X.Sub} (d : ∀ i, Shade r (N i))
    (hx : Bare X) (hN : Legal N := by legal) (hd : Legal d := by legal) :
    Approved N (approval d hd) := by
  have h := noise_aware m (fun i => (d i).val)
  rw [show (fun i => (d i).val.read m) = fun i => (N i).zone from funext fun i => (d i).prop] at h
  obtain ⟨W,hw⟩ := h.lower
  refine ⟨fun U => (h.upper U.zone).trans_eq ?_,X.hull W, le_trans ?_ hw⟩
  · simp only [cost,HX.Obj.Sub.travel_zone, charge]; ring
  · unfold cost
    exact add_le_add (hx.charge_hull_le _) (mul_le_mul_of_nonneg_left
      (meanRoll_mono (by legal) (by legal) (fun i => travel_hull_le ..)) m.lip_nonneg)
