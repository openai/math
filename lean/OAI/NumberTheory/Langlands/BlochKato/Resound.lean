module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Family
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.FlagGrade
import OAI.NumberTheory.Langlands.EN.Tables

/-!
# Transport sensor families through metric similarities

The similarities stretch temperatures by exactly the metric scale. To
transport grading, it suffices to transport heating of a quotient:
`Em.heat_split` gives exact splitting after finite time for the measurements
being transferred. In particular we do not need the similarities to
preserve split projections on general states.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab GaloisReciprocity.Passive _root_.Filter Topology

variable {G H : Geo finiteKit}

structure Resound (d : ℝ) (f : ∀ {A}, State G A → State H A) : Prop where
  pos : 0 < d
  dist_map {A} (x y : State G A) : dist (f x) (f y) = d * dist x y
  map_push {A B} (e : Gate A B) (x : State G A) : f (push e x) = push e (f x)
  map_tens {A B} (x : State G A) (y : State G B) : f (x ⊗ₑ y) = f x ⊗ₑ f y
  map_zero (A) : f (0 : State G A) = 0
  map_anchor (A) (t) : f (anchor G A t) = anchor H A (d * t)

namespace Resound

variable {A B : Lab finiteKit} {t l u d : ℝ} {K L Q : ALab finiteKit}
variable {f : ∀ {A}, State G A → State H A} (h : Resound d f)
include h

theorem map_readLine (p : Piece A B) (t : ℝ) :
    f (readLine G p t) = readLine H p (d * t) := by
  rw [readLine, h.map_push, h.map_tens, h.map_anchor, h.map_zero]
  rfl

theorem pairing_map (x y : State G A) :
    pairing (f x) (f y) = d ^ 2 * pairing x y := by
  rw [pairing, pairing, ← h.map_zero A, h.dist_map, h.dist_map, h.dist_map]
  ring

theorem entropy_map (p : Piece A B) (x : State G A) :
    entropy p (f x) = d * entropy p x := by
  have a : Tendsto (fun t => d * t) atTop atTop := tendsto_id.const_mul_atTop h.pos
  rw [← neg_inj, ← mul_neg]
  refine tendsto_nhds_unique ((tendsto_neg_entropy p (f x)).comp a) ?_
  refine ((tendsto_neg_entropy p x).const_mul d).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Function.comp_apply, ← h.map_readLine, h.pairing_map]
  field_simp [h.pos.ne']

theorem rate_eq (A : Lab finiteKit) : rate H A = rate G A := by
  have e := h.entropy_map (.all A) (anchor G A 1)
  rw [h.map_anchor, mul_one, entropy_anchor, entropy_anchor, one_mul, mul_neg, neg_inj] at e
  exact (mul_left_cancel₀ h.pos.ne' e)

theorem map_heat (p : Piece A B) (x : State G A) (ht : 0 ≤ t) :
    f (heat p x t) = heat p (f x) (d * t) := by
  refine (heat_eq_of_le p (f x) _ (mul_nonneg h.pos.le ht) ?_ ?_).symm
  · rw [h.dist_map, mul_pow, dist_heat_self_sq p x ht, h.rate_eq]
    exact le_of_eq (by ring)
  · rw [h.entropy_map, h.entropy_map, h.rate_eq, entropy_heat p x ht]
    exact le_of_eq (by ring)

theorem map_warm (x : State G A) (ht : 0 ≤ t) :
    f (warm x t) = warm (f x) (d * t) := by
  rw [← heat_all x ht, h.map_heat _ _ ht, heat_all (f x) (mul_nonneg h.pos.le ht)]

theorem emits {x y : State G L.lab} (a : Emits L x y) : Emits L (f x) (f y) := by
  unfold Emits Emit
  rw [← h.map_tens, ← h.map_push, a]

theorem caps {x : State G L.lab} (a : Caps L x l u) :
    Caps L (f x) (d * l) (d * u) where
  le := mul_le_mul_of_nonneg_left a.le h.pos.le
  low := by
    unfold Low Emit
    rw [← h.map_anchor, ← h.map_tens, ← h.map_push, a.low]
  high := by
    unfold High
    rw [← h.map_anchor, ← h.map_tens, ← h.map_push, a.high]

variable [EmHeatTheorem] [Split G]

theorem flag (p : ALab.Flag K L Q) {x : State G L.lab}
    (a : Caps L x l u) (b : Emits L x x) :
    p.ker (f x) = f (p.ker x) ∧ p.quot (f x) = f (p.quot x) := by
  let : Control G := control_finiteKit G
  have le := sub_nonneg.mpr a.le
  let z : Em G L := ⟨x,⟨_,_,a⟩,b⟩
  have e := Em.heat_split p (x := z) a le_rfl
  change push p.coord (heat p.piece x (u-l)) = warm (p.quot x) (u-l) ⊗ₑ p.ker x at e
  apply_fun f at e
  rw [h.map_push, h.map_heat _ _ le, h.map_tens, h.map_warm _ le, p.push_coord_heat] at e
  have j := grade_eq_of_heat _ _ _ (mul_nonneg h.pos.le le) e
  exact ⟨congrArg Prod.snd j,congrArg Prod.fst j⟩

theorem family_ok {p ℓ m : ℕ} {q} (a : FamilyOK (G := G) p ℓ m t q) :
    FamilyOK p ℓ m (d * t) (fun D => f (q D)) where
  caps hD := by
    rw [mul_left_comm (m:ℝ)]
    simpa only [mul_zero] using h.caps (a.caps hD)
  digit hD := by rw [a.digit hD,h.map_anchor]
  cap hD := by simpa only [mul_zero] using h.caps (a.cap hD)
  emits hD := h.emits (a.emits hD)
  prod hD hE := by rw [a.prod hD hE,h.map_tens]
  iso e hD := by rw [← h.map_push,a.iso e hD]
  ker g hD := by rw [(h.flag g (a.caps hD) (a.emits hD)).1,a.ker g hD]
  quot g hD := by rw [(h.flag g (a.caps hD) (a.emits hD)).2,a.quot g hD]
  away hp D := by rw [a.away hp D,h.map_anchor]

end Resound

end OAI.NumberTheory.Langlands.BlochKato
