module
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Crust

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

open Arena.Pt HChannel

theorem unitIndep {B : Obj.{0}} (x : Packet E ⟶ᵢ B) :
    hIndep x (nilRead (Packet E)) := by
  standardize
  exact (Indep.const_left ..).symm

namespace Course
variable [Oven V] {n h : ℕˢ} [NeZero n]
    {x : Packet E ⟶ᵢ HZMod n} (r : Course x h)
    (c : Console E V) {p : ℝˢ}
include r

private theorem grain' (m : Interior E h p) (b : Briefly p) :
    ((c.leaf (salt x (widthSD n p))).d
      (c.center + c.beam (crust x (lump E h p)))).val ≺ U^519 := by
  let y := nilRead (Packet E)
  have t : Tuneful (delta y) := by
    have a := (playable_mute (E:=E)).ok 0 (by standardize; positivity)
    rwa [mute,reads_val] at a
  have g := r.grain c m b (by brief) (unitIndep x) t (delta_keyed y)
  unfold y at g
  rw [c.leaf_delta,c.beam_nil, add_zero_pt] at g
  have v : Tuneful (salt x (widthSD n p)) :=
    salt_tuneful r.spanName r.log r.read (by brief [r.spanName])
  refine fuzzy_chain (fuzzy_near ?_) g
  exact c.leaf_near v (t.prod v) (by trop [v.gentle]) (by trop) le_rfl
    ((appendUnit ..).trans (swap ..))

theorem deep (m : Interior E h p) (b : Briefly p) (cap : h * bitMass E - p ≤ 8*W) :
    (c.leaf (salt x (widthSD n p))).d (c.center + c.beam x) ≤ topS.res (5*W) := by
  have w : WideArrow (nilRead (Packet E)) := by brief
  have i := unitIndep (expand x h)
  have t := tunes_mute (nilRead (Packet E))
  have brim := c.tint_brim r.ferric w i t (heated (notch E h p)) (maxHeat _)
  rw [c.tint_const r.ferric w i t (fun j _ => max_reveals _ j),
    c.tint_const r.ferric w i t (fun j _ => would_reveals _ (notch E h p) j),
    ← c.beam_same (r.would m), ← c.beam_same (expand_same r.span),rise_mute] at brim
  have small : invoice E p h/2 ≤ 6*W^2 := by
    cash [invoice_estimate E m.1 (show p ≤ h * bitMass E by trop),show 0 ≤ W by trop]
  let X := c.center + c.beam (crust x (lump E h p))
  let Y := c.center + c.beam x
  have d : (X.d Y).val ^ 2 ≤ₐ[topS.v] 6*W^2 := by
    unfold X Y; trop [brim.dsq,would_cost (E:=E) p h]
  have v : (X.d Y).val ≤ 4*W :=
    le_of_sq_le_sq (by trop only [d, show (4*W)^2=16*W^2 by ring]) (by trop)
  exact (d_triangle _ X Y).trans (by
    unfold X at *
    rtrop only [v,r.grain' c m b])
