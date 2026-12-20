module
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Scope
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Octave

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

open HChannel

@[internal] def pinpoint (X : Packet E ⟶ᵢ B) : Draw E B := ★(fun z => X z.1)

namespace Console
open Arena.Pt

variable (c : Console E V)

theorem sample_pinpoint (X : Packet E ⟶ᵢ B) : c.sample (pinpoint X) = c.center + c.beam X := by
  rw [sample,play]
  simp only [show ∀ j, coupons (pinpoint X) j = inner X by standardize; intro; rfl]
  exact bake_const spool_full _

theorem leaf_delta [f : HFinite B] (X : Packet E ⟶ᵢ B) :
    c.leaf (delta X) = c.center + c.beam X :=
  (c.sample_same (u:=pinpoint X) (by
    standardize with f
    constructor <;> intro z u h
    · exact (Prob.sample_point ..).trans (h.trans (Prob.sample_point ..).symm)
    · exact (Prob.sample_point ..).symm.trans (h.trans (Prob.sample_point ..)))).trans (c.sample_pinpoint X)

theorem word_reads [HFinite B] (a : d ≤ full) (X : Packet E ⟶ᵢ B) :
    c.word d (reads X) = c.center + c.beam X := by
  unfold word; simp_rw [reads_val,c.leaf_delta]
  exact bake_const a _

variable [Oven V]

theorem sample_pair_pinpoint (i : hIndep X Y) (x : WideArrow X) (y : WideArrow Y)
    {D : Obj.{0}} {s : Draw E D} (z : WideArrow s) (h : Scope X s) :
    c.sample (joint s (pinpoint Y)) = c.sample s + c.beam Y := by
  obtain ⟨_,_,u⟩ := c.beam_span i.symm y x
  unfold sample play
  rw [← bake_translate spool_full (by legal)
    (fun _ hj => (u _ ((c.warm_center X).add (c.warm_coupon z h hj))).1)]
  refine bake_congr (by legal) (by legal) (fun j hj => ?_)
  rw [← (u _ (c.warm_center X)).1.assoc (u _ (c.warm_coupon z h hj)).1]
  unfold Quarry.note Quarry.beam
  rw [show primary (coupons (joint s (pinpoint Y)) j) =
      joint (primary (coupons s j)) (pureRay Y) by standardize; rfl,
    c.pos_joint (((independent_halo i.symm).of (.refl _) (h.depends j)).symm)
      (primary_wide (coupon_wide z hj)) (pure_wide y)]

theorem leaf_plus [f : HFinite C] (i : hIndep X Y) (x : WideArrow X) (y : WideArrow Y)
    {K : PipeKey E} (t : Tuneful K) (v : Tuneful (delta Y)) (h : Keyed X K) :
    (c.leaf (prod K (delta Y))).Near sampleS (c.leaf K + c.beam Y) := by
  rw [show c.leaf K + c.beam Y = c.sample (joint (pen leftPen K) (pinpoint Y)) from
    (c.sample_pair_pinpoint i x y ((default_pen t).mono normal_wide) (h.scope _)).symm]
  have a := c.octave_sample t v
  rw [c.sample_same (u:=joint (pen leftPen K) (pinpoint Y)) ?_] at a
  · exact a.symm
  standardize with f
  constructor <;> intro z u h <;> obtain ⟨h,k⟩ := Prod.mk.inj h
  · exact Prod.ext h ((Prob.sample_point ..).trans (k.trans (Prob.sample_point ..).symm))
  · exact Prod.ext h ((Prob.sample_point ..).symm.trans (k.trans (Prob.sample_point ..)))

theorem word_plus [HFinite C] (i : hIndep X Y) (x : WideArrow X) (y : WideArrow Y)
    (w : Works d k) (v : Tuneful (delta Y)) (h : Hears d k X) :
    (c.word d (jointKeys k (reads Y))).Near sampleS (c.word d k + c.beam Y) := by
  obtain ⟨_,_,u⟩ := c.beam_span i.symm y x
  unfold word
  rw [← bake_translate w.full (by legal)
    (fun j hj => (u _ (c.warm_leaf (w.ok j hj) (h j hj))).1)]
  refine near_bake w.full (by legal) (by legal) (fun j hj => ?_)
  rw [jointKeys_val,reads_val]
  exact c.leaf_plus i x y (w.ok j hj) v (h j hj)
