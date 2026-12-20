module
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Halo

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

namespace Quarry

variable (q : Quarry E V)

def beam (X : Packet E ⟶ᵢ B) := q.pos (pureRay X)

/-- Negative ray built with halo. In particular, for suitable
independent readings jointly distinguishing Packet, the beam of one
and the back of the other are opposite. -/
def back (X : Packet E ⟶ᵢ B) := q.neg (halo X)

@[legal] theorem legal_beam : Legal (fun B (X : Packet E ⟶ᵢ B) => q.beam X) := by
  unfold beam; legal

theorem beam_same (h : hSame X Y) : q.beam X = q.beam Y :=
  q.pos_same (by standardize with h; exact ⟨fun _ _ e => h.1 e,fun _ _ e => h.2 e⟩)

theorem beam_nested (f : hFactors X Y) (x : WideArrow X) (y : WideArrow Y) :
    (q.beam X).pair (q.beam Y) = topS.res (W * hH X) := by
  rw [← pure_h X]
  exact (q.gold.nested (by standardize with f; exact fun _ _ e => f e)
    (pure_wide x) (pure_wide y)).1

theorem beam_sq (x : WideArrow X) :
    (q.beam X).norm^2 = topS.res (W * hH X) := by
  rw [← pure_h X]; exact q.pos_sq _ (pure_wide x)

@[simp] theorem beam_nil : q.beam (nilRead (Packet E)) = 0 := by
  rw [beam,show pureRay (nilRead (Packet E)) = nilRead (Source E) by standardize; rfl]
  exact q.pos_nil

theorem beam_opposite (i : hIndep X Y) (s : hSeparate X Y) (x : WideArrow X) (y : WideArrow Y) :
    q.beam X + q.back Y = 0 :=
  q.gold.opposite (independent_halo i) (separate_joint s) (pure_wide x) (halo_wide y)

theorem beam_joint (i : hIndep X Y) (x : WideArrow X) (y : WideArrow Y) :
    q.beam (joint X Y) = q.beam X + q.beam Y := by
  unfold beam
  rw [show pureRay (joint X Y) = joint (pureRay X) (pureRay Y) by standardize; rfl]
  exact q.pos_joint ((independent_halo i).of (.refl _) (pure_halo (.refl _))) (pure_wide x) (pure_wide y)

def WarmOn (X : Packet E ⟶ᵢ B) (r : V.Pt) := q.Warm (halo X) r

theorem beam_warm (x : WideArrow X) : q.WarmOn X (q.beam X) :=
  (q.warm_pos _ (pure_wide x)).mono (pure_halo (.refl _))

variable {q} {r s : V.Pt}

theorem WarmOn.mono (h : q.WarmOn X r) (f : hFactors X Y) : q.WarmOn Y r :=
  Warm.mono h (halo_halo f)

theorem WarmOn.add (h : q.WarmOn X r) (w : q.WarmOn X s) : q.WarmOn X (r+s) :=
  Warm.add h w

theorem WarmOn.beam (h : q.WarmOn X r) (y : WideArrow Y) : 0 ≤ r.pair (q.beam Y) :=
  Warm.pos h (pure_wide y)

theorem WarmOn.back (h : q.WarmOn X r) (x : WideArrow X) : 0 ≤ r.pair (q.back X) :=
  Warm.neg h (.refl _) (halo_wide x)

theorem beam_span (q : Quarry E V) (i : hIndep X Y) (x : WideArrow X) (y : WideArrow Y) :
    ∃ v, Poles (q.beam X) v ∧ ∀ r, q.WarmOn Y r →
      Split (q.beam X) v r ∧ r.pair (q.beam X) = 0 :=
  span_pos (independent_halo i) (pure_wide x) (halo_wide y)

theorem WarmOn.ind (h : q.WarmOn X r) (i : hIndep X Y) (x : WideArrow X) (y : WideArrow Y) :
    r.pair (q.beam Y) = 0 := by
  obtain ⟨_,_,t⟩ := q.beam_span i.symm y x
  exact (t _ h).2
