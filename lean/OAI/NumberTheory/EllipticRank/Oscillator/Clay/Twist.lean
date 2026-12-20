module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Horn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

/-- Packet permutation: pull back via induced Ear permutation. -/
def Horn.twist (h : Horn E V) (p : HPerm (Packet E)) : V.Aut :=
  (h.action (hitEar p))⁻¹

@[legal] theorem Horn.legal_twist (h : Horn E V) : Legal h.twist := by
  unfold twist; legal
