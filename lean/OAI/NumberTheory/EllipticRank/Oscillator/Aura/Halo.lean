module
public import OAI.NumberTheory.EllipticRank.Oscillator.Concert.Word

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

open Radio

@[internal] def inner (X : Packet E ⟶ᵢ B) : Read E B :=
  ★(fun z => X z.1)

/-- Read on lobby, Packet field only. -/
@[internal] def pureRay (X : Packet E ⟶ᵢ B) := primary (inner X)

/-- Read as `pureRay`, plus *all* fields of Source beyond that lobby Packet
(the bank in lobby, and all guest rooms including their packets). -/
@[internal] def halo (X : Packet E ⟶ᵢ B) : Source E ⟶ᵢ (B ×ᵢ Bank) ×ᵢ Rooms E :=
  ★(fun z => ((X z.1.1,z.1.2),z.2))

theorem pure_h (X : Packet E ⟶ᵢ B) : hH (pureRay X) = hH X := by
  rw [pureRay,primary_h]
  standardize; exact Uniform.fst.H_comp X

theorem packet_small (X : Packet E ⟶ᵢ B) : songS.Mod (hH X) := by
  trop [info_packet_bound E]

theorem pure_small (X : Packet E ⟶ᵢ B) : songS.Mod (hH (pureRay X)) := by
  rw [pure_h]; exact packet_small _

theorem independent_halo (i : hIndep X Y) : hIndep (pureRay X) (halo Y) := by
  standardize with i; exact i.reveal.reveal

theorem pure_halo (f : hFactors X Y) : hFactors (pureRay X) (halo Y) := by
  standardize with f; exact fun _ _ e => f (congrArg (fun z => z.1.1) e)

theorem halo_halo (f : hFactors X Y) : hFactors (halo X) (halo Y) := by
  standardize with f; intro _ _ e
  obtain ⟨e,b⟩ := Prod.mk.inj e
  obtain ⟨e,c⟩ := Prod.mk.inj e
  exact Prod.ext (Prod.ext (f e) c) b

theorem halo_gap (X : Packet E ⟶ᵢ B) :
    info (Source E) - hH (halo X) ≤ info (Packet E) := by
  let P := pureRay (iid (Packet E))
  have e : info (Source E) ≤ hH P + hH (halo X) := by
    standardize
    refine le_trans ?_ (H_pair_le _ _)
    refine (Uniform.equiv (Equiv.refl _)).H_eq.ge.trans (Factors.H_le ?_)
    intro z u g
    obtain ⟨e,f⟩ := Prod.mk.inj g
    obtain ⟨a,b⟩ := Prod.mk.inj f
    exact Prod.ext (Prod.ext e (Prod.mk.inj a).2) b
  have p : hH P ≤ info (Packet E) := by standardize; exact H_le_log_card _
  linarith only [e,p]

theorem separate_joint (s : hSeparate X Y) :
    Function.Injective (joint (pureRay X) (halo Y)) := by
  unfold Function.Injective
  standardize with s
  intro a b e
  obtain ⟨x,e⟩ := Prod.mk.inj e
  obtain ⟨e,r⟩ := Prod.mk.inj e
  obtain ⟨y,t⟩ := Prod.mk.inj e
  exact Prod.ext (Prod.ext (s (Prod.ext x y)) t) r

theorem pure_wide (x : WideArrow X) : WideArrow (pureRay X) := by brief
theorem halo_wide (x : WideArrow X) : WideArrow (halo X) := by brief
