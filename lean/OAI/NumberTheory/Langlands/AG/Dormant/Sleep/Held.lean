module

public import OAI.NumberTheory.Langlands.AG.Dormant.Clad
public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.QC.SmallSupport
public import OAI.NumberTheory.Langlands.AG.StalkFlat

import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.Locally

/-!
# Two ways of testing support
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {M : EQC G} {s : Set X.Pt}

lemma held_iff : Held M s ↔ M.val.smallSupport ⊆ s := by
  constructor
  · rintro h _ ⟨K,_,_,x,rfl,a⟩
    by_contra hz
    exact not_subsingleton_iff_nontrivial.mpr a (h (Field.toIsField K) x ⊥ hz)
  · intro h B fld x p hp
    let := fld.toField
    obtain rfl : p = ⊥ := Subsingleton.elim ..
    by_contra c
    exact hp (h ⟨B,_,_,x,rfl,not_subsingleton_iff_nontrivial.mp c⟩)

lemma netSupp (w : Held M s) (fin : M.val.IsFinite) : M.net.NetSupp s := by
  intro A _ x h
  refine (fin.subsingleton_iff x.val).mpr fun p hp => h (held_iff.mp w ?_)
  exact ((IsLocalRing.specializes_closedPoint p).map (continuous_point x.val)).mem_closed
    fin.isClosed_smallSupport hp

lemma held (h : G.CanNet) (fin : M.val.IsFinite) (w : M.net.NetSupp s) :
    Held M s := by
  rw [held_iff]
  intro p hp
  by_contra hs
  obtain ⟨_,y,hf,ht⟩ := h.atlas
  obtain ⟨t,rfl⟩ := ht.pt p
  let z := (ofPoint y).app (stalkPoint t)
  have hz : Flat (ofPoint z) := by
    rw [← ofPoint_comp]
    exact (flat_ofStalk t).comp hf
  have e : point z (IsLocalRing.closedPoint _) = ptMap (ofPoint y) t := by
    rw [← ptMap_point,point_stalkPoint_closed]
  rw [← e] at hp hs
  exact (fin.subsingleton_iff z).mp (w ⟨z,hz⟩ hs) _ hp

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
