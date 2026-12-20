module
public import OAI.NumberTheory.EllipticRank.HX.Biprod

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Harp

/-- Small indices as wires. -/
structure Wire (G : Scale) where
  ix : NSA.Obj.{0}
  [small : G.Small ix]

attribute [instance] Wire.small

instance : Law (Wire G) (internalSpace Dyn.{1}) := Law.pull Wire.ix
instance : AllLegal (Wire G) := ⟨fun W => legal_all W.ix⟩

@[legal] theorem Wire.legal_ix : Legal (@ix G) := by legal_intro T W h; exact h
@[legal] theorem Wire.legal_mk : Legal (@mk G) := by legal_intro T I h m hm; exact h

def prod (A B : Wire G) : Wire G := ⟨UnionObj A.ix B.ix⟩
@[legal] theorem legal_prod : Legal (@prod G) := by unfold prod; legal

section
variable (W : I → Wire G)

def pack : I ⟶ᵢ fixed Type := ipack fun i => (W i).ix

theorem pack_apply [G.Small I] (h : Legal W) (i) : pack W i = (W i).ix :=
  ipack_apply (by legal) _

open Classical in
/-- Product wire. On small arities and legal wire families, `slot` and `splitSlot`
  identify its index set with the sigma type of the component index sets. -/
def pi : Wire G :=
  if h : G.Small I ∧ Legal W then
    haveI := h.1
    haveI : ∀ i, G.Small (pack W i) := fun i => by rw [pack_apply W h.2]; infer_instance
    ⟨ISigma (pack W)⟩
  else ⟨fixed Unit⟩

theorem pi_ix [G.Small I] (h : Legal W) : (pi W).ix = ISigma (pack W) := by
  rw [pi,dite_eq_left ⟨inferInstance,h⟩]

@[legal] theorem legal_pack : Legal (fun I [G.Small I] => @pack G I) := by unfold pack; legal

@[legal] theorem legal_pi : Legal (fun I [G.Small I] => @pi G I) := by
  legal_intro T I hI m hm W hW
  change Plot (fun t => (pi (W t)).ix)
  simp_rw [pi_ix _ (hW.legal _)]
  legal

variable [G.Small I]

def slot (h : Legal W) (i : I) (j : (W i).ix) : (pi W).ix :=
  itransport _ _ (pi_ix W h).symm (ISigma.mk i (itransport _ _ (pack_apply W h i).symm j))

def splitSlot (h : Legal W) (z : (pi W).ix) : Σ i, (W i).ix :=
  let x := itransport _ _ (pi_ix W h) z
  ⟨ISigma.fst x, itransport _ _ (pack_apply W h _) (ISigma.snd x)⟩

@[legal] theorem legal_slot : Legal (@slot G) := by unfold slot; legal
@[legal] theorem legal_splitSlot : Legal (@splitSlot G) := by unfold splitSlot; legal

theorem tr_tr {A B : NSA.Obj.{0}} (e : A = B) (e' : B = A) (x : A) :
    itransport _ _ e' (itransport _ _ e x) = x := by
  cases e; simp [itransport_eq]

@[simp] theorem slot_splitSlot (h : Legal W) (z : (pi W).ix) :
    slot W h (splitSlot W h z).1 (splitSlot W h z).2 = z := by
  simp [slot,splitSlot,tr_tr]

@[simp] theorem splitSlot_slot (h : Legal W) (i : I) (j : (W i).ix) :
    splitSlot W h (slot W h i j) = ⟨i,j⟩ := by
  let f : ∀ i, pack W i → Σ i, (W i).ix := fun i j => ⟨i,itransport _ _ (pack_apply W h i) j⟩
  let F (x : ISigma (pack W)) := f (ISigma.fst x) (ISigma.snd x)
  change F (itransport _ _ (pi_ix W h) (slot W h i j)) = _
  rw [slot,tr_tr]
  unfold F
  rw [ISigma.apply_mk f]
  simp [f,tr_tr]

theorem slot_cases (h : Legal W) (z : (pi W).ix) : ∃ i j, z = slot W h i j :=
  ⟨_,_,(slot_splitSlot ..).symm⟩

@[simp] theorem slot_inj (h : Legal W) (i : I) (j k : (W i).ix) :
    slot W h i j = slot W h i k ↔ j = k :=
  .intro (fun e => by simpa using congrArg (splitSlot W h) e) (congrArg _)

theorem slot_ne (h : Legal W) {i i' : I} (ne : i ≠ i') (j j') :
    slot W h i j ≠ slot W h i' j' :=
  fun e => ne (by simpa using congrArg (fun z => (splitSlot W h z).1) e)

end
end Little
end OAI.NumberTheory.RankCircuits.HX
