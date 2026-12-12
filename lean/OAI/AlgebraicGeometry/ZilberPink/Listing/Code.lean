module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic
public import OAI.AlgebraicGeometry.ZilberPink.AG.QConj
public import OAI.AlgebraicGeometry.ZilberPink.Listing.ComputableInstances

/-!
# Internal encoding of constructible sets

Here `Coded` means a constructible set defined over qbar. We will
represent such sets by `esa` descriptions of their images under
fixed injections into affine space.

In this part of the proof we use a scoped `ERep (Set X)` instance
which *includes the promise `Coded`*. We justify the intended
representability (`coded_iff` below or in subsequent files). As
such this representation is partial: we don't cover arbitrary
subsets, nor do we claim a decision procedure for validity of a
description. For the final algorithm this will all be internal;
we prove the computational result with ordinary finite codes at
input and output.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

variable {X Y : Type} [Var X] [QForm X] [Var Y] [QForm Y]

structure Coded (s : Set X) : Prop where
  zk : ZK s
  defined : Defined s

variable {s s' : Set X} {t : Set Y} {f g : X → Y}

lemma coded_univ : Coded (univ : Set X) := ⟨zk_univ, defined_univ⟩

lemma coded_empty : Coded (∅ : Set X) := ⟨zk_empty, defined_empty⟩

lemma coded_singleton {x : X} (h : QPt x) : Coded {x} :=
  ⟨zk_singleton, defined_singleton.mpr h⟩

lemma Coded.union (h : Coded s) (h' : Coded s') : Coded (s ∪ s') :=
  ⟨h.zk.union h'.zk, h.defined.union h'.defined⟩

lemma Coded.inter (h : Coded s) (h' : Coded s') : Coded (s ∩ s') :=
  ⟨h.zk.inter h'.zk, h.defined.inter h'.defined⟩

lemma Coded.compl (h : Coded s) : Coded sᶜ := ⟨h.zk.compl, h.defined.compl⟩

lemma coded_iUnion {ι : Sort*} [Finite ι] {u : ι → Set X} (h : ∀ i, Coded (u i)) :
    Coded (⋃ i, u i) :=
  ⟨zk_iUnion (fun _ => (h _).zk), defined_iUnion (fun _ => (h _).defined)⟩

lemma coded_iInter {ι : Sort*} [Finite ι] {u : ι → Set X} (h : ∀ i, Coded (u i)) :
    Coded (⋂ i, u i) :=
  ⟨zk_iInter (fun _ => (h _).zk), defined_iInter (fun _ => (h _).defined)⟩

lemma Coded.zcl (h : Coded s) : Coded (zcl s) := ⟨zc_zcl.zk, h.defined.zcl⟩

lemma Coded.image (h : Coded s) (hf : QMorph f) : Coded (f '' s) :=
  ⟨h.zk.image hf.morph, h.defined.image hf⟩

lemma Coded.preimage (h : Coded t) (hf : QMorph f) : Coded (f ⁻¹' t) :=
  ⟨h.zk.preimage hf.morph, h.defined.preimage hf⟩

lemma coded_exists {P : X → Y → Prop} (h : Coded {p : X × Y | P p.1 p.2}) :
    Coded {x | ∃ y, P x y} := by
  convert h.image qmorph_fst using 1
  ext
  simp

lemma coded_equal (hf : QMorph f) (hg : QMorph g) : Coded {x | f x = g x} :=
  ⟨(zc_eq hf.morph hg.morph).zk, fun σ _ (hx : f _ = g _) => by
    rw [mem_ofPred, ← hf.qconj_apply, ← hg.qconj_apply, hx]⟩

lemma Coded.rel {r : Set (X × Y)} (h : Coded s) (hr : Coded r) :
    Coded {y | ∃ x ∈ s, (x, y) ∈ r} :=
  coded_exists ((h.preimage qmorph_snd).inter (hr.preimage (qmorph_snd.prodMk qmorph_fst)))

lemma coded_graph (hf : QMorph f) : Coded {p : X × Y | f p.1 = p.2} :=
  coded_equal (hf.comp qmorph_fst) qmorph_snd

lemma Coded.image_graph (h : Coded s) (hf : Coded {p : X × Y | f p.1 = p.2}) :
    Coded (f '' s) :=
  h.rel hf

class Code (X : Type) [Var X] [QForm X] where
  ind : Type
  [finite : Finite ind]
  [rep : ERep ind]
  [easy : Easy ind]
  stamp : X → ind → ℂ
  inj : Function.Injective stamp
  graph : Coded {p : X × (ind → ℂ) | stamp p.1 = p.2}
  close : Can (ALL (s : Set X) (_ : Coded s), esa (fun v => v ∈ stamp '' s) ⟶ₑ
    esa (fun v => v ∈ stamp '' zcl s))

attribute [implicit_reducible] Code.rep
attribute [instance] Code.finite Code.rep Code.easy
export Code (stamp)

instance {ι : Type} [Finite ι] [ERep ι] [Easy ι] : Code (ι → ℂ) where
  ind := ι
  stamp := id
  inj := Function.injective_id
  graph := coded_graph QMorph.id
  close := by
    eff_intro s h hs
    rw [image_id] at hs
    rw [image_id, ← h.zk.closure_eq]
    esa_eff

section
variable [Code X]

lemma Coded.stamp (h : Coded s) : Coded (stamp '' s) :=
  h.image_graph Code.graph

scoped instance : ERep (Set X) :=
  ⟨fun s => ensureE (Coded s) (esa (fun v => v ∈ stamp '' s))⟩

lemma eff_set_iff : Eff s ↔ Coded s ∧ Can (esa (fun v => v ∈ stamp '' s)) :=
  can_ensureE_iff

lemma coded {env : EEnv} {e : EProg} (h : Runs env e (getE s)) : Coded s :=
  (eff_set_iff.mp h.can).1

@[scoped effect]
lemma eff_stamp : Can (INPUT s : Set X, esa (fun v => v ∈ stamp '' s)) := by
  eff_intro (_,h)
  eff_apply h eff_body

@[scoped effect]
lemma eff_zcl : Eff (zcl (X := X)) := by
  eff_intro (s,h)
  eff_split
  · eff_apply Code.close s (coded h)
    eff
  · exact (coded h).zcl
end

variable {ι : Type} [Finite ι] [ERep ι] [Easy ι]

@[scoped effect]
lemma eff_mem : Can (INPUT s : Set (ι → ℂ), esa (fun x => x ∈ s)) := by
  eff_intro (s,h)
  esa_via fun x => x ∈ stamp '' s
  · eff
  · rw [show stamp '' s = s from image_id s]

lemma eff_affine : Can (ALL (s : Set (ι → ℂ)) (_ : Coded s), esa (fun v => v ∈ s) ⟶ₑ getE s) := by
  eff_intro s h _
  eff_split
  · rw [show stamp '' s = s from image_id s]
    eff
  · exact h

end OAI.AlgebraicGeometry.ZilberPink.Listing
