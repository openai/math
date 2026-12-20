module

public import OAI.NumberTheory.BSD.Cat.Pt
public import OAI.NumberTheory.BSD.C11.Script.Defs

/-!
# Coherence of framed words by testing on pure tensors

Construction and calculation of pure tensors on words.
Change of framing along any position bijection characterizes
the permutation isomorphism directly on generators.
Consequences: the coherence package used for grouping.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.Word

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

set_option autoImplicit false

variable {G : Stage} [G.Tensor] {X Y : G.Obj} {ι : Type}

/-- Pure tensor in word frame, on formal tensor points. -/
def purePt (w : Word X ι) (x : w.idx → X.TPt) : w.obj.TPt :=
  w.repr.symm.hom.pt (TPt.tensor x)

theorem purePt_spans (w : Word X ι) : TPt.Spans w.purePt :=
  .iso w.repr.symm (.tensor fun _ => .all)

theorem repr_purePt (w : Word X ι) (x : w.idx → X.TPt) :
    w.repr.hom.pt (w.purePt x) = TPt.tensor x :=
  Iso.pt_symm_pt w.repr _

theorem permObj_symm_purePt (u v : Word X ι) (e : u.idx ≃ v.idx) (y : v.idx → X.TPt) :
    (u.permObj v e).symm.hom.pt (v.purePt y) = u.purePt (fun i => y (e i)) := by
  simp [permObj, permRepr, purePt]

theorem permObj_purePt (u v : Word X ι) (e : u.idx ≃ v.idx) (x : u.idx → X.TPt) :
    (u.permObj v e).hom.pt (u.purePt x) = v.purePt (fun j => x (e.symm j)) := by
  apply (u.permObj v e).symm.pt_injective
  rw [Iso.symm_pt_pt, permObj_symm_purePt]
  simp

theorem one_purePt [Fintype ι] [DecidableEq ι] (x : Unit → X.TPt) :
    (one X ι).purePt x = x () := by
  simp [purePt, one, oneRepr]

theorem add_purePt (u v : Word X ι) (x : u.idx ⊕ v.idx → X.TPt) :
    (u.add v).purePt x =
      TPt.tens (u.purePt (fun i => x (.inl i))) (v.purePt (fun j => x (.inr j))) := by
  simp [purePt, add, addRepr]

theorem bind_purePt (s : Word X ι) (t : Word s.obj s.axis)
    (x : t.idx × s.idx → X.TPt) :
    (s.bind t).purePt x = t.purePt (fun i => s.purePt (fun j => x (i,j))) := by
  simp [purePt, bind, bindRepr]

/-- Characterize the permutation isomorphism by its action on pure tensor points. -/
theorem permObj_eq (u v : Word X ι) (e : u.idx ≃ v.idx) (σ : u.obj ≅ₒ v.obj)
    (h : ∀ x, σ.hom.pt (u.purePt x) = v.purePt (fun j => x (e.symm j))) :
    u.permObj v e = σ :=
  TPt.test_iso u.purePt_spans fun x => (u.permObj_purePt v e x).trans (h x).symm

theorem coherence : Coherence where
  permObj_refl w := permObj_eq _ _ _ _ fun _ => id_pt _
  permObj_trans _ _ _ _ _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [Iso.trans_pt, permObj_purePt, permObj_purePt]
    rfl
  add_permObj _ _ _ _ _ _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [Iso.tens_hom, add_purePt, add_purePt, Hom.tens_pt, permObj_purePt, permObj_purePt]
    rfl
  swap_permObj _ _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [add_purePt, add_purePt, braid_pt]
    rfl
  assoc_permObj _ _ _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [add_purePt, add_purePt, assoc_pt, add_purePt, add_purePt]
    rfl
  bind_permObj _ _ _ _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [bind_purePt, bind_purePt, permObj_purePt]
    rfl
  bind_one_permObj _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [bind_purePt, one_purePt, Iso.refl_hom, id_pt]
    rfl
  bind_add_permObj _ _ _ := by
    refine permObj_eq _ _ _ _ fun _ => ?_
    rw [Iso.refl_hom, id_pt,
      bind_purePt, add_purePt, add_purePt, bind_purePt, bind_purePt]
    rfl

end OAI.NumberTheory.BSD.C11.Word
