module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens

/-!
# External products: slices and spectators
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {C : Sheet} [C.Tensor] {H F G : Pen T C}

lemma Joint.slice {s t} (h : H.Joint F G)
    (hs : s ⊆ F.supp) (ht : t ⊆ G.supp) (a b : HMat ℕ) :
    (H.slice (s ∪ t) (a+b)).Joint (F.slice s a) (G.slice t b) where
  supp := rfl
  disjoint := h.disjoint.mono hs ht
  mem hu hv := ⟨(hu.1.mono Finset.subset_union_left).add
    (hv.1.mono Finset.subset_union_right), by rw [add_add_add_comm]; exact h.mem hu.2 hv.2⟩
  obj hu hv := by
    rw [slice_obj, add_add_add_comm]
    exact h.obj hu.2 hv.2
  map hu hu' hv hv' hs ht := by
    rw [slice_map, add_add_add_comm, add_add_add_comm _ _ a b]
    exact h.map hu.2 hu'.2 hv.2 hv'.2 (by simpa using hs) (by simpa using ht)

lemma Joint.slice_fst {s} (h : H.Joint F G) (hg : Widths G.supp G.dom)
    (hs : s ⊆ F.supp) (a : HMat ℕ) :
    (H.slice (s ∪ G.supp) a).Joint (F.slice s a) G := by
  simpa only [add_zero, show G.slice G.supp 0 = G from hg.shift_zero] using
    h.slice hs Finset.Subset.rfl a 0

lemma Joint.slice_snd {t} (h : H.Joint F G) (hf : Widths F.supp F.dom)
    (ht : t ⊆ G.supp) (b : HMat ℕ) :
    (H.slice (F.supp ∪ t) b).Joint F (G.slice t b) := by
  simpa only [zero_add, show F.slice F.supp 0 = F from hf.shift_zero] using
    h.slice Finset.Subset.rfl ht 0 b

lemma Joint.tensL (h : H.Joint F G) (X : C.Ob) :
    (H.tensL X).Joint (F.tensL X) G where
  supp := h.supp
  disjoint := h.disjoint
  mem := h.mem
  obj hu hv := by rw [tensL_obj, h.obj hu hv, ← mul_assoc]; rfl
  map hu hu' hv hv' hs ht := by
    rw [tensL_map, h.map hu hu' hv hv' hs ht, ← mul_assoc]
    rfl

lemma Joint.tensR (h : H.Joint F G) (X : C.Ob) :
    (H.tensR X).Joint F (G.tensR X) where
  supp := h.supp
  disjoint := h.disjoint
  mem := h.mem
  obj hu hv := by rw [tensR_obj, h.obj hu hv, mul_assoc]; rfl
  map hu hu' hv hv' hs ht := by
    rw [tensR_map, h.map hu hu' hv hv' hs ht, mul_assoc]
    rfl

lemma Product.tensL (h : H.Product F G) (X : C.Ob) :
    (H.tensL X).Product (F.tensL X) G := ⟨h.toJoint.tensL X, h.dom⟩

lemma Product.tensR (h : H.Product F G) (X : C.Ob) :
    (H.tensR X).Product F (G.tensR X) := ⟨h.toJoint.tensR X, h.dom⟩

end OAI.NumberTheory.BSD.RADCOM.Pen
