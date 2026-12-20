module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens

/-! Vary the first factor of a joint pen. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen.Joint

variable {T : Tower} {C : Sheet} [C.Tensor] {F G H : Pen T C}

lemma vary_tens (j : H.Joint F G) (X : C.Ob) :
    (H.tensL X).Joint (F.tensL X) G where
  supp := j.supp
  disjoint := j.disjoint
  mem := j.mem
  obj hu hv := by rw [tensL_obj,tensL_obj,j.obj hu hv,mul_assoc]
  map hu hu' hv hv' hs ht := by
    rw [tensL_map,tensL_map,j.map hu hu' hv hv' hs ht,mul_assoc]

lemma vary_over (j : H.Joint F G) {D} (sub : D ⊆ F.dom) :
    H.Joint (F.over D) G where
  supp := j.supp
  disjoint := j.disjoint
  mem hu := j.mem (sub hu)
  obj hu := j.obj (sub hu)
  map hu hu' := j.map (sub hu) (sub hu')

variable {s t : Finset ℕ}

private lemma width_add {u v : HMat ℕ} (hu : u.Width s) (hv : v.Width t) :
    (u+v).Width (s ∪ t) :=
  (hu.mono Finset.subset_union_left).add (hv.mono Finset.subset_union_right)

lemma vary_slice (j : H.Joint F G) (d : Disjoint s G.supp)
    (g : Widths G.supp G.dom) (b : HMat ℕ) :
    (H.slice (s ∪ G.supp) b).Joint (F.slice s b) G where
  supp := rfl
  disjoint := d
  mem hu hv := ⟨width_add hu.1 (g.width hv), by rw [add_right_comm]; exact j.mem hu.2 hv⟩
  obj hu hv := by rw [slice_obj,add_right_comm]; exact j.obj hu.2 hv
  map {u u' v v'} _ _ hu hu' hv hv' hs ht := by
    rw [slice_map, add_right_comm u v b, add_right_comm u' v' b]
    exact j.map hu.2 hu'.2 hv hv' (by rwa [add_sub_add_right_eq_sub]) ht

open QMat
variable {R P : QMat ℕ ℕ}

private lemma width_pair {u v b : HMat ℕ} (hu : u.On s) (hv : v.On t)
    (e : diagId s * R = P) (f : diagId t * R = diagId t) :
    (u+v).pull R + b = (u.pull P + b) + v := by
  rw [HMat.add_pull, add_right_comm, ← e, HMat.pull_mul,hu.pull_diagId,
      ← hv.pull_diagId, ← HMat.pull_mul, f]

variable [T.BasicLaws]

private lemma pull_pair {u v : HMat ℕ} (hu : u.On s) (hv : v.On t)
    (e : diagId s * R = P) (f : diagId t * R = diagId t)
    (hR : R.Allowed) {x y} (hx : x ∈ T.H u) (hy : y ∈ T.H v) :
    T.pull R (x*y) = T.pull P x * y := by
  rw [_root_.map_mul, ← e, ← T.pull_pull hR (.diagId _), T.pull_diagId hu hx,
      ← T.pull_diagId hv hy, T.pull_pull hR (.diagId _), f]

private lemma pull_right_id (j : H.Joint F G) (d : Disjoint s G.supp)
    (g : Widths G.supp G.dom)
    (e : diagId s * R = P) (f : diagId G.supp * R = diagId G.supp)
    (hR : R.Allowed) (hP : P.Allowed) (b : HMat ℕ) :
    (H.pull (s ∪ G.supp) R b).Joint (F.pull s P b) G where
  supp := rfl
  disjoint := d
  mem hu hv := ⟨width_add hu.1 (g.width hv), by
    rw [width_pair hu.1.on (g.width hv).on e f]
    exact j.mem hu.2 hv⟩
  obj hu hv := by
    rw [pull_obj,width_pair hu.1.on (g.width hv).on e f]
    exact j.obj hu.2 hv
  map hu hu' hv hv' hx hy := by
    rw [pull_map,width_pair hu.1.on (g.width hv).on e f,
        width_pair hu'.1.on (g.width hv').on e f,
        pull_pair (hu'.1.on.sub hu.1.on) ((g.width hv').on.sub (g.width hv).on)
          e f hR hx hy]
    exact j.map hu.2 hu'.2 hv hv' (T.pull_mem_at hP hx b) hy

lemma vary_pull (j : H.Joint F G) (d : Disjoint s G.supp)
    (g : Widths G.supp G.dom)
    (hP : P.Allowed) (hr : P.Rows s) (b : HMat ℕ) :
    (H.pull (s ∪ G.supp) (P + diagId G.supp) b).Joint (F.pull s P b) G := by
  refine pull_right_id j d g ?_ ?_ (hP.add (.diagId _)) hP b
  · rw [mul_add,hr.diagId_mul,
      mul_eq_zero_of_disjoint_support (cols_diagId _) (rows_diagId _) d, add_zero]
  · rw [mul_add, mul_eq_zero_of_disjoint_support (cols_diagId _) hr d.symm,
      zero_add,(rows_diagId _).diagId_mul]

end OAI.NumberTheory.BSD.RADCOM.Pen.Joint
