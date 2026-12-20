module
public import OAI.NumberTheory.BSD.Central.Nearest.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Defect and rank ultraproducts

The distance to source cuts passes to limits in compatible squares.
This is for a **rank** ultraproduct at the source; in particular,
applied to the forgetful functor from neutrals, the right hand side
is *not* meant as distance to all clears in an arithmetic ultralimit.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj Filter Topology

variable {ι : Type*} {C D : ι → Stage} {C' D' : Stage} [∀ i, (D i).Strict] [D'.Strict]
variable {L : ∀ i, AddFun (C i) (D i)} {R : AddFun C' D'}
  {T : Transport C C'} {B : Transport D D'} [T.Exact] [B.Exact]
  {σ : Square (fun i => i) L R T B} {u : Ultrafilter ι}

section

variable {X : ∀ i, (C i).Obj} {x : C'.Obj} {Y : ∀ i, (D i).Obj} {y : D'.Obj}
  {l : ∀ i, (L i).Link (X i) (Y i)} {r : R.Link x y} {t : T.Link X x} {b : B.Link Y y}
  {V : ∀ i, (Y i).Cut} {v : y.Cut}

theorem tendsto_defect
    (h : ∀ U, r.cut (t.cut U) = b.cut (fun i => (l i).cut (U i)))
    (ht : T.Ultra u) (hb : B.Limit u) (hk : b.relCut V v) :
    Tendsto (fun i => (l i).defect (V i)) u (𝓝 (r.defect v)) := by
  have key (U : ∀ i, (X i).Cut) :
      Tendsto (fun i => dist ((l i).cut (U i)) (V i)) u
        (𝓝 (dist (r.cut (t.cut U)) v)) := by
    rw [h]
    simpa only [Pi.one_apply, one_mul] using!
      hb.tendsto_d1 (b.rel_cut fun i => (l i).cut (U i)) hk
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨d,had,hd⟩ := exists_between ha
    choose U hU using fun i => (l i).exists_defect_lt (V i) (sub_pos.mpr had)
    apply ((key U).eventually (lt_mem_nhds (hd.trans_le (r.defect_le _ _)))).mono
    intro i hi
    have := lt_trans (show d < _ from hi) (hU i)
    linarith
  · intro a ha
    obtain ⟨k,hk⟩ : ∃ k, dist (r.cut k) v < a := exists_lt_of_ciInf_lt ha
    obtain ⟨U,rfl⟩ := ht.cut_surj t k
    exact ((key U).eventually (gt_mem_nhds hk)).mono fun i hi =>
      lt_of_le_of_lt ((l i).defect_le _ _) hi

theorem Compat.tendsto_defect (h : σ.Compat l r t b)
    (ht : T.Ultra u) (hb : B.Limit u) (hk : b.relCut V v) :
    Tendsto (fun i => (l i).defect (V i)) u (𝓝 (r.defect v)) :=
  Square.tendsto_defect h.cut ht hb hk

variable {E : ι → Stage} {E' : Stage}
  {L' : ∀ i, AddFun (E i) (C i)} {R' : AddFun E' C'}
  {P : Transport E E'} [P.Exact]
  {σ' : Square (fun i => i) L' R' P T}
  {Z : ∀ i, (E i).Obj} {z : E'.Obj}
  {l' : ∀ i, (L' i).Link (Z i) (X i)} {r' : R'.Link z x} {p : P.Link Z z}

theorem Compat.defect_comp [∀ i, (L i).Exact] [R.Exact]
    (h : σ.Compat l r t b) (h' : σ'.Compat l' r' p t)
    (ht : T.Ultra u) (hp : P.Ultra u) (hb : B.Limit u) (hk : b.relCut V v)
    (he : ∀ i, ((l i).comp (l' i)).defect (V i) = (l i).defect (V i)) :
    (r.comp r').defect v = r.defect v := by
  refine tendsto_nhds_unique (Square.tendsto_defect (t := p)
    (l := fun i => (l i).comp (l' i)) ?_ hp hb hk)
    ((h.tendsto_defect ht hb hk).congr fun i => (he i).symm)
  intro U
  simp only [AddFun.Link.comp_cut]
  rw [h'.cut, h.cut]

end

variable [∀ i, (C i).Tensor] [∀ i, (D i).Tensor] [C'.Tensor] [D'.Tensor]
  [∀ i, (L i).Monoidal] [R.Monoidal] [T.Monoidal] [B.Monoidal]

theorem IsMonoidal.cylindrical (hm : σ.IsMonoidal)
    (ht : T.Ultra u) (hb : B.Ultra u)
    (hc : ∀ i, (L i).Cylindrical) :
    R.Cylindrical := by
  intro x x' y y' r r' v
  obtain ⟨X, ⟨t⟩⟩ := ht.lift x
  obtain ⟨X', ⟨t'⟩⟩ := ht.lift x'
  let l i := (L i).root (X i)
  let l' i := (L i).root (X' i)
  let b := σ.bottom l r t
  let b' := σ.bottom l' r' t'
  have h : σ.Compat l r t b := σ.compat_bottom ..
  have h' : σ.Compat l' r' t' b' := σ.compat_bottom ..
  obtain ⟨V,hV⟩ := hb.cut_surj b v
  have k : (b.tens b').relCut (fun i => V i ⊗ₛ ⊤) (v ⊗ₛ ⊤) :=
    ((b.rel_incl hV).tens (b'.rel_incl b'.rel_top)).range
  have hvol := hb.tendsto_vol b'
  simp only [Pi.one_apply, one_mul] at hvol
  exact tendsto_nhds_unique ((hm.tens h h').tendsto_defect ht hb.toLimit k)
    (((h.tendsto_defect ht hb.toLimit hV).mul hvol).congr fun i =>
      (hc i (l i) (l' i) (V i)).symm)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
