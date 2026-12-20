module

public import OAI.NumberTheory.BSD.C07.Spin.Compare
public import OAI.NumberTheory.BSD.C07.Spin.Ink

/-!
# Comparison on neutral models
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin.Anchor
open C07

variable {E : Geo} {B : AC} [B.Tensor] [B.Ntensor]
  {N : LexMod (widthChart E ab) B.N} {X : ℚ → B.N.Obj}

@[implicit_reducible]
def gen (A : Anchor N X) : Anchor (N.push B.nG) (fun d => B.nG.obj (X d)) where
  L := A.L.push B.nG
  sp W d := B.nG.map (A.sp W d)

theorem Fits.gen {A : Anchor N X} {p v} (h : A.Fits p v)
    {v' : Voice (fun d => B.nG.obj (X d))}
    (m : ∀ {d d' l}, d ∈ p → d' ∈ p → l ∈ marks E ((d'-d) • x.sq) →
      B.nG.map (v.op d d' l) = v'.op d d' l) :
    A.gen.Fits p v' where
  bij hw hd := (B.nG.mapIso ⟨_,h.bij hw hd⟩).bijective
  sq hw hw' hd hd' hk hl := by
    have r := (h.sq hw hw' hd hd' hk hl).map B.nG
    rw [B.nG_map_tens, m hd hd' hl] at r
    exact r

variable (A : Anchor N X)

theorem gen_row (w : Window) (d j) (t : w.I) :
    B.nG.map (A.row w d j t) = A.gen.row w d j t := by
  rw [row, row, B.nG.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [B.nG.map_comp, B.nG.map_comp, B.nG_map_tens, B.nG.map_id]
  rfl

theorem gen_raw (w : Window) (d) :
    B.nG.map (A.raw w d) = A.gen.raw w d := by
  refine Hom.pi_ext (g:=A.gen.raw w d) ?_
  intro j
  refine Eq.trans (B.nG.map_comp (eval _ j) (A.raw w d)).symm ?_
  conv_lhs => rw [raw, Hom.eval_pi]
  conv_rhs => rw [raw, Hom.eval_pi]
  split
  · exact A.gen_row ..
  · exact B.nG.map_zero

theorem cmp_written (S : B.N.Obj) (w : Window) (d) :
    Written B.nG ((S ⊗ₒ w.bank N) ⊗ₒ X d) (S ⊗ₒ w.hall A.L d)
      (A.gen.cmp (B.nG.obj S) w d) :=
  ((Written.id).tens ⟨_,A.gen_raw w d⟩).comp (Written.assoc ..)

theorem play_written (w : Window) (d d') (k) :
    Written B.nG (w.hall A.L d) (w.hall A.L d') (w.play A.gen.L d d' k) :=
  ⟨w.play A.L d d' k, rfl⟩

end OAI.NumberTheory.BSD.Spin.Anchor
