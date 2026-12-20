module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Spectators in a reduction

Tensoring by a reduced bundle within the local region at that
duration works like tensoring by a bundle.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

open Sheet Arr Ob Pen

variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ}
  {X Y : W.C.Ob} {U : W.C.Cut}

namespace Killed

lemma right_cut (k : v.Killed d X) (u : U ≤ X.full) (Y) :
    U * (v.red d Y).full = U * Y.full := by
  rw [← im_incl u, ← im_id, ← im_mul,
    ← v.redArr_id, (k.sub U).mul_redArr_eq k (by wt), im_mul, im_id]

lemma left_cut (k : v.Killed d X) (u : U ≤ X.full) (Y) :
    (v.red d Y).full * U = Y.full * U := by
  rw [← im_incl u, ← im_id, ← im_mul,
    ← v.redArr_id, (k.sub U).redArr_mul_eq k (by wt), im_mul, im_id]

lemma lat_right (k : v.Killed d X) (b : W.Bundle Y) :
    LatMapOn ⊥ X.full ⊥ (X * v.red d Y).full (· * (v.red d Y).full) where
  lo := Rectangle.bot_mul _
  hi := (full_mul ..).symm
  sup _ _ := Cut.sup_mul_cut ..
  inf u w := by
    let := b.flat.flatCylinder
    rw [k.right_cut u.2, k.right_cut w.2, k.right_cut (inf_le_left.trans u.2)]
    exact FlatCylinder.inf_mul u.2 w.2

lemma lat_left (k : v.Killed d X) (b : W.Bundle Y) :
    LatMapOn ⊥ X.full ⊥ (v.red d Y * X).full ((v.red d Y).full * ·) where
  lo := Rectangle.mul_bot _
  hi := (full_mul ..).symm
  sup _ _ := Cut.mul_sup_cut ..
  inf u w := by
    let := b.flat.flatCylinder
    rw [k.left_cut u.2, k.left_cut w.2, k.left_cut (inf_le_left.trans u.2)]
    exact FlatCylinder.mul_inf u.2 w.2

variable [EvalTheory] (ω : v.Ev)

lemma loc (k : v.Killed d X) : ω.len.Local X.full :=
  ω.local_full k.isLocal

lemma cylinder (k : v.Killed d X) (u : U ≤ X.full) (b : W.Bundle Y) :
    ω.len (U * (v.red d Y).full) = ω.len U * W.r Y := by
  have l := ((k.sub U).mul_right Y).loc ω
  have val := ω.len.arr_of_mono (b.flat.mono_mul_id (X.mono_incl U)) (by simpa using l)
  have sw := ω.len.obj_of_iso ((X.sub U).iso_swap Y) (by simpa using l)
  rw [LocLen.arr, im_mul, im_incl u, im_id, src_mul, Ob.src_incl, Ob.src_id] at val
  rw [src_swap, tgt_swap] at sw
  rw [k.right_cut u, val, sw, ω.len_bundle_mul b (k.sub _).isLocal,
    ω.len.obj_sub ((k.loc ω).of_le u) u, mul_comm]

lemma gap_cylinder (k : v.Killed d X) (u : U ≤ X.full) (b : W.Bundle Y) :
    ω.len.gap (X * v.red d Y).full (U * (v.red d Y).full) =
      ω.len.gap X.full U * W.r Y := by
  rw [full_mul, ω.len.gap_of_ge (mul_le_mul' u le_rfl), ω.len.gap_of_ge u,
    k.cylinder ω le_rfl b, k.cylinder ω u b, sub_mul]

end Killed

variable {T : Tower} {F : Pen T W.C}

lemma tensR_red_eq (k : ∀ u, v.Killed d (F.obj u)) (Y) :
    F.tensR (v.red d Y) = F.tensR Y := by
  refine Pen.ext rfl rfl (fun u => (k u).mul_red_eq _) ?_
  intro u u' x
  rw [tensR_map, tensR_map, ← redArr_id,
    (k u).mul_redArr_eq (k u') (F.map_on ..)]

lemma lex_tensR_red (k : ∀ u, v.Killed d (F.obj u))
    (h : F.Lex) (b : W.Bundle Y) :
    (F.tensR (v.red d Y)).Lex := by
  rw [tensR_red_eq k]
  exact h.tensR b.flat

lemma cut_tensR_red {K : HMat ℕ → W.C.Cut} (k : ∀ u, v.Killed d (F.obj u))
    (h : F.LexCut K) (b : W.Bundle Y) :
    (F.tensR (v.red d Y)).LexCut (fun u => K u * (v.red d Y).full) := by
  rw [tensR_red_eq k]
  let := b.flat.flatCylinder
  exact (h.pushT Y.tensorRight).congr fun u hu => ((k u).right_cut (h.le hu) Y).symm

lemma Ev.red_full_len [EvalTheory] (ω : v.Ev) (hd : 0 ≤ d) (b : W.Bundle Y) :
    ω.len (v.red d Y).full = d * W.r Y := by
  have k := v.killed_tape hd
  rw [red, ← k.mul_red_eq Y, full_mul, k.cylinder ω le_rfl b, ← LocLen.obj,
    ω.len_tape hd]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
