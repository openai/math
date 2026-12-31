module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat
import OAI.NumberTheory.Langlands.Cloud.Standing

/-!
# Axes at the endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Boat

variable (q : Boat) (w : Height)
variable (X Y : q.N)

section
variable {X Y : q.N₀} (f : Mor X Y)

lemma ok_raw : (q.medium w).ok (q.rawD f) := q.dye.inner w f

lemma sp_raw : q.sp w (q.rawD f) = q.rawE w f := by
  apply spot_eq
  change q.ep.Rel w
    (q.d.W.coeff (q.d.W.wire.map f) w)
    (q.e.W.coeff (q.e.W.wire.map f) w)
  rw [Wires.coeff_wire, Wires.coeff_wire]
  exact q.ep.rel_map w f
end

lemma sp_braid :
    q.sp w (q.D.B.F.map (tBraid X Y).hom) =
      (q.E.eye w).eval.map (tBraid (C := q.E.B.N) X Y).hom :=
  q.sp_raw w (tBraid (C := q.N₀) X Y).hom

variable {X Y} (Z : q.N) {f : q.D.B.Arr X Y}

lemma rel (hf : (q.medium w).ok f) :
    q.ep.Rel w (q.d.W.coeff f w) (long (q.sp w f)) :=
  spot_rel _ (q.shines.print hf)

lemma sp_wr (hf : (q.medium w).ok f) :
    q.sp w (q.D.B.A.wr f Z) = (q.E.eye w).active.wr (q.sp w f) Z := by
  apply spot_eq
  erw [q.d.R.coeff_wr]
  refine (q.rel w hf).wr_of_sq (e := AI.refl (tRight (C := q.e.N) Z)) (q.whisk Z) ?_
  erw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  rfl

lemma wash_rcyl (u : Sb (q.dv w X)) :
    q.wash w (X ⊗ₒ Z) ((q.D.socket w).rcyl Z u) =
      (q.E.socket w).rcyl Z (q.wash w X u) := by
  let b : q.ep.Standing Z := ⟨Z, AI.refl _, q.whisk Z⟩
  refine (b.tintWash_rcyl u).trans ?_
  erw [AF.map_aid, Mor.aid_push]
  rfl

lemma sp_seq {Z} {g : q.D.B.Arr Y Z} (hf : (q.medium w).ok f) (hg : (q.medium w).ok g) :
    q.sp w (f ≫ₐ g) = q.sp w f ≫ₐ q.sp w g :=
  (q.film w).seq hf hg

lemma follows (hf : (q.medium w).ok f) :
    (q.wash w X).Follows (q.wash w Y) ((q.D.eye w).map f) (q.sp w f) :=
  (q.film w).follows hf

lemma sp_wl (hf : (q.medium w).ok f) :
    q.sp w (q.D.B.A.wl Z f) = (q.E.eye w).active.wl Z (q.sp w f) := by
  let d := q.medium w
  erw [Active.wl, Active.wl, tBraid_inv, tBraid_inv,
    q.sp_seq w (d.braid _ _) (d.seq (d.wr hf _) (d.braid _ _)),
    q.sp_seq w (d.wr hf _) (d.braid _ _), sp_braid, sp_braid, q.sp_wr w Z hf]
  rfl

lemma wash_lcyl (u : Sb (q.dv w X)) :
    q.wash w (Z ⊗ₒ X) ((q.D.socket w).lcyl Z u) =
      (q.E.socket w).lcyl Z (q.wash w X u) := by
  symm
  apply eq_of_le_of_rk_ge
  · erw [(q.E.socket w).lcyl_eq, ← wash_rcyl, ← q.sp_braid w X Z]
    exact q.follows w ((q.medium w).braid X Z) _
  · erw [rk_wash, (q.E.socket w).rk_lcyl, (q.D.socket w).rk_lcyl, rk_wash, q.rank]

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
