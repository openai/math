module

public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyGain
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Adding cargo on right, then reordering
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter LatticeModifications PIT Supply
open scoped Ac

section

variable {N : Ac} [Tensor N] {C : Ac} {F : AF N C} (A : Active F)
    {G : Type} [AddCommGroup G] {R : Graded N G}

/-- Move payload P across X. -/
def swab (X P Y : N) : IsoA ((X ⊗ₒ P) ⊗ₒ Y) (P ⊗ₒ (X ⊗ₒ Y)) :=
  ((tBraid X P).tensor (.refl Y)).trans (tAssoc ..)

abbrev appendRight (x : Atom N G) (P : N) : Atom N G := ⟨x.g, x.aux ⊗ₒ P⟩

theorem swab_hom (X P Y : N) :
    (swab X P Y).hom = ((tBraid X P).hom ▷ₐ Y) ≫ₐ (tAssoc ..).hom := rfl

theorem swab_wire {X X' : N} (f : Mor (F X) (F X')) (P Y : N) :
    A.wr (A.wr f P) Y ≫ₐ F.map (swab ..).hom =
      F.map (swab ..).hom ≫ₐ A.wl P (A.wr f Y) := by
  rw [swab_hom, swab_hom, F.map_seq, F.map_seq, ← A.wr_passive, ← A.wr_passive,
    ← Mor.seq_assoc, ← A.wr_seq, A.wr_braid, A.wr_seq, Mor.seq_assoc, A.w_assoc,
    Mor.seq_assoc]

theorem swab_page (X P : N) {Y Y' : N} (f : Mor (F Y) (F Y')) :
    A.wl (X ⊗ₒ P) f ≫ₐ F.map (swab ..).hom =
      F.map (swab ..).hom ≫ₐ A.wl P (A.wl X f) := by
  rw [swab_hom, swab_hom, F.map_seq, F.map_seq, ← Mor.seq_assoc,
    A.wl_natural, Mor.seq_assoc, A.wl_assoc, Mor.seq_assoc]

open Column

theorem append_lay {x y} (f : Ent R A x y) (P) :
    Ent.seq (show Ent R A (appendRight x P) (appendRight y P) from f.whiskR P)
        (Ent.ofEq (x := appendRight y P) (y := lay P y) R A rfl (F.map (tBraid _ _).hom)) =
      Ent.seq (Ent.ofEq (x := appendRight x P) (y := lay P x) R A rfl (F.map (tBraid _ _).hom))
        (show Ent R A (lay P x) (lay P y) from f.whiskL P) := by
  rw [Ent.seq, Ent.ofEq, Car.thenTo_regrade, Ent.seq, Ent.ofEq, Car.regrade_thenTo]
  apply Car.ext
  rw [Car.arr_thenTo, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc, Car.eta_act, Car.act_pure,
    Car.whiskR, Car.arr_mk]
  rw [Mor.seq_assoc, Mor.seq_assoc, ← A.wr_passive, ← A.wr_seq, ← F.map_seq,
    IsoA.inv_hom, AF.map_aid, A.wr_aid, Mor.seq_aid]

end

open Column Rollout

variable {I : Type} (M : Machine I) (i : I)
    (s p : Pkt (M.N i) Grade)
    {x y : Atom (M.N i) Grade}

local notation "B" => M.bench i
local notation "R" => M.R i
local notation "N" => M.N i
local notation "st" => stroke M i s p

attribute [local irreducible] Rollout.stroke

theorem swab_turn [Rollout.Tools] (f : Ent R (B).A x y) (P : N) :
    stroke M i s p (x := appendRight x P) (y := appendRight y P) (f.whiskR P) ≫ₐ
      (B).F.map (swab ..).hom =
      (B).F.map (swab ..).hom ≫ₐ (B).A.wl P (st f) := by
  let b (x : Atom N Grade) : Ent R (B).A (appendRight x P) (lay P x) :=
    add M i x.g ((B).F.map (tBraid x.aux P).hom)
  have k (x : Atom N Grade) :
      (B).F.map (swab x.aux P (page M i s p x.g)).hom =
        st (b x) ≫ₐ (flat M i s p x P).hom := by
    have e : st (b x) = (B).A.wr ((B).F.map (tBraid x.aux P).hom) _ := stroke_plus ..
    rw [swab_hom, AF.map_seq, e, (B).A.wr_passive]
    rfl
  have u :
      Ent.seq (x := appendRight x P) (f.whiskR P) (b y) =
        Ent.seq (b x) (f.whiskL P) := append_lay _ f P
  rw [k y, k x, ← Mor.seq_assoc, ← stroke_seq, u, stroke_seq, Mor.seq_assoc,
    stroke_lay M i s p f, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
