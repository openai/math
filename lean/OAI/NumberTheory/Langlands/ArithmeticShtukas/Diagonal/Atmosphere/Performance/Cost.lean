module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.DeskBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cost of a performance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

theorem aid_play (X : K) : π.play (aid (P.ob X)) = aid _ := by
  rw [← P.ob.map_aid, π.map, AF.map_aid, AF.map_aid]

def eval (d : ℝ) (f : P.arr X Y) := B.W.coeff (π.play f) d

def cost (f : P.arr X Y) (d : ℝ) := (len B.C).rk (π.eval d f)

theorem eval_seq (d) (f : P.arr X Y) (g : P.arr Y Z) :
    π.eval d (f ≫ₐ g) = π.eval d f ≫ₐ π.eval d g := by
  rw [eval, π.seq, Wires.coeff_seq]
  rfl

theorem eval_map (d) (f : Mor X Y) :
    π.eval d (P.ob.map f) = (B.W.eval d).map (F.map f) := by
  rw [eval, π.map, Wires.coeff_wire]

theorem eval_aid (d) (X : K) : π.eval d (aid (P.ob X)) = aid _ := by
  rw [eval, aid_play, Wires.coeff_aid]

include π in
theorem eval_len (d) (X : K) :
    len B.C (B.W.eval d (F X)) = max d 0 * G.rank X := by
  rw [Wires.len_eval, π.mass]

theorem eval_wr (d) (f : P.arr X Y) (Z : K) :
    π.eval d (P.A.wr f Z) = (B.W.eval d).map (F.mul X Z).inv ≫ₐ
      (B.R.activeAt d).wr (π.eval d f) (F Z) ≫ₐ (B.W.eval d).map (F.mul Y Z).hom := by
  rw [eval, π.wr, Wires.coeff_seq, Wires.coeff_seq, Wires.coeff_wire,
    Wires.coeff_wire, Wires.Running.coeff_wr]
  rfl

theorem eval_split (d) {f : P.arr X Y} {g : P.arr Y X} (h : f ≫ₐ g = aid _) :
    π.eval d f ≫ₐ π.eval d g = aid _ := by
  rw [← eval_seq, h, eval_aid]

def evalIso (d) (e : IsoA (P.ob X) (P.ob Y)) :
    IsoA (B.W.eval d (F X)) (B.W.eval d (F Y)) where
  hom := π.eval d e.hom
  inv := π.eval d e.inv
  hom_inv := π.eval_split d e.hom_inv
  inv_hom := π.eval_split d e.inv_hom

theorem cost_aid (X : K) (d) :
    π.cost (aid (P.ob X)) d = max d 0 * G.rank X := by
  rw [cost, eval_aid, Length.rk_aid, π.eval_len]

theorem cost_zero (f : P.arr X Y) (d) : π.cost f d = 0 ↔ B.W.Delay (π.play f) d :=
  (len_faithful B.C).rk_eq_zero

theorem cost_nonpos (f : P.arr X Y) {d} (hd : d ≤ 0) : π.cost f d = 0 :=
  (π.cost_zero ..).mpr (Wires.delay_nonpos hd)

theorem cost_seq_left (f : P.arr X Y) (g : P.arr Y Z) (d) :
    π.cost (f ≫ₐ g) d ≤ π.cost f d := by
  rw [cost, eval_seq]
  exact (len B.C).rk_seq_le_left ..

theorem cost_seq_split (f : P.arr X Y) {g : P.arr Y Z} (h : g.SplitMono) (d) :
    π.cost (f ≫ₐ g) d = π.cost f d := by
  obtain ⟨_, e⟩ := h
  rw [cost, cost, eval_seq, Length.rk_seq_monic _ _ (split_monic (π.eval_split d e))]

theorem cost_seq_iso (f : P.arr X Y) (e : IsoA (P.ob Y) (P.ob Z)) (d) :
    π.cost (f ≫ₐ e.hom) d = π.cost f d :=
  π.cost_seq_split f ⟨_, e.hom_inv⟩ d

theorem cost_iso_seq (e : IsoA (P.ob X) (P.ob Y)) (f : P.arr Y Z) (d) :
    π.cost (e.hom ≫ₐ f) d = π.cost f d := by
  rw [cost, eval_seq]
  exact (len B.C).rk_epic_seq (π.evalIso d e).hom_epic _

theorem cost_wr (f : P.arr X Y) (Z : K) (d) :
    π.cost (P.A.wr f Z) d = π.cost f d * G.rank Z := by
  have epi : ((B.W.eval d).map (F.mul X Z).inv).Epic :=
    ((B.W.eval d).iso _).inv_epic
  have mono : ((B.W.eval d).map (F.mul Y Z).hom).Monic :=
    ((B.W.eval d).iso _).hom_monic
  rw [cost, cost, eval_wr, Length.rk_epic_seq _ epi, Length.rk_seq_monic _ _ mono,
    Wires.Running.rk_wr, π.mass]

theorem cost_wl (Z : K) (f : P.arr X Y) (d) :
    π.cost (P.A.wl Z f) d = π.cost f d * G.rank Z :=
  (π.cost_iso_seq (P.ob.iso (tBraid Z X)) _ _).trans
    ((π.cost_seq_iso _ (P.ob.iso (tBraid Z Y)).symm _).trans (π.cost_wr ..))

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
