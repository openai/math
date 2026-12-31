module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile.Merge
public import OAI.NumberTheory.Langlands.CutTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TilePrice

/-!
# Cylinder pricing on annexed wires
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub

open Arith
open scoped Ac

variable {O : Arith} (h : Hub O) (H : h.R.Bundle) {A B : O.B}

theorem d_pack (z : h.Cut (H.gen ⊗ₒ h.F B) A) :
    (h.obj H (B ⊗ₒ A)).d (Tile.pack h.F H.gen B A z) =
      (h.obj (h.obj H B) A).d z := by
  have e : h.R.gen.map (h.m.bundleT.joiner H.inB B A).hom =
      (h.F.joiner H.gen B A).hom := gen_joiner ..
  rw [Tile.pack_apply, ← e]
  exact d_gen_iso _ _

variable {H} {K : h.R.G}

theorem cyl_pack (A : O.B) (p : h.Cut K B) :
    (Tile.ten h.F K).cyl A p =
      Tile.pack h.F K B A ((tRight (h.F A)).sub p) :=
  Tile.cyl_eq ..

theorem bonus_pack (J : CutTilt (h.Cut K B)) (z : h.Cut (K ⊗ₒ h.F B) A) :
    (J.refMap ((Tile.ten h.F K).cyl A)).bonus (Tile.pack h.F K B A z) =
      (J.refMap (fun p => ((tRight (h.F A)).sub p : h.Cut (K ⊗ₒ h.F B) A))).bonus z := by
  induction J with
  | nil => simp
  | cons w J ih =>
    rw [CutTilt.refMap_cons, CutTilt.refMap_cons, CutTilt.bonus_cons, CutTilt.bonus_cons, ih]
    dsimp only
    rw [cyl_pack, ← OrderIso.map_inf, Tile.rk_pack]

variable (H)

theorem plate_map (f : Mor A B) (p : h.Cut H.gen A) :
    (Tile.plates h.F H.gen).map f p =
      (h.R.gen.map (H.inB ◁ₐ h.m.bundleT.map f)).push p := by
  rw [gen_map_wl]; rfl

theorem d_iso (e : IsoA A B) (p : h.Cut H.gen A) :
    (h.obj H B).d ((Tile.plates h.F H.gen).map e.hom p) = (h.obj H A).d p := by
  rw [plate_map]
  exact d_gen_iso ((tLeft H.inB).iso (h.m.bundleT.iso e)) _

theorem d_annex {p : h.Cut H.gen A} (hp : (h.obj H A).Rational p) (B : O.B) :
    (h.obj (h.obj H B) A).d (Tile.annex h.F B p) =
      (h.obj H A).d p * ↑(h.m.bundle B).rank + (h.m.bundle B).d ⊤ * ↑(rk p) := by
  rw [← d_pack, Tile.pack_annex, TensorPP.lcyl, h.d_iso, cyl_pack, d_pack]
  exact Bundle.d_right_sub (h.obj H A) (h.m.bundle B) hp

theorem d_merge (Y : h.R.Bundle) (p : h.Cut H.gen A) (q : h.Cut Y.gen A) :
    (h.obj (H.bip Y) A).d (Tile.merge h.F p q) =
      (h.obj H A).d p + (h.obj Y A).d q := by
  let B := h.m.bundleT A
  have hl : h.R.gen.map ((bip.inl : Mor H.inB (bip H.inB Y.inB)) ▷ₐ B) =
      bip.inl ▷ₐ h.F A := by
    rw [gen_map_wr, show h.R.gen.map _ = bip.inl from Bundle.map_inl H Y]
    rfl
  have hr : h.R.gen.map ((bip.inr : Mor Y.inB (bip H.inB Y.inB)) ▷ₐ B) =
      bip.inr ▷ₐ h.F A := by
    rw [gen_map_wr, show h.R.gen.map _ = bip.inr from Bundle.map_inr H Y]
    rfl
  rw [Tile.merge_eq_sup, Tile.send, Tile.send, ← hl, ← hr]
  exact d_gen_prod (tRight B) (A := H.inB) (B := Y.inB) _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub
