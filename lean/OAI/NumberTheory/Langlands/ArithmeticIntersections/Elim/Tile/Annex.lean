module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile
public import OAI.NumberTheory.Langlands.TFun.Joiner
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Annexation

Enlarge the spectator by an old wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile

open scoped Ac

variable {C G : Ac.{0}} [Tensor C] [Tensor G] [Abel G] [Measured G] [TensorMeasured G]
variable (F : TFun C G) {I : C → Type} {H K : G} {A B : C}
variable {D : C}

/-- Pack a cut into the original system. -/
def pack (H : G) (B A : C) :
    Cut F (H ⊗ₒ F B) A ≃o Cut F H (B ⊗ₒ A) :=
  (WireSys.ofCategory G).iso (F.joiner H B A)

theorem pack_apply (x : Cut F (H ⊗ₒ F B) A) :
    pack F H B A x = (F.joiner H B A).hom.push x := rfl

theorem symm_pack (p : Cut F H (B ⊗ₒ A)) :
    (pack F H B A).symm p = (F.joiner H B A).inv.push p := rfl

@[simp] theorem rk_pack (x : Cut F (H ⊗ₒ F B) A) :
    rk (pack F H B A x) = rk x :=
  (WireSys.ofCategory G).rk_map_hom _ _

theorem map_eq (g : Mor A B) (p : Cut F H A) :
    (plates F H).map g p = (WireSys.ofCategory G).map (H ◁ₐ F.map g) p := rfl

theorem cyl_eq (B : C) (p : Cut F H A) :
    (ten F H).cyl B p =
      (WireSys.ofCategory G).map (F.joiner H A B).hom
        ((WireSys.ofCategory G).ten.cyl (F B) p) := by
  rw [TFun.joiner_hom, (WireSys.ofCategory G).map_seq]
  rfl

private theorem pack_eq (x : Cut F (H ⊗ₒ F B) A) :
    pack F H B A x = (WireSys.ofCategory G).map (F.joiner H B A).hom x := rfl

theorem pack_map (g : Mor A D) (x : Cut F (H ⊗ₒ F B) A) :
    pack F H B D ((plates F (H ⊗ₒ F B)).map g x) =
      (plates F H).map (B ◁ₐ g) (pack F H B A x) := by
  rw [map_eq, pack_eq, map_eq, pack_eq,
    ← (WireSys.ofCategory G).map_seq, ← (WireSys.ofCategory G).map_seq, TFun.joiner_last]

theorem pack_cyl (D : C) (x : Cut F (H ⊗ₒ F B) A) :
    pack F H B (A ⊗ₒ D) ((ten F (H ⊗ₒ F B)).cyl D x) =
      (ten F H).cyl12 D (pack F H B A x) := by
  rw [pack_eq, cyl_eq, TensorPP.cyl12, map_eq, pack_eq, cyl_eq]
  rw [(WireSys.ofCategory G).ten.cyl_map]
  simp only [← (WireSys.ofCategory G).map_seq]
  rw [Mor.seq_assoc, TFun.joiner_assoc]

/-- Transport cuts into the larger plates by annexation. -/
def annex (B : C) (p : Cut F H A) : Cut F (H ⊗ₒ F B) A :=
  (pack F H B A).symm ((ten F H).lcyl B p)

@[simp] theorem pack_annex (B : C) (p : Cut F H A) :
    pack F H B A (annex F B p) = (ten F H).lcyl B p :=
  (pack F H B A).apply_symm_apply _

theorem annex_inf (B : C) (p q : Cut F H A) :
    annex F B (p ⊓ q) = annex F B p ⊓ annex F B q := by
  simp only [annex, TensorPP.lcyl_inf, map_inf]

theorem annex_sup (B : C) (p q : Cut F H A) :
    annex F B (p ⊔ q) = annex F B p ⊔ annex F B q := by
  simp only [annex, TensorPP.lcyl_sup, map_sup]

theorem annex_top (B : C) :
    annex F B (⊤ : Cut F H A) = ⊤ := by simp [annex]

theorem rk_annex (B : C) (p : Cut F H A) :
    rk (annex F B p) = rk p * len G (F B) := by
  rw [← rk_pack, pack_annex, rk_lcyl]

theorem castIn_cyl (H : G) (B : C) (x : F.wireSys.pred A) :
    castIn F H (F.wireSys.ten.cyl B x) = (ten F H).cyl B (castIn F H x) := by
  change ((WireSys.ofCategory G).ten.lcylMate H)
    ((WireSys.ofCategory G).map (F.mul _ _).hom _) = _
  rw [RawPP.Hom.app_map, (WireSys.ofCategory G).ten.compat_spectate H]
  rfl

theorem castIn_lcyl (H : G) (B : C) (x : F.wireSys.pred A) :
    castIn F H (F.wireSys.ten.lcyl B x) = (ten F H).lcyl B (castIn F H x) := by
  rw [TensorPP.lcyl, RawPP.Hom.app_map, castIn_cyl]
  rfl

theorem regular_annex (H : G) (B : C) :
    Regular F (annex F (H := H) B) where
  sends {A D} g p q le := by
    rw [← (pack F H B D).le_iff_le, pack_map, pack_annex, pack_annex,
      ← (ten F H).lcyl_map]
    exact (ten F H).lcyl_mono _ le
  cyl {A} D p := by
    apply (pack F H B (A ⊗ₒ D)).injective
    rw [pack_cyl, pack_annex, pack_annex, (ten F H).lcyl_cyl_eq]
  castIn {A} x := by
    apply (pack F H B A).injective
    rw [pack_annex, ← castIn_lcyl, pack_eq, TFun.joiner_hom,
      (WireSys.ofCategory G).map_seq]
    change _ = (WireSys.ofCategory G).map _
      ((WireSys.ofCategory G).map _ ((WireSys.ofCategory G).ten.lcyl _ x))
    rw [(WireSys.ofCategory G).ten.assoc_lcyl,
      ← (WireSys.ofCategory G).ten.lcyl_map,
      (WireSys.ofCategory G).pull_lcyl]
    rfl

theorem annex_rect (B : C) (p : Cut F H A) (q : Cut F H D) :
    annex F B ((ten F H).rect p q) =
      (ten F (H ⊗ₒ F B)).rect (annex F B p) (annex F B q) := by
  rw [TensorPP.rect, annex_inf, (regular_annex F H B).cyl, (regular_annex F H B).lcyl]
  rfl

theorem pack_rect_annex (x : Cut F (H ⊗ₒ F B) A) (q : Cut F H D) :
    pack F H B (A ⊗ₒ D) ((ten F (H ⊗ₒ F B)).rect x (annex F B q)) =
      (plates F H).map (tAssoc B A D).hom ((ten F H).rect (pack F H B A x) q) := by
  rw [TensorPP.rect, map_inf, pack_cyl, ← (regular_annex F H B).lcyl, pack_annex,
    TensorPP.cyl12, TensorPP.rect, (plates F H).map_hom_inf, (ten F H).assoc_lcyl]

variable {F} {r : Plan I} {s : Sheet F I H}

theorem Fits.annex {p : Cut F H A} (hp : Fits F r s p) (B : C) :
    Fits F r (fun i => annex F B (s i)) (annex F B p) := by
  intro D i
  rw [← annex_rect, rk_annex, rk_annex, hp _ i, mul_right_comm]

theorem fits_annex_iff (x : Cut F (H ⊗ₒ F B) A) :
    Fits F r (fun i => annex F B (s i)) x ↔ Fits F r s (pack F H B A x) := by
  unfold Fits
  refine forall_congr' fun D => forall_congr' fun i => ?_
  rw [← rk_pack F (B := B), pack_rect_annex, (plates F H).rk_map_hom, rk_pack]

theorem advances_annex (h : Good F r s) (B : C) :
    Advances F r s (annex F B) where
  toRegular := regular_annex ..
  fits hp := hp.annex _
  good := {
    top {_} := by rw [← annex_top F (H := H) B]; exact Fits.annex h.top B
    fits i := Fits.annex (h.fits i) B
    flat x i := by
      rw [← rk_pack, pack_rect_annex, (plates F H).rk_map_hom, ← rk_pack F x]
      exact h.flat .. }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile
