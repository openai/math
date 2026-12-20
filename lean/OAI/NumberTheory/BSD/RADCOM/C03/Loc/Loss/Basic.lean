module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Isogenies, formal identities for cut losses
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {f g : W.C.Arr} {A B : W.C.Ob}
  {X X' Y Y' Z : W.G.Cut}

theorem loss_eq (hf : f :ₒ A ⟶ B) :
    W.loss f = W.deg A (W.η.arr f).ker + W.deg B (W.η.arr f).im - W.d A := by
  rw [loss, hf.src, hf.tgt]

theorem cutLoss_eq (hf : f :ₒ A ⟶ B) (X Y : W.G.Cut) :
    W.cutLoss f X Y =
      W.deg A (X ⊓ (W.η.arr f).comap Y) + W.deg B ((W.η.arr f).map X ⊔ Y) -
        W.deg A X - W.deg B Y := by
  rw [cutLoss, hf.src, hf.tgt]

theorem cutLoss_id (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob A).full) :
    W.cutLoss A.id X Y =
      W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y := by
  rw [cutLoss_eq W (show A.id :ₒ A ⟶ A from ⟨rfl, rfl⟩), W.η.arr_id, Ob.map_id,
    Ob.comap_id, inf_of_le_left hx, inf_of_le_left hy]
  simp

theorem cutLoss_split (h : Y ≤ Y') (h' : Y' ≤ (W.η.arr f).map X ⊔ Y) :
    W.cutLoss f X Y =
      W.cutLoss f (X ⊓ (W.η.arr f).comap Y') Y + W.cutLoss f X Y' := by
  have hm : (W.η.arr f).map X ⊔ Y' = (W.η.arr f).map X ⊔ Y :=
    le_antisymm (sup_le le_sup_left h') (sup_le_sup_left h _)
  unfold cutLoss
  rw [inf_assoc, inf_of_le_right ((W.η.arr f).comap_mono h), hm, Arr.map_inf_comap,
    inf_comm _ Y', inf_sup_assoc_of_le _ h, inf_of_le_left h']
  abel

theorem cutLoss_comp (h : f.tgt = g.src) (X Z : W.G.Cut) :
    W.cutLoss (g ⊚ f) X Z =
      W.cutLoss f X ((W.η.arr g).comap Z) +
        W.cutLoss g ((W.η.arr f).map X ⊔ (W.η.arr g).comap Z) Z := by
  unfold cutLoss
  rw [W.η.arr_comp h, Arr.map_comp, Arr.comap_comp, Arr.map_sup, Arr.map_comap,
    sup_assoc, show ∀ a b : W.G.Cut, (a ⊔ b) ⊓ b = b from fun _ _ => inf_of_le_right le_sup_right,
    show ∀ a b : W.G.Cut, (a ⊓ b) ⊔ b = b from fun _ _ => sup_of_le_right inf_le_right, Arr.src_comp, Arr.tgt_comp, h]
  · abel
  · simp [h]
  all_goals simp

theorem cutLoss_comp' (h : f.tgt = g.src) (X Z : W.G.Cut) :
    W.cutLoss (g ⊚ f) X Z =
      W.cutLoss f X ((W.η.arr f).map X ⊓ (W.η.arr g).comap Z) +
        W.cutLoss g ((W.η.arr f).map X) Z := by
  have he : X ⊓ (W.η.arr f).comap ((W.η.arr g).comap Z) ≤
      (W.η.arr f).comap ((W.η.arr f).map X) := by
    apply (Arr.map_le_iff_le_comap (inf_le_right.trans <| Arr.comap_le_full _ _)).mp
    exact (W.η.arr f).map_mono inf_le_left
  unfold cutLoss
  rw [W.η.arr_comp h, Arr.map_comp, Arr.comap_comp, Arr.comap_inf, sup_inf_self,
    inf_comm ((W.η.arr f).comap ((W.η.arr f).map X)), ← inf_assoc, inf_of_le_left he,
    Arr.src_comp, Arr.tgt_comp, h]
  · abel
  · simp [h]
  all_goals simp

theorem cutLoss_split' (h : X' ≤ X) (h' : X ⊓ (W.η.arr f).comap Y ≤ X')
    (hx : X' ≤ (W.η.ob f.src).full) :
    W.cutLoss f X Y =
      W.cutLoss f X' Y + W.cutLoss f X ((W.η.arr f).map X' ⊔ Y) := by
  rw [W.cutLoss_split (Y' := (W.η.arr f).map X' ⊔ Y) le_sup_right
    (sup_le_sup ((W.η.arr f).map_mono h) le_rfl), sup_comm _ Y,
    Arr.comap_sup_map, Map.src_arr, inf_of_le_left hx, ← inf_sup_assoc_of_le _ h,
    sup_of_le_right h']

variable {W}

namespace Isogeny

variable {D E : W.C.Ob}

theorem mono (h : W.Isogeny A B f) : f.Mono :=
  h.source.mono h.on.src h.generic.mono

theorem d_le (h : W.Isogeny A B f) : W.d A ≤ W.d B :=
  h.source.d_le h.on h.generic

theorem iso (h : W.Isogeny A B f) (e : W.d B ≤ W.d A) : f.Iso :=
  h.source.iso h.on h.generic e

theorem r_eq (h : W.Isogeny A B f) : W.r A = W.r B := by
  simpa [h.on.src, h.on.tgt] using h.generic.rk_eq

theorem of_mono (hf : f :ₒ A ⟶ B) (hb : W.Bundle B)
    (hm : f.Mono) (hr : W.r B ≤ W.r A) : W.Isogeny A B f :=
  ⟨hb.of_mono hf hm, hb, hf, W.eta_iso_of_mono hf hm hr⟩

theorem of_iso (hf : f :ₒ A ⟶ B) (ha : W.Bundle A) (hi : f.Iso) :
    W.Isogeny A B f :=
  ⟨ha, ha.of_iso hf hi, hf, W.η.iso_arrT hi⟩

theorem id (ha : W.Bundle A) : W.Isogeny A A A.id :=
  of_iso ⟨rfl, rfl⟩ ha (by wt)

theorem comp (hg : W.Isogeny B D g) (hf : W.Isogeny A B f) :
    W.Isogeny A D (g ⊚ f) :=
  of_mono (hg.on.comp hf.on) hg.target (hg.mono.comp hf.mono
    (hf.on.tgt.trans hg.on.src.symm)) (hf.r_eq.trans hg.r_eq).ge

theorem plus (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny (A ⊞ D) (B ⊞ E) (f ⊞ g) :=
  of_mono (hf.on.plus hg.on) (hf.target.plus hg.target) (hf.mono.plus hg.mono)
    (by simp [hf.r_eq, hg.r_eq])

theorem mul (hf : W.Isogeny A B f) (hg : W.Isogeny D E g) :
    W.Isogeny (A * D) (B * E) (f * g) := by
  refine ⟨hf.source.mul hg.source, hf.target.mul hg.target, hf.on.mul hg.on, ?_⟩
  let s := W.η.splits.split
  have i₁ := W.η.splits.split_iso f.src g.src (by simp) (by simp)
  have i₂ := W.η.splits.split_iso f.tgt g.tgt (by simp) (by simp)
  have e₁ := W.η.splits.split_on f.src g.src
  have e₂ := W.η.splits.split_on f.tgt g.tgt
  have h : (s f.tgt g.tgt ⊚ W.η.arr (f * g)).Iso := by
    rw [show s f.tgt g.tgt ⊚ W.η.arr (f * g) = W.η.arr f * W.η.arr g ⊚ s f.src g.src from
      (Sheet.Map.Sym.natural f g (by simp) (by simp) (by simp) (by simp)).symm]
    exact (hf.generic.mul hg.generic).comp i₁ (by simp [s, e₁.tgt])
  refine h.mono.of_comp.iso_of_le ?_
  rw [show (W.η.arr (f * g)).tgt = (s f.tgt g.tgt).src by simp [s, e₂.src]]
  exact (i₂.rk_eq.trans h.rk_eq.symm).le

theorem map {V : Coh} [W.Strict] [V.Strict] (hf : W.Isogeny A B f) (F : W.Map V) :
    V.Isogeny (F.c.ob A) (F.c.ob B) (F.c.arr f) := by
  refine ⟨F.bundle hf.source, F.bundle hf.target, F.c.arr_on hf.on, ?_⟩
  rw [F.eta_arr]
  exact F.g.iso_arrT hf.generic

/-- If a composite is an isogeny, a left or right factor that is already an isogeny
forces the other one to be so. -/
theorem of_comp_right (hf : W.Isogeny A B f) (hg : g :ₒ B ⟶ D)
    (h : W.Isogeny A D (g ⊚ f)) : W.Isogeny B D g := by
  refine ⟨hf.target, h.target, hg, ?_⟩
  have h₁ := h.generic
  rw [W.η.arr_compT (hf.on.tgt.trans hg.src.symm)] at h₁
  refine h₁.epi.of_comp.iso_of_le ?_
  rw [W.η.src_arr, W.η.tgt_arr, hg.src, hg.tgt]
  exact (hf.r_eq.symm.trans h.r_eq).le

theorem of_comp_left (hg : W.Isogeny B D g) (hf : f :ₒ A ⟶ B)
    (h : W.Isogeny A D (g ⊚ f)) : W.Isogeny A B f :=
  of_mono hf hg.source h.mono.of_comp (hg.r_eq.trans h.r_eq.symm).le

end Isogeny
end OAI.NumberTheory.BSD.RADCOM.Coh
