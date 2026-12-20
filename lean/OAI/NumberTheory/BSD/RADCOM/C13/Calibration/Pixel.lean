module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelService
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.GramDiag
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Move
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Deficit
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Pixel comparison from Gram valuation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Conservation Sheet Pen OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion
variable {T : Tower} {W : Coh} [W.Linear KB]

structure Values (Y : Tests T W.G) : Prop where
  mono {F : Pen T W.G} {x z b} : F.Fine → F.FlatCut x → F.FlatCut z → b ∈ F.dom →
    (∀ u ∈ F.dom, x u ≤ z u) → cutGram F Y x b ≤ cutGram F Y z b
  quot {F : Pen T W.G} {x} : F.Fine → F.FlatCut x → ∀ b,
    (F.quot x).gram Y Ob.rk b = F.gram Y Ob.rk b - cutGram F Y x b
  sup {F : Pen T W.G} {x z} : F.Fine → F.FlatCut x → F.FlatCut z →
    F.FlatCut (x ⊓ z) → F.FlatCut (x ⊔ z) → ∀ b,
    cutGram F Y (x ⊔ z) b = cutGram F Y x b + cutGram F Y z b - cutGram F Y (x ⊓ z) b

variable [T.Laws] [Laws] [Eul.GramTheory]
variable {Y : Tests T W.G} {F G : Pen T W.G}
variable {X X' l l' r r' : HMat ℕ → W.G.Cut} {b : HMat ℕ}
variable (y : Y.Good) (v : Values Y) (f : F.Fine) (p : Pixel F X l r)

include f p v

omit [T.Laws] [Laws] [Eul.GramTheory] in
private theorem beneath (hb : b ∈ F.dom) :
    gram F Y X l r b ≤ layer F Y l r b := by
  rw [gram,sub_le_self_iff]
  exact sub_nonneg.mpr (v.mono f p.right_meet p.left_meet hb (fun _ h => inf_le_inf (p.le h) le_rfl))

include y

omit [Eul.GramTheory] in
/-- Comparing two pixels in place differing only in constraint.
As the kernel increases, gram decreases. -/
private theorem anti (p' : Pixel F X' l r) (hb : b ∈ F.dom) (hx : X b ≤ X' b) :
    gram F Y X' l r b ≤ gram F Y X l r b := by
  have h := p.flat.le_all p'.flat.toLexCut f.toDomain hb hx
  have i : Set.EqOn ((r ⊓ X') ⊓ (l ⊓ X)) (r ⊓ X) F.dom := by
    intro u hu
    simp only [Pi.inf_apply]
    rw [inf_inf_inf_comm, inf_eq_left.mpr (p.le hu), inf_eq_right.mpr (h _ hu)]
  have hi := p.right_meet.congr i.symm
  have hs := p'.right_meet.sup_of_inf p.left_meet f.lex hi
  have k := v.mono f hs p'.left_meet hb (fun _ hu => sup_le
    (inf_le_inf (p.le hu) le_rfl) (inf_le_inf le_rfl (h _ hu)))
  rw [v.sup f p'.right_meet p.left_meet hi hs,cutGram_congr f y hi i] at k
  rw [gram, gram,sub_le_sub_iff_left]
  unfold layer
  rw [le_sub_iff_add_le', ← add_sub_assoc]; exact k


omit [Eul.GramTheory] in
private theorem iso_compare (g : G.Fine) (p' : Pixel G X' l' r')
    (s : F.supp = G.supp) (hb : b ∈ F.dom ∩ G.dom)
    {a} (i : F.Iso G a)
    (x : (a b).map (X b) ≤ X' b)
    (el : (a b).map (l b) = l' b)
    (er : (a b).map (r b) = r' b) :
    gram G Y X' l' r' b ≤ gram F Y X l r b ∧ layer G Y l' r' b = layer F Y l r b := by
  let R := F.over (F.dom ∩ G.dom)
  have r₁ : R.dom ⊆ F.dom := Set.inter_subset_left
  have r₂ : R.dom ⊆ G.dom := Set.inter_subset_right
  have f' := f.over r₁ (f.inter (s.symm ▸ g.toDomain)) ⟨_,hb⟩
  have p₁ := p.over r₁
  have iso : R.IsoOn G a R.dom := IsoOn.over i R.dom G.dom
  have eq {k k'} (u : R.FlatCut k) (u' : G.FlatCut k') (h : (a b).map (k b) = k' b) :
      ∀ w ∈ R.dom, (a w).comap (k' w) = k w := by
    intro w hw
    refine (u'.comap_iso r₂ iso).eq_all u f'.toDomain hb ?_ hw
    rw [← h]
    exact (iso.isIso hb).mono.comap_map (by rw [(iso.on hb).src]; exact u.le hb)
  let Z w := (a w).comap (X' w)
  obtain ⟨p₂,h⟩ := p'.comap (X := Z) f' g s r₂ iso y (fun _ _ => rfl)
    (eq p₁.left p'.left el) (eq p₁.right p'.right er)
  have xz : X b ≤ Z b :=
    (Arr.map_le_iff_le_comap (by rw [(iso.on hb).src]; exact p₁.flat.le hb)).mp x
  rw [← gram_over r₁ f f' y.toValid p,
    ← layer_over r₁ f f' y.toValid p.left p.right,
    ← (h b hb).1, ← (h b hb).2.1]
  exact ⟨anti y v f' p₁ p₂ hb xz,rfl⟩

private theorem compare (g : G.Fine) (p' : Pixel G X' l' r')
    {S c D e} (k : Compare F X l r S G X' l' r' c D e)
    (hb : b ∈ D) :
    (gram G Y X' l' r' (b+c)).onSet F.supp ≤ S.rk • gram F Y X l r b ∧
    (layer G Y l' r' (b+c)).onSet F.supp = S.rk • layer F Y l r b := by
  have sd : D ⊆ (F.tensR S).dom ∩ (G.slice F.supp c).dom := fun _ h =>
    ⟨(k.mem h).1,f.width (k.mem h).1,(k.mem h).2⟩
  have f' := f.tensR (Biexact.flat S)
  have g' := g.slice k.subset ⟨_,(sd hb).2⟩
  obtain ⟨i,eq⟩ := k.iso.extend f'.lex g'.lex sd k.cofinal
  obtain ⟨u,hu⟩ := p.tensR f S y
  obtain ⟨z,hz⟩ := p'.slice (c := c) g y k.subset
  rw [← (hu b (sd hb).1).1, ← (hu b (sd hb).1).2.1, ← (hz b (sd hb).2).1, ← (hz b (sd hb).2).2]
  apply iso_compare y v f' u g' z rfl (sd hb) i
  · rw [eq hb]; exact k.cone hb
  · rw [eq hb]; exact k.left hb
  · rw [eq hb]; exact k.right hb

omit v p in
theorem diagonal_cutGram (x : F.FlatCut X) {i} (hb : b ∈ F.dom) (hi : i ∈ F.supp) :
    (cutGram F Y X b).diagonal i = len (X (b + HMat.diagId {i})) - len (X b) := by
  have e := f.add_step hb ((HMat.on_diagId _).mono (Finset.singleton_subset_iff.mpr hi))
    (HMat.Step.axis i)
  rw [cutGram,y.diagonal_gram (fine_sub f x) hb hi,sub_obj,sub_obj, Ob.rk_sub (x.le hb),
    Ob.rk_sub (x.le e)]

theorem pixelRule : PixelRule F Y X l r where
  diagonal hb hi := by
    rw [gram,layer,layer]
    rw [HMat.diagonal_sub,HMat.diagonal_sub,HMat.diagonal_sub,
      diagonal_cutGram y f p.left hb hi,diagonal_cutGram y f p.right hb hi,
      diagonal_cutGram y f p.left_meet hb hi,diagonal_cutGram y f p.right_meet hb hi]
    simp only [rk,Pi.inf_apply]
    ring
  quotient _ L R := by
    rw [v.quot f R,v.quot f L,
      v.sup f p.left p.flat p.left_meet L,
      v.sup f p.right p.flat p.right_meet R,
      gram, layer, layer]
    abel
  compare {G X' l' r' S c D e} k g p' _ hb i j hi hj ε q h := by
    obtain ⟨g₀,l₀⟩ := compare y v f p g p' k hb
    have u := h.trans (mul_le_mul_of_nonneg_left
      (HMat.diagonal_mono (beneath v f p (k.mem hb).1) j) (sq_nonneg ε))
    rw [← deficit_onSet _ hi hj, ← diagonal_onSet _ hj,l₀]
    refine (deficit_mono g₀ i j q).trans ?_
    rw [deficit_smul,HMat.diagonal_smul,mul_left_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left u S.rk_nonneg

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
