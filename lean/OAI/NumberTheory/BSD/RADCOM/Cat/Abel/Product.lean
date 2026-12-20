module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Transport product length
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {C D : Sheet}

section
variable [D.Tensor] [D.Length]

private def MulRank (A B : D.Ob) : Prop := (A * B).rk = A.rk * B.rk

private lemma MulRank.flip {A B : D.Ob} (h : MulRank A B) : MulRank B A := by
  have e := (iso_swap B A).rk_eq
  rw [src_swap, tgt_swap] at e
  exact e.trans (h.trans (mul_comm ..))

variable [D.Biexact]

private lemma MulRank.seq {B : D.Ob} {f g : D.Arr} (ex : ShortExact f g)
    (h : MulRank f.src B) (k : MulRank f.tgt B) : MulRank g.tgt B := by
  unfold MulRank at *
  have e := (ex.mul_id B).rk_eq
  rw [src_mul, tgt_mul, tgt_mul, src_id, tgt_id, h, k, ex.rk_eq, add_mul] at e
  exact add_left_cancel e.symm

private lemma MulRank.span [D.Reg] (j : C.Map D) [j.Spans] (A B : D.Ob)
    (h : ∀ X, j.Dom X → ∀ i : D.Arr, i.tgt = j.ob X → i.Mono → MulRank i.src B) :
    MulRank A B := by
  obtain ⟨X,d,P,i,p,⟨rfl,t⟩,mi,⟨s,rfl⟩,ep⟩ := j.presents A
  let k := p.src.incl p.ker
  have tk : k.tgt = i.src := (tgt_incl ..).trans s
  have ex : ShortExact k p :=
    ⟨⟨tgt_incl .., im_incl p.ker_le_full⟩, mono_incl .., ep⟩
  apply MulRank.seq ex
  · exact h X d (i ⊚ k) t (mi.comp ex.mono tk)
  · rw [tk]
    exact h X d i t mi

private lemma mulRank_src [D.Rectangle] {i k : D.Arr} (mi : i.Mono) (mk : k.Mono) :
    MulRank i.src k.src ↔ len (i.im * k.im) = len i.im * len k.im := by
  rw [← im_mul, len_im, len_im, len_im, mi.len_eq, mk.len_eq, (mi.mul mk).len_eq, src_mul]
  rfl

end

variable [D.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [D.Tensor] [D.Rectangle] [D.Length] [D.Biexact]
  (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.LengthPreserving]
include j

omit [D.Ab] [D.Biexact] [j.Embeds] [j.Spans] in
private lemma product_image {X Y} (d : j.Dom X) (e : j.Dom Y)
    {U V} (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (j.cut U * j.cut V) = len (j.cut U) * len (j.cut V) := by
  have m : (j.split X Y).Mono := (j.splits.split_iso _ _ d e).mono
  have s : (j.split X Y).src = j.ob (X * Y) := (j.splits.split_on X Y).src
  have dom := j.splits.dom_mul d e
  have le := Cut.mul_le_full hu hv
  rw [← Map.Rect.split_cut X Y d e U V hu hv, m.len_map (s ▸ j.cut_le_full dom le),
    j.len_cut dom le, Cut.len_mul hu hv, j.len_cut d hu, j.len_cut e hv]

private lemma product_rank (A B : D.Ob) : MulRank A B := by
  apply MulRank.span j
  intro X d i ti mi
  apply MulRank.flip
  apply MulRank.span j
  intro Y e k tk mk
  apply MulRank.flip
  obtain ⟨U,hu,u⟩ := Map.CutSurj.cut_surj X d i.im (ti ▸ i.im_le_full)
  obtain ⟨V,hv,v⟩ := Map.CutSurj.cut_surj Y e k.im (tk ▸ k.im_le_full)
  rw [mulRank_src mi mk, ← u, ← v]
  exact product_image j d e hu hv

lemma product_length : D.ProductLength where
  len_one := by
    have h := j.splits.unit_iso.rk_eq.symm
    rw [j.splits.unit_on.src, j.splits.unit_on.tgt, j.rk_ob j.splits.dom_one, rk_one (C := C)] at h
    rw [← Rectangle.full_one]
    exact h
  len_mul hu hv := by
    rw [← im_incl hu, ← im_incl hv, ← mulRank_src (mono_incl ..) (mono_incl ..)]
    exact product_rank j _ _

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
