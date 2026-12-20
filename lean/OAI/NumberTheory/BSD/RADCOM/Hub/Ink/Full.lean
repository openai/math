module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Pass
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Reading a full page

If passing from a page with covering anchors and all cuts marked,
we have a deep expression comparison. Its induced strong extension
respects spectator bounds by tests on the generators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet

variable {W V : Coh} {X : Type 1}

structure Page.Full (R : Page W X) : Prop where
  covers : R.A.Covers
  mark {x u} : u ≤ R.A.top x → u ∈ R.colors x

variable [W.Core] [V.Core]

/-- A strong extension comparing the pages. -/
structure Seal (R : Page W X) (S : Page V X) where
  p : Comparison R.A S.A
  mark (x a) : p.cut x (R.mark x a) = S.mark x a
  F : W.Strong V
  spect : F.Spect
  via : p.Via F.toMap

section Spect

open Arr

private lemma uniso {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    {T P T' P' : C.Ob} {f g : C.Arr}
    (hf : f :ₒ T ⟶ T') (i : f.Iso) (hg : g :ₒ P ⟶ P') (j : g.Iso)
    {n : ℕ} {D : C.Cut} {K K' : Fin n → C.Cut}
    (d : D ≤ (T*P).full) (k : ∀ a, K a ≤ T.full) (k' : ∀ a, K' a ≤ T.full)
    {r} (h : SpectBound T' P' ((f*g).map D)
      (fun a => f.map (K a)) (fun a => f.map (K' a)) r) :
    SpectBound T P D K K' r := by
  have h := h.iso (T' := T) (P' := P) (by wt) i.inv (by wt) j.inv
  have rmap {u} (l : u ≤ T.full) : f.inv.map (f.map u) = u := by
    rwₒ [i.map_inv,i.mono.comap_map]
  rw [funext (fun a => rmap (k a)),funext (fun a => rmap (k' a))] at h
  rwₒ [← i.inv_mul j,(i.mul j).map_inv,(i.mul j).mono.comap_map] at h
  exact h

private lemma viaIso (F : W.Strong V) {T P T' P' : W.G.Ob} {f g : W.G.Arr}
    (hf : f :ₒ T ⟶ T') (i : f.Iso) (hg : g :ₒ P ⟶ P') (j : g.Iso)
    (h : F.SpectAt T' P') :
    F.SpectAt T P := by
  intro n D K K' r b
  refine uniso (F.g.arr_on hf) (by wt) (F.g.arr_on hg) (by wt)
    (F.g.ob_mulT T P ▸ F.g.cut_le_fullT b.d_le)
    (fun a => F.g.cut_le_fullT (b.k_le a)) (fun a => F.g.cut_le_fullT (b.k'_le a)) ?_
  have d := b.d_le
  have mp {u} (hu : u ≤ T.full) : (F.g.arr f).map (F.g.cut u) = F.g.cut (f.map u) :=
    (F.g.cut_mapT (by wt)).symm
  rw [funext (fun a => mp (b.k_le a)), funext (fun a => mp (b.k'_le a))]
  rwₒ [← F.g.arr_mulT, ← F.g.cut_mapT]
  exact h (b.iso hf i hg j)

end Spect

variable {R : Page W X} {S : Page V X}

private theorem spect_via (p : Comparison R.A S.A) {F : W.Strong V}
    (pm : ∀ x a, p.cut x (R.mark x a) = S.mark x a)
    (v : p.Via F.toMap) (h : Pass R S) (full : R.Full) :
    F.Spect := by
  suffices ∀ x y, F.SpectAt (R.A.host x) (R.A.host y) by
    intro T P t q
    obtain ⟨x,f,hf,i⟩ := full.covers t
    obtain ⟨y,g,hg,j⟩ := full.covers q
    exact viaIso F (W.η.arr_on (show f.inv :ₒ T ⟶ R.A.bun x from by wt)) (by wt)
      (W.η.arr_on (show g.inv :ₒ P ⟶ R.A.bun y from by wt)) (by wt) (this _ _)
  intro x y n D K K' r b
  obtain ⟨a,rfl⟩ := full.mark (x := x*y) (u := D) (by rw [Anchors.top,R.A.host_mul]; exact b.d_le)
  choose k hk using fun j => full.mark (b.k_le j)
  choose k' hk' using fun j => full.mark (b.k'_le j)
  rw [← funext hk,← funext hk'] at b ⊢
  let l := v.link
  have eq z c :
      (l z).iso.map (F.g.cut (R.mark z c)) = S.mark z c :=
    (v.cut (R.le ..)).trans (pm ..)
  have mul : (l (x*y)).iso = (l x).iso * (l y).iso := by
    unfold l
    rw [v.link_mul, Sheet.Map.Link.mul_iso_strict]
  refine uniso (l x).iso_on (l x).isIso (l y).iso_on (l y).isIso
    (F.g.ob_mulT _ _ ▸ F.g.cut_le_fullT b.d_le)
    (fun j => F.g.cut_le_fullT (b.k_le j)) (fun j => F.g.cut_le_fullT (b.k'_le j)) ?_
  rw [← mul]
  simp only [eq]
  exact h.spect x y a k k' b

theorem Pass.seal [W.Trimmed] [ComparisonTheory]
    (h : Pass R S) (full : R.Full) : Nonempty (Seal R S) := by
  have : Nonempty (Label X) := ⟨.top⟩
  choose! a ha using fun x u hu => full.mark (x := x) (u := u) hu
  let cut x u := S.mark x (a x u)
  have cm x b : cut x (R.mark x b) = S.mark x b :=
    h.eq_iff.mpr (ha _ _ (R.le x b))
  have reg {x u} (r : W.Reg (R.A.bun x) u) :
      V.Reg (S.A.bun x) (cut x u) ∧
      V.deg (S.A.bun x) (cut x u) = W.deg (R.A.bun x) u := by
    rw [← ha _ _ r.le, cm]
    exact h.reg (by rw [ha _ _ r.le]; exact r)
  let p : Comparison R.A S.A :=
    { cut := cut
      le := fun _ => S.le ..
      top := fun x => by rw [← R.top x,cm,S.top]
      bot := fun x => by rw [← R.bot x,cm,S.bot]
      inf := fun hu hv => Eq.symm (h.inf (by
        rw [ha _ _ hu,ha _ _ hv,ha _ _ (inf_le_left.trans hu)]))
      sup := fun hu hv => Eq.symm (h.sup (by
        rw [ha _ _ hu,ha _ _ hv,ha _ _ (sup_le hu hv)]))
      map := fun f _ hu => Eq.symm (h.map f (by
        rw [ha _ _ hu,ha _ _ (R.A.map_le ..)]))
      comap := fun f _ hu => Eq.symm (h.comap f (by
        rw [ha _ _ hu,ha _ _ (R.A.comap_le ..)]))
      right := fun _ hu => Eq.symm (h.right (by
        rw [ha _ _ hu,ha _ _ (R.A.mul_le hu le_rfl)]))
      len_cut := fun hu => by rw [← ha _ _ hu,cm,h.len_eq]
      reg := fun r => (reg r).1
      deg := fun r => (reg r).2 }
  have deep : p.Deep := by
    rintro x n ⟨w,K⟩ t hw k
    have e : R.mark x ∘ (a x ∘ K) = K :=
      funext fun j => ha x (K j) (k j)
    exact (h.pressure x (a x ∘ K) t hw).trans (by rw [e])
  obtain ⟨F,⟨v⟩⟩ := ComparisonTheory.strong p full.covers deep
  exact ⟨⟨p,cm,F,spect_via p cm v h full,v⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
