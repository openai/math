module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Reprint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord

/-!
# Postal data satisfy assembly laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

open Assembly World

variable [Engine] [Finite L] [∀ n, Finite (Ls n)] [Nontrivial N] (D : Stage p N κ)

private lemma core : CoreLaw D.post where
  toBaseLaw := post_base D
  increment {w t x} hx _ _ hn hs f _ hg hz _ hr := by
    obtain ⟨_,hc,k⟩ := CoreLaw.increment (d := D.rawData)
      (w := w.val) (t := t) (x := x) hx hn hs f hg hz hr
    obtain ⟨v,hv,pv,k⟩ := reprint hc (Live.isOpen hx) k
    exact ⟨⟨v,pv w.property⟩,hv,k⟩
  vertical {w} _ _ _ hx _ he := by
    obtain ⟨v,hv,pv,y,k⟩ := prints_cut (w := w.val) hx he
    exact ⟨⟨v,pv w.property⟩,hv,y,k.right,k.left⟩

private lemma plus : PlusLaw D where
  read_add := Law.read_add (d := D.rawData)
  conditional := Law.conditional (d := D.rawData)
  copy := Law.copy (d := D.rawData)

lemma post_law : Law D.post where
  toCoreLaw := core D
  rename_le e _ _ h := World.rename_mono e h
  rename_cost e {u v} := Law.rename_cost (d := D.rawData) e (u := u.val) (v := v.val)
  rename_live e {u} := Law.rename_live (d := D.rawData) e (u := u.val)
  rename_read e {u} := Law.rename_read (d := D.rawData) e (u := u.val)
  fixes_le {ρ u} := Law.fixes_le (d := D.rawData) (ρ := ρ) (u := u.val)
  fixes_mono {ρ u v} := Law.fixes_mono (d := D.rawData) (ρ := ρ) (u := u.val) (v := v.val)
  fixes_old {ρ u} := Law.fixes_old (d := D.rawData) (ρ := ρ) (u := u.val)
  rename_bit := Law.rename_bit (d := D.rawData)
  read_add {w} := Law.read_add (d := D.rawData) (w := w.val)
  holds_ext {u v} := Law.holds_ext (d := D.rawData) (u := u.val) (v := v.val)
  bit_empty := Law.bit_empty (d := D.rawData)
  bit_univ := Law.bit_univ (d := D.rawData)
  bit_compl := Law.bit_compl (d := D.rawData)
  bit_inter := Law.bit_inter (d := D.rawData)
  read_bit {w} := Law.read_bit (d := D.rawData) (w := w.val)
  holds_empty {w} := Law.holds_empty (d := D.rawData) (w := w.val)
  holds_univ {w} := Law.holds_univ (d := D.rawData) (w := w.val)
  holds_compl {w} := Law.holds_compl (d := D.rawData) (w := w.val)
  holds_inter {w} := Law.holds_inter (d := D.rawData) (w := w.val)
  conditional {w} := Law.conditional (d := D.rawData) (w := w.val)
  convex_holds w := Law.convex_holds (d := D.rawData) w.val
  copy {w} _ _ he y h := Law.copy (d := D.rawData)
    (w := w.val) he y fun b hb r hr => by
      obtain ⟨v,hv,k⟩ := h b hb r hr
      exact ⟨v.val,hv,k⟩
  split {w} _ hx a _ _ hh := by
    let := plus D
    obtain ⟨v,hv,pv,k⟩ := split_prints (w := w.val) hx a hh
    exact ⟨⟨v,pv w.property⟩,hv,k⟩
  bit_realize {w t e} h := by
    change w.val.Has (D.record (0,t) e) at h
    refine ⟨⟨w.val.add _ h.legal,prints_add (.of_forall fun _ => .bit _ _) w.property⟩, h.add,?_⟩
    exact live_bit (.of_forall fun _ => Or.inr rfl)
  diagonal {w t} x b hx vf budget h := by
    obtain ⟨z,hz,k⟩ := Law.diagonal (d := D.rawData) (w := w.val) (t := t)
      x b hx vf budget fun i j hij => by
        obtain ⟨v,hv,k⟩ := h i j hij
        exact ⟨v.val,hv,k⟩
    refine ⟨z,hz,fun i => ?_⟩
    obtain ⟨_,hc,_,hv⟩ := k i
    have hl : w.val.Live t (z - x i) := Data.Live.sub hz.1 (hx i).1
    obtain ⟨v,hv,pv,k⟩ := reprint hc hl.isOpen hv
    exact ⟨⟨v,pv w.property⟩,hv,hl.extend hv.le,k⟩
  replay {w u v r} h hv := by
    obtain ⟨e,he,ha⟩ := w.val.exists_apart u.val v.val
    change w.val.Cost u.val r at h
    have h' : w.val.Cost (u.val.rename e) r :=
      (h.rename e).congr he.k_eq (.of_forall fun _ => rfl)
    have ok := compat_of_apart hv h'.le ha
    have hp : (v.val.union (u.val.rename e) ok).Clean := by
      filter_upwards [v.property,u.property.rename e,v.val.good,(u.val.rename e).good,ok]
        with n hv hu gv gu h
      exact hv.union hu h gv gu
    exact ⟨e,⟨_,hp⟩,he,le_union_right ok,h'.union hv ha⟩
  chain_free f h := by
    have mono (i j) (hij : i ≤ j) : (f i).val.Free (f j).val := by
      induction j,hij using Nat.le_induction with
      | base => exact Cost.refl
      | succ j _ ih => exact ih.trans (h j)
    have ht : ∀ᶠ g in D.diagonal, ∀ i, (f i).val.Free (diag g (fun j => (f j).val)) := by
      refine eventually_countable_forall.mpr fun i => ?_
      simpa only [diag_const] using diag_cost (u := fun _ => (f i).val)
        ((eventually_ge_atTop i).mono fun j => mono i j)
    obtain ⟨g,k,hp⟩ := (ht.and (diag_clean (.of_forall fun i => (f i).property))).exists
    exact ⟨⟨_,hp⟩,k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
