module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Shelf
public import OAI.NumberTheory.Langlands.PostBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.BlochKato.Section.FamSym.AxisSymmetry

/-!
# Sector guards: external and horizontal slot generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Langlands

open Section S7 Sheets Transverse
open scoped NNReal

open Langlands.ArithmeticIntersections.Packet Square Fam
open ENNReal (ofReal)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable [Scene F] {S : Space} {ι : Type} {A : Slots G ι S}
variable (V : Viewer A F)

omit [Scene F] in
private lemma narrow (i) {x} (h : x ≤ F.scalar 0) : F.Narrow i x := by
  refine ⟨_,Pole.zero _,?_⟩
  simpa using h

private lemma sample [T2Space G] [Nonempty ι] (s : A.Seams) (i : Bool) (X : MP G ι) (a b : ℝ) :
    F.ell (wp i a b) (V.slot i X) ⊥ =
      ofReal b * ofReal (max a 0 - min (max a 0) X.mass) := by
  obtain ⟨P,e⟩ := Post.exists_w G ι (wp i a b)
  have p : Apart P (V.slot i X) :=
    P.supported.apart fun g _ => V.smul_slot g i X
  have q : Apart P (⊥ : F) :=
    P.supported.apart fun g _ => by rw [smul_eq_ren,map_bot]
  rw [← e, V.ell p q (V.slot_le ..) bot_le,V.eval_bot,V.eval_slot,
    Ivl.gap_hi_eq (P.has_slot s i X),P.size_slot s,P.rk_box s,e]
  simp [← sub_mul]
  rw [mul_comm _ (max b 0)]
  simp

private lemma constant [F.Sound] (h : F.Localized) (i) (a b) (u) :
    F.ell (wp i a b) (F.scalar 0 ⊓ V.ext.inc u) ⊥ =
      ofReal b * ofReal (max a 0 * rk u) := by
  have e := V.ext.ell_free (V.ext.supported h u) (wp i a b)
  rw [← ENNReal.ofReal_toReal ((F.small_scalar 0).mono inf_le_left |>.finite _ _).ne, e,
    vol_wp,mul_comm (max a 0), mul_assoc]
  simp

theorem spanning [T2Space G] [Nonempty ι] [F.Sound]
    (s : A.Seams) (h : F.Localized) (u : ∀ i, F.UnaryLaws i) (k) :
    Spanning V k (integral F k) where
  slot j keep X := by
    refine ⟨V.slot_le ..,fun i e => ?_⟩
    have ji : j = i := by simpa [e,eq_comm] using keep
    subst j
    exact ⟨narrow _ (V.slot_le ..),fun a b => by simp [len,sample V s]⟩
  ext _ := ⟨inf_le_left, fun _ _ =>
    ⟨narrow _ inf_le_left, fun a b => by simp [len,constant V h]⟩⟩
  joins K hk := by
    have l := sSup_le (fun _ hx => (hk hx).1)
    refine ⟨l,fun i e => ?_⟩
    have n := narrow i l
    rw [sSup_eq_iSup'] at n ⊢
    exact (u i).joins (fun x => (hk x.prop).2 i e) n
  meets K hk ne := by
    have : Nonempty K := ne.to_subtype
    refine ⟨?_,fun i e => ?_⟩
    · obtain ⟨x,hx⟩ := ne; exact (sInf_le hx).trans (hk hx).1
    rw [sInf_eq_iInf']
    exact (u i).meets (fun x => (hk x.prop).2 i e)

omit [Scene F] in
private lemma sup {α : Sort*} (n : F.NullityFacts) (i) (f : α → F.Generic)
    (h : ∀ k, F.Thin i (f k)) :
    F.Thin i (⨆ k, f k) := n.thin_sSup (Set.forall_mem_range.mpr h)

omit [Scene F] in
private lemma inf {α : Sort*} (n : F.NullityFacts) (i) (f : α → F.Generic)
    (h : ∀ k, F.Thin i (f k)) :
    F.Thin i (⨅ k, f k) := n.thin_sInf (Set.forall_mem_range.mpr h)

theorem keeps [F.Sound] [AxisAPI] (n : F.NullityFacts) (i) : Keeps F i where
  ren g x hx := by
    have e := (F.ren g).axis F.free (!i) x
    unfold Fam.Thin; simpa [smul_eq_generic_ren] using e.trans hx
  window a b ha hb s := by
    rw [Crossover.window, Finset.sup_eq_iSup]
    exact sup n i _ (fun x => sup n i _ fun _ => n.thin_inf (ha _) (hb _))
  add hx hy t := by
    rw [Score.ge_eq_iInf_gt]
    refine inf n i _ (fun s => inf n i _ fun _ => ?_)
    rw [Score.gt_add]
    exact sup n i _ (fun x => sup n i _ fun _ => n.thin_inf (hx _) (hy _))

end OAI.NumberTheory.Langlands.BlochKato.Corpus
