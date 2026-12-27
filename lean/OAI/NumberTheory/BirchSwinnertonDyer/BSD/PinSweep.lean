module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Recite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay

/-!
# Reading the basic transitions of the Wide
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open BSD.Log

namespace BSD.P4.WX.Pose.Lays
variable {C : Context} {W : WX C} {p : W.Pose} {X : W.α → Ribbon}
variable (hx : p.Lays X)

abbrev highIntegral (i : W.α) (a : W.Cap) (ha : ((X i).wide C).High (a i)) :
    Viewer (VP.eval i) (hx.wireBox.boxE a).sec (((X i).wide C).E (a i)) :=
  (hx.records.seesE a i ha).see

lemma peer_read_mark {a b : W.Cap} (v : W.Plc) {k : W.Depth} (l : W.Depth)
    (ab : a ≤ b) (hb : v.get b = -k) (hk : k ≤ -v.get a)
    (i : W.α) (ha : ((X i).wide C).High (a i)) :
    (hx.highIntegral i a ha).peer (hx.markIntegral i v l hb)
      (hx.wireBox.refinesER v (l-k) ab).hom =
      ((X i).wide C).read (v i) (l i) ha (hk i) := by
  rw [markIntegral, Viewer.peer_along_right, Iso.symm_inv,
    ← hx.records.valid.read_eq v l hk ab hb]
  exact hx.records.send_read v l hk i ha

end BSD.P4.WX.Pose.Lays

namespace BSD.P3.Raw.Cabin.Covers
open P4 Pin

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a) (w : Wrd Unit) (p : Nat.Primes) (n : ℕ)
variable {c d : Ceiling} {v : Place ℚ} {k l k' l' : ℝ}

lemma recites_inc (hc : D.ClearTop a w c) (hd : D.ClearTop a w d) (cd : c ≤ d) :
    (h.tapeE w p n hc).Recites (h.tapeE w p n hd)
      ((D.music a w p n).inc hc cd) := by
  have e : b.cap0 c ≤ b.cap0 d := fun _ => cd
  exact (h.albumE w p hc).recites_refines (h.albumE w p hd) n
    ((h.lays w).wireBox.refinesE e) ((h.lays w).records.send_inc e () hc)

lemma recites_read (l : ℝ) (hc : D.ClearTop a w c) (cd : c ≤ d) (e : d v = -k)
    (hk : k ≤ -c v) :
    (h.tapeE w p n hc).Recites (h.tapeR w p n l e)
      ((D.music a w p n).read v l hc hk) := by
  have cd' : b.cap0 c ≤ b.cap0 d := fun _ => cd
  have hk' : b.dp0 k ≤ -(b.plc0 v).get (b.cap0 c) := fun _ => hk
  exact (h.albumE w p hc).recites_refines (h.albumR w p l e) n
    ((h.lays w).wireBox.refinesER _ _ cd')
    ((h.lays w).peer_read_mark _ _ cd' (b.get0 e) hk' () hc)

lemma recites_tr (ec : c v = -k) (ed : d v = -k') (cd : c ≤ d)
    (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.tapeR w p n l ec).Recites (h.tapeR w p n l' ed)
      (((D.music a w p n).band v).tr hk hl) := by
  have cd' : b.cap0 c ≤ b.cap0 d := fun _ => cd
  have hl' : b.dp0 l' ≤ b.dp0 l := fun _ => hl
  exact (h.albumR w p l ec).recites_mail (h.albumR w p l' ed) n rfl
    ((h.lays w).markStep (b.micProbe p n) _ (b.get0 ec) (b.get0 ed) cd' hl')
    ((h.lays w).peer_mark_tr _ _ (b.get0 ec) (b.get0 ed) cd' hl' hk)

lemma recites_band_tr (v) (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.tapeB w p n v k l).Recites (h.tapeB w p n v k' l')
      (((D.music a w p n).band v).tr hk hl) := by
  exact h.recites_tr w p n _ _ (Finsupp.single_le_single.mpr (neg_le_neg hk)) hk hl

lemma recites_up (l : ℝ) (ec : c v = -k) (ed : d v = -k) (cd : c ≤ d) :
    (h.tapeR w p n l ec).Recites (h.tapeR w p n l ed) (𝟙 _) := by
  simpa using h.recites_tr w p n ec ed cd le_rfl (le_refl l)

end BSD.P3.Raw.Cabin.Covers

end OAI.NumberTheory.BirchSwinnertonDyer
