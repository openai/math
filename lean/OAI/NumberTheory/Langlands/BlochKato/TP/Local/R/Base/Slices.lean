module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Digit
import OAI.NumberTheory.Langlands.BlochKato.TP.Exchange

/-!
# Shortening finite contacts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


lemma seam_monic (he : Fray e) (n) (ht : 0 ≤ t) :
    (B.F n).Monic {B.tick a.x t} (a.cut e) := by
  have h := (B.tick_reg a he n a.x).monic ht
  have hn : 0 ≤ a.cut e := seam_nonneg he.nn
  rw [(B.F n).monic_iff hn]
  intro d
  have g := ((B.F n).monic_iff h.nonneg _).mp h d
  rw [(B.F n).den_singleton hn,(B.F n).den_singleton hn] at g
  rwa [(B.F n).den_singleton h.nonneg,(B.F n).den_singleton h.nonneg,inf_comm,sub_right_comm d]

lemma seam_ses (he : Fray e) (hf : Fray f) {g : Seam K} (hg : g = e + f)
    (n) (ht : 0 ≤ t) (hd : B.Hot a (d - a.cut f)) :
    ∃ (i : (B.F n).To (B.cuts a e t) (d - a.cut f) (B.cuts a g t) d)
      (p : (B.F n).To (B.cuts a g t) d (B.cuts a f t) d),
      SES (i.map.cycles 0) (p.map.cycles 0) := by
  have : ∃ (i : (B.F n).To (B.cuts a e t) (d - a.cut f) (B.cuts a g t) d)
      (p : (B.F n).To (B.cuts a g t) d (B.cuts a f t) d), SES i.map.f p.map.f := by
    have eq z : B.cuts a z t = {a.cut z, B.tick a.x t} := Set.pair_comm ..
    rw [eq,eq,eq]
    exact Fabric.splice_window (seam_nonneg he.nn) (B.seam_monic a hf _ ht)
      (by rw [hg,map_add]) _
  obtain ⟨i,j,k⟩ := this
  exact ⟨i,j,(Short.ofSES k).ses_cycles 0 (B.warm a he _ ht hd _ (by norm_num))⟩

abbrev thin (n) (e) (d) (hs : 0 ≤ s) (le : s ≤ t) :
    (B.F n).To (B.cuts a e t) d (B.cuts a e s) d :=
  (B.F n).shortenTo _ _ _ hs le

lemma thin_ses (he : Fray e) (n) (hs : 0 ≤ s) (le : s ≤ t) (hd : B.Hot a d) :
    ∃ (i : (B.F n).To (B.cuts a e (t-s)) (d - B.tick a.x s) (B.cuts a e t) d),
      SES (i.map.cycles 0) ((B.thin a n e d hs le).map.cycles 0) := by
  have hs' := sub_nonneg.mpr le
  obtain ⟨i,_,h⟩ := Fabric.splice_window (map_nonneg (B.tick a.x) hs')
    ((B.tick_reg a he n a.x).monic hs)
    (show B.tick a.x t = _ by rw [map_sub,sub_add_cancel]) d
  exact ⟨i,(Short.ofSES h).ses_cycles 0
    (B.warm a he _ hs' (B.hot_sub_tick a hd _) _ (by norm_num))⟩

lemma thin_surj (he : Fray e) (n) (hs : 0 ≤ s) (le : s ≤ t) (hd : B.Hot a d) :
    Surjective ((B.thin a n e d hs le).map.cycles 0) :=
  let ⟨_,_,_,h⟩ := B.thin_ses a he n hs le hd
  h

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
