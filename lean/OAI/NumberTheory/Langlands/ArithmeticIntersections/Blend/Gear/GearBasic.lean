module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend.Gear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.AFExact

/-!
# A rigid gear is total
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}

namespace Gear

variable (G : Gear P Q)

lemma sat : G.loom.Sat := by
  intro A B A' B' i j f hf
  have hc := G.send i j f
  constructor
  · rw [hc.eq]
    exact i.inv_monic.seq ((G.exactC.map_monic (hf ()).monic).seq j.hom_monic)
  · obtain ⟨k,_⟩ := G.exactC.carries_proj (hc.subVia_range G.exactC)
    have := (hf ()).bundle
    exact IsBundle.of_iso k.symm

variable {X Y : R.C} {X' Y' : S.C}

lemma carries_reduce (p a b) {i : IsoA (G.c X) X'} {j : IsoA (G.c Y) Y'}
    {f : Mor X Y} {f' : Mor X' Y'} (hc : G.c.Carries i j f f') :
    G.c.Carries (G.reduced p a b i) (G.reduced p a b j)
      ((P.reduce p _ _).map f) ((Q.reduce p a b).map f') := by
  have h : G.c.map _ ≫ₐ _ = _ ≫ₐ (Q.reduce p a b).map _ := (G.red p a b).natural f
  unfold AF.Carries reduced
  simp only [IsoA.trans_hom, AF.iso_hom]
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, ← AF.map_seq, hc.comm,
    AF.map_seq, Mor.seq_assoc]

variable {G}

lemma Rigid.rules (h : G.Rigid) : G.loom.Rules where
  add i j f g := ((G.send i j f).add (G.send i j g)).eq.symm
  deg {A A'} i := by
    change S.deg A'.obj * _ = _
    rw [← S.deg_iso i]
    exact h.deg _
  neutral {A A'} i hn := (h.neutral _ (hn ())).of_iso i.symm
  aid i := (G.c.carries_aid i).eq.symm
  seq i j k f g := ((G.send i j f).seq (G.send j k g)).eq
  reduce p _ _ i j f _ := (G.carries_reduce p _ _ (G.send i j f)).eq
  zero p a b i j _ := (G.c.carries_zero (G.reduced p a b i) (G.reduced p a b j)).eq.symm
  loc_seq p a b i j k f g _ := ((G.loc i j p a b f).seq (G.loc j k p a b g)).eq

lemma Rigid.exact (h : G.Rigid) : G.warp.Exact where
  toRules := h.rules
  bot i := G.g.subVia_bot _
  top i := G.g.subVia_top _
  sup := by
    rintro A A' i r _ s _ rfl rfl
    exact G.exactG.subVia_sup _ _ _
  inf := by
    rintro A A' i r _ s _ rfl rfl
    exact G.exactG.subVia_inf _ _ _
  push := by
    rintro A B A' B' i j f r _ rfl
    exact (G.generic i j f).subVia_push G.exactG _
  pull := by
    rintro A B A' B' i j f r _ rfl
    exact (G.generic i j f).subVia_pull G.exactG _

  rank {A A' i r r'} hr := by
    obtain ⟨j,_⟩ := G.exactG.carries_incl hr
    exact ((S.rank_iso j).symm.trans (h.rank (r ()).obj))
  win_bot p _ _ _ i := G.c.subVia_bot _
  win_top p _ _ _ i := G.c.subVia_top _
  win_sup p _ _ _ i _ _ := G.exactC.subVia_sup _ _ _
  win_inf p _ _ _ i _ _ := G.exactC.subVia_inf _ _ _
  win_push p a b _ i j f _ := (G.loc i j p a b f).subVia_push G.exactC _
  win_pull p a b _ i j f _ := (G.loc i j p a b f).subVia_pull G.exactC _
  win_deg p a b _ i r := by
    obtain ⟨j,_⟩ := G.exactC.carries_incl
      (show G.c.subVia (G.reduced p a b i) (r ()) = G.warp.win p a b i r from rfl)
    change _ * _ = _
    rw [← S.deg_iso j]
    exact h.deg _

lemma Rigid.total (h : G.Rigid) : G.warp.Total where
  toExact := h.exact
  maps _ _ := ⟨_,rfl⟩
  sat := G.sat
  support := rfl
  can := G.can

lemma Slides.carries (h : G.Slides) (p) {a b c d} (i : IsoA (G.c X) X')
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    G.c.Carries (G.reduced p a b i) (G.reduced p c d i)
      ((P.place p).slide ..) ((Q.place p).slide ..) := by
  have nat : (Q.reduce p a b).map i.hom ≫ₐ (Q.place p).slide a b c d _ =
      (Q.place p).slide .. ≫ₐ (Q.reduce p c d).map i.hom :=
    (wr_seq_wl i.hom _).trans (wl_seq_wr ..).symm
  unfold AF.Carries reduced
  simp only [IsoA.trans_hom, AF.iso_hom]
  rw [← Mor.seq_assoc, (h p X hac hcb hbd).comm, Mor.seq_assoc, Mor.seq_assoc, nat]

lemma Slides.slide (h : G.Slides) : G.warp.Slide where
  win_pre p _ _ _ i _ hab hbc := (h.carries p i le_rfl hab hbc).subVia_pull G.exactC _
  win_suf p _ _ _ i _ hab hbc := (h.carries p i hab hbc le_rfl).subVia_push G.exactC _

end Gear

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Blend
