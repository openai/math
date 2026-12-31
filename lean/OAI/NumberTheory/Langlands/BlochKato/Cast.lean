module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Job
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
public import OAI.NumberTheory.Langlands.BlochKato.Section.PastePart

/-!
# Gluing the cast

At any slot the cast agrees with its prescribed input model.
It can be cut along the slots of the chart or along the far slots.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  {K : Kit F} {C D : Script.Chart B A}

lemma Script.Chart.Good.split (h : C.Good) : Section.Split Finset.univ C.d :=
  ⟨fun i _ => (h.slot i).nonneg, fun _ _ _ _ e => h.sep e⟩

lemma Script.Chart.Good.separate_far (h : C.Good) (i p) :
    Separate C.total (B.far i p) :=
  (Separate.sum (B.far_nonneg _ _) fun j _ => ((h.slot j).separate_far i p).symm).symm

lemma Script.Chart.Good.separate_deepSlot (h : C.Good) (K : Kit F) :
    Separate C.total K.deepSlot :=
  Separate.sum h.total_nonneg fun _ _ => h.separate_far _ _

namespace Kit.Snap

lemma close_nil (S : K.Snap A) : S.close .nil = F.free := by simp [close, Script.Chart.nil]

namespace Valid

variable {S : K.Snap A} (h : S.Valid) {d : B.D} {t : Tone A}
include h

lemma clip_step (hd : B.Slot d) (ht : t.Good) : (S.clip d t).FiniteStep := by
  obtain ⟨ι,I,R,g,e⟩ := h.frame hd ht
  rw [← e]
  exact R.step g

lemma fuel_step (hd : B.Slot d) (ht : t.Good) : (S.fuel d t).FiniteStep :=
  (h.clip_step hd ht).mapScore _

lemma paste_deep (z) :
    Paste F.free K.farSet (Function.uncurry B.far)
      (fun a => S.out a.1 a.2 (z a.1 a.2)) (S.deep z) :=
  paste_spec K.split_far fun _ _ => (h.out _ _ _).near

lemma near_deep (z) : Near K.deepSlot F.free (S.deep z) := (h.paste_deep z).near

lemma here_deep (z) (i p) : Here (B.far i p) (S.out i p (z i p)) (S.deep z) :=
  (h.paste_deep z).here (i,p) (K.mem_farSet _)

variable [F.Sound] [Fam.BasicAPI]

lemma near_coat (hd : B.Slot d) (ht : t.Good) : Near d F.free (S.coat d t) :=
  F.free.near_paint hd.nonneg (h.fuel_step hd ht).bounded

lemma paste_close (hc : C.Good) :
    Paste F.free Finset.univ C.d (fun j => S.coat (C.d j) (C.t j)) (S.close C) :=
  paste_spec hc.split fun j _ => h.near_coat (hc.slot j) (hc.tone j)

lemma near_close (hc : C.Good) : Near C.total F.free (S.close C) := (h.paste_close hc).near

lemma here_close (hc : C.Good) (j) : Here (C.d j) (S.coat (C.d j) (C.t j)) (S.close C) :=
  (h.paste_close hc).here j (Finset.mem_univ _)

lemma close_one (hd : B.Slot d) (ht : t.Good) : S.close (.one d t) = S.coat d t := by
  unfold close
  apply Paste.eq
  constructor
  · simpa [Script.Chart.one] using h.near_coat hd ht
  · intro _ _; exact Here.refl hd.nonneg _


lemma glue_close (hc : C.Good) (z) :
    Glue C.total K.deepSlot (S.close C) (S.deep z) (S.cast C z) :=
  (h.near_close hc).glue_spec (h.near_deep z) hc.total_nonneg K.deepSlot_nonneg

lemma cast_nil (z) : S.cast .nil z = S.deep z := by
  simpa only [Script.Chart.nil_total, Near.zero] using
    (h.glue_close Script.Chart.nil_good z).2.symm

lemma near_cast (hc : C.Good) (z) :
    Near (C.total + K.deepSlot) F.free (S.cast C z) :=
  (h.glue_close hc z).near hc.total_nonneg K.deepSlot_nonneg (h.near_close hc)

lemma here_cast (hc : C.Good) (z) (j) :
    Here (C.d j) (S.coat (C.d j) (C.t j)) (S.cast C z) :=
  (h.here_close hc j).trans ((h.glue_close hc z).1.here (K.separate_deepSlot (hc.slot j)))

lemma here_cast_far (hc : C.Good) (z) (i p) :
    Here (B.far i p) (S.out i p (z i p)) (S.cast C z) :=
  (h.here_deep z i p).trans ((h.glue_close hc z).2.here (hc.separate_far i p).symm)

lemma close_plus (hc : C.Good) (hd : D.Good) (cd : C.Apart D) :
    Glue C.total D.total (S.close C) (S.close D) (S.close (C.plus D)) :=
  Paste.glue_sumElim (Z := fun j => S.coat ((C.plus D).d j) ((C.plus D).t j))
    (h.paste_close hc) (h.paste_close hd) (h.paste_close (hc.plus hd cd))


end Valid
end Kit.Snap
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato.Section

lemma Glue.reassociate {D : DivSys} {d e f : D}
    {M : Type} [Lattice M] [Twists M D] {a b c x y z : M}
    (hx : Glue d e a b x) (hy : Glue e f b c y)
    (hz : Glue (d+e) f x c z)
    (hd : 0 ≤ d) (hef : Separate e f) :
    Glue d (e+f) a y z := by
  have n1 : Near (d+f) y z :=
    (hy.1.symm.mono (le_add_of_nonneg_left hd)).trans
      ((hx.2.mono (le_add_of_nonneg_right hef.right)).trans
        (hz.1.mono (le_add_of_nonneg_left hd)))
  have n2 : Near (d+e) y z :=
    (hy.2.symm.mono (le_add_of_nonneg_left hd)).trans hz.2
  have n := n2.both n1 (add_nonneg hd hef.left) (add_nonneg hd hef.right)
  rw [← add_inf, hef, add_zero] at n
  exact ⟨(hx.1.mono (le_add_of_nonneg_right hef.right)).trans
    (hz.1.mono (le_add_of_nonneg_left hef.left)), n⟩

end OAI.NumberTheory.Langlands.BlochKato.Section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit.Snap.Valid

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  {K : Kit F} {C D E : Script.Chart B A} [F.Sound] [Fam.BasicAPI]
  {S : K.Snap A} (h : S.Valid)
include h

lemma cast_plus (hc : C.Good) (hd : D.Good) (cd : C.Apart D) (z) :
    Glue C.total (D.total + K.deepSlot) (S.close C) (S.cast D z) (S.cast (C.plus D) z) := by
  have g := h.glue_close (hc.plus hd cd) z
  rw [Script.Chart.plus_total] at g
  exact (h.close_plus hc hd cd).reassociate (h.glue_close hd z) g hc.total_nonneg
    (hd.separate_deepSlot K)

lemma cast_prefix (hc : C.Good) (hd : D.Good) (he : E.Good)
    (cd : C.Apart D) (cde : (C.plus D).Apart E) (z) :
    Glue C.total ((D.plus E).total + K.deepSlot)
      (S.close C) (S.cast (D.plus E) z) (S.cast ((C.plus D).plus E) z) := by
  have g := h.cast_plus (hc.plus hd cd) he cde z
  change Separate _ _ at cde
  rw [Script.Chart.plus_total] at g cde
  have de := cde.mono hd.total_nonneg (le_add_of_nonneg_left hc.total_nonneg)
  rw [Script.Chart.plus_total, add_assoc]
  exact (h.close_plus hc hd cd).reassociate (h.cast_plus hd he de z) g hc.total_nonneg
    (de.add (hd.separate_deepSlot K))

end OAI.NumberTheory.Langlands.BlochKato.Kit.Snap.Valid
