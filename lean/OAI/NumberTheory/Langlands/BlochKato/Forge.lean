module

public import OAI.NumberTheory.Langlands.BlochKato.Smelt
public import OAI.NumberTheory.Langlands.BlochKato.Roll

/-! # Axis accounts of a cast -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

@[expose] def drift {D : DivSys} {F : Fam D} (m : F.Model) (i : Bool) (x : Score2 F.Generic) : ℝ :=
  m.pot i x - F.free.pot i x

variable {D : DivSys} {F : Fam D} [F.Sound] [OrdinaryAPI] {i : Bool}

lemma drift_glue {x : Score2 F.Generic} (hx : x ∈ (F.free.pot i).dom)
    {d e} (s : Separate d e) {m n w : F.Model}
    (hm : Near d F.free m) (hn : Near e F.free n) (g : Glue d e m n w) :
    w.drift i x = m.drift i x + n.drift i x := by
  unfold drift
  linarith only [F.ord.pot_glue s hm hn g hx]

lemma drift_J {x : Score2 F.Generic} (hx : x ∈ (F.free.pot i).dom)
    {d} (hd : 0 ≤ d) {m : F.Model} (hm : Near d F.free m) :
    m.drift i x = D.deg d i *
      (F.axisScope d F.free i).J x ((F.axisScope d F.free i).pt m) := by
  rw [drift, F.ord.pot_J hd hm hx, add_sub_cancel_left]

lemma drift_paste {x : Score2 F.Generic} (hx : x ∈ (F.free.pot i).dom)
    {ι : Type*} {s : Finset ι} {g : ι → D} {z : ι → F.Model}
    (h : Section.Split s g) (n : ∀ j ∈ s, Near (g j) F.free (z j)) :
    (paste F.free s g z).drift i x = ∑ j ∈ s, (z j).drift i x :=
  paste_accum h n _ (fun m y => m.drift i x = y) (sub_self _) (fun _ _ => rfl) (by
    intro _ _ _ _ _ _ _ s a b g ha hb
    rw [drift_glue hx s a b g, ha, hb])

variable [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

lemma axis_eq_of_drift {m n : F.Model}
    (h : ∀ x ∈ (F.free.pot i).dom, m.drift i x = n.drift i x) :
    m.axis i = n.axis i := by
  ext y
  have pf (o : F.Model) := (o.axis i).pf (o.axis_l2 i)
  have p (o : F.Model) : Score2.ind y ∈ (F.free.pot i).dom ↔ o.axis i y ≠ ⊥ := by
    rw [F.ord.pot_dom F.free o]; exact (pf o).ind_mem y
  by_cases a : Score2.ind y ∈ (F.free.pot i).dom
  · have q (o : F.Model) : ↑(o.pot i (.ind y)) = o.axis i y := by
      rw [pot, (pf o).ind_val]; exact EReal.coe_toReal ((o.axis i).ne_top y) ((p o).mp a)
    rw [← q, ← q n, sub_left_inj.mp (h _ a)]
  · have q (o : F.Model) := not_ne_iff.mp (mt (p o).mpr a)
    rw [q, q n]

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit.Snap

/-- Ordinary contribution of a chart, with a clipped prescription. -/
@[expose] def ink (S : K.Snap A) (i : Bool) (C : Script.Chart B A) (x : Score2 F.Generic) :=
  ∑ j, B.D.deg (C.d j) i * (F.axisScope (C.d j) F.free i).J x
    ((F.axisScope (C.d j) F.free i).pt (S.coat (C.d j) (C.t j)))

lemma ink_plus (S : K.Snap A) i C D x :
    S.ink i (C.plus D) x = S.ink i C x + S.ink i D x :=
  Fintype.sum_sum_type _

variable {i : Bool} {C : Script.Chart B A} {x : Score2 F.Generic}

lemma ink_axis (S : K.Snap A) (hc : C.Axial (!i)) :
    S.ink i C x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have z : B.D.deg (C.d j) i = 0 := by rw [← hc j]; cases i <;> simp <;> rfl
  rw [z,zero_mul]

namespace Valid

open Fam.Model

variable [F.Sound] [Fam.OrdinaryAPI]
    {S : K.Snap A} (h : S.Valid) (hx : x ∈ (F.free.pot i).dom)
include h hx

lemma drift_deep (z) :
    (S.deep z).drift i x = ∑ a ∈ K.farSet,
      (S.out a.1 a.2 (z a.1 a.2)).drift i x :=
  drift_paste hx K.split_far (fun _ _ => (h.out ..).near)

variable [Fam.BasicAPI]

lemma drift_close (hc : C.Good) :
    (S.close C).drift i x = S.ink i C x := by
  have n j := h.near_coat (hc.slot j) (hc.tone j)
  rw [close, drift_paste hx hc.split (fun j _ => n j)]
  exact Finset.sum_congr rfl fun j _ => drift_J hx (hc.slot j).nonneg (n j)

variable {P : Plan K.remote A} {L : P.Log}

lemma drift_cell (hl : L.Good) (k : P.both) :
    ((S.slate L).model k).drift i x =
      (S.deep P.rig).drift i x + (S.ink i L.rel x + S.ink i (L.axis i (P.key i k)) x) := by
  have hc := (hl.cell k).1
  rw [slate_model, drift_glue hx (hc.separate_deepSlot K)
    (h.near_close hc) (h.near_deep _) (h.glue_close hc _),
    h.drift_close hx hc, add_comm, Plan.Log.cell, ink_plus, ink_plus]
  cases i
  · rw [S.ink_axis (i := false) (hl.axial true k.2),add_zero]; rfl
  · rw [S.ink_axis (i := true) (hl.axial false k.1),add_zero]; rfl

omit hx
variable [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

lemma decoupled (hl : L.Good) : (S.slate L).Decoupled := by
  have a i p q (e : P.key i p = P.key i q) :
      ((S.slate L).model p).axis i = ((S.slate L).model q).axis i :=
    axis_eq_of_drift fun _ hy => by rw [h.drift_cell hy hl,h.drift_cell hy hl,e]
  exact ⟨a false, a true⟩

end Valid
end Kit.Snap
end OAI.NumberTheory.Langlands.BlochKato
