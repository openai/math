module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SkipRep

/-!
# Looking at a dressed cell in a window

Given a regular box at the address of the cell and adequate window axes,
its sections after evaluation at this family point are canonically represented
by the dressed cell. Comparison via the singleton window at that point.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log Skip

variable {C : Context} {g : Glass C.R} {W V U : WX C}

namespace WX

namespace Step
variable (s : W.Step V) (t : V.Step U)
variable {x : W.Box} {y : V.Box} {z : U.Box}

/-- Identification at matched boxes. -/
abbrev secIso (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y) :
    (s.obsG g).obj (x.secG g) ≅ y.secG g :=
  (s.slotTxnG hx hy e.toMatchTray).appTo e.d

abbrev skip (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y) :
    Skip (x.secG g) (y.secG g) :=
  ⟨s.obsG g,(s.secIso hx hy e).hom⟩

lemma tight_skip (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y) :
    (s.skip hx hy e).Tight := inferInstanceAs (IsIso (s.secIso hx hy e).hom)

lemma skip_refl (hx : x.BlankG g) :
    (refl W).skip hx hx (.refl x) = here (𝟙 _) :=
  ((same_slotTxnG_refl hx).skip (MatchBox.refl x).d rfl).trans (Txn.skip_id _ _)


lemma skip_trans (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (e : s.MatchBox x y) (f : t.MatchBox y z) :
    s.skip hx hy e ≫ₛ t.skip hy hz f = (s.trans t).skip hx hz (e.trans f) :=
  (Txn.skip_trans _ _ e.d f.d).trans
    ((s.same_slotTxnG_trans t hx hy hz e.toMatchTray f.toMatchTray).symm.skip _ (e.trans f).d)

lemma skip_congr {s' : W.Step V} {hx : x.BlankG g} {hy : y.BlankG g}
    {e : s.MatchBox x y} {e' : s'.MatchBox x y} (h : s = s') :
    s.skip hx hy e = s'.skip hx hy e' := by cases h; rfl

lemma sound (hx : x.SoundG g) (hy : y.BlankG g) (e : s.MatchBox x y) : y.SoundG g :=
  ⟨hy,e.d ▸ (s.slotTxnG hx.blank hy e.toMatchTray).conc hx.conc⟩

end Step

namespace Box
variable (x : W.Box) (g : Glass C.R)

abbrev skip (k : g.Over) : Skip (x.secG g) (x.secG (g.trans k)) :=
  ⟨k.change W,(x.moreSec g k).hom⟩

lemma tight_skip (k : g.Over) : (x.skip g k).Tight :=
  inferInstanceAs (IsIso (x.moreSec g k).hom)

lemma skip_def (k : g.Over) :
    x.skip g k = (x.moreSlot g k).skip (x := x.d) rfl :=
  (Txn.skip_rfl _).symm


lemma skip_id : x.skip g (.id _) = here (𝟙 _) := by
  have h : (x.moreSlot g (.id _)).Same (Txn.id _) := by
    rw [Tray.moreSlot_id]; exact (Txn.Same.change ..).symm
  exact (x.skip_def ..).trans ((h.skip rfl rfl).trans (Txn.skip_id _ _))

lemma skip_trans (k : g.Over) (l : k.Over) :
    x.skip g k ≫ₛ x.skip (g.trans k) l = x.skip g (k.trans l) := by
  have h : (x.moreSlot g (k.trans l)).Same
      ((x.moreSlot g k).trans (x.moreSlot (g.trans k) l)) := by
    rw [Tray.moreSlot_trans]; exact (Txn.Same.change ..).symm
  rw [skip_def,skip_def,skip_def]
  exact (Txn.skip_trans _ _ rfl rfl).trans (h.symm.skip rfl rfl)

end Box

lemma Step.skip_more (s : W.Step V) {x : W.Box} {y : V.Box} (k : g.Over)
    (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchBox x y) :
    s.skip hx hy e ≫ₛ y.skip g k =
      x.skip g k ≫ₛ s.skip (hx.more k) (hy.more k) e := by
  rw [y.skip_def,x.skip_def]
  exact (Txn.skip_trans _ _ e.d rfl).trans
    (((s.same_slotTxnG_more k hx hy e.toMatchTray).skip _ _).trans
      (Txn.skip_trans _ _ rfl e.d).symm)

end WX


namespace WX

/-- Evaluation on observations. -/
abbrev test (W : WX C) (g : Glass C.R) (i : W.α) : Obj (W.vpG g) ⥤ Obj (Raw g.K) :=
  Obj.change (VP.eval i)

lemma Step.obsG_test (s : W.Step V) (g : Glass C.R) (j : V.α) :
    s.obsG g ⋙ V.test g j = W.test g (s.r j) :=
  (Obj.change_comp ..).symm.trans (Obj.change_congr (s.pullIn_eval _ _))

lemma more_test (W : WX C) (g : Glass C.R) (k : g.Over) (i : W.α) :
    k.change W ⋙ W.test (g.trans k) i = W.test g i ⋙ Obj.change k.push :=
  Obj.change_square (k.pushVP_eval W i)

namespace Box

/-- The slot-section cell is at the dressed address at this point. -/
structure SeesG (x : W.Box) (g : Glass C.R) (i : W.α) (X : Dress C) : Prop where
  blank : x.BlankG g
  valid : X.Valid
  subset : X.support ⊆ W.range i
  addr : x.addr i = X.cell

abbrev Sees (x : W.Box) := x.SeesG (.clear _)

namespace SeesG
variable {x : W.Box} {y : V.Box} {i : W.α} {j : V.α} {X : Dress C}

lemma step {s : W.Step V} (h : x.SeesG g (s.r j) X)
    (e : s.MatchBox x y) (hy : y.BlankG g) :
    y.SeesG g j X :=
  ⟨hy,h.valid,h.subset.trans (s.subset j),(e.addr j).symm.trans h.addr⟩


lemma more (h : x.SeesG g i X) (k : g.Over) :
    x.SeesG (g.trans k) i X :=
  ⟨h.blank.more _,h.valid,h.subset,h.addr⟩

lemma push (h : x.Sees i X) (g : Glass C.R) : x.SeesG g i X :=
  h.more g

lemma regauge (h : x.SeesG g i X) {a : Gauge X.raw}
    (ha : a.Over (C.inBlock X.support)) :
    x.SeesG g i (X.regauge a) :=
  ⟨h.blank,h.valid.regauge ha,h.subset,h.addr⟩

lemma sound (h : x.SeesG g i X) (one : Subsingleton W.α) :
    x.SoundG g :=
  (h.valid.good.sound ⟨one,h.subset⟩ h.addr).push g

end SeesG
end Box
end WX

abbrev Dress.rawG (X : Dress C) (g : Glass C.R) : Raw g.K :=
  g.push.obj X.raw

lemma Dress.Valid.sees (X : Dress C) (h : X.Valid)
    {i} (c : W.Covers X.support i)
    {x : W.Box} (e : x.addr i = X.cell) :
    x.Sees i X :=
  ⟨(h.good.sound c e).blank,h,c.subset,e⟩

lemma Dress.Valid.exists_sees {X : Dress C} (h : X.Valid)
    {i} (c : W.Covers X.support i) :
    ∃ x : W.Box, x.Sees i X := by
  obtain ⟨x,e,_⟩ := h.good.exists_sound c
  exact ⟨x,h.sees X c e⟩


namespace WX.Box.SeesG
variable {x : W.Box} {i : W.α} {X : Dress C}

lemma defaultBasis (h : x.SeesG g i X) :
    x.SeesG g i (X.cell.dress C X.support) :=
  ⟨h.blank,h.valid.good.valid,h.subset,h.addr⟩

end WX.Box.SeesG

namespace SightSpec

/-- Candidate representation of the sightings. -/
structure Data (C : Context) where
  rep {W : WX C} {g : Glass C.R} {x : W.Box} {i : W.α} {X : Dress C} :
    x.SeesG g i X → RepBy ((W.test g i).obj (x.secG g)) (X.rawG g)

namespace Data

variable (d : Data C)

abbrev ray {x : W.Box} {i : W.α} {X : Dress C} (h : x.SeesG g i X) :=
  (d.rep h).ray (VP.eval i)

structure Valid : Prop where
  step {W V : WX C} {g : Glass C.R} (s : W.Step V) {x : W.Box} {y : V.Box}
    {j : V.α} {X : Dress C} (hx : x.SeesG g (s.r j) X) (hy : y.SeesG g j X)
    (e : s.MatchBox x y) :
      s.skip hx.blank hy.blank e ≫ₛ d.ray hy = d.ray hx
  more {W : WX C} {g : Glass C.R} (k : g.Over)
    {x : W.Box} {i : W.α} {X : Dress C} (hx : x.SeesG g i X) :
      x.skip g k ≫ₛ d.ray (hx.more k) = d.ray hx ≫ₛ repSkip k.push (𝟙 _)

  basis {W : WX C} {g : Glass C.R} {x : W.Box} {i : W.α} {X : Dress C}
    (hx : x.SeesG g i X) :
      d.ray hx =
        d.ray hx.defaultBasis ≫ₛ here ((reps _).map (g.push.map X.basis.hom))
  support {W : WX C} {g : Glass C.R} {i : W.α} {x y : W.Box} {X Y : Dress C}
    (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (f : x.secG g ⟶ y.secG g) :
      ((d.rep hx).send (d.rep hy) ((W.test g i).map f)).over (g.live (W.support i))
  scale {W : WX C} {g : Glass C.R} {i : W.α} {x : W.Box} {X : Dress C}
    (hx : x.SeesG g i X) {v : W.vpG g} (r : RepBy (x.secG g) v) :
      let t := (r.change (VP.eval i)).cmp (d.rep hx)
      t.hom.over (g.live (W.support i)) ∧ t.inv.over (g.live (W.support i))

end Data
end SightSpec
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
