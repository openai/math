module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.OpsAccess

/-!
# Computing tree wire operations in windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

namespace TreeWire
variable (X : TreeWire C)

lemma inc_eq {a b} (ha : X.High a) (ab : a ≤ b) :
    X.wide.inc ha ab = (X.dressE a).res (X.dressE b) :=
  congrArg (fun z => z.inc ha ab) X.ops_eq

lemma tr_eq (v) {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (X.wide.band v).tr hk hl = (X.dressB v k l).res (X.dressB v k' l') :=
  congrArg (fun z => z.tr v hk hl) X.ops_eq

lemma read_eq (v) {k} (l) {a} (ha : X.High a) (hk : k ≤ -a v) :
    X.wide.read v l ha hk =
      (X.playRead v k l a).arrow (X.dressE a) (X.dressB v k l) :=
  congrArg (fun z => z.read v l ha hk) X.ops_eq

end TreeWire

namespace WX.WireBox.Records

variable {W : WX C} {x : W.WireBox} {X : W.α → TreeWire C}
variable {a b : W.Cap} {k l k' l' : W.Depth}
variable (h : x.Records X)
include h


lemma send_inc (ab : a ≤ b) (i) (ha : (X i).High (a i)) :
    (h.seesE a i ha).send (h.seesE b i (ha.trans (Wide.deg_mono (ab i))))
      (x.refinesE ab).hom = (X i).wide.inc ha (ab i) := by
  rw [TreeWire.inc_eq]
  exact h.send_inc_ops ab i ha

lemma lifts_inc (ha : x.High a) (ab : a ≤ b) :
    (h.capturesE a ha).Lifts (h.capturesE b (ha.trans (Ctrl.deg_mono ab)))
      (x.refinesE ab).hom (fun i => (X i).wide.inc ((h.high _).mp ha i) (ab i)) := by
  exact fun i => h.send_inc ab i _

lemma send_tr (v : W.Plc) (hk : k' ≤ k) (hl : l' ≤ l) (i) :
    (h.seesB v k l i).send (h.seesB v k' l' i) (x.refinesB v hk hl).hom =
      ((X i).wide.band (v i)).tr (hk i) (hl i) := by
  rw [TreeWire.tr_eq]
  exact h.send_tr_ops v hk hl i

lemma lifts_tr (v : W.Plc) (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.capturesB v k l).Lifts (h.capturesB v k' l') (x.refinesB v hk hl).hom
      (fun i => ((X i).wide.band (v i)).tr (hk i) (hl i)) := by
  exact h.send_tr v hk hl

lemma send_read (v : W.Plc) (l) (hk : k ≤ -v.get a) (i)
    (ha : (X i).High (a i)) :
    (h.seesE a i ha).send (h.seesB v k l i) (h.valid.read v l hk) =
      (X i).wide.read (v i) (l i) ha (hk i) := by
  rw [TreeWire.read_eq]
  exact h.send_read_ops v l hk i ha

lemma lifts_read (v : W.Plc) (l) (ha : x.High a) (hk : k ≤ -v.get a) :
    (h.capturesE a ha).Lifts (h.capturesB v k l) (h.valid.read v l hk)
      (fun i => (X i).wide.read (v i) (l i) ((h.high _).mp ha i) (hk i)) := by
  exact fun i => h.send_read v l hk i _


/-- Reading after restriction agrees with restriction. -/
lemma res_triangle {d : W.Box} {D : Dress C} {i}
    (hd : d.Sees i D) (v : W.Plc) (l) (ha : (X i).High (a i)) (hk : k ≤ -v.get a)
    (r : d.Refines (x.boxE a)) (s : d.Refines (x.boxB v k l)) :
    D.res ((X i).dressE (a i)) ≫ (X i).wide.read (v i) (l i) ha (hk i) =
      D.res ((X i).dressB (v i) (k i) (l i)) := by
  rw [← hd.send_res (h.seesE a i ha) r, ← hd.send_res (h.seesB v k l i) s,
    ← h.send_read v l hk i ha]
  exact (hd.send_comp _ _ _ _).symm.trans
    (congrArg _ (h.valid.res_read v l hk r s))

end WX.WireBox.Records


namespace TreeWire.Valid

lemma triangle_aux {X : TreeWire C} {D : Dress C}
    (hx : X.Valid) (hd : D.Valid)
    (v) {k} (l) {a} (ha : X.High a) (hk : k ≤ -a v)
    (hE : D.cell.Refines (X.dressE a).cell) (hB : D.cell.Refines (X.dressB v k l).cell) :
    D.res (X.dressE a) ≫ X.wide.read v l ha hk =
      D.res (X.dressB v k l) := by
  obtain ⟨W,i,c⟩ := (hx.block.union hd.block).exists_cover
  obtain ⟨x,g⟩ := hx.exists_records (c.mono Set.subset_union_left)
  obtain ⟨d,e⟩ := hd.exists_sees (c.mono Set.subset_union_right)
  exact g.res_triangle (a := Ctrl.const _ a) (k := Ctrl.const _ k)
    e (Places.const _ v) (Ctrl.const _ l) ha (fun _ => hk)
    (e.of_refines (g.seesE _ i ha) c.one hE)
    (e.of_refines (g.seesB ..) c.one hB)

end TreeWire.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
