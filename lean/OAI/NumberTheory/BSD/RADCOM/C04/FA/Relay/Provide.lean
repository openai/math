module
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Stitch
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Batch
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Link

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay

open Sheet Coh Filter OAI.NumberTheory.HeckeWeil.AR Lift

private lemma over_both {B : Bay} {b x y : B.L} (hx : B.Over b x) (hy : B.Over b y) :
    B.Over b (x ⊓ y) ∧ B.Over b (x ⊔ y) := by
  have fin := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx.fin,hy.fin⟩)
    (B.good.submod x y)
  obtain ⟨hi, hs⟩ := ENNReal.add_ne_top.mp fin
  exact ⟨⟨le_inf hx.le hy.le, hi⟩, ⟨hx.le.trans le_sup_left, hs⟩⟩

section Build

variable {ι : Type} [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Zonal]
variable {V T : Coh} [V.Zonal] [T.Zonal]

variable {L : Coh.Limit U W V} {F : T.Strong V} {B : ι → Bay}

variable {C : ∀ i, Chart (B i) (W i)}
variable (a : ∀ X : Lineup B, X.Ok U → Link L F (fun i => (C i).obj (X i)))

namespace Build
open Classical

/-- Cut pairing for the relay. -/
structure Pair (X : Lineup B) (x : X.Bits) (t : T.G.Cut) : Prop where
  ok : X.Ok U
  over : ∀ᶠ i in U, (X i).Over (x i)
  cut : (a X ok).Cut (fun i => (C i).box (X i) (x i)) t

def obj (X : Lineup B) : T.C.Ob :=
  if ok : X.Ok U then (a X ok).tgt else 0

def arr (X Y : Lineup B) (f : X.IndexMap Y) : T.C.Arr :=
  if ok : X.Ok U ∧ Y.Ok U then
    (a X ok.1).arr (a Y ok.2) (fun i => (C i).arr (X i) (Y i) (f i))
  else (0 : T.C.Ob).id

lemma obj_eq {X : Lineup B} (ok : X.Ok U) : obj a X = (a X ok).tgt :=
  dite_eq_left ok

lemma arr_eq {X Y : Lineup B} (ox : X.Ok U) (oy : Y.Ok U) (f) :
    arr a X Y f = (a X ox).arr (a Y oy) (fun i => (C i).arr (X i) (Y i) (f i)) :=
  dite_eq_left (And.intro ox oy)

def relay [FreeUl U] [T.Dense] [T.Trimmed] [F.Trim] [L.Here] [L.Parts] [F.Zonal] :
    Relay U B T where
  obj := obj a
  arr := arr a
  Cut := Pair a
  neutral ok := by rw [obj_eq a ok]; exact (a _ ok).neutral
  rank ok := by
    rw [obj_eq a ok]
    exact (a _ ok).rank.congr' (ok.eventually_ok.mono fun i h => (C i).rank h)
  arr_on s := by
    rw [arr_eq a s.src s.tgt, obj_eq a s.src, obj_eq a s.tgt]
    exact Link.arr_on _ _ _
  arr_mono s := by
    rw [arr_eq a s.src s.tgt]
    refine Link.arr_mono _ _ (.of_forall fun i => (C i).arr_on _) ?_
    filter_upwards [s.src.eventually_ok, s.tgt.eventually_ok, s.mapsTo] with i ox oy hf
      using (C i).arr_mono ox oy hf
  arr_id ok := by
    rw [arr_eq a ok ok, obj_eq a ok]
    exact Link.arr_id _ (.of_forall fun i => (C i).arr_id _)
  arr_comp s t u e := by
    rw [arr_eq a u.src u.tgt, arr_eq a t.src t.tgt, arr_eq a s.src s.tgt]
    refine Link.arr_comp _ _ _ (.of_forall fun i => (C i).arr_on _)
      (.of_forall fun i => (C i).arr_on _) ?_
    filter_upwards [s.src.eventually_ok, s.tgt.eventually_ok, t.tgt.eventually_ok,
      s.mapsTo, t.mapsTo, e] with i ox oy oz hf hg he
    rw [he]
    exact (C i).arr_comp ox oy oz hf hg
  base ok := by
    rw [obj_eq a ok]
    exact ⟨ok, ok.eventually_ok.mono fun _ h j => ⟨le_rfl, base_fin (h j)⟩,
      (a _ ok).full.congr (ok.eventually_ok.mono fun i h => ((C i).box_base h).symm)⟩
  exists_cut {X} ok {x} over bounded := by
    obtain ⟨M,hb⟩ := bounded
    obtain ⟨t,h⟩ := (a X ok).exists_cut
      ((ok.eventually_ok.and over).mono fun i p => (C i).reg p.1 p.2)
      (((ok.eventually_ok.and over).and hb).mono fun i p =>
        ((C i).cost p.1.1 p.1.2).trans p.2)
    exact ⟨t,ok,over,h⟩
  cut_ok hx := hx.ok
  reg hx := by rw [obj_eq a hx.ok]; exact hx.cut.reg
  length hx := by
    rw [obj_eq a hx.ok]
    exact hx.cut.codim.congr' ((hx.ok.eventually_ok.and hx.over).mono fun i p =>
      (C i).codim p.1 p.2)
  cost {_ _ _} hx {_ _} bound tend := by
    rw [obj_eq a hx.ok]
    refine hx.cut.cost ?_ tend
    filter_upwards [hx.ok.eventually_ok, hx.over, bound] with i ok over h
      using ((C i).cost ok over).trans h
  sup hx hy :=
    ⟨hx.ok,
      (hx.over.and hy.over).mono fun _ p j => (over_both (p.1 j) (p.2 j)).2,
      (hx.cut.inf hy.cut).congr ((hx.over.and hy.over).mono fun i p =>
        ((C i).box_sup p.1 p.2).symm)⟩
  inf hx hy :=
    ⟨hx.ok,
      (hx.over.and hy.over).mono fun _ p j => (over_both (p.1 j) (p.2 j)).1,
      (hx.cut.sup hy.cut).congr
        ((hx.ok.eventually_ok.and (hx.over.and hy.over)).mono fun i p =>
          ((C i).box_inf p.1 p.2.1 p.2.2).symm)⟩
  le hx hy l := by
    refine hy.cut.le hx.cut ?_
    filter_upwards [hx.over, hy.over, l] with i u v m using (C i).box_le u v m
  map_le hx hy s l := by
    rw [arr_eq a hx.ok hy.ok]
    refine hx.cut.map_le hy.cut (.of_forall fun i => (C i).arr_on _) ?_
    filter_upwards [hx.ok.eventually_ok, hy.ok.eventually_ok, hx.over, hy.over, s.mapsTo, l]
      with i ox oy u v hf m using (C i).map_le ox oy u v hf m
  apart {_ _ _ _ _} hx hy {_} s {_} hz h := by
    rw [obj_eq a hx.ok]
    refine hx.cut.apart hy.cut hz ?_
    filter_upwards [hx.ok.eventually_ok, hx.over, hy.over, h] with i ok u v p
      using (C i).apart_batch ok u v s hz p
  under {_ _ _ _ _} hx hy {_ _} s {_} hz h := by
    rw [obj_eq a hx.ok]
    refine hx.cut.under hy.cut _ hz ?_
    filter_upwards [hx.ok.eventually_ok, hx.over, hy.over, h] with i ok u v p
      using (C i).under_batch ok u v s hz p

end Build
end Build

public theorem provide [UPTheory] [Outer.{0}] : Stitch where
  stitch U _ D₀ W _ hw := by
    obtain ⟨V,_,L,_,_,T,_,_,_,F,lit,trim,coords⟩ := Outer.limit U W D₀ hw
    refine ⟨T,inferInstance,lit,?_⟩
    intro B hr
    let C (i) : Chart (B i) (W i) := ⟨(hr i).choose, (hr i).choose_spec⟩
    have links (X : Lineup B) (ok : X.Ok U) :
        Nonempty (Link L F (fun i => (C i).obj (X i))) := by
      obtain ⟨M,hM⟩ := ok.bounded
      refine Link.exists_link _ _ _ (ok.eventually_ok.mono fun i h =>
        (C i).neutral h) ⟨M,?_⟩
      filter_upwards [ok.eventually_ok, hM] with i h b
      exact ((C i).rank h).le.trans b
    exact ⟨Build.relay fun X ok => (links X ok).some⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
