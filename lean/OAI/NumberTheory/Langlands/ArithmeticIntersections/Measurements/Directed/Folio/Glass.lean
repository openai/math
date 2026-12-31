module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Near
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

@[expose] public section

noncomputable section

/-!
# Scored biproducts
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open scoped Ac NNReal

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  {I : Type} {x y : I → C} (P : BiproData x)
  (F : ∀ i, Score (Sb (x i)))

omit [Measured C] [LengthComplete C] in
private theorem compare [Finite I] (u v : Sb P.obj)
    (h : ∀ i, (P.incl i).push ((P.proj i).push u) ≤ v) : u ≤ v := by
  let := Fintype.ofFinite I
  rw [← Mor.aid_push u, ← P.total]
  refine Finset.sum_induction _ (fun g : Mor P.obj P.obj => g.push u ≤ v) ?_ ?_ ?_
  · intro a b ha hb
    rw [← Mor.sends_iff_push] at ha hb ⊢
    intro z hz
    rw [Mor.add_apply]
    exact Sb.add_mem _ (ha hz) (hb hz)
  · simp
  · intro i _
    rw [Mor.seq_push]
    exact h i

def panes (t : ℝ) : Sb P.obj := ⨅ i, (P.proj i).pull ((F i).ge t)

theorem through (t) (u) : u ≤ panes P F t ↔ ∀ i, (P.proj i).push u ≤ (F i).ge t := by
  simp only [panes, le_iInf_iff, Mor.push_le_iff]

theorem panes_right (i t) : (P.proj i).push (panes P F t) ≤ (F i).ge t :=
  (through ..).mp le_rfl i

theorem panes_left (i t) : (P.incl i).push ((F i).ge t) ≤ panes P F t := by
  refine (through ..).mpr fun j => ?_
  rw [← Mor.seq_push]
  by_cases h : i = j
  · subst j; rw [P.diag, Mor.aid_push]
  · rw [P.off h, Mor.zero_push]
    exact bot_le

variable [Finite I]

def vitrage : Score (Sb P.obj) where
  ge := panes P F
  ge_eq t := by
    refine le_antisymm (le_iInf₂ fun s h => (through ..).mpr fun i =>
      (panes_right ..).trans ((F i).ge_antitone h.le)) ((through ..).mpr fun i => ?_)
    rw [(F i).ge_eq]
    exact le_iInf₂ fun s h => ((P.proj i).push_mono (iInf₂_le s h)).trans (panes_right ..)
  iSup_ge_eq_top := by
    refine top_unique (compare P _ _ fun i => Mor.push_le_iff.mpr ?_)
    apply le_trans le_top
    rw [← (F i).iSup_ge_eq_top]
    exact iSup_le fun s => Mor.push_le_iff.mp ((panes_left ..).trans (le_iSup _ s))
  iInf_ge_eq_bot := by
    refine bot_unique (compare P _ _ fun i => Mor.push_le_iff.mpr (le_trans ?_ bot_le))
    rw [← (F i).iInf_ge_eq_bot]
    exact le_iInf fun s => ((P.proj i).push_mono (iInf_le _ s)).trans (panes_right ..)

theorem vitrage_incl (i) : (P.incl i).ScoreCost (F i) (vitrage P F) 0 := by
  intro t; rw [sub_zero]; exact panes_left ..

theorem vitrage_proj (i) : (P.proj i).ScoreCost (vitrage P F) (F i) 0 := by
  intro t; rw [sub_zero]; exact panes_right ..

variable {z : C} {G : Score (Sb z)} {d : ℝ}

theorem vitrage_in {g : Mor z P.obj}
    (h : ∀ i, (g ≫ₐ P.proj i).ScoreCost G (F i) d) :
    g.ScoreCost G (vitrage P F) d := by
  intro t
  exact (through ..).mpr fun i => by rw [← Mor.seq_push]; exact h i t

theorem vitrage_out {g : Mor P.obj z}
    (h : ∀ i, (P.incl i ≫ₐ g).ScoreCost (F i) G d) :
    g.ScoreCost (vitrage P F) G d := by
  intro t
  refine Mor.push_le_iff.mpr (compare P _ _ fun i => Mor.push_le_iff.mp ?_)
  rw [← Mor.seq_push]
  exact ((P.incl i ≫ₐ g).push_mono (panes_right ..)).trans (h i t)

theorem vitrage_unique {U : Score (Sb P.obj)}
    (h : ∀ i, (P.incl i).ScoreCost (F i) U 0) (k : ∀ i, (P.proj i).ScoreCost U (F i) 0) :
    U = vitrage P F := by
  have hu : (aid _).ScoreCost (vitrage P F) U 0 :=
    vitrage_out P F fun i => by rw [Mor.seq_aid]; exact h i
  have hv : (aid _).ScoreCost U (vitrage P F) 0 :=
    vitrage_in P F fun i => by rw [Mor.aid_seq]; exact k i
  exact le_antisymm (fun t => by simpa using hv t) fun t => by simpa using hu t

theorem vitrage_zero : vitrage P (fun _ => 0) = 0 :=
  (vitrage_unique P _ (fun _ => Mor.scoreCost_zero _) fun _ => Mor.scoreCost_zero _).symm

variable (Q : BiproData y) (H : ∀ i, Score (Sb (y i)))
  {f : ∀ i, IsoA (x i) (y i)} {g : IsoA P.obj Q.obj}

theorem vitrage_near
    (sq : ∀ i, P.incl i ≫ₐ g.hom = (f i).hom ≫ₐ Q.incl i) :
    Near g (vitrage P F) (vitrage Q H) d ↔ ∀ i, Near (f i) (F i) (H i) d := by
  have sq' (i) : Q.incl i ≫ₐ g.inv = (f i).inv ≫ₐ P.incl i := by
    calc
      _ = (f i).inv ≫ₐ ((f i).hom ≫ₐ Q.incl i) ≫ₐ g.inv := by simp [Mor.seq_assoc]
      _ = _ := by rw [← sq]; simp [Mor.seq_assoc]
  constructor
  · rintro ⟨h,k⟩ i
    constructor
    · simpa only [sq, Mor.seq_assoc, Q.diag, Mor.seq_aid, add_zero, zero_add] using
        ((vitrage_incl P F i).seq h).seq (vitrage_proj Q H i)
    · simpa only [sq', Mor.seq_assoc, P.diag, Mor.seq_aid, add_zero, zero_add] using
        ((vitrage_incl Q H i).seq k).seq (vitrage_proj P F i)
  · intro h
    constructor
    · refine vitrage_out P F fun i => ?_
      rw [sq]
      simpa using (h i).1.seq (vitrage_incl Q H i)
    · refine vitrage_out Q H fun i => ?_
      rw [sq']
      simpa using (h i).2.seq (vitrage_incl P F i)

theorem vitrage_bounded : (vitrage P F).Bounded ↔ ∀ i, (F i).Bounded := by
  simp only [bounded_iff]
  rw [← vitrage_zero P]
  simp_rw [vitrage_near P F P (fun _ => 0) (g := .refl _) (f := fun _ => .refl _) (by simp)]
  refine ⟨fun ⟨a,ha⟩ i => ⟨a,ha i⟩, fun h => ?_⟩
  choose a ha using h
  obtain ⟨d, hd⟩ := (Set.finite_range a).bddAbove
  exact ⟨d, fun i => (ha i).mono (hd (Set.mem_range_self i))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

/-!
# Direct sums of modelable scores
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {I : Type} [Finite I]

private def glassIso {C : Ac.{0}} {x y : I → C} (P : BiproData x) (Q : BiproData y)
    (f : ∀ i, IsoA (x i) (y i)) : IsoA P.obj Q.obj :=
  P.iso.trans ((bipro.iso f).trans Q.iso.symm)

private theorem glass_iso {C : Ac.{0}} {x y : I → C} (P : BiproData x) (Q : BiproData y)
    (f : ∀ i, IsoA (x i) (y i)) (i) :
    P.incl i ≫ₐ (glassIso P Q f).hom = (f i).hom ≫ₐ Q.incl i := by
  change P.incl i ≫ₐ P.iso.hom ≫ₐ (bipro.iso f).hom ≫ₐ Q.iso.inv = _
  rw [← Mor.seq_assoc, P.incl_iso_hom, bipro.iso_hom, bipro.incl_map_seq, Q.incl_iso_inv]

variable {R : Arith} [Compatible R] {W : Set R.Place} {x : I → R.B}
  (P : BiproData x) (F : ∀ i, Badge (x i))

def glass : Badge P.obj := vitrage (R.gen.mapBipro P) F

theorem glass_incl (i) : (R.gen.map (P.incl i)).ScoreCost (F i) (glass P F) 0 :=
  vitrage_incl (R.gen.mapBipro P) F i

theorem glass_proj (i) : (R.gen.map (P.proj i)).ScoreCost (glass P F) (F i) 0 :=
  vitrage_proj (R.gen.mapBipro P) F i

theorem hn_cost {x y : R.B} (f : Mor x y) :
    (R.gen.map f).ScoreCost (Bundle.hn x) (Bundle.hn y) 0 := by
  intro t
  rw [sub_zero]
  exact Bundle.map_hn x y f t

theorem hue_cost {x y : R.B} (f : Mor x y) (c) :
    (R.gen.map f).ScoreCost (hue x c) (hue y c) 0 := by
  simpa using (hn_cost f).scale c.prop

theorem hue_glass (c) : hue P.obj c = glass P (fun i => hue (x i) c) :=
  vitrage_unique (R.gen.mapBipro P) (fun i => hue (x i) c)
    (fun i => hue_cost (P.incl i) c) fun i => hue_cost (P.proj i) c

set_option backward.isDefEq.respectTransparency.types false in
theorem glass_slopes :
    Bundle.BoundedSlopes P.obj ↔ ∀ i, Bundle.BoundedSlopes (x i) := by
  simp only [Bundle.boundedSlopes_iff_bounded, ← hue_one]
  rw [hue_glass, glass]
  exact vitrage_bounded ..

private theorem glass_models (n : ℕ) (e : ℝ)
    (h : ∀ i, ∃ m : Facsimile W (x i), Models m n (F i) e) :
    ∃ m : Facsimile W P.obj, Models m n (glass P F) e := by
  choose m hm using h
  let y : I → R.B := fun i => (m i).obj
  obtain ⟨Q⟩ := BiproData.exists_data y
  let k := (R.bound W).incl
  let g := (R.bound W).gen
  let f := glassIso (k.mapBipro Q) (k.mapBipro P) fun i => (m i).iso
  refine ⟨⟨Q.obj,f⟩, (glass_slopes Q).mpr (fun i => (hm i).bounded), ?_⟩
  change Near (g.iso f) (hue Q.obj _) _ _
  rw [hue_glass]
  refine (vitrage_near (R.gen.mapBipro Q) _ (R.gen.mapBipro P) F
    (f := fun i => g.iso (m i).iso) ?_).mpr fun i => (hm i).near
  intro i
  change g.map ((k.mapBipro Q).incl i) ≫ₐ g.map f.hom =
    g.map (m i).iso.hom ≫ₐ g.map ((k.mapBipro P).incl i)
  erw [← g.map_seq, ← g.map_seq, glass_iso]
  rfl

theorem modelable_glass (h : ∀ i, Modelable W (F i)) :
    Modelable W (glass P F) := by
  let := Fintype.ofFinite I
  simp only [Modelable, Converges] at h
  choose m e he hall using h
  let d : ℕ → ℝ := fun n => ∑ i, |e i n|
  have all (n) : ∃ k : Facsimile W P.obj, Models k n (glass P F) (d n) := by
    refine glass_models P F n (d n) fun i => ⟨m i n, (hall i n).bounded,
      (hall i n).near.mono ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun j => |e j n|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  choose k hk using all
  refine ⟨k,d,?_,hk⟩
  simpa using tendsto_finsetSum Finset.univ fun i _ => (he i).abs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
