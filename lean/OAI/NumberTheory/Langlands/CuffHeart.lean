module

public import OAI.NumberTheory.Langlands.TriCat.CuffCut
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Cuffs in hearts. Reflection and lifting along displays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory TriCat
open scoped Ac

variable {C D : TriCat.{0}} {a : ℝ}

lemma Cuts.cuffPair_iff {P : Cuts C} {X Y : P.heart a}
    {p d : Mor X X} {q : Mor X Y} :
    CuffPair p.unheart q.unheart d.unheart ↔ Ac.CuffPair p q d := by
  constructor
  · rintro ⟨r, Z, u, v, h, k, hp, hd⟩
    let W : P.heart a := ⟨Z, k.ext.cuff_ioc h.ext X.2⟩
    exact .of_ses (Z := W) (a := .heart u) (b := .heart v) (r := .heart r)
      (Cuts.shortExact_iff.mpr h) (Cuts.shortExact_iff.mpr k) hp hd
  · intro hc
    obtain ⟨r, Z, u, v, h, k, rfl, rfl⟩ := hc.ses
    exact ⟨_, _, _, _, Cuts.shortExact_iff.mp h, Cuts.shortExact_iff.mp k, rfl, rfl⟩

namespace Price.Display

variable {P : Price C} {Q : Price D} {F : C ⥤ D} [F.Additive]
    {X Y : C} {p d : X ⟶ X}

omit [F.Additive] in
lemma cuff_ioc (h : P.Display Q F) (hx : P.Ioc a (a + 1) X) :
    Q.Ioc a (a + 1) (F.obj X) := ⟨h.high hx.1, h.low hx.2⟩

lemma cuff_faithful (h : P.Display Q F) :
    (Cuts.heartAF F (p := a) (fun _ => h.cuff_ioc)).Faithful := by
  apply AF.faithful_iff.mpr
  intro U V f e
  exact Mor.unheart_inj (h.short_zero U.2.1 V.2.2 e)

lemma reflect_cuffPair (h : P.Display Q F) (hx : P.Ioc a (a + 1) X)
    {q : X ⟶ Y} (k : CuffPair (F.map p) (F.map q) (F.map d)) :
    CuffPair p q d := by
  have hy := k.chain.ioc (h.cuff_ioc hx)
  let U : P.heart a := ⟨X, hx⟩
  let V : P.heart a := ⟨Y, h.high_iff.mp hy.1, h.low_iff.mp hy.2⟩
  exact (Cuts.cuffPair_iff (X := U) (Y := V) (p := .heart p)
    (q := .heart q) (d := .heart d)).mpr
      (.of_map h.cuff_faithful (Cuts.cuffPair_iff.mp k))

lemma lift_cuffPair (h : P.Display Q F) (hx : P.Ioc a (a + 1) X)
    {W : D} {q' : F.obj X ⟶ W} (k : CuffPair (F.map p) q' (F.map d)) :
    ∃ (Y : C) (q : X ⟶ Y) (i : F.obj Y ≅ W), CuffPair p q d ∧ F.map q ≫ i.hom = q' := by
  let U : P.heart a := ⟨X, hx⟩
  let V : Q.heart a := ⟨W, k.chain.ioc (h.cuff_ioc hx)⟩
  let G := Cuts.heartAF F (p := a) (fun _ => h.cuff_ioc)
  have hf : G.Faithful := h.cuff_faithful
  have l : Ac.CuffPair (G.map (Mor.heart (X := U) (Y := U) p))
      (Mor.heart (Y := V) q') (G.map (.heart d)) := Cuts.cuffPair_iff.mp k
  obtain ⟨Y, q, m⟩ := Ac.CuffPair.exists_cuff (hf.of_map_exact l.pd) (hf.of_map_exact l.dp)
  have n : CuffPair p q.unheart d := Cuts.cuffPair_iff.mpr m
  obtain ⟨i, hi⟩ := (n.cuff.map h.exact).iso_mate k.cuff (h.cuff_ioc hx)
  exact ⟨_, _, i, n, hi⟩

end Price.Display

end OAI.NumberTheory.Langlands
