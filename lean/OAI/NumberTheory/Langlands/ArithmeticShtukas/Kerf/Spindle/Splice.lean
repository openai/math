module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Rent
import OAI.NumberTheory.Langlands.PierLaw

/-!
## Splicing with charged periods
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

open Reservoir

variable {d} {h w : Win} (r : d.Rig h w) {l : d.Stock}

private lemma charged_anchor {δ} {f}
    (hf : Reservoir.Anchor (b := d.barge) δ d.peg f) :
    d.Charged (l w) δ ((d.apron w).map f) := by
  obtain ⟨o,g,hg,p,rfl⟩ := hf
  let u : d.Turn w := ⟨_, o.fromWire rfl hg⟩
  exact d.charged (l w) u rfl p

include r

lemma draw :
    ∃ p m, CuffPair (C := (d.X w).triCat) p (d.trimX h w) m ∧
      d.Charged (l w) h p ∧ d.Charged (l w) ((w : ℝ)-h) m := by
  obtain ⟨k⟩ := r.x
  obtain ⟨f,hf⟩ := anchor_exists (b := d.barge) k d.peg h
  obtain ⟨g,hg⟩ := anchor_exists (b := d.barge) k d.peg ((w : ℝ)-h)
  exact ⟨_,_,r.xp f g hf hg,charged_anchor hf,charged_anchor hg⟩

omit [GeneralizedBooleanAlgebra M] in
lemma trim_cuffed (a) : Cuffed (C := (d.Y w).triCat) (d.trim h w a) := by
  obtain ⟨k⟩ := r.y
  obtain ⟨_,hf⟩ := anchor_exists (b := d.barge) k (d.loaded a) h
  exact ((r.yp a).cuff k hf).cuffed

omit r [Serre.Available] [Wires.ExtensionKit] in
private lemma cuff_via {C : TriCat} {X X' Y Y' : C}
    {p : X ⟶ X} {p' : X' ⟶ X'} {q' : X' ⟶ Y'} (c : Cuff p' q')
    {i : X ≅ X'} (j : Y ≅ Y') (e : p ≫ i.hom = i.hom ≫ p') :
    Cuff p (i.hom ≫ q' ≫ j.inv) := by
  refine c.of_iso i.symm j.symm ?_ ?_
  · rw [← cancel_mono i.hom, Category.assoc, Category.assoc, e]
    simp
  · simp

lemma splice_cuff {p} (c : d.Charged (l w) h p) :
    Cuff (C := (d.Y w).triCat)
      ((l w).s.src.h.map p) (d.splice l h w) := by
  obtain ⟨k⟩ := r.y
  obtain ⟨n,hn,hs,e⟩ := c
  have a : Cuff (C := (d.Y w).triCat) (d.skim w _ _ _ hn)
      (d.trim h w d.box) := (r.yp _).cuff k
        (anchor_load (b := d.barge) d.clear d.sat d.box n hs hn)
  exact cuff_via a ((d.widenY h w).h.mapIso (l h).rent) e

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
