module

public import OAI.NumberTheory.Langlands.AF.InRoll
public import OAI.NumberTheory.Langlands.DG.Eff
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Preservation of effective acyclicity under an exact additive functor

Proof using a universal cycle. Used only for changing reading heart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG.cpx
open _root_.CategoryTheory
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}

-- A tuple killed by the images of finitely many constraints factors
-- through the image of the kernel of the tuple of constraints.
private lemma factor (hf : F.Exact)
    {I : Type} [Finite I] {b : C} {B : I → C}
    (t : ∀ i, Mor b (B i)) {x : D} (f : Mor x (F b))
    (h : ∀ i, f ≫ₐ F.map (t i) = 0) :
    ∃ (k : C) (u : Mor k b) (g : Mor x (F k)),
      (∀ i, u ≫ₐ t i = 0) ∧ g ≫ₐ F.map u = f := by
  let d := bipro.lift t
  have hu := hf.map_monic d.ker.incl_monic
  have r : f.range ≤ F.sub d.ker := by
    rw [hf.sub_ker, Mor.range_le_ker_iff]
    apply (F.biproIso B).hom_monic.cancel.mp
    apply bipro.ext_in
    intro i
    simp only [Mor.zero_seq, Mor.seq_assoc, AF.biproIso_hom_proj, ← AF.map_seq]
    exact (bipro.lift_proj t i).symm ▸ h i
  refine ⟨_,_,_, ?_, hu.lift_seq f r⟩
  have e : d.ker.incl ≫ₐ d = 0 :=
    Mor.range_le_ker_iff.mp (le_of_eq d.ker.range_incl)
  intro i
  rw [← bipro.lift_proj t i, ← Mor.seq_assoc, e, Mor.zero_seq]

variable [Linear ℚ C] [Linear ℚ D]

local instance inRoll_add : F.inRoll.Additive where
  map_add := F.map_add _ _

-- Any cycle on the image comes from a cycle at some object K
-- (followed by precomposing with g).
private lemma cycle_factor (hf : F.Exact) (A : (cpx C).Obj) (k : ℤ) (x : D)
    (f : ∀ i, Mor x (F (A.cell i)))
    (h : Cycle ((map F.inRoll).obj A) k x f) :
    ∃ (K : C) (p : ∀ i, Mor K (A.cell i)) (g : Mor x (F K)),
      Cycle A k K p ∧ ∀ i, g ≫ₐ F.map (p i) = f i := by
  let m := bipro.lift f ≫ₐ (F.biproIso A.cell).inv
  let t i := if A.shift i = k then bipro.proj A.cell i else 0
  have e i : m ≫ₐ F.map (t i) = f i := by
    unfold t m
    split
    · rw [Mor.seq_assoc, AF.biproIso_inv_proj, bipro.lift_proj]
    · rw [AF.map_zero, Mor.seq_zero]
      exact (h.zero i ‹_›).symm
  let d j := ∑ i, t i ≫ₐ A.d i j
  have kill j : m ≫ₐ F.map (d j) = 0 := by
    simp only [d, AF.map_sum, AF.map_seq, Mor.seq_sum, ← Mor.seq_assoc, e]
    exact h.sum j
  obtain ⟨K, u, g, r, z⟩ := factor hf d m kill
  refine ⟨K,fun i => u ≫ₐ t i,g,⟨?_, ?_⟩, fun i => ?_⟩
  · intro i ne
    rw [show t i = 0 from ite_eq_right ne, Mor.seq_zero]
  · intro j
    simpa only [d, Mor.seq_sum, ← Mor.seq_assoc] using! r j
  · rw [AF.map_seq, ← Mor.seq_assoc, z, e]

open Limits

lemma Eff.mapAF {A : (cpx C).Obj} {k} (h : Eff A k) (hf : F.Exact) :
    Eff ((map F.inRoll).obj A) k := by
  rw [eff_iff] at *
  intro x f cyc
  obtain ⟨K, p, g, c, e⟩ := cycle_factor hf A k x f cyc
  obtain ⟨y, m, hm, b, bz, bs⟩ := h K p c
  have : Epi (F.map m).cat := Mor.epi_cat.mpr (Mor.cancelLeft_iff.mpr
    (hf.map_epic (Mor.cancelLeft_iff.mp (Mor.epi_cat.mp hm))))
  let l := Mor.ofCat (pullback.fst g.cat (F.map m).cat)
  let r := Mor.ofCat (pullback.snd g.cat (F.map m).cat)
  have z : l ≫ₐ g = r ≫ₐ F.map m := pullback.condition (f := g.cat) (g := (F.map m).cat)
  refine ⟨_, pullback.fst g.cat (F.map m).cat, inferInstance,
    fun i => r ≫ₐ F.map (b i), fun i ne => ?_, fun j => ?_⟩
  · exact (congrArg (r ≫ₐ ·)
      ((congrArg F.map (bz i ne)).trans (F.map_zero ..))).trans (Mor.seq_zero _ _)
  · have a : ∑ i, Mor.ofCat (b i) ≫ₐ A.d i j = Mor.ofCat m ≫ₐ p j := bs j
    change ∑ i, (r ≫ₐ F.map (b i)) ≫ₐ F.map (A.d i j) = l ≫ₐ f j
    simp only [Mor.seq_assoc, ← AF.map_seq, ← Mor.seq_sum, ← AF.map_sum]
    rw [a, AF.map_seq, ← Mor.seq_assoc, ← z, Mor.seq_assoc, e]

end OAI.NumberTheory.Langlands.DG.cpx
