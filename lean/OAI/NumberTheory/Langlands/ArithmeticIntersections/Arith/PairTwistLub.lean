module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FormPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EpicLine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.AFBasic

/-!
# LUBs for paired twists
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

theorem Form.lub_iff_epic {P : S.G} (X Y Z : Form P)
    (f : Mor X.rep.obj Z.rep.obj) (g : Mor Y.rep.obj Z.rep.obj)
    (hf : X.rep.map Z.rep f = aid _) (hg : Y.rep.map Z.rep g = aid _) :
    IsLUB {X,Y} Z ↔ (bip.desc f g).Epic := by
  have h := Z.rep.shadow_reframe X.rep (.refl _) f hf
  have k := Z.rep.shadow_reframe Y.rep (.refl _) g hg
  rw [reframe_refl, X.form_rep] at h
  rw [reframe_refl, Y.form_rep] at k
  have r := Z.rep.shadow_self
  rw [Z.form_rep] at r
  rw [Z.rep.isLUB_iff_shadow h.1 k.1 (show Z ≤ _ by rw [Z.form_rep]),
    h.2, k.2, r, eq_comm, ← bip.range_desc, Mor.epic_iff_range]

variable {p : Passage U R S}
variable {X Y Z : ∀ i, (R i).UnitForm} {X' Y' Z' : S.UnitForm}

private theorem enterLub
    (x : Bridge p (fun i => (X i).rep) X'.rep)
    (z : Bridge p (fun i => (Z i).rep) Z'.rep)
    (hx : p.unit.GenMor x (fun _ => aid _) (aid _))
    (hz : p.unit.GenMor z (fun _ => aid _) (aid _))
    (le : ∀ᶠ i in U.f, X i ≤ Z i) :
    ∃ f : ∀ i, Mor (X i).rep.obj (Z i).rep.obj,
      (∀ᶠ i in U.f, (X i).rep.map (Z i).rep (f i) = aid _) ∧
      X'.rep.map Z'.rep (x.mor z f) = aid _ := by
  have he : ∀ᶠ i in U.f, ∃ f, (X i).rep.map (Z i).rep f = aid _ :=
    le.mono fun _ hi => (Form.le_iff ..).mp hi
  obtain ⟨f,hf⟩ := U.eventually_exists.mp he
  refine ⟨f,hf,?_⟩
  have m := hx.seq ((x.GenMor_mor z f).congr hf)
  simp only [Mor.aid_seq] at m
  exact m.unique hz

theorem Bridge.FormPair.lub_unit
    (a : p.unit.FormPair X X') (b : p.unit.FormPair Y Y') (c : p.unit.FormPair Z Z')
    (h : ∀ᶠ i in U.f, IsLUB {X i, Y i} (Z i)) : IsLUB {X', Y'} Z' := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  obtain ⟨z,hz⟩ := c
  obtain ⟨f,hf,hf'⟩ := enterLub x z hx hz (h.mono fun _ hi => hi.1 (by simp))
  obtain ⟨g,hg,hg'⟩ := enterLub y z hy hz (h.mono fun _ hi => hi.1 (by simp))
  have he : ∀ᶠ i in U.f, (bip.desc (f i) (g i)).Epic := by
    filter_upwards [h,hf,hg] with i hi hf hg
    exact (Form.lub_iff_epic _ _ _ _ _ hf hg).mp hi
  rw [Form.lub_iff_epic _ _ _ _ _ hf' hg', ← mor_desc]
  refine mor_epic_line (x.bip y) z _ he ?_
  filter_upwards [he,hg] with i hi hg
  apply desc_kernel_gen (X i).rep (Y i).rep (Z i).rep _ _ hi _ rfl
  apply ((Y i).rep.monic_map_iff (Z i).rep _).mp
  rw [hg]
  exact (Mor.IsIso.aid _).monic

theorem Passage.PairTwist.lub {X Y Z : ∀ i, (R i).Twist} {X' Y' Z' : S.Twist}
    (a : p.PairTwist X X') (b : p.PairTwist Y Y') (c : p.PairTwist Z Z')
    (h : ∀ᶠ i in U.f, IsLUB {(X i).form, (Y i).form} (Z i).form) :
    IsLUB {X'.form, Y'.form} Z'.form :=
  Bridge.FormPair.lub_unit (p := p) (X := fun i => (X i).form)
    (Y := fun i => (Y i).form) (Z := fun i => (Z i).form) a b c h
