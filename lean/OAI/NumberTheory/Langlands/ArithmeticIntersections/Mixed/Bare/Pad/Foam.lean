module

public import Mathlib.Data.Finset.Lattice.Fold
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Padded drops and saturated belts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare
open Arith
open scoped Ac

variable {R : Arith} {X Y U V : R.Bundle}

structure Pad (Z X U : R.Bundle) where
  iso : IsoA (Z.tensor X).obj U.obj

namespace Pad
variable {Z : R.Bundle} (e : Pad Z X U)

def gen : IsoA (Z.tensor X).gen U.gen :=
  (Z.tensor X).mapIso U e.iso

def cut (x : X.Cut) : U.Cut :=
  e.gen.hom.push ((tLeft Z.gen).sub x)

def refl (Z X : R.Bundle) : Pad Z X (Z.tensor X) := ⟨.refl _⟩

@[simp] theorem cut_refl (x : X.Cut) :
    (refl Z X).cut x = (tLeft Z.gen).sub x := by
  change ((Z.tensor X).map _ (aid _)).push _ = _
  simp [Bundle.map_aid]

theorem mono : Monotone e.cut :=
  e.gen.hom.push_mono.comp (tLeft Z.gen).sub_mono

theorem tensor_map (Z : R.Bundle) (f : Mor X.obj Y.obj) :
    (Z.tensor X).map (Z.tensor Y) ((tLeft Z.obj).map f) =
      (tLeft Z.gen).map (X.map Y f) := by
  change (Z.tensor X).map (Z.tensor Y) (aid Z.obj ⊗ₐ f) = _
  rw [Bundle.map_tensor, Bundle.map_aid]
  rfl

def Square (d : Pad Z Y V) (f : Mor X.obj Y.obj) (g : Mor U.obj V.obj) : Prop :=
  (tLeft Z.obj).map f ≫ₐ d.iso.hom = e.iso.hom ≫ₐ g

variable {e} {d : Pad Z Y V} {f : Mor X.obj Y.obj} {g : Mor U.obj V.obj}

theorem Square.gen (h : e.Square d f g) :
    (tLeft Z.gen).map (X.map Y f) ≫ₐ d.gen.hom = e.gen.hom ≫ₐ U.map V g := by
  rw [← tensor_map]
  have hi := congrArg ((Z.tensor X).map V) h
  rw [Bundle.map_seq _ (Z.tensor Y), Bundle.map_seq _ U] at hi
  exact hi

theorem Square.push (h : e.Square d f g) (x) :
    d.cut ((X.map Y f).push x) = (U.map V g).push (e.cut x) := by
  rw [cut, cut, (R.exact_leftG _).sub_push, ← Mor.seq_push, h.gen, Mor.seq_push]

theorem Square.pull (h : e.Square d f g) (y) :
    e.cut ((X.map Y f).pull y) = (U.map V g).pull (d.cut y) := by
  apply e.gen.hom_epic.pull_injective
  rw [cut, e.gen.hom_monic.pull_push, (R.exact_leftG _).sub_pull, ← Mor.seq_pull]
  rw [← h.gen, Mor.seq_pull, cut, d.gen.hom_monic.pull_push]

theorem Square.range (h : e.Square d f g) :
    d.cut (X.map Y f).range = (U.map V g).range := by
  rw [cut, (R.exact_leftG _).sub_range, ← Mor.range_seq, h.gen,
    Mor.range_seq, e.gen.hom_epic.range, Mor.push_top]

variable (d)

def mount (f : Mor X.obj Y.obj) : Mor (Z.tensor X).obj V.obj :=
  (tLeft Z.obj).map f ≫ₐ d.iso.hom

theorem square_mount (f : Mor X.obj Y.obj) : (refl Z X).Square d f (d.mount f) :=
  (Mor.aid_seq _).symm

theorem sat_mount (hf : f.SatMono) : (d.mount f).SatMono := by
  refine ⟨((R.exact_left _).map_monic hf.monic).seq d.iso.hom_monic, ?_⟩
  have key : (d.mount f).range =
      (d.iso.inv ≫ₐ (tLeft Z.obj).map f.range.proj).ker := by
    rw [mount, Mor.range_seq, Mor.ker_seq, ← (R.exact_left _).sub_range,
      ← (R.exact_left _).sub_ker, Sb.ker_proj]
    apply d.iso.hom_epic.pull_injective
    rw [d.iso.hom_monic.pull_push, ← Mor.seq_pull, d.iso.hom_inv]
    simp
  rw [key]
  have := hf.bundle
  have : IsBundle ((tLeft Z.obj) f.range.quot) :=
    inferInstanceAs (IsBundle (Z.obj ⊗ₒ f.range.quot))
  exact R.isBundle_quot_ker _

private theorem make_iso (hf : f.Epic) {g : Mor X.obj V.obj} (hg : g.Epic)
    (h : (X.map Y f).ker = (X.map V g).ker) :
    ∃ i : IsoA Y.obj V.obj, f ≫ₐ i.hom = g := by
  have hh : f.ker = g.ker := by simpa using congrArg X.sat h
  obtain ⟨i,hi⟩ := hf.exists_desc g hh.le
  obtain ⟨j,hj⟩ := hg.exists_desc f hh.ge
  refine ⟨⟨i, j, ?_, ?_⟩, hi⟩
  · apply hf.cancel.mp
    rw [← Mor.seq_assoc, hi, hj, Mor.seq_aid]
  · apply hg.cancel.mp
    rw [← Mor.seq_assoc, hj, hi, Mor.seq_aid]

variable (e)

theorem exit (hf : f.Epic) (hg : g.Epic)
    (h : e.cut (X.map Y f).ker = (U.map V g).ker) :
    ∃ d : Pad Z Y V, e.Square d f g := by
  have h' :
      ((Z.tensor X).map (Z.tensor Y) ((tLeft Z.obj).map f)).ker =
      ((Z.tensor X).map V (e.iso.hom ≫ₐ g)).ker := by
    rw [tensor_map, Bundle.map_seq _ U, Mor.ker_seq, ← h, cut]
    exact ((R.exact_leftG _).sub_ker _).symm.trans (e.gen.hom_monic.pull_push _).symm
  obtain ⟨i,hi⟩ := make_iso ((R.exact_left _).map_epic hf) (e.iso.hom_epic.seq hg) h'
  exact ⟨⟨i⟩, hi⟩

theorem cut_sup (x y : X.Cut) : e.cut (x ⊔ y) = e.cut x ⊔ e.cut y := by
  rw [cut, cut, cut, (R.exact_leftG _).sub_sup, Mor.push_sup]

theorem cut_finset_sup {ι : Type*} (s : Finset ι) (f : ι → X.Cut) :
    e.cut (s.sup f) = s.sup (fun i => e.cut (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cut]
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, cut_sup, ih]

theorem rank (hz : Z.rank = 1) (x : X.Cut) :
    R.rank (e.cut x).obj = R.rank x.obj := by
  refine ((len R.G).sb_push_monic e.gen.hom_monic _).trans
    (((len R.G).rk_monic ((R.exact_leftG Z.gen).map_monic x.incl_monic)).trans ?_)
  refine (R.rank_tensor Z.gen x.obj).trans ?_
  change Z.rank * _ = _
  rw [hz, one_mul]

theorem reflect (hz : Z.rank = 1) {x y} (h : e.cut x ≤ e.cut y) : x ≤ y := by
  by_contra hn
  have hlt : y < x ⊔ y := lt_of_le_of_ne le_sup_right (Ne.symm (mt sup_eq_right.mp hn))
  have m : R.rank y.obj < R.rank (x ⊔ y).obj :=
    (len_faithful R.G).sb_strictMono _ hlt
  rw [← e.rank hz y, ← e.rank hz (x ⊔ y), cut_sup, sup_eq_right.mpr h] at m
  exact m.false

end Pad

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
