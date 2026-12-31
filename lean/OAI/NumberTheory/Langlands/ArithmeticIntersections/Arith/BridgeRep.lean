module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrayBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ArrayUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Bundle bridge gives an array RankUL

Over an unrestricted arithmetic limit. Includes height recovery.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Packet Filter Topology
open scoped Ac ENNReal

variable {I : Type} {U : UFrame I} {S : Arith}

namespace Bridge

variable {R : I → Arith} [∀ i, Coherent (R i)]
  {l : ALim U R (Map.id S)} {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  (b : Bridge l.pass A B)

theorem array_gen {a c : Mat} (f : Mor a c) :
    (b.array a).GenMor (b.array c) (fun i => (R i).gen.map ((A i).arrays.map f))
      (S.gen.map (B.arrays.map f)) := by
  have h := (b.array a).GenMor_mor (b.array c) (fun i => (A i).arrays.map f)
  rw [b.array_map] at h
  exact h

def arrayUL : Bundle.ArrayUL U A B where
  cls {a} := (b.array a).cut
  surj {a} := (b.array a).cut_surjective
  tendsto_len {a} p := ((b.array a).Cut_cut p).tendsto_rk
  cls_top {a} := ((b.array a).cut_eq_iff ..).mpr (b.array a).Cut_top
  cls_bot {a} := ((b.array a).cut_eq_iff ..).mpr (b.array a).Cut_bot
  cls_sup {a} p q := ((b.array a).cut_eq_iff ..).mpr
    (((b.array a).Cut_cut p).sup ((b.array a).Cut_cut q))
  cls_inf {a} p q := ((b.array a).cut_eq_iff ..).mpr
    (((b.array a).Cut_cut p).inf ((b.array a).Cut_cut q))
  cls_map {a c} f p := ((b.array c).cut_eq_iff ..).mpr
    ((b.array_gen f).push ((b.array a).Cut_cut p))
  cls_pre {a c} f p := ((b.array a).cut_eq_iff ..).mpr
    ((b.array_gen f).pull ((b.array c).Cut_cut p))

theorem arrayUL_relaxes : Bundle.Relaxes b.arrayUL where
  le {a} p _ h := by
    obtain ⟨r,t⟩ : ∃ r, Tendsto (fun i => ((A i).array a).d (p i)) U.f (𝓝 r) :=
      ⟨_, (U.ultra.map (fun i => ((A i).array a).d (p i))).le_nhds_lim⟩
    exact (EReal.toENNReal_le_toENNReal
        (EReal.neg_le_neg_iff.mpr (((b.array a).Cut_cut p).upper t))).trans_eq
      (tendsto_nhds_unique ((EReal.continuous_toENNReal.tendsto _).comp t.neg) h)
  recovers {a} p := by
    obtain ⟨q,e⟩ := (b.array a).cut_surjective p
    replace e := ((b.array a).cut_eq_iff ..).mp e
    obtain ⟨r,g,t⟩ := e.lower
    exact ⟨r, ((b.array a).cut_eq_iff ..).mpr g,
      ((EReal.continuous_toENNReal.tendsto _).comp t.neg)⟩

theorem arrayUL_iff {a : Mat} (f : (i : I) → (A i).arrayPP.pred a) (x : B.arrayPP.pred a) :
    b.arrayUL.cls f = x ↔ (b.array a).Cut f x :=
  (b.array a).cut_eq_iff f x

end Bridge

variable {R : Arith} [R.Coherent] {p : Passage U (fun _ => R) S}
  {m : Map R S} (d : Diagonal p m) (A : R.Bundle)

set_option backward.isDefEq.respectTransparency.types false in
theorem Diagonal.array_Cut {a : Mat} (x : A.arrayPP.pred a) :
    ((d.bridge A).array a).Cut (fun _ => x) (m.arrayPP A x) := by
  let q := d.bridge (A.array a)
  let r := (d.bridge A).array a
  have u : q.mor r (fun _ => aid _) = ((m.arrayAI A).app a).hom := by
    apply Bridge.mor_array
    intro j
    simp only [Mor.aid_seq]
    refine (d.mor (A.array a) A _).trans ?_
    exact (Mat.lift_pr (A.arrays.seq m.bundleAF) (m.bundle A).arrays (aid _) j).trans
      (Mor.seq_aid _) |>.symm
  have f := q.GenMor_mor r (fun _ => aid _)
  rw [u] at f
  have g := f.push (d.cut _ x)
  simp only [Bundle.map_aid, Mor.aid_push] at g
  rw [AddMap.arrayPP_apply]
  exact g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
