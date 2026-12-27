module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq
public import OAI.NumberTheory.BirchSwinnertonDyer.Simple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.ActIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame

/-!
# Phase bases

`phaseLabel` is the Galois matrix relative to the fundamental phase lift.
`phaseEt` is the matrix from insertion basis to global étale coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open Disk P3 P2 _root_.MeasureTheory MeasureTheory SimpleFunc

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

section
variable (G : MatRep ℤ_[p] GQ ι) (n : ℕ)

def phaseLabel : MIso ι ι (SimpleFunc (Phase p) (WInt p n)) :=
  let f (i j : ι) : GQ → ℤ_[p] := fun g ↦ G.act g i j
  have hf (i j) : Continuous (f i j) := G.continuous_act.matrix_elem _ _
  have hg : Measurable (fun θ : Phase p ↦ θ.rep.g) :=
    TimeType.continuous_g.measurable.comp Phase.measurable_rep
  MIso.ofEval (fun θ ↦ (G.actIso θ.rep.g).map (algebraMap _ (WInt p n)))
    (.of fun i j ↦ WInt.simpleComp n (hf i j) hg)
    (.of fun i j ↦ WInt.simpleComp n (hf i j) hg.inv)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma phaseLabel_eval (θ : Phase p) :
    (G.phaseLabel n).map (evalRingHom θ) =
      (G.actIso θ.rep.g).map (algebraMap _ _) := rfl

lemma phaseLabel_reduce (h : m ≤ n) :
    (G.phaseLabel n).map (mapRingHom (WInt.reduce h)) = G.phaseLabel m := by
  refine MIso.simple_ext fun θ ↦ ?_
  rw [MIso.eval_map_simple, phaseLabel_eval, phaseLabel_eval]
  ext i j; exact WInt.reduce_algebraMap h _

end

section
variable (X : LocalRep p ι) (n : ℕ) (c : ℝ)

def phaseFrame : MIso ι ι (SimpleFunc (Phase p) (WLoc p n)) :=
  MIso.ofSimple ((freq p c).map fun j ↦ (X.frame j).map (Mer.toWLoc p n))

lemma phaseFrame_eval (θ : Phase p) :
    (X.phaseFrame n c).map (evalRingHom θ) =
      (X.frame (freq p c θ)).map (Mer.toWLoc p n) := rfl

lemma phaseFrame_reduce (h : m ≤ n) :
    (X.phaseFrame n c).map (mapRingHom (WLoc.reduce h)) = X.phaseFrame m c := by
  refine MIso.simple_ext fun θ ↦ ?_
  rw [MIso.eval_map_simple, phaseFrame_eval, phaseFrame_eval]
  ext i j; exact Mer.reduce_toWLoc _ _ h _

end

variable (G : MatRep ℤ_[p] GQ ι) (n : ℕ) (c : ℝ)

def phaseEt : MIso ι ι (SimpleFunc (Phase p) (WLoc p n)) :=
  (G.phaseLabel n).map (mapRingHom WLoc.ι) * (G.res (ratPlace p).loc).phaseFrame n c

lemma phaseEt_eval (θ : Phase p) :
    (G.phaseEt n c).map (evalRingHom θ) =
      (G.actIso θ.rep.g).map (algebraMap _ (WLoc p n)) *
        ((G.res (ratPlace p).loc).frame (freq p c θ)).map (Mer.toWLoc p n) := by
  rw [phaseEt, MIso.map_mul, MIso.eval_map_simple, phaseLabel_eval, phaseFrame_eval, MIso.map_map]
  rw [IsScalarTower.algebraMap_eq ℤ_[p] (WInt p n) (WLoc p n)]

lemma phaseEt_reduce (h : m ≤ n) :
    (G.phaseEt n c).map (mapRingHom (WLoc.reduce h)) = G.phaseEt m c := by
  unfold phaseEt
  rw [MIso.map_mul, phaseFrame_reduce, ← phaseLabel_reduce G n h, MIso.map_map, MIso.map_map]
  have he :
      (mapRingHom (X := Phase p) (WLoc.reduce (p := p) h)).comp (mapRingHom WLoc.ι) =
        (mapRingHom WLoc.ι).comp (mapRingHom (WInt.reduce h)) := by
    ext f θ
    exact WLoc.reduce_ι h _
  rw [he]

def phaseBasis : (Matrix ι ι (SimpleFunc (Phase p) (WLoc p n)))ˣ :=
  (G.phaseEt n c).toUnit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
