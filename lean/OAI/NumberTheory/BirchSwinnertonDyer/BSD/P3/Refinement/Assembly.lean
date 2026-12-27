module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.KitSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Buoyancy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Convergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric

/-!
# Assembly: refined seam laws, hence system of edge kits
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Current
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable (B : AxBlock (Axis z) I)

universe u

public noncomputable def pairSystem (ne : x ≠ y) :
    PhaseActions.EdgeSystem.{u} (M.phaseActions n B) ne :=
  ((M.pairLayer n B ne).bridge (M.pair_buoyant n B ne)).system


open Filter Topology
open scoped RankMetric

local notation "T" => Twist I (RefinedPole p) Seam

public theorem convergence (ne : x ≠ y)
    {qs : List (Cut T)}
    (l : QSlot.Live ((M.fplus n).mat B) (pins p x y) qs)
    (r : QSlot.Regular ((M.fplus n).mat B) qs)
    {E : Cut Seam} {hE : E.val.Compact} {P : ℕ → Pair p → Cyc.Flotilla p}
    (hp : Quadrature hE P) (t : T) :
    let L := M.pairLayer n B ne
    Tendsto (fun j => imageSubobject (L.radio l r t (opus ∘ P j)).coeHom)
      atTop (𝓝 (L.inlet r
        (show t - (seamCut x y E : Cut T) ≤ t from sub_le_self _ (seamCut x y E : Cut T).2))) :=
  (M.pair_buoyant n B ne).convergence l r hp t

public lemma box_ready {qs : List (Cut T)} {vs : List I}
    (box : Gates Twist.rectangleHom vs qs) (no : vs.Nodup)
    {a b : Cut (Duration p)}
    (hx : durationPin x a ∈ qs) (hy : durationPin y b ∈ qs) :
    QSlot.Live ((M.fplus n).mat B) (pins p x y) qs ∧
      QSlot.Regular ((M.fplus n).mat B) qs := by
  refine ⟨?_, (M.sounder n B).regular_gates box no⟩
  have one (i) (w) (h : durationPin i w ∈ qs) :
      ∃ k : ℕ, QSlot.Killed (QSlot ((M.fplus n).mat B) qs) (k • expPin p i 1) := by
    simpa [←map_nsmul, nsmul_one] using
      (exists_durationPin_le_expPin_nat (S := Seam) i w).imp
        (fun k hk => (QSlot.killed ((M.fplus n).mat B) h).mono hk)
  intro q hq
  simp [pins] at hq
  rcases hq with rfl|rfl
  · exact one _ _ hx
  · exact one _ _ hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
