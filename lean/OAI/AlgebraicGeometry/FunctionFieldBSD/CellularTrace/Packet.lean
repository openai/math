module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Station
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.TowerAct
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntegralCellularCohomology.ShLattice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Skeleton

/-!
# Lattice tests

To prove traces with finite coefficients for sheaves coming with a
lifting tower, we can compare traces over ℚℓ. We form the long exact
sequence of towers
`0 → compact1 → cell1 → cell2 → compact2 → 0`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence Deep
open _root_.AlgebraicGeometry CategoryTheory

namespace Test
open La Sea

variable {p ℓ r : ℕ} [Fact p.Prime]

open Sel

structure Packet (p ℓ : ℕ) [Fact p.Prime] extends ShLattice (EtSite (Sp (G p))) ℓ where
  deck (n) : (F n).Hom (F n)
  square {n m} (h : n ≤ m) : (map h).comp (deck m) = (deck n).comp (map h)

set_option maxHeartbeats 1000000 in
abbrev compactObs (p r : ℕ) [Fact p.Prime] (i : ℤ) :
    Obs.{1} (EtSite (Sp (G p))) where
  obj A := (sea A).C.H i
  map := ((C p).hc i).map.comp ⟨⟨baseMap, rfl⟩, fun _ _ => rfl⟩
  id := ((C p).hc i).id
  comp f g := ((C p).hc i).comp (baseMap f) (baseMap g)
  phi A := (act (σ p r) A).C.H i
  comm f x := by
    have := congrArg (fun a => a.C.H i) (Sea.nat (σ p r) f).symm
    simp only [Pocket.Arrow.comp_C, Pocket.Hom.arrow_C, Cx.Hom.comp_H] at this
    exact DFunLike.congr_fun this x

section
variable {S : Site} {A B : AbSh.{_,0} S}

lemma intertwine {D E : Obs S} {f : D.obj A → E.obj B}
    (h : Semiconj f (D.phi A) (E.phi B)) (r : ℕ) :
    Semiconj f (D.iter r A) (E.iter r B) := by
  exact h.iterate_right r

abbrev repeatObs (D : Obs S) (r : ℕ) : Obs S :=
  { D with
    phi := D.iter r
    comm f x := (intertwine (fun y => (D.comm f y).symm) r x).symm }

lemma repeat_good {D : Obs S} {n : ℕ} (h : D.Good n) (r : ℕ) :
    (repeatObs D r).Good n :=
  ⟨h.finite, h.ses⟩

end

namespace Packet

variable (P : Packet p ℓ)

abbrev spin (r n : ℕ) : (sea (P.F n)).Arrow (sea (P.F n)) :=
  (Sea.map (P.deck n)).arrow.comp (act (σ p r) _)

variable [Fact ℓ.Prime]

abbrev observe (D : Obs.{1} (EtSite (Sp (G p)))) : TowerAct.{1} ℓ where
  T := P.tower D
  op := {
    f n := (D.map (P.deck n)).comp (D.phi _)
    comm := by
      intro n m h x
      have e := congrArg D.map (P.square h)
      rw [D.comp, D.comp] at e
      exact (DFunLike.congr_fun e _).trans (congrArg (D.map _) (D.comm _ x).symm)
  }

abbrev compact (r : ℕ) (i : ℤ) := P.observe (compactObs p r i)

lemma spin_eq (i : ℤ) (n) : (P.spin r n).C.H i = (P.compact r i).op.f n := by
  rw [spin, Pocket.Arrow.comp_C, Pocket.Hom.arrow_C, Cx.Hom.comp_H]
  rfl

/-- Rational compact contribution gives finite-level cell contribution. -/
theorem via_compact (s : Skeleton p ℓ) (c : ℕ)
    (h : (P.compact r 1).Fine →
      (c : ℚ_[ℓ]) = -(P.compact r 1).tr + (P.compact r 2).tr)
    (n : ℕ) :
    (c : ZMod (ℓ^n)) =
      -(repeatObs s.C1 r).trace (ℓ^n) (P.deck n) +
      (repeatObs s.C2 r).trace (ℓ^n) (P.deck n) := by
  let X := P.observe (repeatObs s.C1 r)
  let Y := P.observe (repeatObs s.C2 r)
  have hx : X.T.IsLattice := P.lattice fun n => repeat_good (s.good1 n) _
  have hy : Y.T.IsLattice := P.lattice fun n => repeat_good (s.good2 n) _
  refine TowerAct.reduce (A := X) (B := Y) hx hy c ?_ n
  obtain ⟨fine, _, eq⟩ := TowerAct.four (A := P.compact r 1) (B := X)
    (C := Y) (D := P.compact r 2)
    (TowerAct.fine_of_lattice hx) (TowerAct.fine_of_lattice hy)
    ⟨fun m => s.e _, fun _ _ => (s.e_nat _ _).symm⟩
    ⟨fun m => s.d _, fun _ _ => (s.nat _ _).symm⟩
    ⟨fun m => s.q _, fun _ _ => (s.q_nat _ _).symm⟩
    (fun m => s.row m (P.lisse m))
    (fun m x => (s.e_nat (P.deck m) _).trans (congrArg _ (s.e_iter _ r x)))
    (fun m x => (s.nat (P.deck m) _).trans (congrArg _ (intertwine (s.d_phi _) r x)))
    (fun m x => (s.q_nat (P.deck m) _).trans (congrArg _ (s.q_iter _ r x)))
  rw [h fine, ← eq]; abel

end Packet
end Test
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
