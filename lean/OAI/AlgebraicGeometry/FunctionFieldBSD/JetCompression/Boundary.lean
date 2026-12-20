module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.SheafCodes.Square

/-!
# Restricting to the boundary
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Carrier Coding Endpoint Filter

variable {r : ℕ} {k : Type} [Field k] [Fact (ringChar k).Prime] {d : ℕ}

namespace BFlag

variable {X Y : Scheme.{0}}

abbrev boundarySh (F : BFlag X) (G : X.TB (Fin r)) (m : ℕ) :=
  (G.pull (F.ι m)).sheaf

def PointedTB (F : BFlag X) (G : X.TB (Fin r)) : Prop :=
  ∀ m, (G.pull (F.ι m)).Neutral

namespace PointedTB

variable {F : BFlag X} {G : X.TB (Fin r)}
  (h : F.PointedTB G)

include h

theorem vb (m : ℕ) : (F.boundarySh G m).VBOfRank r := by
  simpa using (h m).rank

theorem pull {f : Y ⟶ X} {F' : BFlag Y} (e : F.pull f = F') :
    F'.PointedTB (G.pull f) := by
  intro m
  have a := (h m).pull (mapD e m)
  rw [← Scheme.TB.pull_comp, mapD_ι, Scheme.TB.pull_comp] at a
  exact a

def pb (h : F.PointedTB G) {f : Y ⟶ X} {F' : BFlag Y} (e : F.pull f = F') (m : ℕ) :
    ((F.boundarySh G m).pb (mapD e m)).Equiv (F'.boundarySh (G.pull f) m) :=
  by
    rw [boundarySh, boundarySh, ← Scheme.TB.pull_comp, ← mapD_ι e, Scheme.TB.pull_comp]
    exact (h m).pb _

def thick (h : F.PointedTB G) {m n : ℕ} (e : m ≤ n) :
    ((F.boundarySh G n).pb (X.thickIncl F.x e)).Equiv (F.boundarySh G m) :=
  by
    let a := (h n).pb (X.thickIncl F.x e)
    rw [← Scheme.TB.pull_comp, Scheme.thickIncl_ι] at a
    exact a

end PointedTB
end BFlag

local notation "p" => ringChar k

namespace Panel

abbrev pushed (P : Panel k d) (G : P.X.TB (Fin r)) (e m : ℕ) :=
  (P.F.boundarySh G _).fwd (P.frobD e m)

lemma pushed_good [IsAlgClosed k] [PushGood] {P : Panel k d}
    {G : P.X.TB (Fin r)} (h : P.F.PointedTB G) (hr : 0 < r) {m} (hm : 0 < m) :
    ∀ᶠ e in atTop, P.Good hm 3 (r * (p ^ e)^2) (P.pushed G e m) := by
  filter_upwards [(PushGood.laws P).good_frobD hr _ (h.vb 1)] with e he
  exact he hm _ (h.vb _).vb (h.thick _)

end Panel

namespace Dilation

abbrev pushed (L : Dilation k d) (q : Setup d) (G : L.X.TB (Fin r)) (e : ℕ) :=
  (L.F.boundarySh G _).fwd (L.frobD e q.m)

namespace Eval

variable {L : Dilation k d} {G : L.X.TB (Fin r)} {P : Panel k d}
  {R : P.Path} (E : L.Eval R) (q : Setup d)

abbrev onFiber (G : L.X.TB (Fin r)) := G.pull E.fiber

abbrev onJet (G : L.X.TB (Fin r)) (j : ℕ) := G.pull (E.jet j)

omit [Fact (ringChar k).Prime] in
lemma pull_onJet {j : ℕ} (hj : 0 < j) :
    (E.onJet G j).pull (R.closed hj) = E.onFiber G := by
  rw [onJet, ← Scheme.TB.pull_comp, E.closed, onFiber]

abbrev cornerSlice (G : L.X.TB (Fin r)) (e j : ℕ) :=
  E.slice q (L.pushed q G e) j

def sliceEquiv (h : L.F.PointedTB G) (e j : ℕ) :
    (E.cornerSlice q G e j).Equiv
      (((R.jetF _).boundarySh (E.onJet G (j*p^e)) _).fwd (R.jetFrobD e j q.m)) :=
  E.slice_push _ _ _ (h.vb _).vb.qc (h.pb (E.flag _) _)

lemma iter [IsAlgClosed k] [PushGood] (h : L.F.PointedTB G)
    (e : ℕ) {j : ℕ} (hj : 0 < j) :
    ModSh.IterExt ((P.pushed (E.onFiber G) e q.m).fwd (R.closedD hj q.m))
      (j*p^e) (E.cornerSlice q G e j) := by
  have u : (R.jetF _).PointedTB (E.onJet G (j*p^e)) := h.pull (E.flag _)
  have t := (PushGood.laws P).layers_frobD R e hj (m := q.m) (u.vb _).vb
  have hm := mul_pow_pos' (k := k) hj e
  rw [← E.pull_onJet hm]
  exact (t.equiv (E.sliceEquiv q h e j).symm).equiv_layer
    (((u.pb (R.pull_closed hm) _).fwd (P.frobD _ _)).fwd _)

end Eval
end Dilation
end OAI.AlgebraicGeometry.FunctionFieldBSD
