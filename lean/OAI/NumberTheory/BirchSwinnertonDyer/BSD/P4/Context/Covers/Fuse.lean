module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stage

/-!
# Carrier action at the chamber, and at jet precision
-/

@[expose] public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable (h : C.Covers G s)


abbrev placeDock (_u : I → ℝ) (k : ℝ) : I × Cab k → Docking :=
  fun p => Docking.plate p.2.val

variable (u)

lemma tm_mark :
    h.tm u (reference C.R u s) = h.zone.mark (mag u k) (placeDock u k) :=
  h.tm_reference u

abbrev fuseObj := h.zone.image (mag u k) (placeDock u k)

/-- Action read at the pose (baseline) representation. -/
abbrev fuse : (h.edge u).Hom (h.fuseObj u) (h.fuseObj u) :=
  (h.theta u (fun _ => 1) []).actAt (h.tm_mark u)
    (h.zone.pose (mag u k) (placeDock u k))

lemma theta_unit_at {x : C.exactCat s (mag u k)}
    {d} (e : h.tm u (reference C.R u s) = d)
    (r : RepAt (h.zone.hearth (mag u k)) d x)
    (le : d ≤ .base (h.wx u).ref) :
    (h.edge u).Equivar
      (r.send (h.ink u).unitRep
        ((Γ (h.zone.hearth (mag u k))).map (homOfLE le)))
      ((h.theta u (fun _ => 1) []).actAt e r) (G.unit (h.base u)) := by
  cases e
  exact h.theta_unit r le

lemma fuse_inside :
    (h.edge u).Equivar (h.zone.imageι (mag u k) (placeDock u k))
      (h.fuse u) (G.unit (h.base u)) := by
  rw [← (h.zone.pose_ι (mag u k) (placeDock u k)).send]
  exact h.theta_unit_at u (h.tm_mark u) _ (h.zone.anchor_le _ _)

abbrev fuseWire {R : Ray C.R.W.arch} (h : C.Covers R.G s) : R.Wire h.zone.air :=
  (R.G.pull (R.row (C.region s)).fromExact).edge (h.fuse (fun n : ℕ => ell n))

lemma fuseWire_inside {R : Ray C.R.W.arch} (h : C.Covers R.G s) :
    R.Inside h.fuseWire := by
  have d := (R.G.pull (R.row (C.region s)).fromExact).square
    (h.fuse_inside (fun n : ℕ => ell n))
  have e : (R.G.pull (R.row (C.region s)).fromExact).edge
      (R.G.unit (h.base fun n : ℕ => ell n)) = R.G.unit (R.row (C.region s)) :=
    R.G.pull_std _ _
  rw [e] at d
  exact d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
