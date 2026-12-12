module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.RootCovers

/-!
Calibration at cusp.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane
open scoped unitInterval
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable [Current]

def turn (V : TensorPresentation O L.n) {s τ h} {x : O.Mark} (t : Trail φ s τ h x) : High L :=
  (spool L (V.tr t.route))⁻¹

lemma kit_turn (K : Kit m V) {φ' s τ h s' τ' h' x y z w}
    (i : Match m z x) (j : Match m w y)
    (t : Trail φ s τ h x) (u : Trail φ' s' τ' h' y)
    (r : Route z w) (e : u.route = t.route.then (i.route j r)) :
    EtalePathAction.sol r (K.F.pushSol (turn V t) (K.β i)) =
      K.F.pushSol (turn V u) (K.β j) := by
  rw [← K.rides i j r, ← K.F.pushSol_mul]
  rw [show turn V u * _ = turn V t by
    rw [turn,e,V.tr_then,map_mul,_root_.mul_inv_rev,inv_mul_cancel_right]; rfl]
  exact EtalePathAction.sol_comp ..
section
variable [FiniteDimensional ℚ E] {P : Plane E} {p : Port P} {h : p.cusp} {d : ℕ+}
  {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G} {s τ s' τ' : ℂ}
  (l : LiftedRay h d (.id _) s τ) (c : p.Cap d F) (x : Sol (shoalBase l.o) F)

def home : Port.Home c :=
  have := b_conn (d:=d) h
  EtalePathAction.sol (sail l.runs.path).symm (bud c (live.symm x))

def traverse (n : LiftedRay h d φ s' τ') : Route (shoalBase l.o) (shoalBase n.o) :=
  send _ rfl rfl ((inlet h d).up l.runs n.runs (via φ rfl))

lemma arrive (n : LiftedRay h d φ s' τ') {f}
    (w : Port.Wake c (field φ) (φ.comp (home l c x).toRingHom) (radial s') n.wave f) :
    f = (EtalePathAction.sol (traverse l n) x).toRingHom := by
  have := b_conn (d:=d) h
  have := o_conn (d:=d) h
  let q := (inlet h d).up l.runs n.runs (via φ rfl)
  let y := EtalePathAction.sol q (live.symm x)
  have r : live y = EtalePathAction.sol (traverse l n) x :=
    (live_tr q _).trans (congrArg _ (live.apply_symm_apply x))
  let z : Sol (φ.comp (hub p d)) c.J := EtalePathAction.sol (via φ rfl) (home l c x)
  rw [← r]
  refine cusp_wake c h z n.runs.path (fun i a => (n.at_pt i).field a)
    (fun i => (n.at_pt i).s_value) (fun _ => rfl) ?_ y ?_
  · rw [show z.toRingHom = φ.comp _ from EtalePathAction.sol_field _ _]; exact w
  · dsimp only [y]
    have e := (inlet h d).loc_up l.runs n.runs (via φ rfl)
    rw [send_via] at e
    change send (p.o d) _ _ q = _ at e
    rw [bud_tr,e,EtalePathAction.sol_trans,EtalePathAction.sol_trans]
    rfl

end

variable [FiniteDimensional ℚ E] {p : Pool} {K : Kit m V}

def CuspLifting (P : PuiseuxLift K m.rear p) (Φ : Set Move) : Prop :=
  ∀ (t : Signal p), t.φ ∈ Φ → ∀ τ, Puiseux.q (τ / p.e.val) = t.z → Safe m.rear t.φ t.s τ →
    ∀ {x} (u : Trail t.φ t.s τ (Puiseux.q τ) x), ∃ y, At t.φ t.s (Puiseux.q τ) y ∧ ∃ j : Match m y x,
      P.eval t = K.F.push (turn V u) (K.frame j)

variable {rs rw : ℝ} (b : Bridge Φ m rs rw) {d : ℕ+} {s τ : ℂ}

lemma Bridge.beacon (b : Bridge Φ m rs rw) (K : Kit m V) (pay : Pays L p m.rear) :
    ∃ P : PuiseuxLift K m.rear p, CuspLifting P Φ := by
  obtain ⟨τ,g⟩ := safe_home b.rear
  obtain ⟨l⟩ := swell b.rear p.e g
  obtain ⟨x,i⟩ := Walkable.matches (b.walkable (.inl rfl)) l.arrive
  have h := b.swell_trail (.inl rfl) l i
  let z := K.F.pushSol (turn V h) (K.β i)
  obtain ⟨c,cali⟩ := calibrated K pay (ite_eq_left b.rear).symm
  obtain ⟨P,w⟩ := cali (home l c z)
  refine ⟨P, fun t v τ e g y u => ?_⟩
  obtain ⟨n⟩ := swell b.rear p.e g
  have j := (b.match_iff (.inr v) n.arrive y).mpr u.tip_eq
  have a := n.wave_one.trans e
  have f := arrive l c z n (w.tracks t _ _ (by unfold radial; fun_prop) n.wave_cont
    (by simp [radial]) n.wave_zero (by simp [radial]) a
    (fun i hi => ⟨radial_size ..,n.wave_ne i hi, by rw [← a]; exact n.wave_size i⟩))
  have k := kit_turn K i j h u (traverse l n) (b.route (.inr v) n l i j h u)
  exact ⟨_,n.arrive,j,f.trans (congrArg Sol.toRingHom k)⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
