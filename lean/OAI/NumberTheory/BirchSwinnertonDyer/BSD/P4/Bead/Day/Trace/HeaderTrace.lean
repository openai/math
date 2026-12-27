module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.TestFocus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardTraceBoth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FiLens

/-!
# Sensor tests at the hub, through Fi exits

Given integral representatives, trace the raw finite comparison
formulas to every probe in the bead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log Common.Hodge WX

namespace Trace
variable {C : Context} {B : Bead C} (d : B.Day) (τ : ℕ)
local notation "H" => B.header

/-- Homogeneous interface between gauge records and sensor tests,
to avoid comparing terms inside section projections. -/
private def stamp {C : Context} {W : WX C} {p : Nat.Primes}
    {X Y : W.vpG (.towerPlus _ p)}
    {A B : Sh W.I W.T (Obj (W.vpG (.towerPlus _ p)))} {m : W.T}
    (r : RepBy ((Γ A).obj m) X) (t : RepBy ((Γ B).obj m) Y)
    (f : A ⟶ B) (i : W.α) : X.raw i ⟶ Y.raw i :=
  (r.send t ((Γmap f).app m)).raw i

private lemma stamped {C : Context} {W : WX C} (h : W.Header) (p) (i : W.α)
    (u v : Header.Key) (f : h.slotF p u ⟶ h.slotF p v)
    {r} {t} (er : r = h.rep (h.G p) u) (et : t = h.rep (h.G p) v) :
    (h.eval p i).map (h.record (h.G p) u v f) = stamp r t f i := by
  subst r t
  rfl

open Tray

private lemma test (w z : Wrd Unit)
    {f : (tray C B.toSpec w τ).slotF d.p ⟶ (tray C B.toSpec z τ).slotF d.p}
    {a} (h : (tray_solid ..).TraceF (tray_solid ..) f a)
    (g : d.hall w τ ⟶ d.hall z τ) (e : g = a B.x d.n)
    {b : (B.word w τ).finite d.p ⟶ (B.word z τ).finite d.p}
    (r : b = stamp
      (Box.atopF (boxRep C B.toSpec w τ) d.p)
      (Box.atopF (boxRep C B.toSpec z τ) d.p) f B.x) :
    C.R.TestF d.p d.n b
      ((d.beadView w τ).peer (d.beadView z τ) ((Γmap g).app d.zero)) := by
  subst g b
  exact test_traceF (boxRep C B.toSpec w τ) (boxRep C B.toSpec z τ)
    h (RepBy.rel_send ..) B.x d.n

open scoped ObjLinear

theorem test_jet (z : GJet d.p τ) (m : Brume d.p)
    (hz : Vapor.ofG d.p B.lo B.hi τ z = Vapor.of d.p B.lo B.hi τ m) :
    C.R.TestF d.p d.n (B.jet d.p τ z).coeHom (d.wispPeer τ m) := by
  rw [B.jet_eq]
  refine test d τ 1 1 (((H).chamber τ).trace_mist _ z m hz) (d.wisp τ m) rfl ?_
  change (B.indexEval d.p).map ((H).jetVP d.p τ z).coeHom = _
  rw [(H).jetVP_apply]
  exact stamped H d.p B.x ((H).S τ) ((H).S τ) ((H).mist d.p τ z)
    (atop_scalar C B.toSpec τ ((H).G d.p)) (atop_scalar C B.toSpec τ ((H).G d.p))

theorem test_beta (V : Primary) (i : V.obj.ι) :
    C.R.TestF d.p d.n (B.beta V d.p i τ)
      ((d.beadView 1 τ).peer (d.beadView (plus V B.lo) τ)
        ((Γmap (d.watch.beta (d.cuts τ) () B.lo V i)).app d.zero)) := by
  rw [B.beta_eq]
  let j := ((H).ward τ).toHolster
  refine test d τ 1 (plus V B.lo) (f := j.beta () B.lo V d.p i)
    (a := fun x n => (probe% (hub C) d.p x n).sense.beta _ () B.lo V i)
    ⟨_, j.rel_beta () B.lo V d.p i, j.test_betaFi () B.lo V d.p i⟩
    (d.watch.beta (d.cuts τ) () B.lo V i) rfl ?_
  exact stamped H d.p B.x ((H).S τ) ((H).L V τ) ((H).seed V d.p τ i)
    (atop_scalar C B.toSpec τ ((H).G d.p)) (atop_plus C B.toSpec τ ((H).G d.p) V B.lo)

theorem test_jetD (V : Primary) (v : Module.Dual ℚ_[d.p] (V.dR d.p)) (u)
    (r : Vapor.RepRow V B.lo B.hi τ B.hi v u) :
    C.R.TestF d.p d.n ((B.jetD V d.p τ).row v)
      ((d.beadView (plus V B.hi) τ).peer (d.beadView 1 τ)
        ((Γmap (d.watch.waft (.ins (.plus V) () B.hi) none (by simp) (d.moored τ) u)).app d.zero)) := by
  rw [B.jetD_eq]
  refine test d τ (plus V B.hi) 1 (((H).chamber τ).trace_row V _ u v r)
    (d.watch.waft (.ins (.plus V) () B.hi) none (by simp) (d.moored τ) u) rfl ?_
  change (B.indexEval d.p).map (((H).dVP V d.p τ).row v) = _
  rw [(H).dVP_row]
  exact stamped H d.p B.x ((H).D V τ) ((H).S τ) (((H).pos V d.p τ).row v)
    (atop_plus C B.toSpec τ ((H).G d.p) V B.hi) (atop_scalar C B.toSpec τ ((H).G d.p))

theorem test_jetN (V : Primary) (v : V.dR d.p) (u)
    (r : Vapor.RepCol V B.lo B.hi τ B.hi v u) :
    C.R.TestF d.p d.n ((B.jetN V d.p τ).row (Module.Dual.eval ℚ_[d.p] _ v))
      ((d.beadView (minus V B.hi) τ).peer (d.beadView 1 τ)
        ((Γmap (d.watch.waft (.ins (.minus V) () B.hi) none (by simp) (d.moored τ) u)).app d.zero)) := by
  rw [B.jetN_eq]
  refine test d τ (minus V B.hi) 1 (((H).chamber τ).traceNeg_row V _ u v r)
    (d.watch.waft (.ins (.minus V) () B.hi) none (by simp) (d.moored τ) u) rfl ?_
  change (B.indexEval d.p).map (((H).nVP V d.p τ).row (Module.Dual.eval ℚ_[d.p] _ v)) = _
  rw [(H).nVP_row]
  exact stamped H d.p B.x ((H).N V τ) ((H).S τ) (((H).neg V d.p τ).row (Module.Dual.eval ℚ_[d.p] _ v))
    (through_minus B.toSpec τ V B.hi (hub_loose C ((H).G d.p))) (atop_scalar C B.toSpec τ ((H).G d.p))

end Trace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day
