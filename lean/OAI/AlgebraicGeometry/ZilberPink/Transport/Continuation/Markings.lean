module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ChartConditions
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Tags
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrderProof
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Solutions

/-!
Markings on the chart, via finite transport (cf *Arithmetic estimates* Tags/TorsorFrame).
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open HodgeBounds.PuiseuxBounds
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}

abbrev spool (L : TensorBand) : GL L.n ℤ_[2] →* High L :=
  ArithmeticSystem.toDigitRing (L.R.len+1)

def Match (m : PlaneChart O E) (y : m.P.A →+* ℂ) (x : O.Mark) : Prop :=
  ∀ j, y.comp (m.map j) = O.loc x j

variable {y z : m.P.A →+* ℂ} {x x' : O.Mark}

def Match.route (h : Match m y x) (k : Match m z x') (p : Route y z) : O.Route x x' :=
  fun j => send _ (h j) (k j) p

def Walkable (m : PlaneChart O E) (φ : Move) : Prop :=
  ∀ {y s w}, At φ s w y → ∀ j (a : (O.t j).E), y (m.map j (algebraMap _ _ a)) = a

def go (V : TensorPresentation O L.n) {F : MarkedSystems.Torsor m.P.A (High L)}
    (i : Match m y x) (j : Match m z x') (p : Route y z) (u : Sol y F) :=
  F.pushSol (spool L (V.tr (i.route j p))) (EtalePathAction.sol p u)

structure Kit (m : PlaneChart O E) (V : TensorPresentation O L.n) where
  F : MarkedSystems.Torsor m.P.A (High L)
  reduces : ∃ low : MarkedSystems.Torsor m.P.A (ReturnEstimates L), Reduces 2 F low
  β {v a} : Match m v a → Sol v F
  ridesGo {v w a b} (h : Match m v a) (k : Match m w b) (p : Route v w) :
    go V h k p (β h) = β k

def Walkable.point (g : Walkable m φ) {s w} (a : At φ s w y) (j) : (O.U j).Pt :=
  ⟨y.comp (m.map j),g a j⟩

lemma Walkable.matches (g : Walkable m φ) {s w} (a : At φ s w y) : ∃ x, Match m y x := by
  choose x e using fun j => (O.U j).mark_properties.2.1 (g.point a j)
  exact ⟨x,fun j => congrArg Sol.toRingHom (e j).symm⟩

private lemma loop_tag {H : MarkedSystems.Hall} {G : Type} [Group G] {f : H.Anchor →* G} (t : Tagged f)
    (p : H.Anchor) : t.T.pushSol (f p) (Hall.Route.sol p (t.e 1)) = t.e 1 := by
  rw [t.move,mul_one]
  exact (t.right ..).trans (congrArg _ (mul_inv_cancel _))

variable {w : m.P.A →+* ℂ} {x'' : O.Mark}

private lemma series (V : TensorPresentation O L.n)
    (i : Match m y x) (j : Match m z x') (k : Match m w x'') (p q) :
    V.tr (i.route k (p.trans q)) = V.tr (j.route k q) * V.tr (i.route j p) := by
  rw [← V.tr_then]
  exact congrArg V.tr (funext fun n => send_trans _ _ (j n) _ _ _)

private lemma go_trans (V : TensorPresentation O L.n) {F : MarkedSystems.Torsor m.P.A (High L)}
    (i : Match m y x) (j : Match m z x') (k : Match m w x'') (p q) (u : Sol y F) :
    go V i k (p.trans q) u = go V j k q (go V i j p u) := by
  unfold go
  rw [series V i j k, map_mul, F.pushSol_mul, EtalePathAction.sol_trans, Equiv.trans_apply]
  unfold Torsor.pushSol
  rw [EtalePathAction.sol_comp]

private lemma via_cancel {S : OAI.NumberTheory.Transcendence.Site} {a b : S.pt} (p q : S.FPath a b) :
    p = (p.trans q.symm).trans q := by simp [Site.FPath.trans_assoc]

private lemma absorb (V : TensorPresentation O L.n) {F : MarkedSystems.Torsor m.P.A (High L)}
    (h : Match m y x) (i : Match m z x') (u : Sol y F)
    (loop : ∀ p, go V h h p u = u) (p q : Route y z) :
    go V h i p u = go V h i q u := by
  exact (congrArg (fun r => go V h i r u) (via_cancel p q)).trans
    ((go_trans V h h i _ _ _).trans (congrArg (go V h i q) (loop _)))

private lemma finish {b : m.P.A →+* ℂ} (h : Match m b x)
    (F : MarkedSystems.Torsor m.P.A (High L))
    (red : ∃ low : MarkedSystems.Torsor m.P.A (ReturnEstimates L), Reduces 2 F low)
    (u₀ : Sol b F) (loop : ∀ p, F.pushSol (spool L (V.tr (h.route h p))) (EtalePathAction.sol p u₀) = u₀) :
    Nonempty (Kit m V) := by
  have loop (p) : go V h h p u₀ = u₀ := loop p
  let path (y : m.P.A →+* ℂ) : Route b y := (EtSite.path_nonempty ..).some
  refine ⟨⟨F, red, fun i => go V h i (path _) u₀, ?_⟩⟩
  intro v w _ _ i j p
  exact (go_trans V h i j (path _) p u₀).symm.trans (absorb V h j u₀ loop _ _)

private def Acquires (L : TensorBand) {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    (b : R →+* ℂ) : Prop :=
  ∀ act : Route b b →* GL L.n ℤ_[2], Continuous act →
    ∃ (F : MarkedSystems.Torsor R (High L)) (u : Sol b F),
      (∃ low : MarkedSystems.Torsor R (ReturnEstimates L), Reduces 2 F low) ∧
      ∀ p, F.pushSol (spool L (act p)) (EtalePathAction.sol p u) = u

private lemma acquire (L : TensorBand) (H : MarkedSystems.Hall) : Acquires L (H.loc H.zero).toRingHom := by
  intro act c
  change H.Anchor →* _ at act
  let tag (n : ℕ) : Tagged ((ArithmeticSystem.toDigitRing n).comp act) :=
    (Tagged.nonempty ((ArithmeticSystem.locallyConstant_toSpool _).comp_continuous c)).some
  let t := tag (L.R.len+1)
  refine ⟨t.T,t.e 1,?_,loop_tag t⟩
  have l : 1 ≤ L.R.len+1 := Nat.succ_pos _
  have d := DipFacts.of_prerequisites
  exact ⟨(tag 1).T,Dip.drop _ l, d.surj _ _, d.group _ zero_lt_one _, ⟨(t.map (tag 1) (Dip.drop _ l)
    (fun p => ArithmeticSystem.toSpool_low l (act p))).choose⟩⟩

private lemma family {T I : Type*} {Y : I → Type*} [TopologicalSpace T]
    [∀ i, TopologicalSpace (Y i)] (f : ∀ i, T → Y i) (h : ∀ i, Continuous (f i)) :
    Continuous (fun t i => f i t) := continuous_pi h

private lemma cont (i : Match m y x) (j : Match m z x') : Continuous (i.route j) :=
  family (fun a => send _ (i a) (j a)) (fun _ => continuous_send _ _ _)

private lemma acq {b : m.P.A →+* ℂ} (h : Match m b x) (a : Acquires L b) :
    Nonempty (Kit m V) := by
  let act : Route b b →* GL L.n ℤ_[2] :=
    MonoidHom.mk' (fun p => V.tr (h.route h p)) (fun _ _ => series V h h h ..)
  have c : Continuous act := V.continuous_tr.comp (cont h h)
  obtain ⟨F,u,r,e⟩ := a act c
  exact finish h F r u e

lemma Kit.exists [FiniteDimensional ℚ E] (g : Walkable m (.id _)) (V : TensorPresentation O L.n) :
    Nonempty (Kit m V) := by
  let H := m.P.H
  let b := H.loc H.zero
  obtain ⟨x,h⟩ := g.matches (y:=b.toRingHom) ⟨b.commutes,rfl,rfl⟩
  exact acq h (acquire L H)

lemma Kit.rides (K : Kit m V) (i : Match m y x) (j : Match m z x') (p : Route y z) :
    K.F.pushSol (spool L (V.tr (i.route j p))) (EtalePathAction.sol p (K.β i)) = K.β j :=
  K.ridesGo i j p

variable (K : Kit m V)

lemma Kit.sail (r : Path y z) (s : Path x x') (i : Match m y x) (j : Match m z x')
    (h : ∀ t, Match m (r t) (s t)) :
    EtalePathAction.sol (sail r) (K.β i) = K.β j := by
  have d := K.rides i j (Tangent.sail r)
  rw [V.tr_sail, map_one,K.F.pushSol_one] at d
  · exact d
  intro n
  let p := s.map (continuous_apply n)
  refine ⟨⟦p⟧, ?_⟩
  refine Eq.trans ?_ (sail_forget (O.U n) (p.map (O.U n).loc.continuous))
  exact send_sail _ (i n) (j n) _ _ (fun t => h t n)

attribute [local instance] etaleAnFacts

-- Adapting *Arithmetic estimates* Shipping.
lemma Kit.continuous {T : Type} [TopologicalSpace T] [LocallyPathConnectedSpace T]
    {y : T → (m.P.A →+* ℂ)} {x : T → O.Mark} (cy : Continuous y) (cx : Continuous x)
    (h : ∀ t, Match m (y t) (x t)) (b : K.F) :
    Continuous (fun t => K.β (h t) b) := by
  refine OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.track_cont (pointSeat.comp ⟨y,cy⟩)
    (fun t => (EtalePathAction.read _).symm (K.β (h t))) ?_ b
  intro t u p
  induction p using Quotient.inductionOn with | _ p =>
  erw [← Arch.path_map]
  exact congrArg (EtalePathAction.read _).symm (K.sail (p.map cy) (p.map cx) _ _ (fun _ => h _))

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
