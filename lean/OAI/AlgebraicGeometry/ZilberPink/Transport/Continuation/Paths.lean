module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.EndpointData

/-!
Trails, the interpolated Flights.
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
def trail (O : VariationTuple) (φ : Move) (s h : ℂ) (j : O.J) (u : I) :=
  sweep O φ (radial s u) (radial h u) j

lemma trail_zero (j s h) :
    trail O φ s h j 0 = φ ∘ (O.a j).b := by
  funext i; simp [trail,sweep,radial]

lemma trail_one (j s h) :
    trail O φ s h j 1 = sweep O φ s h j := by
  simp [trail,radial]

lemma trail_line (j s) :
    trail O φ s 0 j = (O.a j).line φ s := by
  funext u i; simp [trail,sweep,radial, Arc.line]

lemma trail_cont {T : Type} [TopologicalSpace T] {h : T → ℂ} {u : T → I}
    (hc : Continuous h) (uc : Continuous u) (j s) :
    Continuous (fun t => trail O φ s (h t) j (u t)) := by
  unfold trail sweep radial
  fun_prop

def base (O : VariationTuple) (j) := (O.a j).base.toRingHom

def tip (O : VariationTuple) (φ : Move) (s τ h : ℂ) (j) :=
  splice (sweep O φ s h j) (Puiseux.q τ)

structure Trail (φ : Move) (s τ h : ℂ) (x : O.Mark) : Prop where
  clear (j) : (O.B j).Clear (trail O φ s h j) τ

  fixed (j) (a : (O.t j).E) : φ a = a
  tip_eq (j) : (O.B j).z (x j) = tip O φ s τ h j

variable {s τ h h' : ℂ} {x y : O.Mark}

namespace Trail

def ray (t : Trail φ s τ h x) (j) :=
  (O.B j).ray _ _ (t.clear j)

lemma runs (t : Trail φ s τ h x) (j) :
    (O.B j).edge.Runs (t.ray j) (φ.comp (base O j)) (O.loc x j) := by
  let d : (O.B j).D.Pt :=
    ⟨φ.comp (base O j), fun a => (congrArg φ ((O.a j).base.commutes a)).trans (t.fixed j a)⟩
  refine (O.B j).runs_ray _ _ (t.clear j) (trail_cont continuous_const continuous_id j s)
    d ((O.U j).loc (x j)) ?_ ?_
  · rw [trail_zero]; rfl
  · rw [trail_one]; exact t.tip_eq j

variable [Current]

def route (t : Trail φ s τ h x) : O.Route O.home x :=
  fun j => (O.B j).edge.up (O.a j).runs (t.runs j) (via φ rfl)

/-- Constancy on marked sweeps. -/
lemma constant {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (V : TensorPresentation O L.n)
    {h : T → ℂ} {x : T → O.Mark}
    (hc : Continuous h) (xc : Continuous x)
    (t : ∀ a, Trail φ s τ (h a) (x a)) (a b : T) :
    V.tr (t b).route = V.tr (t a).route := by
  let u : O.Route (x a) (x b) :=
    fun j => (O.B j).edge.up ((t a).runs j) ((t b).runs j) (.refl _)
  have e : (t b).route = (t a).route.then u := by
    funext j
    refine Eq.trans ?_ ((O.B j).edge.up_trans (O.a j).runs ((t a).runs j) ((t b).runs j)
      (via φ rfl) (.refl _))
    rw [Site.FPath.trans_refl]; rfl
  rw [e, V.tr_then,V.tr_sail,one_mul]
  let p := PathConnectedSpace.somePath a b
  intro j
  let q := (p.map xc).map (continuous_apply j)
  refine ⟨⟦q⟧, Eq.trans ?_ (sail_forget _ (q.map (O.U j).loc.continuous))⟩
  dsimp only [u]
  rw [← sail_refl]
  exact (O.B j).edge.up_sail _ _ _ _ (fun i => (t (p i)).ray j)
    (by rw [p.source]) (by rw [p.target]) (fun i => (t _).runs j)
    ((O.B j).family_ray _ _ _ (trail_cont (hc.comp (p.continuous.comp continuous_fst)) continuous_snd j s)
      continuous_const)

end Trail

lemma direct (f : O.RayLift φ s τ) : Trail φ s τ 0 f.mark where
  clear j := by rw [trail_line]; exact (f j).clear
  fixed j a := by
    refine (congrArg φ ((O.a j).base.commutes a).symm).trans ?_
    exact (RingHom.congr_fun (f j).via _).trans ((f j).x.commutes a)
  tip_eq j := by
    rw [tip,← trail_one,trail_line]
    exact (f j).coord

private lemma aux [Current] {R W : Type} [CommRing R] [CommRing W] (E : Edge R W)
    {a b c x y z u v} (h : E.Runs a x u) (k : E.Runs b y v) (l : E.Runs c z v)
    (i : φ.comp x = y) (j : φ.comp x = z) (e : b = c) :
    E.up h k (via φ i) = E.up h l (via φ j) := by
  subst y z c
  rfl

lemma direct_route [Current] (f : O.RayLift φ s τ) :
    (direct f).route = f.route := by
  funext j
  refine aux _ (O.a j).runs ((direct f).runs j) (f j).runs rfl (f j).via ?_
  unfold Trail.ray Arc.RayLift.ray
  simp only [trail_line]

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
