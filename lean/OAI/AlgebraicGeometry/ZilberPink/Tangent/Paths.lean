module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Route
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Interface for tangential transport on paths
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped unitInterval

/-- Smooth pair (with parameter) and map into its boundary.
All affines; many uses are with SampleSpaces. -/
structure Edge (R W : Type) [CommRing R] [CommRing W] where
  A : Type
  [ring : CommRing A]
  [rat : Algebra ℚ A]
  t : A
  base : A →+* R
  loc : A →+* W
  smooth : (Polynomial.eval₂RingHom (algebraMap ℚ A) t).Smooth
  zero : base t = 0
  away : letI := loc.toAlgebra; IsLocalization.Away t W
  conn : ConnectedSpace (PrimeSpectrum W)

attribute [instance] Edge.ring Edge.rat

@[ext]
structure Ray (A : Type) [CommRing A] where
  point : I → A →+* ℂ
  z : I → ℂ

def Ray.turn {A : Type} [CommRing A] (a : Ray A) (k : ℤ) : Ray A :=
  { a with z i := a.z i + k }

lemma q_int (k : ℤ) : Puiseux.q k = 1 := by
  rw [Puiseux.q,mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I _

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']

namespace Edge
variable (E : Edge R W)

section
variable
  {x y z : R →+* ℂ} {u v w : W →+* ℂ} {a b c : Ray E.A}

structure Runs (a : Ray E.A) (x : R →+* ℂ) (u : W →+* ℂ) : Prop where
  start : a.point 0 = x.comp E.base
  finish : a.point 1 = u.comp E.loc
  cont : Continuous a.point
  arg : ContinuousOn a.z {i | a.point i E.t ≠ 0}
  exp (i) (hi : a.point i E.t ≠ 0) : Puiseux.q (a.z i) = a.point i E.t

structure Family {S : Type} [TopologicalSpace S] (ray : S → Ray E.A) : Prop where
  cont : Continuous (fun p : S × I => (ray p.1).point p.2)
  arg : ContinuousOn (fun p : S × I => (ray p.1).z p.2)
    {p | (ray p.1).point p.2 E.t ≠ 0}

/-- Squares of pairs. Exponent is 1 for ordinary coordinate-preserving squares. -/
structure Square (E' : Edge R' W') where
  ambient : E'.A →+* E.A
  face : R' →+* R
  openMap : W' →+* W
  e : ℕ := 1
  pos : 0 < e
  power : ambient E'.t = E.t ^ e
  onFace : face.comp E'.base = E.base.comp ambient
  onOpen : openMap.comp E'.loc = E.loc.comp ambient

variable {E}
structure Square.Sends {E' : Edge R' W'} (f : E.Square E')
    (a : Ray E.A) (a' : Ray E'.A) : Prop where
  point (i : I) : (a.point i).comp f.ambient = a'.point i
  arg (i) (hi : a.point i E.t ≠ 0) : a'.z i = a.z i * f.e

def Runs.path (h : E.Runs a x u) : Path (x.comp E.base) (u.comp E.loc) :=
  ⟨⟨_,h.cont⟩,h.start,h.finish⟩

lemma Runs.turn (h : E.Runs a x u) (k : ℤ) :
    E.Runs (a.turn k) x u where
  start := h.start
  finish := h.finish
  cont := h.cont
  arg := h.arg.add continuousOn_const
  exp i hi := by
    change Puiseux.q (a.z i + k) = _
    rw [Puiseux.q_add,q_int,mul_one]; exact h.exp i hi

lemma Family.comp {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {r : S → Ray E.A} (h : E.Family r) {f : T → S} (hf : Continuous f) :
    E.Family (fun t => r (f t)) :=
  let hc : Continuous (fun p : T × I => (f p.1, p.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  ⟨h.cont.comp hc,h.arg.comp hc.continuousOn (fun _ hi => hi)⟩

lemma Runs.family {S : Type} [TopologicalSpace S] (h : E.Runs a x u) :
    E.Family (fun _ : S => a) :=
  ⟨h.cont.comp continuous_snd,h.arg.comp continuous_snd.continuousOn (fun _ hi => hi)⟩

end

structure Flow where
  up {x y u v a b} (h : E.Runs a x u) (k : E.Runs b y v) : Route x y → Route u v
  cont {x y u v a b} (h : E.Runs a x u) (k : E.Runs b y v) :
    Continuous (up h k)
  trans {x y z u v w a b c} (h : E.Runs a x u) (k : E.Runs b y v) (l : E.Runs c z w)
      (p : Route x y) (q : Route y z) :
    up h l (p.trans q) = (up h k p).trans (up k l q)

  sails {x y u v a b} (h : E.Runs a x u) (k : E.Runs b y v)
      (p : Path x y) (q : Path u v)
      (r : I → Ray E.A) (h0 : r 0 = a) (h1 : r 1 = b)
      (runs : ∀ i, E.Runs (r i) (p i) (q i))
      (fam : E.Family r) :
    up h k (sail p) = sail q
  loc {x y u v a b} (h : E.Runs a x u) (k : E.Runs b y v)
      (p : Route x y) :
    send E.loc rfl rfl (up h k p) =
      (sail h.path).symm.trans ((send E.base rfl rfl p).trans (sail k.path))

end Edge

structure System where
  flow {R W : Type} [CommRing R] [CommRing W] (E : Edge R W) : E.Flow
  natural {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
    {E : Edge R W} {E' : Edge R' W'}
    (f : E.Square E')
    {x y u v a b x' y' u' v' a' b'}
    (h : E.Runs a x u) (k : E.Runs b y v)
    (h' : E'.Runs a' x' u') (k' : E'.Runs b' y' v')
    (i : x.comp f.face = x') (j : y.comp f.face = y')
    (s : u.comp f.openMap = u') (t : v.comp f.openMap = v')
    (ha : f.Sends a a') (hb : f.Sends b b') (p : Route x y) :
    send f.openMap s t ((flow E).up h k p) = (flow E').up h' k' (send f.face i j p)

/-- Interface proposition (to be discharged); existence of the system
of tangential lifts. -/
class Current : Prop where
  exists_system : Nonempty System

variable [Current]
def Current.run : System := Classical.choice Current.exists_system

open Current
namespace Edge

variable (E : Edge R W)
  {x y z : R →+* ℂ} {u v w : W →+* ℂ} {a b c : Ray E.A}

/-- Lift a boundary path to a path between punctured points, by
tangential transport. -/
def up (h : E.Runs a x u) (k : E.Runs b y v) : Route x y → Route u v :=
  (run.flow E).up h k

lemma continuous_up (h : E.Runs a x u) (k : E.Runs b y v) :
    Continuous (E.up h k) :=
  (run.flow E).cont h k

lemma up_trans (h : E.Runs a x u) (k : E.Runs b y v) (l : E.Runs c z w)
    (p : Route x y) (q : Route y z) :
    E.up h l (p.trans q) = (E.up h k p).trans (E.up k l q) :=
  (run.flow E).trans h k l p q

lemma up_sail (h : E.Runs a x u) (k : E.Runs b y v)
      (p : Path x y) (q : Path u v)
      (r : I → Ray E.A) (h0 : r 0 = a) (h1 : r 1 = b)
      (runs : ∀ i, E.Runs (r i) (p i) (q i))
      (fam : E.Family r) :
    E.up h k (sail p) = sail q :=
  (run.flow E).sails h k p q r h0 h1 runs fam

lemma loc_up (h : E.Runs a x u) (k : E.Runs b y v)
      (p : Route x y) :
    send E.loc rfl rfl (E.up h k p) =
      (sail h.path).symm.trans ((send E.base rfl rfl p).trans (sail k.path)) :=
  (run.flow E).loc h k p

open Site.FPath

lemma up_refl (h : E.Runs a x u) :
    E.up h h (.refl _) = .refl _ := by
  rw [← sail_refl x, ← sail_refl u]
  exact E.up_sail h h _ _ (fun _ => a) rfl rfl (fun _ => h) h.family

lemma up_symm (h : E.Runs a x u) (k : E.Runs b y v) (p : Route x y) :
    E.up k h p.symm = (E.up h k p).symm := by
  apply trans_injective (E.up h k p)
  rw [← up_trans, trans_symm, up_refl, trans_symm]

variable {E}

lemma Square.send_up {E' : Edge R' W'}
    (f : E.Square E')
    {x' y' u' v' a' b'}
    (h : E.Runs a x u) (k : E.Runs b y v)
    (h' : E'.Runs a' x' u') (k' : E'.Runs b' y' v')
    (i : x.comp f.face = x') (j : y.comp f.face = y')
    (s : u.comp f.openMap = u') (t : v.comp f.openMap = v')
    (ha : f.Sends a a') (hb : f.Sends b b') (p : Route x y) :
    send f.openMap s t (E.up h k p) = E'.up h' k' (send f.face i j p) :=
  run.natural f h k h' k' i j s t ha hb p

variable (E)

/-- The “inertia” route at a ray. To identify as going around one turn,
use `up_sail` with a ray rotating one turn. -/
def inertia (h : E.Runs a x u) : Route u u :=
  E.up h (h.turn 1) (.refl _)

end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
