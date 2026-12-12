module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.AffineCharts
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Solutions

/-!
Comparing cap continuations at arithmetic and arch points.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open scoped unitInterval
attribute [local instance] etaleAnFacts

lemma tracks {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] [Module.Finite A B] [ConnectedSpace (PrimeSpectrum A)]
    {x y : A →+* ℂ} (p : Path x y) (u : Sol x B) (v : Sol y B)
    (r : I → B →+* ℂ) (z : r 0 = u.toRingHom) (e : r 1 = v.toRingHom)
    (c : ∀ b, Continuous (fun t => r t b))
    (h : ∀ t a, r t (algebraMap A B a) = p t a) :
    EtalePathAction.sol (sail p) u = v :=
  congrArg (EtalePathAction.read _) ((OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.track_iff pointSeat p ((EtalePathAction.read _).symm u)
    ((EtalePathAction.read _).symm v)).mp
      ⟨fun t => (EtalePathAction.read _).symm ⟨r t,h t⟩, fun b =>
        ⟨c b, RingHom.congr_fun z b, RingHom.congr_fun e b⟩⟩)

variable {E : IntermediateField ℚ ℂ} {P : Plane E} {p : Port P} {d : ℕ+}
  {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

abbrev shoalBase (o : p.O d →+* ℂ) := o.comp (p.α d)
abbrev shoalCap (o : p.O d →+* ℂ) := o.comp (p.o d)

/-- At an open root-chart point, options. -/
abbrev CoverCosts (F : MarkedSystems.Torsor P.A G) (o : p.O d →+* ℂ) :=
  Sol o (p.T d F)

def live {o : p.O d →+* ℂ} : CoverCosts F o ≃ Sol (shoalBase o) F :=
  Sol.tensorEquiv

variable {o n : p.O d →+* ℂ} (c : p.Cap d F)

def bud : CoverCosts F o ≃ Sol (shoalCap o) c.J :=
  Equiv.ofBijective _ (c.bijective_restrict o)

lemma shoal_at (o : p.O d →+* ℂ) {φ : Move} {s u : ℂ}
    (k : ∀ a, shoalCap o (p.k d a) = field φ a)
    (hs : shoalCap o (p.s d) = s)
    (hu : shoalCap o (p.u d) = u) :
    At φ s (p.c + u ^ (d:ℕ)) (shoalBase o) := by
  refine ⟨fun a => by rw [RingHom.comp_apply,p.α_k]; exact k a,
    by rw [RingHom.comp_apply,p.α_s]; exact hs,?_⟩
  rw [RingHom.comp_apply,p.α_w]
  simp [←hu,p.map_c]

section
variable [ConnectedSpace (PrimeSpectrum (p.O d))]

lemma live_tr (q : Route o n) (x : CoverCosts F o) :
    live (EtalePathAction.sol q x) = EtalePathAction.sol (send (p.α d) rfl rfl q) (live x) := by
  refine Sol.ext (RingHom.congr_fun (EtalePathAction.natural (p.α d)
    (seat _ rfl) (seat _ rfl) (p.take d F) ?_ q (live x) x rfl).symm)
  exact RingHom.ext (fun a => p.take_map a)

variable [ConnectedSpace (PrimeSpectrum (p.B d))]

lemma bud_tr (q : Route o n) (x : CoverCosts F o) :
    bud c (EtalePathAction.sol q x) = EtalePathAction.sol (send (p.o d) rfl rfl q) (bud c x) := by
  refine Sol.ext (RingHom.congr_fun (EtalePathAction.natural (p.o d)
    (seat _ rfl) (seat _ rfl) c.j ?_ q (bud c x) x rfl).symm)
  exact (IsScalarTower.algebraMap_eq _ c.J _).symm.trans (IsScalarTower.algebraMap_eq ..)
end

/-- For ordinary port. The cap fiber at hub can be chosen to target any live mark. -/
lemma hub_hit (plain : p.cusp = false) :
    ∃ o : p.O d →+* ℂ, shoalCap o = p.hub d (algebraMap E ℂ) ∧
      At (.id ℂ) 0 p.c (shoalBase o) := by
  let g := p.hub d (algebraMap E ℂ)
  have inv : IsUnit (g (p.key d)) := by simp [Port.key,plain]
  let o : p.O d →+* ℂ := IsLocalization.Away.lift _ inv
  have go : shoalCap o = g := RingHom.ext (IsLocalization.Away.lift_eq _ inv)
  refine ⟨o,go,?_⟩
  simpa only [zero_pow d.pos.ne', add_zero] using
    shoal_at (φ:=.id ℂ) (s:=0) (u:=0) o
      (by rw [go]; intro _; exact p.pt_k ..) (by rw [go]; exact p.pt_s ..)
      (by rw [go]; exact p.pt_u ..)

lemma ordinary_wake (plain : p.cusp = false) (b : CoverCosts F o)
    (φ : Move) {s z : I → ℂ} {y}
    (w : Port.Wake c (field φ) (φ.comp (bud c b).toRingHom) s z y) :
    ∃ r : I → Frame F,
      r 0 = φ.comp (live b).toRingHom ∧ r 1 = y ∧
      Continuous r ∧ ∀ t, At φ (s t) p.c ((r t).comp (algebraMap P.A _)) := by
  obtain ⟨g,a,gy,A,B,h,k,S,U⟩ := w
  let e : p.T d F →+* c.J := c.extend (.id _) (by simp [Port.key,plain])
  let r (t) := (a t).comp e

  have eq t x : r t (c.j x) = a t x := congrArg (a t) (c.extend_j ..)
  have l : r 0 = φ.comp b.toRingHom := c.ext fun x => by rw [eq,A]; rfl
  have f : r 1 = g := c.ext fun x => by rw [eq,B]; rfl
  refine ⟨fun t => (r t).comp (p.take d F), by dsimp only; rw [l]; rfl, by dsimp only; rw [f,gy],
    continuous_points.mpr fun _ => h _, fun t => ?_⟩
  let q := (r t).comp (algebraMap (p.O d) _)
  dsimp only
  rw [show ((r t).comp (p.take d F)).comp (algebraMap P.A _) = shoalBase q from
    RingHom.ext (fun x => congrArg (r t) (p.take_map x))]
  have d' x : shoalCap q x = a t (c.a x) := by
    change r t (algebraMap _ _ (algebraMap _ (p.O d) x)) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply _ c.J _]
    exact eq ..
  simpa only [zero_pow d.pos.ne',add_zero] using shoal_at (φ:=φ) (s:=s t) (u:=0) q
    (fun x => (d' _).trans (k ..)) ((d' _).trans (S t)) (by rw [d',U,plain]; rfl)

lemma cusp_wake [ConnectedSpace (PrimeSpectrum (p.B d))]
    (cusp : p.cusp) {x : p.B d →+* ℂ}
    (pt : Sol x c.J) (path : Path x (shoalCap o)) {emb : E →+* ℂ} {s z : I → ℂ}
    (k : ∀ t a, path t (p.k d a) = emb a)
    (S : ∀ t, path t (p.s d) = s t) (U : ∀ t, path t (p.u d) = z t) {f}
    (w : Port.Wake c emb pt.toRingHom s z f) (x' : CoverCosts F o)
    (eq : EtalePathAction.sol (sail path) pt = bud c x') :
    f = (live x').toRingHom := by
  obtain ⟨g,a,rfl,A,B,h,k',S',U'⟩ := w
  have b (t) : (a t).comp c.a = path t :=
    p.ext_B d (fun x => (k' t x).trans (k t x).symm) ((S' t).trans (S t).symm)
      ((U' t).trans (by rw [ite_eq_left cusp,U]))
  let v : Sol (shoalCap o) c.J :=
    ⟨a 1,RingHom.congr_fun ((b 1).trans path.target)⟩
  have eqv := tracks path pt v a A rfl h (fun t => RingHom.congr_fun (b t))
  have r : x'.toRingHom = g :=
    c.ext (fun x => (DFunLike.congr_fun (eq.symm.trans eqv) x).trans (RingHom.congr_fun B x))
  rw [← r]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
