module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.DeckChange
import all OAI.NumberTheory.Transcendence.Geo.An.Etale

/-!
Upper and lower sky. Sheet uses Sp.exists_lift as in LocalStep.RayLift.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open Exterior CompositeHeights
open scoped Matrix.Norms.L2Operator
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}

variable {c : ℕ} {s w : ℂ} {R : FourierArray m V c}

lemma ChartBranch.sheet {N : ℕ} (co : ChartBranch m φ s N)
    (R : FourierArray m V c) {f : ℂ → ℂ} {z}
    (ok : f z ∈ AnalyticChart m.P φ s) (a : AnalyticAt ℂ f z) :
    ∃ y : ℂ → Frame R.F, ∀ᶠ t in 𝓝 z,
      Plane.Lit (field φ) s (f t) (y t) ∧ ∀ i, AnalyticAt ℂ (fun u => y u i) t := by
  have e := a.continuousAt.eventually ((AnalyticChart m.P φ s).isOpen.mem_nhds ok)
  obtain ⟨b,hb⟩ := At.exists (P:=m.P) (φ:=φ) (s:=s) (w:=f z) ok
  have : Nonempty (m.P.A →+* ℂ) := ⟨b⟩
  obtain ⟨x,ex⟩ : ∃ x : ℂ → m.P.A →+* ℂ, ∀ᶠ t in 𝓝 z, At φ s (f t) (x t) :=
    ⟨fun t => Classical.epsilon (At φ s (f t)),e.mono fun _ h => Classical.epsilon_spec (At.exists h)⟩
  obtain ⟨u,i⟩ := Walkable.matches co.walkable ex.self_of_nhds
  have h : Analytic.RegAt .hol (fun t => ⇑(x t)) z := by
    refine Analytic.regAt_pi'.mpr ?_
    filter_upwards [a.eventually_analyticAt,ex.eventually_nhds] with t at' ht r
    exact Analytic.holAt_iff.mpr (At.analytic ht analyticAt_const at' r)
  have k : (R.frame i).comp (algebraMap m.P.A _) = x z := RingHom.ext (R.β i).commutes
  obtain ⟨y,h,-,j⟩ := _root_.AlgebraicGeometry.Sp.exists_lift h
    (RingHom.smooth_algebraMap.mpr (by infer_instance)) k
  refine ⟨y,?_⟩
  filter_upwards [ex,h.eventually,j] with t ht a b
  rw [← b] at ht
  exact ⟨⟨ht.field,ht.s_value,ht.w_value⟩,fun _ => (a.apply _).analyticAt⟩

private lemma field_nbhd (B : BlaschkeData) {a} (h : a ∈ B.holes) :
    B.field ∈ 𝓝[≠] a := by
  have v := Metric.isOpen_ball.mem_nhds (B.small a h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds v,
    show (B.holes : Set ℂ)ᶜ ∈ 𝓝[≠] a from nhdsNE_le_cofinite a (by simp)] with z hz n
  exact ⟨Metric.ball_subset_closedBall hz,n⟩

structure SheetSection (B : BlaschkeData) (φ : Move) (s : ℂ) (m : PlaneChart O E) : Prop where
  nz (z) : z ∈ B.field → z ≠ 0
  observe (z) : z ∈ B.field → B.cp / z ∈ AnalyticChart m.P φ s

variable {B : BlaschkeData} {x : Frame R.F} {N : ℕ}

def turnstile (R : FourierArray m V c) (x : Frame R.F) (r : Bool → MatrixFamily L) (y : Frame R.F) :=
  dbl (fun rev => wrap R x (r rev) y)

lemma turnstile_an (x : Frame R.F) (r : Bool → MatrixFamily L) {y : ℂ → Frame R.F}
    {a} (h : ∀ t, AnalyticAt ℂ (fun z => y z t) a) (b l i d) :
    AnalyticAt ℂ (fun z => way b (turnstile R x r (y z) l i d)) a := by
  have k rev : AnalyticAt ℂ (fun z => wrap R x (r rev) (y z) l i d) a :=
    have c : ∀ t, AnalyticAt ℂ (fun _ => x t) a := fun _ => analyticAt_const
    ((R.reliable.hol c h l i d).mul analyticAt_const).mul (R.reliable.hol h c l i d)
  exact double_an (k false) (k true) b

lemma turnstile_deck [FiniteDimensional ℚ E]
    (hx : Plane.Lit (field φ) s 1 x)
    {y y' : Frame R.F} (hy : Plane.Lit (field φ) s w y) (hy' : Plane.Lit (field φ) s w y')
    (r : Bool → MatrixFamily L) (b l i d) :
    ∃ p : Equiv.Perm (L.row l i),
      (HodgeBounds.AnnularComparison.pm ℂ (HodgeBounds.AnnularComparison.Rect.turn p)).val * way b (turnstile R x r y l i d) =
      way b (turnstile R x r y' l i d) * (HodgeBounds.AnnularComparison.pm ℂ (HodgeBounds.AnnularComparison.Rect.turn p)).val := by
  have := Port.plainCountable m.P
  obtain ⟨u,rfl⟩ := (R.F.unique_push _ _ (hy.base hy')).exists
  have a rev := wrap_move R hx hy 1 u (r rev)
  simp only [Torsor.push_one,coat_plain] at a
  exact coat_deck u a b l i d

lemma turnstile_pole
    (o : SheetSection B φ s m) (hx : Plane.Lit (field φ) s 1 x) (r : Bool → MatrixFamily L) :
    ∃ W : ℕ, ∀ a ∈ B.holes, ∀ y : ℂ → Frame R.F,
      (∀ z ∈ B.field, Plane.Lit (field φ) s (B.cp / z) (y z)) →
      ∀ b l i d, Clean a (6*c*d + W) (fun z => way b (turnstile R x r (y z) l i d)) := by
  choose k hk using fun a => R.reliable.pole hx B.cp a (o.nz _ B.cp_mem)
  refine ⟨6*B.holes.sup k + 3, fun a ha y hy b l i d => ?_⟩
  obtain ⟨f,g⟩ := hk a y (mem_of_superset (field_nbhd B ha) hy) l i d
  have e rev : Clean a _ (fun z => wrap R x (r rev) (y z) l i d) :=
    ((clean_of_clears f).mul (Clean.const Nat.zero_lt_one (r rev l i d))).mul (clean_of_clears g)
  exact ((e false).double (e true) (by omega) b).mono (by
    have := Finset.le_sup (f:=k) ha
    rw [mul_assoc]; omega)

lemma sky [FiniteDimensional ℚ E]
    (co : ChartBranch m φ s N) (o : SheetSection B φ s m)
    (hx : Plane.Lit (field φ) s 1 x)
    (r : Bool → MatrixFamily L) (rim : Circle → L.MetricVelocity)
    (bound : ∀ θ, ∃ y : Frame R.F,
      Plane.Lit (field φ) s (B.cp / (B.halo.turn θ : ℂ)) y ∧
      rim θ = twins (fun rev => wrap R x (r rev) y)) :
    ∃ W, ∀ l i d,
      Sky B (L.row l i) (L.row l i) (Bool × Fin d) (6*c*d + W)
        (dbl r l i d).val (fun θ => rim θ l i d) := by
  obtain ⟨W,k⟩ := turnstile_pole o hx r
  refine ⟨W,fun l i d => ?_⟩
  let Q (b : Bool) : Orbit B (L.row l i) (L.row l i) (Bool × Fin d) := {
    power := 6*c*d + W
    gate := fun z u => ∃ y : Frame R.F, Plane.Lit (field φ) s (B.cp / z) y ∧
      u = way b (turnstile R x r y l i d)
    unit := by
      rintro _ _ _ ⟨_,_,rfl⟩; exact Units.isUnit _
    deck := by
      rintro _ _ _ _ ⟨y,h,rfl⟩ ⟨v,g,rfl⟩; exact turnstile_deck hx h g ..
    sheet := by
      intro z hz
      obtain ⟨y,hy⟩ := co.sheet R (f := (B.cp / ·)) (o.observe z hz)
        (analyticAt_const.div analyticAt_id (o.nz z hz))
      refine ⟨fun z => way b (turnstile R x r (y z) l i d),_,
        mem_nhdsWithin_of_mem_nhds hy,fun w hw => ?_,fun w hw => ⟨_,hw.1,rfl⟩⟩
      exact (turnstile_an x r hw.2 b l i d).differentiableAt.differentiableWithinAt
    thin := by
      intro f h a ha
      have : Nonempty (Frame R.F) := ⟨x⟩
      choose! y v e using h
      have t := k _ ha y v b l i d
      have s : B.field ⊆ {a}ᶜ := fun _ hz g => hz.2 (Set.mem_singleton_iff.mp g ▸ ha)
      refine Tendsto.congr' ?_ (Tendsto.mono_left t (nhdsWithin_mono _ s))
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [e z hz] }
  have x0 : Plane.Lit (field φ) s (B.cp / B.cp) x := by rwa [div_self (o.nz _ B.cp_mem)]
  have d0 : dbl r l i d = turnstile R x r x l i d := by simp [turnstile,wrap_self]
  rw [d0]
  refine ⟨Q false,Q true,rfl,rfl,⟨x,x0,rfl⟩,⟨x,x0,?_⟩,?_,?_⟩
  · exact Matrix.inv_eq_right_inv (Units.mul_inv _)
  · intro θ
    obtain ⟨y,v,e⟩ := bound θ
    exact ⟨y,v,by dsimp only; rw [e]; rfl⟩
  intro θ
  obtain ⟨y,v,e⟩ := bound θ
  exact ⟨y,v,by dsimp only; rw [e]; exact Matrix.inv_eq_right_inv (Units.mul_inv _)⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
