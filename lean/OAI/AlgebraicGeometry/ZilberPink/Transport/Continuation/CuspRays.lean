module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.EndpointData
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.RootDiagram

/-!
Cusp ray continuation via root cogs.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} {P : Plane E} {p : Port P} {d : ℕ+}
  {φ : Move} {s τ : ℂ}

variable (h : p.cusp)
include h

lemma cusp_t : p.t = p.A.w := by simp [Port.t,p.cusp_eq h]

lemma cusp_center : p.A.value (algebraMap E ℂ) 0 0 ≠ 0 := by
  simpa [p.c_zero h] using (p.center 1 (algebraMap E ℂ)).ne_zero

def center : p.A.A →+* ℂ := p.A.pt _ _ _ (cusp_center h).isUnit
lemma center_at : At (.id ℂ) 0 0 (center h) :=
  ⟨fun _ => p.A.pt_k ..,p.A.pt_s ..,p.A.pt_w ..⟩

variable [FiniteDimensional ℚ E]

abbrev mouth : Edge ℂ P.A where
  A := p.A.A
  t := p.t
  base := center h
  loc := p.i
  smooth := by rw [cusp_t h]; exact BoundaryPair.smooth_X _
  zero := by rw [cusp_t h]; exact (center_at h).w_value
  away := p.away h
  conn := inferInstance

omit [FiniteDimensional ℚ E] in
lemma o_local : IsLocalization.Away (p.u d) (p.O d) := by
  rw [← show p.key d = _ from ite_eq_left h]
  infer_instance

lemma b_conn : ConnectedSpace (PrimeSpectrum (p.B d)) :=
  Root.connected _ _ _ (mouth h).zero
omit h in
abbrev b_rat (p : Port P) (d : ℕ+) : Algebra ℚ (Root p.t d) := inferInstance

lemma b_clear : letI : Algebra ℚ (p.B d) := b_rat p d; Clear (p.u d) :=
  Root.clear p.t d (mouth h).clear

lemma o_conn : ConnectedSpace (PrimeSpectrum (p.O d)) := by
  have := o_local (d:=d) h
  have := b_conn (d:=d) h
  let : Algebra ℚ (p.B d) := b_rat p d
  exact Clear.conn (t:=p.u d) (b_clear h)

abbrev hub (p : Port P) (d : ℕ+) := p.hub d (algebraMap E ℂ)

omit [FiniteDimensional ℚ E] in
lemma hub_cusp : (hub p d).comp (p.b d) = center h := by
  have k := center_at h
  refine p.A.ext (fun a => (p.pt_k ..).trans (k.field a).symm)
    ((p.pt_s ..).trans k.s_value.symm) ?_
  rw [RingHom.comp_apply,p.b_w,map_add,p.map_c,p.c_zero h,map_pow]
  rw [show hub p d (p.u d) = 0 by exact p.pt_u .., zero_pow d.pos.ne',k.w_value,zero_add]

abbrev inlet (d : ℕ+) : Edge ℂ (p.O d) where
  A := p.B d
  ring := inferInstance
  rat := b_rat p d
  t := p.u d
  base := hub p d
  loc := p.o d
  smooth := b_clear h
  zero := p.pt_u ..
  away := by unfold Port.o; rw [toAlgebra_algebraMap]; exact o_local h
  conn := o_conn h

def Safe (p : Port P) (φ : Move) (s τ : ℂ) : Prop :=
  ∀ i, p.A.value (field φ) (radial s i) (radial (Puiseux.q τ) i) ≠ 0

structure LiftedRay (d : ℕ+) (φ : Move) (s τ : ℂ) where
  o : p.O d →+* ℂ
  r : Ray (p.B d)
  runs : (inlet h d).Runs r φ o
  at_pt (i) : At φ (radial s i) (radial (Puiseux.q τ) i) ((r.point i).comp (p.b d))
  z (i) : r.z i = rayLog τ i / (d:ℕ)

lemma lower_ray (g : Safe p φ s τ) :
    ∃ c : (mouth h).RootDiagram, c.x = φ ∧
      (∀ i, At φ (radial s i) (radial (Puiseux.q τ) i) (c.ray.point i)) ∧
      c.ray.z = rayLog τ := by
  choose f a using fun i => At.exists (g i)
  have w i : f i p.t = radial (Puiseux.q τ) i := (cusp_t h).symm ▸ (a i).w_value
  have nz : IsUnit (f 1 p.t) := by rw [w]; simp [radial,Puiseux.q]
  refine ⟨⟨φ,(mouth h).unlock _ nz,⟨f,rayLog τ⟩,?_⟩,rfl,a,rfl⟩
  refine ⟨?_,((mouth h).unlock_comp _ nz).symm,
    At.cont a (by unfold radial; fun_prop) (by unfold radial; fun_prop),?_,?_⟩
  · refine (a 0).eq ?_
    have b := center_at h
    change At _ _ _ (φ.comp (center h))
    exact ⟨fun x => congrArg φ (b.field x), by simp [b.s_value,radial], by simp [b.w_value,radial]⟩
  · have nz i (hi : f i p.t ≠ 0) : i.val ≠ 0 := fun e => hi (by simp [w,radial,e])
    change ContinuousOn (rayLog τ) {i | f i p.t ≠ 0}
    exact continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
      (continuous_subtype_val.continuousOn.log nz)).div_const _)
  · intro i hi
    exact (q_rayLog τ i (lt_of_le_of_ne i.prop.1 (Ne.symm fun e => hi
        ((w i).trans (by simp [radial,e]))))).trans (w i).symm

lemma swell (d : ℕ+) (g : Safe p φ s τ) : Nonempty (LiftedRay h d φ s τ) := by
  have : Nonempty Move := ⟨φ⟩
  obtain ⟨c,rfl,a,z⟩ := lower_ray h g
  let r : Ray (p.B d) := c.cap d
  have nz := (c.load d).arrives.isUnit
  let l := (c.load d).runs
  refine ⟨⟨(inlet h d).unlock (r.point 1) nz,r,
    ⟨?_, ((inlet h d).unlock_comp _ nz).symm, l.cont,l.arg,l.exp⟩,?_, fun i =>
      congrArg (fun x : ℂ => x / (d:ℕ)) (congrFun z i)⟩⟩
  · have e : hub p d = ((mouth h).hub d).base := by
      refine Root.ext (fun x => (RingHom.congr_fun (hub_cusp h) x).trans
        (RingHom.congr_fun ((mouth h).drop d).onFace x)) ?_
      exact (p.pt_u ..).trans ((mouth h).hub d).zero.symm
    change _ = c.x.comp (hub p d)
    rw [e]; exact l.start
  intro i
  have e : (r.point i).comp (p.b d) = c.ray.point i := c.cap_base d i
  rw [e]; exact a i

omit h
namespace LiftedRay
variable {h : p.cusp} (m : LiftedRay h d φ s τ)

lemma arrive : At φ s (Puiseux.q τ) (shoalBase m.o) := by
  have b := m.at_pt 1
  rw [m.runs.finish] at b
  have e : (m.o.comp (inlet h d).loc).comp (p.b d) = (shoalBase m.o).comp p.i :=
    RingHom.ext fun x => congrArg m.o (p.α_i d x).symm
  rw [e] at b
  refine ⟨fun a => by rw [← p.i_k]; exact b.field a,?_,?_⟩
  · simpa [p.i_s,radial] using b.s_value
  · simpa [p.i_w,radial] using b.w_value

def wave (i) := m.r.point i (p.u d)

lemma wave_cont : Continuous m.wave := continuous_points.mp m.runs.cont _

lemma wave_zero : m.wave 0 = 0 := by
  rw [wave,m.runs.start,RingHom.comp_apply]
  exact (congrArg φ (inlet h d).zero).trans (map_zero _)

lemma wave_pow (i) : m.wave i ^ (d:ℕ) = radial (Puiseux.q τ) i := by
  have e := (m.at_pt i).w_value
  rw [RingHom.comp_apply,p.b_w,p.c_zero h,zero_add,map_pow] at e
  exact e

lemma wave_ne (i) (hi : i ≠ 0) : m.wave i ≠ 0 := by
  rw [← pow_ne_zero_iff d.pos.ne',wave_pow]
  exact mul_ne_zero (by exact_mod_cast (show i.val ≠ 0 from fun e => hi (Subtype.ext e)))
    (Complex.exp_ne_zero _)

lemma wave_one : m.wave 1 = Puiseux.q (τ / (d:ℕ)) :=
  (m.runs.exp 1 (m.wave_ne 1 one_ne_zero)).symm.trans (by simp [m.z,rayLog])

lemma wave_size (i) : ‖m.wave i‖ ≤ ‖m.wave 1‖ := by
  apply le_of_pow_le_pow_left₀ d.pos.ne' (norm_nonneg _)
  rw [← norm_pow,← norm_pow,wave_pow,wave_pow,show radial (Puiseux.q τ) 1 = Puiseux.q τ by simp [radial]]
  exact radial_size ..

end LiftedRay

lemma q_surj {z : ℂ} (h : z ≠ 0) : ∃ τ, Puiseux.q τ = z := by
  rw [Puiseux.q_eq]; exact ⟨_,Function.Periodic.qParam_right_inv one_ne_zero h⟩

include h in
omit [FiniteDimensional ℚ E] in
lemma safe_home : ∃ τ, Safe p (.id _) 0 τ := by
  obtain ⟨r,r0,u⟩ := Metric.mem_nhds_iff.mp
    ((p.A.isOpen_good.preimage (show Continuous (Plane.xy (0:ℂ)) from
      continuous_splice continuous_const continuous_id)).mem_nhds
      (show Plane.xy 0 0 ∈ p.A.good from cusp_center h))
  obtain ⟨z,e⟩ := exists_norm_eq ℂ (half_pos r0).le
  obtain ⟨τ,f⟩ := q_surj (norm_pos_iff.mp (e.symm ▸ half_pos r0))
  refine ⟨τ,fun i => ?_⟩
  rw [show radial 0 i = 0 by simp [radial], f]
  exact @u (radial z i) (mem_ball_zero_iff.mpr ((radial_size ..).trans_lt (e.trans_lt (half_lt_self r0))))

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
