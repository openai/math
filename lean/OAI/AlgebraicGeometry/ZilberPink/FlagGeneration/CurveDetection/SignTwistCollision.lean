module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistMovingRoot

/-!
# Geometry of the collision for line cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

def geo : Geometry B where
  poly := m.g
  ne := m.g_mon.ne_zero
  d := m.d
  pos := by unfold d; omega
  u := u
  k := m.k

lemma eval (s) : m.geo.eval s = m.g.map s.toRingHom := rfl

lemma n_eval (s : B.H.Pt) (z) : ev s z m.n₁ = z - s m.r := by
  rw [n₁,map_sub,ev_X,ev_C]

lemma simple (s : B.H.Pt) (z) (hz : ev s z m.g = 0) (h : ¬ Special s z) :
    ev s z (derivative m.g) ≠ 0 := by
  rw [m.g_J,derivative_mul,map_add,map_mul,map_mul,m.n_eval,
    show derivative m.n₁ = 1 by simp [n₁],map_one,mul_one]
  by_cases e : z - s m.r = 0
  · rw [e,mul_zero,zero_add, J,map_mul,ev_X]
    obtain rfl := sub_eq_zero.mp e
    exact mul_ne_zero (fun k => h ⟨m.edge_r.mpr k,k⟩) (m.H0_r s)
  · rw [m.g_J,map_mul,m.n_eval] at hz
    have k := (mul_eq_zero.mp hz).resolve_right e
    rw [k, add_zero]
    exact mul_ne_zero ((sep_iff (S := B.H) _).mp m.J_sep s z k) e

variable {s : B.H.Pt}

lemma n_edge (h : Edge s) : m.n₁.map s.toRingHom = X := by
  rw [n₁,Polynomial.map_sub,map_X,map_C,
    show s.toRingHom m.r = 0 from m.edge_r.mp h,map_zero,sub_zero]

lemma eval_edge (h : Edge s) :
    m.geo.eval s = X*X*m.H0.map s.toRingHom := by
  rw [m.eval,m.g_pair,pair,Polynomial.map_mul,Polynomial.map_mul,map_X,m.n_edge h]

lemma coeff_two (h : Edge s) : (m.geo.eval s).coeff 2 = ev s 0 m.H0 := by
  rw [m.eval_edge h,mul_assoc,coeff_X_mul,coeff_X_mul,coeff_zero_eq_eval_zero,ev_apply]

lemma drive_zero (h : Edge s) (a) : ev s 0 (m.drive a) = s (m.velocity a) := by
  obtain ⟨v,e⟩ := m.drive_mod a
  apply sub_eq_zero.mp
  rw [← ev_C s 0,← map_sub,e,map_mul,m.n_eval,m.edge_r.mp h,sub_zero,zero_mul]

lemma scaling (h : Edge s) {a} (hs : ScalingDir a) (c : ℂ)
    (norm : c * s (m.velocity a) = 1) :
    m.geo.Scaling s (c • (m.k a).map s.toRingHom) := by
  obtain ⟨v,e⟩ := m.drive_scale hs
  refine ⟨c • v.map s.toRingHom, ?_, ?_⟩
  · rw [k,e,Polynomial.map_mul,Polynomial.map_mul,map_X,m.eval_edge h,
      smul_mul_assoc,mul_smul_comm]
    congr 1
    ring
  · rw [m.coeff_two h,coeff_smul,smul_eq_mul,coeff_zero_eq_eval_zero,← ev_apply]
    apply eq_inv_of_mul_eq_one_right
    rw [← m.drive_zero h,e,map_mul] at norm
    linear_combination norm

lemma same_of_scales {v} (e : m.geo.Scales s v) : m.Same s v := by
  obtain ⟨hs,hv,k⟩ := e
  change ∀ i, i ≠ u → _ at k
  refine ⟨P.injective_coord ?_, k t (by simp [t,u]), (m.edge_r.mp hs).trans (m.edge_r.mp hv).symm⟩
  rw [m.coord,m.coord]
  exact funext fun i => k (some (some i)) (by simp [u])

lemma good_geo : m.geo.Good where
  monic := m.g_mon
  degree := m.g_deg
  zero := by
    change m.g.coeff 0 = 0
    rw [m.g_pair,pair,mul_assoc,coeff_X_mul_zero]
  double s h := by
    rw [m.coeff_two h,m.eval_edge h,mul_assoc,coeff_X_mul,coeff_X_mul_zero]
    exact ⟨rfl,m.H0_zero s⟩
  simple s z hz h := by
    rw [m.eval,derivative_map]
    exact m.simple s z hz h
  lift a :=
    ⟨_,fun j => by rw [coeff_C_mul]; rfl, (m.steer_apply .. ▸ m.steer_g a)⟩
  scaling s h := by
    change m.geo.Scaling s ((m.k none).map s.toRingHom)
    simpa only [one_smul] using
      m.scaling h (Or.inl rfl) 1 (by rw [m.velocity_w,map_one,one_mul])
  speed s h := m.scaling h (Or.inr rfl) (s m.U) (by rw [← map_mul,m.velocity_u,map_one])
  static s v e := (m.same_of_scales e).same_g
  static' s j h := by
    have e := congrArg (fun p => p.coeff j) (m.dg_edge h)
    dsimp only at e
    rw [coeff_map,coeff_zero] at e
    exact e
