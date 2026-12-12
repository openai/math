module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Extension
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Analyticity

/-!
# Coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

/-- Fourier-Jacobi coefficient in the Plücker fiber. -/
def C (i) (n : ℕ) (x) := (n.factorial:ℂ)⁻¹ • iteratedDeriv n (c.ball F i x) 0

lemma C_hol (i n x) : HolAt (c.C F i n) x := by
  have := DomainLaws.manifold J
  exact regAt_const.smul (iter_vertical x (c.ball_hol F i x) n)

lemma C_read (i n x) {f : ℂ → ℂ} {v : F.L.m → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (e : ∀ᶠ q in 𝓝[≠] 0, c.ball F i x q = f q • v) :
    c.C F i n x = PowerSeries.coeff n (taylorSeries 0 f) • v := by
  have e' : c.ball F i x =ᶠ[𝓝 0] fun q => f q • v :=
    (c.ball_analytic F i x).frequently_eq_iff_eventually_eq
      (hf.smul analyticAt_const) |>.mp e.frequently
  rw [C,e'.iteratedDeriv_eq,iteratedDeriv_smul_const hf.contDiffAt,
    smul_smul,coeff_taylorSeries,div_eq_inv_mul]

open scoped Classical in
def needle {ι : Type} [Fintype ι] (v : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  if h : v = 0 then 0 else
    (Module.Projective.exists_dual_eq_one ℂ h).choose.toContinuousLinearMap

omit [DomainLaws] [PureDomainLaws] in
lemma needle_self {ι : Type} [Fintype ι] {v : ι → ℂ} (h : v ≠ 0) :
    needle v v = 1 := by
  rw [needle, dite_eq_right h]
  exact (Module.Projective.exists_dual_eq_one ℂ h).choose_spec

def solo (x v i) := (needle v) ∘ c.ball F i x

lemma solo_an (x v i) : AnalyticAt ℂ (c.solo F x v i) 0 :=
  ((needle v).analyticAt _).comp (c.ball_analytic F i x)

def basisVec (x) (v) := v ∈ c.line F x ∧ v ≠ 0

lemma exists_basisVec (x) : ∃ v, c.basisVec F x v := F.L.bulb_nonzero (c.color x)

lemma move_basis {x y g v} (a : Hodge.Align g (J.h x) (J.h y)) (bv : c.basisVec F x v) :
    c.basisVec F y (c.A F g *ᵥ v) :=
  ⟨c.mem_align F a bv.1, c.A_ne F g bv.2⟩

variable {c F} {x : J.dom} {v : F.L.m → ℂ} (b : c.basisVec F x v)
include b

lemma basisVec.expand {w} (h : w ∈ c.line F x) : w = needle v w • v := by
  obtain ⟨a,rfl⟩ := c.prop F b.1 b.2 h
  rw [map_smul, needle_self b.2, smul_eq_mul,mul_one]

lemma basisVec.ball_eq (i) :
    ∀ᶠ q in 𝓝[≠] 0, c.ball F i x q = c.solo F x v i q • v :=
  (c.ball_mem F i x).mono fun _ => b.expand

lemma basisVec.C_eq (i n) :
    c.C F i n x = PowerSeries.coeff n (taylorSeries 0 (c.solo F x v i)) • v :=
  c.C_read F i n x (c.solo_an F x v i) (b.ball_eq i)

omit b
variable (c F)

lemma C_mem (i n x) : c.C F i n x ∈ c.line F x := by
  obtain ⟨w,d⟩ := c.exists_basisVec F x
  rw [d.C_eq]
  exact Submodule.smul_mem _ _ d.1

open _root_.AlgebraicGeometry.PSpace

lemma rep_arc {z} (h : (x,z) ∈ c.tube) (w) (a : F.ι → ℂ)
    (ha : ∀ i, c.ball F i x (e z) = a i • w) :
    Rep (F.φ (c.venue.p (c.arc x z))) a := by
  obtain ⟨d,r,u,-,n,t⟩ := F.rep (c.arc x z)
  let b := needle u (c.A F (c.n z) *ᵥ w)
  have m (i) : d i = b * a i := by
    have e := t i
    rw [← c.ball_carry F i h,ha,mulVec_smul] at e
    rw [mul_comm]
    simpa only [map_smul,needle_self n,smul_eq_mul,mul_one] using congrArg (needle u) e.symm
  have unit := r.unimod.isUnit_factor b m
  have d_eq : d = unit.unit • a := funext m
  have := r.unit_smul unit.unit⁻¹
  rwa [d_eq,inv_smul_smul] at this

variable {c F}
include b

lemma basisVec.project :
    ∀ᶠ z in high, Rep (F.φ (c.venue.p (c.arc x z))) (fun i => c.solo F x v i (e z)) := by
  filter_upwards [c.tube_high x,high_e.eventually (eventually_all.mpr b.ball_eq)] with z t h
  exact c.rep_arc F t v _ h

lemma basisVec.wave (a : F.ι → ℂ) (g : ℂ → ℂ) :
    ¬ ∀ i, ∀ᶠ q in 𝓝 0, c.solo F x v i q = a i * g q := by
  intro eq
  have h : ∀ᶠ z in high, Rep (F.φ (c.venue.p (c.arc x z))) a := by
    filter_upwards [c.tube_high x,high_e.eventually (eventually_all.mpr b.ball_eq),
      (high_e.mono_right nhdsWithin_le_nhds).eventually (eventually_all.mpr eq)] with z t f e
    exact c.rep_arc F t _ a (fun i => (f i).trans (by rw [e,mul_smul]))
  obtain ⟨z,hz⟩ := h.exists
  exact c.arc_varies x _ (h.mono fun _ hu => F.injective (hu.unique hz))

lemma basisVec.sep {y u} (d : c.basisVec F y u)
    (e : ∀ i, taylorSeries 0 (c.solo F x v i) = taylorSeries 0 (c.solo F y u i)) :
    J.proj s KJ x = J.proj s KJ y := by
  apply c.arc_sep
  filter_upwards [b.project,d.project,(high_e.mono_right nhdsWithin_le_nhds).eventually
    (eventually_all.mpr fun i => (taylorSeries_eq_iff (c.solo_an ..)
      (c.solo_an ..)).mp (e i))]
  intro z p q h
  rw [funext h] at p
  exact F.injective (p.unique q)

omit b
variable (c F)

lemma C_ne (x) : ∃ i n, c.C F i n x ≠ 0 := by
  obtain ⟨w,d⟩ := c.exists_basisVec F x
  by_contra! h
  apply d.wave 0 0
  intro i
  simp only [Pi.zero_apply,zero_mul]
  apply (taylorSeries_eq_zero_iff (c.solo_an ..)).mp
  ext n
  rw [map_zero]
  exact (smul_eq_zero.mp ((d.C_eq i n).symm.trans (h i n))).resolve_right d.2

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
