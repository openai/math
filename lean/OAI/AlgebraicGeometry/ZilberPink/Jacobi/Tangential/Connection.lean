module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.LogData

/-!
# Pulling back the logarithmic connection
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}

namespace GeometricPeriods

variable {f : k.Sheets → B.dom} {w : k.W} {z : ℂ}

structure Station (k : GeometricPeriods B) (f : k.Sheets → B.dom) (y : k.Sheets) : Prop where
  hol : HolAt f y
  mem : k.C.p (f y) ∈ k.P.U
  unit (i) : i ∈ k.P.b → y.1 i ≠ 0
  sheet : ∀ᶠ t in 𝓝 y, ∀ i, k.P.z (k.C.p (f t)) i = e t.2 ^ k.rate i * t.1 i

lemma Fly.station {c x} (hf : k.Fly w c f) (h : k.Tent x w c) :
    ∀ᶠ y in sky w, k.Station f y := by
  filter_upwards [hf.hol,sky_eventually (hf.lies.and
    (sky_clear.eventually h.atNear))] with y a b
  obtain ⟨eq,m,u,-⟩ := b.self_of_nhds
  simp only [Function.comp_apply] at eq
  refine ⟨a,eq ▸ m,u,?_⟩
  filter_upwards [b] with t e i
  simp only [Function.comp_apply] at e
  exact e.1 ▸ e.2.2.2 i

namespace Station
variable (h : k.Station f (w,z))
include h

lemma analytic : AnalyticAt ℂ (k.P.e ∘ f) (w,z) :=
  holAt_iff.mp ((k.hol h.mem).comp h.hol)

private lemma test (d : ℂ → k.Sheets) (hd : HolAt d 0) (zero : d 0 = (w,z))
    (a : k.P.I → ℂ)
    (rate : ∀ i, deriv (fun t => e (d t).2 ^ k.rate i * (d t).1 i) 0 /
      (if i ∈ k.P.b then e z ^ k.rate i * w i else 1) = a i) :
    HasDerivAt (fun t => k.P.e (f (d t)))
      (k.P.e (f (w,z)) * ∑ i, a i • k.P.A i (k.C.p (f (w,z)))) 0 := by
  have der := k.P.conn (fun t => f (d t))
    ((show HolAt f (d 0) by rw [zero]; exact h.hol).comp hd)
    (by rw [zero]; exact h.mem)
  dsimp only at der
  rw [zero] at der
  convert der using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have t := hd.continuousAt.tendsto
  rw [zero] at t
  rw [h.sheet.self_of_nhds i,(show (fun t => k.P.z (k.C.p (f (d t))) i)
    =ᶠ[𝓝 0] fun t => e (d t).2 ^ k.rate i * (d t).1 i from
      (t.eventually h.sheet).mono fun _ h => h i).deriv_eq, ← rate]

lemma vertical :
    HasDerivAt (fun z => k.P.e (f (w,z))) (k.P.e (f (w,z)) *
      (tatePeriod • k.res (k.C.p (f (w,z))))) z := by
  rw [res,Finset.smul_sum]
  simp_rw [smul_smul]
  have := h.test (fun t => (w,z+t)) (regAt_const.prodMk (regAt_const.add regAt_id))
    (by simp) (fun i => tatePeriod*(k.rate i:ℂ)) (by
      intro i
      by_cases m : i ∈ k.P.b
      · rw [ite_eq_left m, div_eq_iff (mul_ne_zero (pow_ne_zero _ (e_ne _)) (h.unit i m))]
        simp_rw [← e_nat]
        refine (((der_e _).comp 0 (((hasDerivAt_id' (0:ℂ)).const_add z).const_mul
          (k.rate i:ℂ))).mul_const (w i) |>.deriv).trans ?_
        rw [add_zero]
        ring
      simp [m,not_ne_iff.mp ((k.bound _).not.mpr m)])
  erw [hasDerivAt_iff_isLittleO_nhds_zero] at this ⊢
  simpa only [zero_add, add_zero] using this
omit h

lemma lateral {w : ℂ → k.W} (h : k.Station f (w 0,z)) (hw : AnalyticAt ℂ w 0) :
    HasDerivAt (fun t => k.P.e (f (w t,z))) (k.P.e (f (w 0,z)) *
      ∑ i, deriv (fun t => w t i) 0 • k.ink (k.C.p (f (w 0,z))) (w 0) i) 0 := by
  simp_rw [ink, smul_smul]
  have aw := holAt_of_analyticAt hw
  refine h.test (fun t => (w t,z)) (aw.prodMk regAt_const) rfl _ ?_
  intro i
  dsimp only
  rw [deriv_const_mul _ (holAt_iff.mp (aw.apply i)).differentiableAt]
  split
  · rw [mul_div_mul_left _ _ (pow_ne_zero _ (e_ne _)),div_eq_mul_inv]
  · rename_i m
    simp [not_ne_iff.mp ((k.bound _).not.mpr m)]

end Station
end GeometricPeriods
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
