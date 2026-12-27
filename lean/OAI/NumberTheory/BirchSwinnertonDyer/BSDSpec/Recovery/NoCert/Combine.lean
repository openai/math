module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Crystal

/-!
# Product of targets
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

private theorem addAt {v m v' m' : ℂ → ℝ} {z}
    (h : Ports.Central v z (m z) (v z)) (h' : Ports.Central v' z (m' z) (v' z)) :
    Ports.Central (v + v') z ((m + m') z) ((v + v') z) := by
  rcases h with ⟨f,a,b,c⟩; rcases h' with ⟨g,d,e,t⟩
  refine ⟨f + g, a.add d, congrArg₂ (· + ·) b e, ?_⟩
  filter_upwards [c,t] with w h h'
  simp only [Pi.add_apply,h,h']
  ring

open Abelian P5 MeasureTheory

private theorem compare (T U V : Target) (hp : V.P = T.P * U.P) :
    V.m = T.m + U.m ∧ V.v = T.v + U.v := by
  have sing z := addAt (T.spectrum.singularities z) (U.spectrum.singularities z)
  have me : MeasurableSet initial :=
    (isOpen_lt continuous_const Complex.continuous_re).measurableSet
  obtain ⟨hv,hm⟩ := V.spectrum.unique (T.v + U.v) (T.m + U.m)
      (fun z => ⟨_,sing z⟩) (by
    filter_upwards [ae_restrict_mem me] with z hz
    have hx : 3/2 < (1+z).re := by
      change 1/2 < z.re at hz
      simp; linarith
    have has (S : Target) :=
      (S.av.eulerOk.converges _ S.euler _ hx).2.2
    have he : centered V.D z = centered T.D z * centered U.D z := by
      refine (has V).unique (((has T).mul (has U)).congr_fun ?_)
      intro p
      simp [EulerProduct.factor, eulerProduct, hp, toC, mul_comm]
    rw [Pi.add_apply, T.spectrum.matches_log hz, U.spectrum.matches_log hz, he, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (T.outcome.nonvanishing z hz))
        (norm_ne_zero_iff.mpr (U.outcome.nonvanishing z hz))])
  refine ⟨hm.symm, ?_⟩
  funext z
  obtain ⟨f,a,b,c⟩ := sing z
  have h : Ports.Central V.v z ((T.m+U.m) z) ((T.v+U.v) z) :=
    ⟨f,a,b,(hv.symm.filter_mono inf_le_right).trans c⟩
  exact (BSD.P4.Spec.central_iff.mp (V.spectrum.singularities z)).2.2.symm.trans
    (BSD.P4.Spec.central_iff.mp h).2.2

/-- Make a target on demand. -/
def fromAV (A : AV ℚ) : Target := (exists_target _ A.spec_isAV).choose

theorem fromAV_av (A : AV ℚ) : (fromAV A).av.av = A := by
  let f : {X : Points ℚ // X.IsAV} → AV ℚ := fun X => X.property.av
  have h : (⟨(fromAV A).A,(fromAV A).av⟩ : {X : Points ℚ // X.IsAV}) =
      ⟨_,A.spec_isAV⟩ := Subtype.ext (exists_target _ A.spec_isAV).choose_spec
  exact congrArg f h

theorem toC_inj : Function.Injective toC := Polynomial.map_injective _ Int.cast_injective

theorem combine (T U : Target) :
    ∃ V : Target, V.P = T.P * U.P ∧ V.g = T.g + U.g ∧
      V.A.rank = T.A.rank + U.A.rank ∧ V.m = T.m + U.m ∧
      Real.log V.X.B = Real.log T.X.B + Real.log U.X.B := by
  let V := fromAV (T.av.av.prod U.av.av)
  have he : V.av.av = _ := fromAV_av _
  have hp : V.P = T.P * U.P := by
    funext p
    rw [Pi.mul_apply]
    by_cases h : p.Prime
    · let q : Nat.Primes := ⟨p,h⟩
      apply toC_inj
      have mul a b : toC (a*b) = toC a * toC b := Polynomial.map_mul ..
      rw [show p = q.val from rfl, mul, V.toC_eq, T.toC_eq, U.toC_eq, he]
      rw [show (T.av.av.prod U.av.av).euler = _ from GS.euler_prod _ _]
      rw [show (T.av.av.euler * U.av.av.euler) (BSD.ratPlace q) =
           T.av.av.euler _ * U.av.av.euler _ from rfl,
        Polynomial.reverse_mul_of_domain, Polynomial.mul_comp]
    · rw [V.outside _ h, T.outside _ h, U.outside _ h, mul_one]
  obtain ⟨hm,hv⟩ := compare T U V hp
  refine ⟨V,hp,?_,?_,hm,?_⟩
  · rw [V.g_av, T.g_av, U.g_av, he, AV.dim_prod]
  · have eq := congrFun hm 0
    rw [Pi.add_apply, V.spectrum.center.1, T.spectrum.center.1, U.spectrum.center.1] at eq
    exact_mod_cast eq
  · rw [← V.spectrum.center.2, ← T.spectrum.center.2, ← U.spectrum.center.2, hv]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
