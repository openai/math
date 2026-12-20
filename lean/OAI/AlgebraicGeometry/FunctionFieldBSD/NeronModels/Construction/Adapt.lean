module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Delta
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Depend
import Mathlib.LinearAlgebra.Determinant

/-!
# Adapting a basis to a vertical point

First take a basis integral there. Minimize the order of evaluation
determinant at an auxiliary vertical point on a power. If there isn't
a sample yielding unit determinant then a dependence modulo the parameter
gives an improvement.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open Module

variable {n : ℕ}

private lemma det_step {R : Type} [CommRing R] (M N : Matrix (Fin n) (Fin n) R)
    (p : R) (c : Fin n → R) (j : Fin n)
    (h : ∀ k, p * N k j = ∑ i, c i * M k i)
    (e : ∀ k i, i ≠ j → N k i = M k i) :
    p * N.det = c j * M.det := by
  let w (k) := N k j
  have g : M.updateCol j w = N := by
    ext k i
    by_cases hi : i = j <;> simp [hi,w,e]
  have a : p • w = fun k => ∑ i, c i • M k i := funext h
  rw [← g, ← Matrix.det_updateCol_smul, a, Matrix.det_updateCol_sum]
  rfl

private lemma basis_step {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis (Fin n) K V) {p : K} (hp : p ≠ 0) (c : Fin n → K)
    {j : Fin n} (h : c j ≠ 0) :
    ∃ b' : Basis (Fin n) K V, p • b' j = ∑ i, c i • b i ∧ ∀ i, i ≠ j → b' i = b i := by
  let v := Function.update (⇑b) j (p⁻¹ • ∑ i, c i • b i)
  have s : p • v j = ∑ i, c i • b i := by simp [v,hp]
  have e (i) (hi : i ≠ j) : v i = b i := Function.update_of_ne hi ..
  have d : p * b.det v = c j * b.det b := by
    rw [Basis.det_apply,Basis.det_apply]
    refine det_step _ _ p c j (fun k => ?_) (fun k i hi => ?_)
    · have := congrArg (b.coord k) s
      rw [map_smul,map_sum] at this
      simp only [map_smul] at this
      simp only [Basis.toMatrix_apply]
      exact this
    · rw [Basis.toMatrix_apply,Basis.toMatrix_apply,e i hi]
  rw [Basis.det_self,mul_one] at d
  have hd : b.det v ≠ 0 := right_ne_zero_of_mul (d.symm ▸ h)
  obtain ⟨l,t⟩ := b.is_basis_iff_det.mpr hd.isUnit
  refine ⟨Basis.mk l t.ge,?_⟩
  rw [Basis.coe_mk]
  exact ⟨s,e⟩

variable {B : Base} {X : SFT B.X} [IsIntegral X.X] [Smooth X.π]
variable {z : X.X} {v : B.V}

private lemma scale (tz : FibTop X.π z) (hz : X.π z = v.x) (x : Fr X) :
    ∃ (c : B.K) (y : X.X.Os z), IsUnit c ∧ toFr z y = c • x := by
  have := tz.dvr hz
  obtain ⟨⟨a,b,hb⟩,e⟩ := IsLocalization.surj (nonZeroDivisors (X.X.Os z)) x
  change x * toFr z b = toFr z a at e
  obtain ⟨k,u,m⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) (os_prime hz).irreducible
  have p : v.incl v.uniformizer ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr v.irreducible_uniformizer.ne_zero
  refine ⟨_, a * ↑(u⁻¹), p.isUnit.pow k, ?_⟩
  rw [map_mul, ← e, mul_assoc, ← map_mul, m]
  rw [mul_comm u.val, mul_assoc, Units.mul_inv, mul_one]
  rw [map_pow, Over.par,toFr_hom hz, Algebra.smul_def,map_pow,mul_comm]

variable {W : Type} [AddCommGroup W] [Module B.K W] (f : W →ₗ[B.K] Fr X)

private def Ok (z : X.X) (g : Fin n → X.X.Os z) : Prop :=
  ∃ b : Basis (Fin n) B.K W, ∀ i, toFr z (g i) = f (b i)

private lemma ok_init (b : Basis (Fin n) B.K W)
    (tz : FibTop X.π z) (hz : X.π z = v.x) :
    ∃ g : Fin n → X.X.Os z, Ok f z g := by
  choose c g u h using fun i => scale tz hz (f (b i))
  exact ⟨g,b.isUnitSMul u,fun i => by rw [Basis.isUnitSMul_apply,map_smul,h]⟩

private lemma ok_step (hz : X.π z = v.x)
    {g : Fin n → X.X.Os z} (hg : Ok f z g)
    (c : Fin n → v.O) {j} (h : IsUnit (c j)) (y : X.X.Os z)
    (e : (overOs hz).par * y = ∑ i, (overOs hz).hom (c i) * g i) :
    Ok f z (Function.update g j y) := by
  have p : v.incl v.uniformizer ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr v.irreducible_uniformizer.ne_zero
  obtain ⟨b,hb⟩ := hg
  obtain ⟨b',e',s⟩ := basis_step b p (v.incl ∘ c) (j := j) (h.map _).ne_zero
  refine ⟨b',fun i => ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · apply smul_right_injective (Fr X) p
    dsimp only
    rw [Function.update_self, ← map_smul f, e', Algebra.smul_def,
      ← toFr_hom hz, ← map_mul, ← Over.par, e, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul,toFr_hom hz,hb,Function.comp_apply,map_smul,Algebra.smul_def]
  · rw [Function.update_of_ne ne.symm, s _ ne.symm,hb]

variable [IsIntegral (X.power n).X]

private lemma delta_ne (i : Function.Injective f)
    {g : Fin n → X.X.Os z} (hg : Ok f z g)
    {a : (X.power n).X} {ψ : Fin n → X.X.Os z →+* (X.power n).X.Os a}
    (r : Reads (osPt a) ψ) : delta ψ g ≠ 0 := by
  obtain ⟨b,h⟩ := hg
  obtain ⟨D,d,p⟩ := exists_generic_delta _ (b.linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr i))
  exact fun e => d (by rw [← p z g h a ψ r,e,map_zero])

theorem exists_adapted (i : Function.Injective f) (b : Basis (Fin n) B.K W)
    (tz : FibTop X.π z) (hz : X.π z = v.x) :
    ∃ b' : Basis (Fin n) B.K W, Adapted z (f ∘ b') := by
  obtain ⟨a,ha,-,ψ,r⟩ := top_sample tz n
  obtain ⟨g,hg,min⟩ := (wellFounded_dvdNotUnit.onFun (f := delta ψ)).has_min
    {g | Ok f z g} (ok_init f b tz hz)
  suffices Sample z g by
    obtain ⟨b',h⟩ := hg
    exact ⟨b',g,h,this⟩
  by_contra ns
  obtain ⟨c,j,u,y,e⟩ := dep_of_no_sample tz hz g ns
  have ok := ok_step f hz hg c u y e.symm
  apply min _ ok
  refine ⟨delta_ne f i ok r, ?_⟩
  have p := overOs (ha.trans hz)
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp (u.map p.hom)
  have eq : p.par * delta ψ (Function.update g j y) = p.hom (c j) * delta ψ g := by
    unfold delta
    refine det_step _ _ _ (fun l => p.hom (c l)) j (fun k => ?_) (fun k l n => ?_)
    · rw [← (overOs hz).map_par _ (r.base k) p,Matrix.of_apply,Function.update_self,
        ← map_mul, ← e,map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← (overOs hz).comp_hom _ (r.base k) p]
      rfl
    · simp [n]
  refine ⟨p.par * x, fun h => p.not_unit (IsUnit.mul_iff.mp h).1, ?_⟩
  rw [← mul_assoc, mul_comm _ p.par,eq, mul_comm _ (delta ψ g),mul_assoc,hx,mul_one]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
