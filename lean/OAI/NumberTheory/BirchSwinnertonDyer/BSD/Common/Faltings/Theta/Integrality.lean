module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Neighbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArrayAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SpreadModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.ModelExtension

/-!
Completing the choice of a model.

`Param.exists_param` chooses a model with a biextension and a section
of its diagonal line bundle. The section is nonzero at the origin.
After scaling by a nonzero integer, it evaluates to an integral element
in every diagonal frame of unit norm at every finite prime.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open CategoryTheory AlgebraicGeometry Filter

structure Param (R : Type) [CommRing R] where
  i : R →+* ℚ
  lift : ∀ᶠ p : Nat.Primes in cofinite, ∃ ψ : R →+* LocalInt ℚ_[p],
    (algebraMap ℚ ℚ_[p]).comp i = (algebraMap _ _).comp ψ
  M : GS R
  [smooth : M.IsSmooth]
  [conn : M.GeomConnected]
  [prop : IsProper M.scheme.hom]
  [av : (M.bc i).IsAV]
  P : Biext M M
  ample : (diag (P.bc i)).IsVeryAmpleClosed
  sym : (P.bc i).IsAdjoint (P.bc i).flip (𝟙 _) (𝟙 _)
  s : (diag P).Section
  nz : ev (P.bc i) (s.bc i) (((P.bc i).obj (algebraMap ℚ ℂ)).h.zero 0) ≠ 0
  small : Small (P.bc i) (s.bc i)

namespace Param

attribute [instance] smooth conn prop av

variable {R : Type} [CommRing R]


abbrev A (W : Param R) : AV ℚ := ⟨W.M.bc W.i,W.av⟩

abbrev Q (W : Param R) : Biext W.A.toGS W.A.toGS := W.P.bc W.i

abbrev t (W : Param R) : (diag W.Q).Section := W.s.bc W.i

lemma theta_ne (W : Param R) (G : Gauge (A := W.A) W.Q) : G.theta W.t 0 ≠ 0 := by
  rw [Gauge.theta,G.h_zero,map_zero]
  exact W.nz

open GS Biext in
-- As in ProjectiveSaw, DualViaQuotient
private lemma of_cross (B : AV ℚ) {L : LineBundle B.space} (h : L.IsVeryAmpleClosed)
    {P : Biext B.toGS B.toGS} (hp : P.line.cl = B.crossCls L.cl) :
    (diag P).IsVeryAmpleClosed ∧ P.IsAdjoint P.flip (𝟙 _) (𝟙 _) := by
  constructor
  · have : IsIso (-𝟙 B.toGS).space := (Sch.isIso_scheme_iff _).mp
      ((GS.isIso_scheme_iff _).mpr (GS.neg_isIso _))
    exact (h.mul (h.pull_iso ((-𝟙 B.toGS).space))).of_cl_eq (by
      rw [diag,diagonal_id,hp,(B.cubical _).diagonal_cross]; rfl)
  · have e : P.line.cl = P.flip.line.cl := by
      change P.line.cl = swapCls _ _ P.line.cl
      rw [hp,swap_cross]
    apply isAdjoint_iff.mpr
    rw [e]
    rfl

section Setup

variable [IsDomain R] [IsPrincipalIdealRing R] [Algebra R ℚ] [IsFractionRing R ℚ]
  (M : GS R) [M.IsSmooth] [M.FiniteType] [(M.bc (algebraMap R ℚ)).IsAV]

local notation "j" => algebraMap R ℚ

private lemma choose_section (P : Biext M M) (amp : (diag (P.bc j)).IsVeryAmpleClosed) :
    ∃ s : (diag P).Section,
      ev (P.bc j) (s.bc j) (((P.bc j).obj (algebraMap ℚ ℂ)).h.zero 0) ≠ 0 ∧
      Small (P.bc j) (s.bc j) := by
  let x := ((P.bc j).obj (algebraMap ℚ ℂ)).h.zero 0
  have hx : ((P.bc j).obj _).fst x = ((P.bc j).obj _).snd x := by simp [x]
  obtain ⟨u,hu⟩ := exists_ev_ne _ amp hx
  obtain ⟨r,hr,v,hv⟩ := ModelExtension.section_model ℚ M (diag P) u
  have ne : ev (P.bc j) (v.bc j) x ≠ 0 := by
    rw [hv,ev_scale _ _ _ hx]
    exact mul_ne_zero ((map_ne_zero _).mpr
      (by simpa using (IsFractionRing.injective R ℚ).ne hr)) hu
  obtain ⟨d,hd,h⟩ := small_scale (P.bc j) (v.bc j)
  have bc : ((d:R) • v).bc j = (d:ℚ) • v.bc j := by
    rw [← map_natCast j]; rfl
  exact ⟨(d:R) • v, by
    rw [bc,ev_scale _ _ _ hx]; exact mul_ne_zero ((map_ne_zero _).mpr (by exact_mod_cast hd)) ne,
    by rw [bc]; exact h⟩

private lemma of_model [M.GeomConnected] [IsProper M.scheme.hom]
    (lift : ∀ᶠ p : Nat.Primes in cofinite, ∃ ψ : R →+* LocalInt ℚ_[p],
      (algebraMap ℚ ℚ_[p]).comp j = (algebraMap _ _).comp ψ) :
    ∃ W : Param R, W.A.toGS = M.bc j := by
  let B : AV ℚ := ⟨M.bc j,inferInstance⟩
  obtain ⟨L,hL⟩ := B.exists_veryAmple
  obtain ⟨P,hP⟩ := (Biext.exists_iff _).mpr (B.cubical L.cl).biPrimitive
  obtain ⟨P',e⟩ := ModelExtension.extend ℚ M M P
  obtain ⟨amp,sym⟩ := of_cross B hL (e.trans hP)
  obtain ⟨s,nz,sm⟩ := choose_section M P' amp
  exact ⟨{ i := j
           lift := lift
           M := M
           P := P'
           ample := amp
           sym := sym
           s := s
           nz := nz
           small := sm },rfl⟩

end Setup

open scoped nonZeroDivisors

theorem exists_param (B : AV ℚ) :
    ∃ (R : Type) (_ : CommRing R) (W : Param R), Nonempty (W.A.toGS ≅ B.toGS) := by
  obtain ⟨a,ha,M,ft,sm,cc,-,pr,⟨e⟩⟩ := GS.exists_model_away ℤ ℚ B.toGS
  let R := Localization.Away a
  let : Algebra R ℚ := (RingNet.locι ℚ ℤ⁰ a ha).toAlgebra
  have := IsScalarTower.of_algebraMap_eq'
    (Subsingleton.elim (algebraMap ℤ ℚ) ((algebraMap R ℚ).comp (algebraMap ℤ R)))
  have : IsFractionRing R ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) _ _
  have : IsDomain R := Function.Injective.isDomain (algebraMap R ℚ) (IsFractionRing.injective _ _)
  have : IsPrincipalIdealRing R := ⟨fun I ↦ by
    rw [← IsLocalization.map_under (Submonoid.powers a) R I]
    infer_instance⟩
  have : IsProper M.scheme.hom := pr inferInstance
  have : (M.bc (algebraMap R ℚ)).IsAV := GS.IsAV.of_iso e
  obtain ⟨W,h⟩ := of_model M (by
    have nz : (a : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero ha
    have ev : ∀ᶠ p : Nat.Primes in cofinite, ‖algebraMap ℚ ℚ_[p] a‖ = 1 :=
      FPlace.eventually_norm_eq_one nz
    filter_upwards [ev] with p hp
    have unit : IsUnit (algebraMap ℤ (LocalInt ℚ_[p]) a) := by
      rw [LocalInt.isUnit_iff]
      change ‖algebraMap _ ℚ_[p] (algebraMap ℤ (LocalInt ℚ_[p]) a)‖ = _
      simpa using hp
    exact ⟨IsLocalization.Away.lift a unit,
      IsLocalization.ringHom_ext (Submonoid.powers a) (Subsingleton.elim ..)⟩)
  exact ⟨R,_,W, by rw [h]; exact ⟨e⟩⟩

end Param

/-!
Integrality of squares of normalized traces.

`Param.Input.num` is the square of a sum over a subgroup of the p-torsion,
divided by the subgroup order. Away from p each summand is integral and the
denominator is a unit. For sufficiently large p the summands are values of
a regular function on the p-torsion scheme over the valuation ring. At p
the trace bound gives the required divisibility by the subgroup order.
-/

open Filter Recipe
open scoped LocalNorm LocalIntAlgebra

private lemma integral_crit (x : Ω)
    (h : ∀ q, ∀ σ : Ω →ₐ[ℚ] K q, ‖σ x‖ ≤ 1) :
    IsIntegral ℤ x := by
  refine (BoundedArray.facts.integral_iff x).mpr (fun n hn σ ↦ ?_)
  let q : Nat.Primes := ⟨n,hn.out⟩
  let : IsAlgClosure ℚ Ω := AlgebraicClosure.instIsAlgClosure ℚ
  let i : Ω →ₐ[ℚ] K q := IsAlgClosed.lift
  let j : K q →+* PadicComplex n := UniformSpace.Completion.coeRingHom
  let := (j.comp i.toRingHom).toAlgebra
  have eq : j ((i.comp (σ.restrictNormal Ω)) x) = σ x := σ.restrictNormal_commutes Ω x
  rw [← eq]
  exact le_trans (UniformSpace.Completion.norm_coe _).le (h q _)

lemma map_kill {D E : Type} [AddMonoid D] [AddMonoid E] {n : ℕ} {x : D} (h : n • x = 0)
    (f : D →+ E) : n • f x = 0 := by rw [← map_nsmul,h,map_zero]

lemma comp_kill {D E I : Type} [AddMonoid D] [AddMonoid E] {n : ℕ} {x : I → D}
    (h : n • x = 0) (f : D →+ E) : n • (f ∘ x) = 0 :=
  funext fun i ↦ map_kill (congrFun h i) f

namespace Param

variable {R : Type} [CommRing R] {W : Param R} {p : Nat.Primes}

structure Input (W : Param R) (p : Nat.Primes) where
  a : Fin 3 → ℕ
  a0 : a 0 = 1
  size : p.val^2 ∣ Recipe.size a
  L : AddSubgroup (W.A.pts Ω)
  [fin : Fintype L]
  kill (z : L) : p.val • z.val = 0
  stable (σ : Aut) : ∀ z ∈ L, σ • z ∈ L

attribute [instance] Input.fin

variable (d : W.Input p)

lemma Input.dvd : p.val ∣ Recipe.size d.a := dvd_trans (dvd_pow_self _ (by decide)) d.size

def Input.total (m : ℕ) (y : Fin 3 → W.A.pts Ω) :=
  ∑ z : d.L, term W.Q W.t p m d.a y z.val

def Input.num (m : ℕ) (y : Fin 3 → W.A.pts Ω) : Ω :=
  d.total m y ^ 2 / Fintype.card d.L

variable {m : ℕ} {y : Fin 3 → W.A.pts Ω}

lemma Input.map_total (hy : m^2 • y = 0) {F : Type} [Field F] [Algebra ℚ F] (i : Ω →ₐ[ℚ] F) :
    i (d.total m y) =
      ∑ z : d.L, term W.Q W.t p m d.a (W.A.mapPts i ∘ y) (W.A.mapPts i z.val) := by
  rw [total,map_sum]
  exact Finset.sum_congr rfl (fun z _ ↦
    map_term _ _ d.dvd hy (d.kill z) i.toRingHom i.comp_algebraMap)

lemma Input.galois (hy : m^2 • y = 0) (σ : Aut) :
    σ (d.num m y) = d.num m (σ • y) := by
  let e : d.L ≃ d.L :=
    { toFun z := ⟨_,d.stable σ _ z.property⟩
      invFun z := ⟨_,d.stable σ⁻¹ _ z.property⟩
      left_inv z := Subtype.ext (inv_smul_smul σ _)
      right_inv z := Subtype.ext (smul_inv_smul σ _) }
  have h : σ (d.total m y) = d.total m (σ • y) :=
    (d.map_total hy σ.toAlgHom).trans (Fintype.sum_equiv e _ _ (fun _ ↦ rfl))
  rw [num,num,map_div₀,map_natCast,map_pow,h]

private lemma away (hy : m^2 • y = 0) {q} (ne : q ≠ p) (i : Ω →ₐ[ℚ] K q) :
    ‖i (d.total m y)‖^2 ≤ ‖(Fintype.card d.L : K q)‖ := by
  rw [d.map_total hy]
  exact norm_sq_away _ W.small ne d.dvd (fun z ↦ Subtype.ext (d.kill z))
    (comp_kill hy _) (fun z ↦ map_kill (d.kill z) _)

section

local notation "O" => LocalInt (K p)
local notation "κ" => algebraMap O (K p)

private lemma regular_at (hy : m^2 • y = 0) (ψ : R →+* O) (i : Ω →ₐ[ℚ] K p)
    (e : i.toRingHom.comp ((algebraMap _ _).comp W.i) = (κ).comp ψ) :
    let T := (W.M.bc ψ).tors p.val
    ∃ (x : d.L → T.pt κ) (F : T.space.Func),
      (∀ z, (x z).val = W.M.map _ e z.val) ∧
      i (d.total m y) = ∑ z, T.space.eval (x z) F := by
  intro T
  let f := W.M.map _ e
  let x (z : d.L) : T.pt κ := ⟨f z.val,map_kill (d.kill z) _⟩
  have bij := W.M.map_bijective_valuation (show (κ).comp ψ = _ from rfl)
  choose Y hY using fun j ↦ bij.2 (f (y j))
  have tor : m^2 • Y = 0 := funext fun j ↦ bij.1 (by
    rw [Pi.smul_apply,Pi.zero_apply,map_nsmul,hY,map_zero]
    exact congrFun (comp_kill hy f) j)
  obtain ⟨F,hF⟩ := regular W.P W.s d.dvd tor
  refine ⟨x,F,fun _ ↦ rfl,?_⟩
  rw [Input.total,map_sum]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [hF κ (x z), show _ ∘ Y = f ∘ y from funext hY]
  refine (congrArg i (term_bc W.P W.s (f := W.i) (i := algebraMap ℚ Ω) p m d.a y z.val)).trans ?_
  exact map_term W.P W.s d.dvd hy (d.kill z) i.toRingHom e

end

def Integral (W : Param R) (p : Nat.Primes) :=
  ∀ d : W.Input p, ∀ m : ℕ, ∀ y, m^2 • y = 0 → IsIntegral ℤ (d.num m y)

lemma eventually_integral (W : Param R) : ∀ᶠ p in cofinite, W.Integral p := by
  filter_upwards [W.lift,W.M.norm_sq_trace_le W.i] with p lift tr d m y hy
  obtain ⟨ψ,hψ⟩ := lift
  refine integral_crit _ (fun q i ↦ ?_)
  rw [Input.num,map_div₀,map_pow,map_natCast,norm_div,norm_pow]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  by_cases h : q = p
  swap
  · exact away d hy h _
  subst q
  let O := LocalInt (K p)
  have e : i.toRingHom.comp ((algebraMap _ _).comp W.i) =
      (algebraMap O _).comp ((algebraMap _ O).comp ψ) := by
    have e : i.toRingHom.comp (algebraMap ℚ Ω) =
        (algebraMap _ _).comp (algebraMap ℚ ℚ_[p]) := Subsingleton.elim ..
    rw [← RingHom.comp_assoc,e,RingHom.comp_assoc,hψ]
    rfl
  obtain ⟨x,F,hx,h⟩ := regular_at d hy _ _ e
  rw [h]
  exact (tr ψ).2 i e d.L d.stable x hx F

lemma column (n : ℕ) [Fact n.Prime] (hn : 4 < n) : ∃ a, a 0 = 1 ∧ n^2 ∣ size a := by
  obtain ⟨x,y,h⟩ := ZMod.sq_add_sq n (-1/4)
  let s := x.val^2 + y.val^2
  have lifts : n ∣ 1 + 4*s := by
    have : (4 : ZMod n) ≠ 0 := by
      simpa using (ZMod.natCast_eq_zero_iff 4 n).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) hn)
    rw [← ZMod.natCast_eq_zero_iff]
    simp [s,h,mul_div_cancel₀ _ this]
  refine ⟨![1,(3+4*s)*x.val,(3+4*s)*y.val],rfl,?_⟩
  simp [size, Fin.sum_univ_succ]
  refine dvd_trans (pow_dvd_pow_of_dvd lifts 2) ⟨1+s, ?_⟩
  unfold s
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Param
