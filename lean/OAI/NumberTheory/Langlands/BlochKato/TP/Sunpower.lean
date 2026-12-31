module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Backlight
public import OAI.NumberTheory.Langlands.CentralBinding
public import OAI.NumberTheory.Langlands.Reel.Radiance
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.Param.ParamGood

/-! # Arithmetic light for TP -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Extensions
open _root_.Filter Reel GlobalLanglandsGroup GaloisReciprocity TimeGroup

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {F : Type} [Field F] [NumberField F]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

lemma integral_trace {X : FRep (QpBar ℓ) (AbsGal F)} {w}
    (r : Radiance X w) :
    ∃ d : ℕ, ∀ᶠ v : FinPlace F in cofinite, ∀ j : ℕ,
      IsIntegral ℤ ((v.q : QpBar ℓ)^(d*j) * X.char (v.aFrob ^ j)) := by
  obtain ⟨_,_,d,r⟩ := r
  refine ⟨d,r.mono fun v h j => ?_⟩
  rw [← X.powerSum_roots,Multiset.powerSum,pow_mul,← Multiset.sum_map_mul_left]
  apply IsIntegral.multiset_sum
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  rw [← mul_pow]
  exact (h.1.integral hy).pow j

variable [HasLoc K]
section
variable [Stabilizers K] [PrimeDistribution K] [LocPlaced K]

lemma slice_trace {X : FRep (QpBar ℓ) (AbsGal F)} {e : ClosureHom ℚ F}
    {P : Param (ZF K e)} (h : Satake ι X P) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ j : ℕ,
      ∀ z ∈ placeSlice K e v (j * Real.log v.q),
        P.char z = ι (X.char (v.aFrob^j)) := by
  filter_upwards [P.eventually_goodAt,h] with v g s j z hz
  have m : (aFrob K e v)^j ∈ placeSlice K e v (j * Real.log v.q) := by
    obtain ⟨t,x,r,n⟩ := LocPlaced.aFrob_mem e v (K := K)
    exact ⟨by simp [t],x,r,(x.DF e).pow_mem n j⟩
  change P.roots (aFrob K e v)⁻¹ = (X.roots v.gFrob).map ι at s
  rw [← P.sum_roots,g.roots_eq_of_slice hz m,P.roots_pow,
    ← inv_inv (aFrob K e v),P.roots_inv,s,
    ← X.sum_roots,X.roots_pow,show v.aFrob = v.gFrob⁻¹ by rw [v.gFrob_eq,inv_inv],
    X.roots_inv,map_multiset_sum]
  simp [Multiset.map_map]

end
variable [PeriodRings] [Weak K] [LiftAPI K] {X : FRep (QpBar ℓ) (AbsGal ℚ)}

section

lemma find_light (h : X.Geometric) (s : X.Simple) (w : X.HasWeight ι (-1)) :
    ∃ Y : UDual K, Y.dim = X.dim ∧
      ∀ z : ZF K (.id ℚ), Y.char z.2 = (centralParam K (.id ℚ) ι X).dual.char z := by
  let P := (centralParam K (.id ℚ) ι X).dual
  let k := (KF.rational K (.id ℚ)).symm
  let Q : Param K := P.comp
    ((ContinuousMonoidHom.inr ..).comp ⟨k.toMulEquiv.toMonoidHom,k.continuous⟩)
  let g := (ContinuousMonoidHom.snd ..).comp (ZF.subtype K (.id ℚ))
  have a : Q.comp g = P := by
    apply Param.ext
    funext z
    change (centralParam ..).dual.char (1,z.2) = (centralParam ..).dual.char z
    rw [centralParam.dual_char K _ h w,centralParam.dual_char K _ h w]
  have qs : Q.Simple := Param.simple_of_comp Q g (by
    rw [a]; exact centralParam.dual_simple K _ ι h s)
  obtain ⟨Y,e⟩ : ∃ Y : UDual K, Y.toParam = Q :=
    ⟨_,Q.toParam_irrep Q.unitary_of_compact qs⟩
  rw [← e] at a
  refine ⟨Y,?_,fun z => ?_⟩
  · rw [← Y.dim_toParam,← Y.toParam.dim_comp g,a]
    unfold P centralParam
    rw [Param.dual_dual,Param.dim_twist]
    exact (satake K _ ι h).dim
  · rw [← Y.char_toParam]
    exact congrArg (fun p => p.char z) a

theorem light_exists [LocalWDData] (H : HilbRep (TimeGroup K)) [CentralMultiplicity H]
    (h : X.Geometric) (s : X.Simple) (w : X.HasWeight ι (-1))
    {D : Type} [Fintype D] [DecidableEq D] (d : X.dim = Fintype.card D) :
    ∃ U : K → Matrix D D ℂ, Bright H U (X.ordL ι ∅).toNat ∧ ∀ z : ZF K (.id ℚ),
      (Real.sqrt (scale z) : ℂ) * (U z.2).trace = (aut K (.id ℚ) ι X).char z := by
  obtain ⟨Y,yd,c⟩ := find_light (K := K) h s w
  let e : Fin Y.dim ≃ D := Fintype.equivOfCardEq (by simp [yd,d])
  obtain ⟨U,hU,t⟩ := (backlight H h w Y c).reindex e
  refine ⟨U,hU,fun z => ?_⟩
  rw [t]
  change _ * Y.char z.2 = _
  rw [c,centralParam,Param.dual_dual,Param.char_twist,scale,Real.sqrt_eq_rpow,← Real.exp_mul,Complex.ofReal_exp]
  -- char twist = exp * char
  rw [show HasTime.time z = z.1.toAdd from rfl]
  push_cast
  rw [← mul_assoc,← Complex.exp_add]
  ring_nf
  simp

end

end OAI.NumberTheory.Langlands.BlochKato.TP
