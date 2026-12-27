module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Voice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Theta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Pulling back to the upper half-plane

Interior holomorphy and cuspidal vanishing via valuative properness.
`turn` precomposes an abelian variety point; `tune` pulls back
a differential to a function; it intertwines `turn` with weight-two slash.
-/

public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct

open scoped LaurentSeries
open UpperHalfPlane Auto Filter Topology

def tick : Mer →ₐ[ℂ] DualNumber Mer where
  toFun f := ⟨f, Mer.theta f⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_one' := TrivSqZeroExt.ext rfl Mer.theta.map_one_eq_zero
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add Mer.theta _ _)
  map_mul' x y := TrivSqZeroExt.ext rfl (by
    change Mer.theta _ = _ + Mer.theta x * y
    rw [mul_comm (Mer.theta x)]
    exact Mer.theta.leibniz x y)
  commutes' c := TrivSqZeroExt.ext rfl (Mer.theta.map_algebraMap c)

variable (S : Subalgebra ℂ Mer) (hs : ∀ f : S, Mer.theta f ∈ S)

include hs in
private def tap : S →ₐ[ℂ] DualNumber S where
  toFun f := ⟨f, ⟨_,hs f⟩⟩
  map_zero' := TrivSqZeroExt.ext rfl (Subtype.ext (map_zero _))
  map_one' := TrivSqZeroExt.ext rfl (Subtype.ext Mer.theta.map_one_eq_zero)
  map_add' _ _ := TrivSqZeroExt.ext rfl (Subtype.ext (map_add Mer.theta _ _))
  map_mul' x y := TrivSqZeroExt.ext rfl (Subtype.ext (by
    change Mer.theta _ = _ + Mer.theta x * y
    rw [mul_comm (Mer.theta x)]
    exact Mer.theta.leibniz x y))
  commutes' c := TrivSqZeroExt.ext rfl (Subtype.ext (Mer.theta.map_algebraMap c))

variable {K : Type} [Field K] [Algebra ℂ K] {A : AV ℚ}

-- If θ preserves a subalgebra meeting K in a valuation ring,
-- differentiating a K-point can equally be done there.
private lemma ticker (i : K →ₐ[ℂ] Mer) (h : ∀ f : K, i f ∈ S ∨ i f⁻¹ ∈ S)
    (x : A.pt (via K)) (w : Forms A) :
    ∃ y : A.pt (via S), voice tick (remap i.toRingHom x) w =
      S.val (voice (tap S hs) y w) := by
  let R := S.comap i
  let V : ValuationSubring K := ⟨R.toSubring,h⟩
  have : ValuationRing R := inferInstanceAs (ValuationRing V)
  have : IsFractionRing R K := inferInstanceAs (IsFractionRing V K)
  obtain ⟨y,hy⟩ := (A.map_bijective_valuation (a := via R) (Subsingleton.elim ..)).2 x
  let j := (i.comp R.val).codRestrict S (fun r => r.property)
  refine ⟨remap j.toRingHom y, ?_⟩
  change remap R.val.toRingHom y = x at hy
  rw [←hy, voice_remap, voice_remap, voice_remap, ←voice_echo]
  exact congrArg (fun d => voice d y w) (AlgHom.ext fun _ => rfl)

private lemma sign (s : ℂ⸨X⸩) :
    0 ≤ s.orderTop ∨ 0 ≤ s⁻¹.orderTop := by
  by_cases h : s = 0
  · simp [h]
  by_contra! e
  have h' : s.orderTop + s⁻¹.orderTop ≤ s.orderTop + 0 := add_le_add le_rfl e.2.le
  rw [add_zero] at h'
  have := h'.trans_lt e.1
  rw [←HahnSeries.orderTop_mul, mul_inv_cancel₀ h,HahnSeries.orderTop_one] at this
  exact lt_irrefl _ this

theorem ticking_hol (i : K →ₐ[ℂ] Mer) (x : A.pt (via K)) (w : Forms A) :
    (voice tick (remap i.toRingHom x) w).Hol := by
  intro z
  let R := Mer.regRing z
  have h : ∀ f : K, i f ∈ R ∨ i f⁻¹ ∈ R := by
    intro f
    change Mer.Reg _ z ∨ Mer.Reg _ z
    rw [Mer.reg_iff, Mer.reg_iff, map_inv₀, map_inv₀]
    exact sign _
  obtain ⟨y,hy⟩ := ticker R (fun f => Mer.Reg.theta f.property) i h x w
  rw [hy]
  exact (voice (tap R _) y w).property

variable (N : ℕ) [NeZero N]

private def tail : Subalgebra ℂ Mer where
  carrier := {f | ∃ s, f.HasQ N s ∧ 0 ≤ s.orderTop}
  add_mem' := by
    rintro f g ⟨s,h,h'⟩ ⟨t,k,k'⟩
    exact ⟨_,h.add k,(le_min h' k').trans HahnSeries.min_orderTop_le_orderTop_add⟩
  mul_mem' := by
    rintro f g ⟨s,h,h'⟩ ⟨t,k,k'⟩
    exact ⟨_,h.mul k,by rw [HahnSeries.orderTop_mul]; exact add_nonneg h' k'⟩
  algebraMap_mem' c := by
    refine ⟨_,Mer.q_const (NeZero.pos _) c,?_⟩
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
    exact HahnSeries.orderTop_single_le

private theorem stable (f : tail N) : Mer.theta f ∈ tail N := by
  obtain ⟨s,h,h'⟩ := f.property
  refine ⟨_,h.theta, ?_⟩
  rw [HahnSeries.le_orderTop_iff_forall] at h' ⊢
  intro n hn
  simp [h' n hn]

private def ct (f : tail N) : ℂ := f.property.choose.coeff 0

private lemma converges (f : tail N) :
    Tendsto f.val atImInfty (𝓝 (ct N f)) :=
  f.property.choose_spec.1.limit f.property.choose_spec.2

private lemma high (f : tail N) :
    ∀ᶠ z in atImInfty, f.val.Reg z :=
  f.property.choose_spec.1.growth.reg

private def last : tail N →ₐ[ℂ] ℂ where
  toFun := ct N
  map_zero' := by
    refine tendsto_nhds_unique (converges N _) ?_
    change Tendsto (fun z => (0:Mer) z) _ _
    simp
  map_one' := by
    refine tendsto_nhds_unique (converges N _) ?_
    change Tendsto (fun z => (1:Mer) z) _ _
    simp
  map_add' f g := by
    refine tendsto_nhds_unique (converges N _)
      (((converges N f).add (converges N g)).congr' ?_)
    filter_upwards [high N f, high N g] with z hz kz using (hz.add_apply kz).symm
  map_mul' f g := by
    refine tendsto_nhds_unique (converges N _)
      (((converges N f).mul (converges N g)).congr' ?_)
    filter_upwards [high N f, high N g] with z hz kz using (hz.mul_apply kz).symm
  commutes' c := by
    refine tendsto_nhds_unique (converges N _) ?_
    change Tendsto (fun z => algebraMap ℂ Mer c z) _ _
    simp

-- Reducing differentiation to the limit at infinity gives zero.
private lemma last_silent (f : tail N) :
    (((echo (last N)).comp (tap (tail N) (stable N))) f).snd = 0 := by
  let g : tail N := ⟨_,stable N f⟩
  change g.property.choose.coeff 0 = 0
  rw [g.property.choose_spec.1.unique f.property.choose_spec.1.theta]
  simp

theorem ticking_vanish (i : K →ₐ[ℂ] Mer) (h : ∀ f : K, ∃ s, (i f).HasQ N s)
    (x : A.pt (via K)) (w : Forms A) :
    IsZeroAtImInfty (voice tick (remap i.toRingHom x) w) := by
  have h' (f : K) : i f ∈ tail N ∨ i f⁻¹ ∈ tail N := by
    obtain ⟨s,hs⟩ := h f
    rw [map_inv₀]
    exact (sign s).imp (fun h => ⟨_, hs, h⟩) (fun h => ⟨_,hs.inv,h⟩)
  obtain ⟨y,hy⟩ := ticker (tail N) (stable N) i h' x w
  rw [hy]
  have hc := voice_silent _ (last_silent N) y w
  rw [voice_echo] at hc
  unfold IsZeroAtImInfty ZeroAtFilter
  rw [←hc]
  exact converges N _

open CongruenceSubgroup
open scoped MatrixGroups ModularForm

private def rate (g : GQ) (z : ℍ) : ℂ :=
  g.real.1.det / denom g.real z ^ 2

private lemma smooth (g : GQ) (z : ℍ) :
    AnalyticAt ℂ (rate g ∘ ofComplex) z := by
  have hc : AnalyticAt ℂ (fun w => (ofComplex w : ℂ)) z :=
    analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm
  apply analyticAt_const.div
  · exact ((analyticAt_const.mul hc).add analyticAt_const).pow _
  · exact pow_ne_zero _ (denom_ne_zero _ _)

private def speed (g : GQ) : Mer := Mer.ofHol _ (smooth g)

private lemma speed_slash (g : GQ) (f : Mer) :
    Mer.theta (Mer.slash g f) = speed g * Mer.slash g (Mer.theta f) := by
  apply Mer.eq_of_germ I
  refine EventuallyEq.trans ?_ (Mer.mul_germ ..).symm
  filter_upwards [Mer.nearby (Mer.slash g f) I] with z hz
  rw [Pi.mul_apply, Function.comp_apply, hz.theta_slash_apply, mul_comm]
  simp only [Function.comp_apply, Mer.slash_apply]
  rfl

private lemma rate_slash (g : GQ) (z : ℍ) (f : ℍ → ℂ) :
    rate g z * f (g.real • z) = (f ∣[(2:ℤ)] g.real) z := by
  rw [ModularForm.slash_apply, abs_of_pos g.det_real_pos]
  rw [σ, _root_.ite_eq_left g.det_real_pos]
  simp [rate,div_eq_mul_inv]
  rw [mul_comm _ (f _), ←mul_assoc]

private def beat := tick.comp F.mer

@[expose] def turn (g : GQ) : A.pt (via F) →+ A.pt (via F) :=
  remap (F.slash g).toRingHom

private lemma beat_turn (g : GQ) (x : A.pt (via F)) (w : Forms A) :
    voice beat (turn g x) w = speed g * Mer.slash g (voice beat x w) := by
  let i := (F.slash g).toAlgHom
  let j := (Mer.slash g).toAlgHom
  have h : beat.comp i = (pitch (speed g)).comp ((echo j).comp beat) := by
    apply AlgHom.ext
    intro f
    apply TrivSqZeroExt.ext
    · exact F.mer_slash _ _
    · change Mer.theta (F.mer (F.slash g f)) = speed g * _
      rw [F.mer_slash, speed_slash]
      rfl
  change voice _ (remap i.toRingHom _) _ = _
  rw [voice_remap, h, voice_pitch, voice_echo]
  rfl

private lemma bright_sound (x : A.pt (via F)) (w : Forms A) :
    (voice beat x w).Hol := by
  unfold beat
  rw [← voice_remap]
  exact ticking_hol _ _ _

def tune : A.pt (via F) →+ (Forms A →ₗ[ℂ] (ℍ → ℂ)) where
  toFun x := LinearMap.pi fun z => (Mer.eval z).toLinearMap.comp
    ((voice beat x).codRestrict Mer.holRing.toSubmodule (bright_sound x))
  map_zero' := by
    ext w z
    change voice beat 0 w z = 0
    rw [map_zero, LinearMap.zero_apply, Mer.zero_apply]
  map_add' x y := by
    ext w z
    change voice beat _ w z = _
    rw [map_add, LinearMap.add_apply]
    exact (bright_sound _ _ z).add_apply (bright_sound _ _ z)

private lemma tune_eq (x : A.pt (via F)) (w : Forms A) :
    tune x w = voice beat x w := rfl

lemma tune_turn (g : GQ) (x : A.pt (via F)) (w : Forms A) :
    tune (turn g x) w = tune x w ∣[(2:ℤ)] g.real := by
  ext z
  rw [tune_eq,tune_eq,←rate_slash,beat_turn]
  have hs : (speed g).Reg z := Mer.hol_ofHol _ _ _
  rw [hs.mul_apply ((bright_sound _ _).slash g z), Mer.slash_apply]
  rfl

lemma tune_int (γ : SL(2, ℤ)) (x : A.pt (via F)) (w : Forms A) :
    tune (turn (GQ.int γ) x) w = tune x w ∣[(2:ℤ)] γ := by
  rw [tune_turn, GQ.real_int]
  rfl

lemma tune_same {x y : A.pt (via F)} (h : Same x y) :
    tune x = tune y := by
  obtain ⟨c,rfl⟩ := h
  ext w
  simp [tune_eq, voice_konst]

lemma tune_app {B : AV ℚ} (t : A.toGS ⟶ B.toGS) (x : A.pt (via F)) (w : Forms B) :
    tune (t.app _ x) w = tune x (w.comp t.lie) := by
  rw [tune_eq,tune_eq,voice_app]

variable {N}

private lemma tune_vanish (x : A.pt (via (F.levelField N)))
    (w : Forms A) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (tune (widen x) w ∣[(2:ℤ)] γ) := by
  rw [←tune_int,tune_eq,beat,←voice_remap, turn,widen,remap_remap,remap_remap]
  let i := F.mer.comp ((F.slash (GQ.int γ)).toAlgHom.comp (F.levelField N).val)
  refine ticking_vanish N i ?_ x w
  intro f
  exact ⟨_,((F.mem_levelField.mp f.property).slash γ).hasQ (NeZero.pos _)⟩

@[expose] def shine (σ : ℂ ≃+* ℂ) : A.pt (via F) →+ A.pt (via F) :=
  remap (F.gal σ).toRingHom

structure Ready (N : ℕ) (x : A.pt (via F)) : Prop where
  slash (γ : SL(2, ℤ)) (h : γ ∈ Gamma1 N) : turn (GQ.int γ) x = x
  gal (σ : ℂ ≃+* ℂ) : shine σ x = x

abbrev Cusp (N : ℕ) := CuspForm (Gamma1 N) 2

variable {x : A.pt (via (F.levelField N))}

/-- Pull back Lie forms, giving weight-two cusp forms. -/
def sing (h : Ready N (widen x)) : Forms A →ₗ[ℂ] Cusp N where
  toFun w :=
    { toFun := tune (widen x) w
      slash_action_eq' := by
        rintro _ ⟨γ,hγ,rfl⟩
        exact (tune_int γ (widen x) w).symm.trans (by rw [h.slash γ hγ])
      holo' := fun z => mdifferentiableAt_iff.mpr
        (AnalyticAt.differentiableAt (bright_sound _ _ z))
      zero_at_cusps' := by
        intro c hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono ?_)]
        · exact fun γ _ => tune_vanish x w γ
        · rintro _ ⟨γ,hγ,rfl⟩
          exact ⟨γ,rfl⟩ }
  map_add' u v := DFunLike.coe_injective (map_add (tune _) _ _)
  map_smul' c w := DFunLike.coe_injective (map_smul (tune _) _ _)

theorem sing_coe (h : Ready N (widen x)) (w : Forms A) :
    (sing h w : ℍ → ℂ) = tune (widen x) w := by rfl

open scoped Polynomial

omit [NeZero N] in
theorem tune_injective (hx : Bright x) :
    Function.Injective (tune (widen x)) := by
  let L := F.over N
  let a := (IsScalarTower.toAlgHom ℂ (RatFunc ℂ) L).comp
    (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ))
  let := a.toRingHom.toAlgebra
  have : IsScalarTower ℂ ℂ[X] L := IsScalarTower.of_algebraMap_eq
    fun r => (a.commutes r).symm
  have : IsScalarTower ℂ[X] (RatFunc ℂ) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyEtale ℂ[X] (RatFunc ℂ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℂ[X])
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc ℂ) L
  have := Algebra.FormallyEtale.comp ℂ[X] (RatFunc ℂ) L
  let i := L.val.restrictScalars ℂ
  have hj : ((beat.comp i) (algebraMap ℂ[X] L Polynomial.X)).snd ≠ 0 := by
    change Mer.theta (F.mer (algebraMap (RatFunc ℂ) F
      (algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X))) ≠ 0
    rw [RatFunc.algebraMap_X,F.baseC_X]
    exact F.theta_j_ne
  intro v w h
  let y : A.pt (via L) := x
  have hy : Bright y := hx
  refine voice_injective hy (beat.comp i) hj ?_
  rw [←voice_remap,←voice_remap]
  exact Mer.ext (congrFun h)

theorem sing_injective (h : Ready N (widen x)) (hx : Bright x) :
    Function.Injective (sing h) := fun _ _ e => tune_injective hx (congrArg DFunLike.coe e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
