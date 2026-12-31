module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWarpBlowup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon

/-!
# Single-patch warp law

Proof of `Mem.WarpTheory` combining the centered estimate,
shuttered-ray properties and longitude localization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section

/-!
## Support and regularity of the phase-fiber-localized shot

A Weyl shift and a rotation away from its centered counterpart.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory]

open KSpin

variable {p : Post} {ℓ : K} {r m : ℝ}
  (hr : WarpPitch r m ℓ) (hp : p.Mild m)
  {v : Taper} (hv : Band m v) {u : Tile} (hu : Band m u)

include hr hp hv hu

theorem band_blow (j : Fin 2) : Band (500*m) (p.blowup ℓ j v u) where
  lifts := (Mast.const hp).blowL hr (.const hv) (.const hu) .id j
  support _ h := (support_blow hr hp hv hu h).mono (by linarith [hr.nonneg])
  hol x := (model_hol hr hp hv hu j x).1

theorem band_emit : Band (500*m) (p.emit v u) where
  lifts := (Mast.const hp).emitL (.const hv) (.const hu) .id
  support _ h := (support_emit hr hp hv hu h).mono (by linarith [hr.nonneg])
  hol x := (model_hol hr hp hv hu 0 x).2

omit hr hv hu

theorem pass (j : Fin 2) : p.blowup ℓ j v u =
    (2*K.pi/ℓ^2) • weylShift (-(ℓ⁻¹ • p.center)) (p.shot ℓ j 0 v u) := by
  have h : pairZ p.ζ p.Z = 2 * (p.L.τ*p.f) := by
    rw [pair_axes p, axes_Z, axes_ζ]
    simp
    linear_combination 2*p.L.τ * C_sq hp
  funext x
  simp only [blowup, Pi.smul_apply, weylShift, smul_eq_mul, center, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, pairZ_neg_left, pairZ_sub_right,
    pairZ_smul_left, pairZ_smul_right, pairZ_neg_right, h]
  rw [sub_neg_eq_add, add_comm x]
  ring_nf

def hub (p : Post) (ℓ θ : K) : Zond := ℓ⁻¹ • (phase θ p.Z, phase θ p.ζ)

include hr hu

theorem rotate (j : Fin 2) (θ : K) :
    p.shot ℓ j θ v u =
      KC.phase (winding j * θ) • ratio ℓ •
        weylShift (hub p ℓ θ) (p.blowup ℓ j v u ∘ phase (-θ)) := by
  funext z
  let x := phase (-θ) z
  have e : z = phase θ x := by simp [x, ← phase_add]
  have o := kOrth_phase θ
  have f1 : (hub p ℓ θ).1 = phase θ (ℓ⁻¹ • p.center).1 :=
    (o.linear.map_smul ..).symm
  have f2 : (hub p ℓ θ).2 = phase θ (ℓ⁻¹ • p.center).2 :=
    (o.linear.map_smul ..).symm
  have h := shot_phase hr.toPitch hp hu j v θ 0 x
  rw [zero_add] at h
  rw [e, h, Pi.smul_apply,
    smul_eq_mul, Pi.smul_apply, weylShift, f1, f2, ← o.linear.map_smul,
    ← o.linear.map_sub, o, ← o.linear.map_sub, Function.comp_apply, ← phase_add,
    neg_add_cancel, phase_zero, ← weylShift, pass hp, weylShift_real, weylShift_weylShift_neg,
    Pi.smul_apply, smul_smul]
  have hr' : ratio ℓ * (2*K.pi/ℓ^2) = 1 := by
    unfold ratio
    field_simp [hr.pos.ne', K.pi_ne_zero]
  rw [hr', one_smul]

include hv
variable [LinChangeTheory]

theorem band_shot (j : Fin 2) (θ : K) : Band (r+10000*m) (p.shot ℓ j θ v u) := by
  have h : 500*m ≤ r + 10000*m := by linarith [hr.nonneg, hr.room]
  have hc := (la hp hr.nonneg).price_center
  have o := kOrth_phase θ
  have d : Price (-(r+10000*m)) (hub p ℓ θ) := (hr.price.inv.price.smul
    ((o.price_iff.mpr hc.fst).pair (o.price_iff.mpr hc.snd))).mono (by linarith [hr.nonneg])
  rw [rotate hr hp hu]
  have k := (kOrth_phase (-θ)).band_comp (band_blow hr hp hv hu j)
  exact (((k.mono h h).band_weylShift d).const_smul (ratio ℓ)).const_smul (KC.phase _)

theorem kwin_shot (j : Fin 2) {θ : K} {z : Zond}
    (h : kwin kVac (p.shot ℓ j θ v u) z ≠ 0) : Price (-10000*m) (z - hub p ℓ θ) := by
  have k := (kOrth_phase (-θ)).band_comp (band_blow hr hp hv hu j)
  rw [rotate hr hp hu, kwin_smul_right, kwin_real_right, Pi.smul_apply, Pi.smul_apply,
    softZ_kVac.kwin_weylShift_right k.softZ] at h
  have n : 0 ≤ 500*m := by linarith [hr.nonneg]
  apply (((band_kVac.mono n n).kwin k).support _ _).mono (by linarith)
  intro e
  exact h (by rw [e, mul_zero, smul_zero, smul_zero])

theorem kwig_blow {w : Taper} (hw : Band m w) {t : Tile} (ht : Band m t)
    (j i : Fin 2) (x : Zond) :
    kwig (p.blowup ℓ j v u) (p.blowup ℓ i w t) x =
      (2*K.pi/ℓ^2)^2 • kwig (p.shot ℓ j 0 v u) (p.shot ℓ i 0 w t) (ℓ⁻¹ • p.center + x) := by
  rw [pass hp, pass hp, kwig_real_left, kwig_real_right, Pi.smul_apply, Pi.smul_apply,
    smul_smul, (band_shot hr hp hv hu j 0).softZ.kwig_weylShift
      (band_shot hr hp hw ht i 0).softZ, sub_neg_eq_add, add_comm x, ← sq]

omit hp hv hu

theorem Mast.shotL {A S : Type} [Reps A S] {s : Set A} {p : A → Post}
    (hp : Mast s m p) {v : A → Taper} (hv : Cargo s m v) {u : A → Tile} (hu : Cargo s m u)
    {θ : A → K} (ht : LiftsOn θ s) {x : A → Sp} (hx : LiftsOn x s) (j : Fin 2) :
    LiftsOn (fun i => (p i).shot ℓ j (θ i) (v i) (u i) (x i)) s := by
  have l : LiftsOn (fun i => hub (p i) ℓ (θ i)) s :=
    (LiftsOn.const _).smul ((lift_phase ht hp.pos).pair (lift_phase ht hp.mom))
  have m := hp.blowL hr hv hu (lift_phase ht.neg (hx.sub l.fst)) j
  have d := (l.snd.pairZ (hx.sub ((LiftsOn.const (1/2 : K)).smul l.fst))).phase
  refine ((((LiftsOn.const (winding j)).mul ht).phase).mul
    ((LiftsOn.const (ratio ℓ)).smul (d.mul m))).congr ?_
  intro i hi
  dsimp only
  rw [rotate hr (hp.mild _ hi) (hu.band _ hi)]
  rfl

end Post.Warp
end

/-!
## Shot average and reconstruction of the ray
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]

open scoped ComplexConjugate
open Set

def tickle : Taper := fun x => conj (kVac x) * kVac x

variable {r m : ℝ} {ℓ : K}

theorem tickle_band (hm : 0 ≤ m) : Band m tickle :=
  (band_kVac.conj.mul band_kVac).mono hm hm

theorem tickle_price : Price 0 tickle := fun x => by
  simpa [tickle] using ((price_kVac.apply x).conj.mul (price_kVac.apply x))

theorem tickle_int : integralZ volumeZ tickle = 1 := by
  rw [← kip2_kVac (A:=K), kip2_kc]
  rfl

def windup (ℓ : K) (v : Taper) : Taper := fun x => v (wrapAngle x/ℓ)

theorem periodic_windup (v : Taper) : PeriodicAngle (windup ℓ v) :=
  periodicAngle_wrapAngle.post (fun t => v (t/ℓ))

section
variable (hr : Pitch r m ℓ) {v : Taper} (hv : Band m v)
include hr hv

theorem tick_supp (x : K) (hx : v x ≠ 0) : |x| < K.pi / ℓ :=
  (lt_div_iff₀' hr.pos).mpr (by
    simpa [abs_mul, abs_of_pos hr.pos] using tiny_pi (little hr (hv.support _ hx)))

theorem lifts_windup : Lifts (windup ℓ v) :=
  lifts_wrapAngle_div hr.pos hv.lifts (tick_supp hr hv)

theorem windup_int (a : K) :
    (∫ᶻ t, windup ℓ v (a-t) ∂circleZ) =
      (ℓ/(2*K.pi)) • integralZ volumeZ v := by
  have p := periodic_windup (ℓ:=ℓ) v
  have l := lifts_windup hr hv
  simp only [sub_eq_add_neg]
  rw [circleZ_neg (p.translate' a) (((LiftsOn.const a).add .id).post l),
    circleZ_translate' a p l, ← circleZ_wrapAngle_div hr.pos hv.lifts (tick_supp hr hv),
    smul_smul, div_mul_div_cancel₀ K.two_pi_pos.ne', div_self hr.pos.ne', one_smul]
  rfl

theorem shot_avg (p : Post) (j : Fin 2) (u : Tile) (z : Sp) :
    (∫ᶻ θ, p.shot ℓ j θ v u z ∂circleZ) =
      (ℓ/(2*K.pi)) • (integralZ volumeZ v * p.ray ℓ j u z) := by
  change (∫ᶻ θ, windup ℓ v (eyeAngle _ _ z - θ) * _ ∂circleZ) = _
  rw [integralZ_mul_const_c, windup_int hr hv, smul_mul_assoc]

end

theorem Cargo.fst {A S B V X T : Type} [Reps A S] [Reps B V] [Reps X T]
    [Prices X] [Arcs X] [Sub X] {s : Set A} {t : Set B} {u : A → X → KC}
    (hu : Cargo s m u) : Cargo (s ×ˢ t) m (fun h => u h.1) :=
  hu.comp (.fst .id) (fun _ h => h.1)

theorem Mast.fst {A S B V : Type} [Reps A S] [Reps B V]
    {s : Set A} {t : Set B} {p : A → Post} (hp : Mast s m p) :
    Mast (s ×ˢ t) m (fun h => p h.1) :=
  hp.comp (.fst .id) (fun _ h => h.1)

variable [GenericTheory]

theorem Cargo.band_int {A S X T : Type} [Reps A S] [Reps X T]
    [Prices X] [Arcs X] [Sub X] {μ : MeasureZ A} [μ.Finite]
    {u : A → X → KC} (hu : Cargo μ.set m u) :
    Band m (fun x => ∫ᶻ i, u i x ∂μ) where
  lifts := LiftsOn.integralZ_finite (hu.lifts.comp (.pair (.snd .id) (.fst .id))
    (fun _ h => ⟨h.2, h.1⟩))
  support x h := by
    by_contra hn
    exact h ((integralZ_congr (fun i hi => (hu.band i hi).eq_zero hn)).trans (integralZ_zero μ))
  hol y _ ax dx := arc_integralZ_finite
    (fun i hi => (hu.band i hi).hol y ax dx) (fun _ _ => hu.eval (.const _))

variable (hr : WarpPitch r m ℓ)
include hr

theorem unshoot (p : Post) (j : Fin 2) (u : Tile) (z : Sp) :
    p.ray ℓ j u z = (2*K.pi/ℓ) • ∫ᶻ θ, p.shot ℓ j θ tickle u z ∂circleZ := by
  rw [shot_avg hr.toPitch (tickle_band hr.nonneg), tickle_int, one_mul, smul_smul,
    div_mul_div_cancel₀ hr.pos.ne', div_self K.two_pi_pos.ne', one_smul]

theorem Mast.rayL {A S : Type} [Reps A S] {s : Set A} {p : A → Post} (hp : Mast s m p)
    {u : A → Tile} (hu : Cargo s m u) {x : A → Sp} (hx : LiftsOn x s) (j : Fin 2) :
    LiftsOn (fun i => (p i).ray ℓ j (u i) (x i)) s := by
  simp only [unshoot hr]
  refine (LiftsOn.const _).smul (LiftsOn.integralZ_finite ?_)
  exact hp.fst.shotL hr (.const (tickle_band hr.nonneg)) hu.fst (.snd .id)
    (hx.comp (.fst .id) (fun _ h => h.1)) j

theorem band_ray {p : Post} (hp : p.Mild m) {u : Tile} (hu : Band m u) (j : Fin 2) :
    Band (r+10000*m) (p.ray ℓ j u) := by
  have b := tickle_band hr.nonneg
  have c : Cargo circleZ.set (r+10000*m) (fun θ => p.shot ℓ j θ tickle u) :=
    ⟨(Mast.const hp).shotL hr (.const b) (.const hu) (.fst .id) (.snd .id) j,
      fun _ _ => band_shot hr hp b hu j _⟩
  rw [funext (unshoot hr p j u)]
  exact c.band_int.const_smul _

end Post.Warp
end

/-!
## The warp law
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

open Set

variable {r m : ℝ} {ℓ : K} {p : Post}

section
variable {X T : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X T] [AddCommGroup T] [Module ℝ T] [RepsCart X T]

variable {A : Type}

theorem fence {s : Set A} {f : A → X → KC} (a : ℝ)
    (h : ∀ i ∈ s, ∀ x, f i x ≠ 0 → Price a x) : SupportFamilyZ f s volumeZ.set := by
  obtain ⟨t,ht,e⟩ := WarpCov.encl (A:=X) a
  rw [volumeZ_set]
  exact ⟨t,ht,subset_univ _, fun _ hi _ _ hx => e _ (h _ hi _ hx)⟩

variable {S : Type} [Reps A S]

theorem exchange {μ : MeasureZ A} [μ.Finite] {f : A → X → KC} (a : ℝ)
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ))
    (h : ∀ i ∈ μ.set, ∀ x, f i x ≠ 0 → Price a x) :
    (∫ᶻ i, (∫ᶻ x, f i x) ∂μ) = ∫ᶻ x, (∫ᶻ i, f i x ∂μ) :=
  integralZ_swap (by rwa [volumeZ_set])
    ((fence a h).uncurry_of_compact MeasureZ.Finite.compact_set)
end

section
variable {A S : Type} [Reps A S] {μ : MeasureZ A} [μ.Finite] {u : A → Tile}

theorem spect_int (hu : Cargo μ.set m u) (d e b : K) :
    p.spect (fun x => ∫ᶻ i, u i x ∂μ) d e b = ∫ᶻ i, p.spect (u i) d e b ∂μ := by
  simp only [← integral_kernel, integralZ_smul]
  rw [exchange (-m)]
  · simp only [kernel, straw, integralZ_const_mul_c]
    rfl
  · have l := LiftsOn.id (U:=μ.set ×ˢ (univ : Set K))
    exact ((LiftsOn.const _).mul l.snd).neg.phase.mul
      (hu.fst.eval (((LiftsOn.const _).add ((LiftsOn.const _).mul l.snd)).pair
        (lifts_arr2 l.snd (.const _))))
  · intro i hi a h
    exact ((hu.band i hi).support (tip p.L.σ ((d,b),a)) (right_ne_zero_of_mul h)).snd 0

theorem ray_int (hr : WarpPitch r m ℓ) (hp : p.Mild m) (j : Fin 2)
    (hu : Cargo μ.set m u) (z : Sp) :
    p.ray ℓ j (fun x => ∫ᶻ i, u i x ∂μ) z = ∫ᶻ i, p.ray ℓ j (u i) z ∂μ := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp [ray_at_zero]
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=p) hr.pos hz
  rw [formula hr.toPitch hp hu.band_int j hd he, spect_int hu,
    ← integralZ_const_mul_c, ← integralZ_smul, ← integralZ_smul]
  exact integralZ_congr fun _ hi => (formula hr.toPitch hp (hu.band _ hi) j hd he b χ).symm

end

variable (hr : WarpPitch r m ℓ)
include hr

theorem widen : 500*m ≤ 10000*m := by linarith [hr.nonneg]

theorem rayLaw (hp : p.Mild m) (j : Fin 2) {u : Tile} (hu : Band m u) :
    p.RayLaw r m ℓ j u where
  band := band_ray hr hp hu j
  price ha := (price_ray hr hp hu ha j).mono (by linarith [hr.nonneg])
  phase := ray_phase hr.toPitch hp hu j
  shift := ray_shift hr.toPitch hp hu j
  helicity := ray_hel hr.toPitch hp hu j

theorem shotLaw (hp : p.Mild m) (j : Fin 2) {v : Taper} (hv : Band m v)
    {u : Tile} (hu : Band m u) :
    p.ShotLaw r m ℓ j v u where
  band := band_shot hr hp hv hu j
  phase := shot_phase hr.toPitch hp hu j _
  shift := shot_shift hr.toPitch hp hu j _
  avg := shot_avg hr.toPitch hv p j u
  kwin_ne := kwin_shot hr hp hv hu j
  band_blowup := (band_blow hr hp hv hu j).mono (widen hr) (widen hr)
  band_emit := (band_emit hr hp hv hu).mono (widen hr) (widen hr)
  price_emit ha hb := (price_emit hr hp hu ha hb).mono (by linarith [hr.nonneg])
  approx ha hb := (approx hr hp hv hu ha hb j).mono (by linarith [hr.nonneg])
  odd ha hb i := (odd hr hp hv hu ha hb j i).mono (by linarith [hr.nonneg])

theorem law : WarpLaw r m ℓ where
  ray hp := rayLaw hr hp
  shot hp := shotLaw hr hp
  near_eye {p} hp {z} hz := by
    let x := z - ℓ⁻¹ • p.Z
    have h : Near r m ℓ p x := ⟨hr,hp,hz.mono (by linarith [hr.nonneg])⟩
    rw [show z = origin p ℓ x from (add_sub_cancel ..).symm, h.eye]
    exact (hr.price.price.mul h.rollIn_price).mono (by linarith [hr.nonneg])
  kwig_blowup hp j i _ _ hv hw _ _ hu ht := kwig_blow hr hp hv hu hw ht j i
  arc_blowup hp hp' j _ av hv _ au hu x :=
    (float_win hr (move_mono hp (widen hr)) hp' hv av hu au j (.const x)
      (fun _ _ => by rw [sub_self]; exact .zero)).1
  arc_emit hp hp' _ av hv _ au hu x :=
    (float_win hr (move_mono hp (widen hr)) hp' hv av hu au 0 (.const x)
      (fun _ _ => by rw [sub_self]; exact .zero)).2
  lifts_ray hp hp' j _ lu hu :=
    (Mast.fst ⟨hp,hp'⟩).rayL hr (Cargo.fst ⟨lu,hu⟩) (.snd .id) j
  lifts_shot hp hp' j _ ht _ lv hv _ lu hu :=
    (Mast.fst ⟨hp,hp'⟩).shotL hr (Cargo.fst ⟨lv,hv⟩) (Cargo.fst ⟨lu,hu⟩)
      (ht.comp (.fst .id) (fun _ h => h.1)) (.snd .id) j
  lifts_emit hp hp' _ lv hv _ lu hu :=
    (Mast.fst ⟨hp,hp'⟩).emitL (Cargo.fst ⟨lv,hv⟩) (Cargo.fst ⟨lu,hu⟩) (.snd .id)
  ray_integral hp j _ _ _ _ _ _ lu hu := ray_int hr hp j ⟨lu,hu⟩

end Post.Warp
end

/-!
## Longitudinal windows

Regularity for tiles. Chirping removes the large longitudinal carrier;
the phase derivative only sees variation *within* the patch.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]

variable [RibbonTheory]

open Set

variable {x : Leaf} {ℓ : K} {r m : ℝ}

def tint (x : Leaf) (ℓ α t : K) : K :=
  (primitive x.g (α+ℓ*t)-primitive x.g α)/ℓ^2 - x.g α*t/ℓ

theorem chirp_tint (α t : K) : Mem.chirp ℓ x.g α t = KC.phase (tint x ℓ α t) := by
  rw [Mem.chirp, stamp, stamp, KC.conj_phase, ← KC.phase_add, ← KC.phase_add, tint, sub_div]
  simp only [sub_eq_add_neg]

theorem box_price {a b : K} {p q : ℝ} {f : K → K}
    (h : Price p (b-a)) (hf : Lifts f) (hq : ∀ i ∈ uIcc a b, Price q (f i)) :
    Price (p+q) (integralZ (boxZ a b) f) :=
  price_integralZ_finite (by rwa [boxZ_mass_k]) (hf.restrict _) (by rwa [boxZ_set_k])

variable (hr : Pitch r m ℓ) (hx : x.Mild r m ℓ)
include hx

theorem bend {a b : K} {p : ℝ} (h : Price p (b-a)) :
    Price (p + -m) (x.g b - x.g a) := by
  have k := hx.carrier.ribbon
  rw [← integralZ_eq_sub (k.lifts.restrict _) (k.deriv.lifts.restrict _)
    (fun i _ => (k.holAt i).hasDifZ 1)]
  exact box_price h k.deriv.lifts (fun _ _ => hx.carrier.lip _)

include hr

theorem tint_diff (α s t : K) :
    tint x ℓ α t - tint x ℓ α s =
      (∫ᶻ i in (α+ℓ*s)..(α+ℓ*t), x.g i - x.g α)/ℓ^2 := by
  rw [integralZ_sub, ← hx.carrier.ribbon.primitive_sub, integralZ_const, boxZ_mass_k]
  simp [tint]
  field_simp [hr.pos.ne']
  ring

theorem tint_step (α : K) {s t : K} (hs : Price (-m) s) (hd : Price (100*m) (t-s)) :
    Price 0 (tint x ℓ α t - tint x ℓ α s) := by
  have h : Price (r+100*m) ((α+ℓ*t)-(α+ℓ*s)) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact hr.price.price.mul hd
  have b i (hi : i ∈ uIcc (α+ℓ*s) (α+ℓ*t)) : Price (r + -m + -m) (x.g i - x.g α) := by
    apply bend hx
    have k : Price (r + -m) (i-(α+ℓ*s)) :=
      (h.of_abs_le (abs_sub_left_of_mem_uIcc hi)).mono (by linarith [hr.nonneg])
    rw [show i - α = i-(α+ℓ*s) + ℓ*s by ring]
    exact k.add (hr.price.price.mul hs)
  rw [tint_diff hr hx]
  exact ((box_price h (hx.carrier.ribbon.lifts.sub (.const _)) b).div
    (hr.price.pow 2).low).mono (by push_cast; linarith [hr.nonneg])

omit hx in
theorem landed (α : K) {s t : K} (h : High (100*m) (t-s)) :
    α+ℓ*t ∈ disc (r+m) (α+ℓ*s) := by
  rw [mem_disc, add_sub_add_left_eq_sub, ← mul_sub]
  exact (hr.price.price.mul_high h).mono (by linarith [hr.nonneg])

theorem chirp_arc (α : K) {t : K → K} (ht : Arc t)
    (h : Price (-m) (t 0)) (d : ∀ i ∈ delta, High (100*m) (t i - t 0)) :
    Arc (fun i => Mem.chirp ℓ x.g α (t i)) := by
  simp only [chirp_tint]
  refine Arc.phase ?_ (fun _ hi => tint_step hr hx α h (d _ hi).price)
  have l := (Arc.const α).add ((Arc.const ℓ).mul ht)
  have p : Arc (fun i => primitive x.g (α + ℓ*t i)) :=
    (hx.carrier.ribbon.saw_ribbon.hol _ l (fun _ hi => landed hr α (d _ hi))).add
      (l.smul (.const _))
  simp only [tint, div_eq_mul_inv]
  exact ((p.sub (.const _)).mul (.const _)).sub
    (((Arc.const _).mul ht).mul (.const _))

variable {c : Taper} (hc : Band m c)
include hc

theorem liftPane : Lifts (fun h : K × PatchDom => x.tile ℓ h.1 c h.2) := by
  have l := lifts_stamp hx.carrier.ribbon.lifts ℓ
  have a : Lifts (fun h : K × PatchDom => h.1) := .fst .id
  have t : Lifts (fun h : K × PatchDom => h.2.1) := .fst (.snd .id)
  have b := a.add ((LiftsOn.const ℓ).mul t)
  have g := a.post hx.carrier.ribbon.lifts
  have d := ((g.mul t).div (.const ℓ) (fun _ _ => hr.pos.ne')).neg.phase
  exact ((t.post hc.lifts).mul (((b.post l).mul (a.post l).conj).mul d)).mul
    ((b.pair (.snd (.snd .id))).post hx.web.lifts)

theorem paneSupp (α : K) {q : PatchDom} (h : x.tile ℓ α c q ≠ 0) :
    Price (-m) q :=
  ⟨hc.support _ (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    hx.web.support _ _ (right_ne_zero_of_mul h)⟩

theorem bandPane (α : K) : Band (100*m) (x.tile ℓ α c) where
  lifts := (LiftsOn.pair (.const α) .id).post (liftPane hr hx hc)
  support _ h := (paneSupp hr hx hc α h).mono (by linarith [hr.nonneg])
  hol z q aq dq := by
    have d i (hi : i ∈ delta) : High (100*m) (q i - q 0) := by
      rw [← sub_sub_sub_cancel_right _ _ z]
      exact (mem_disc.mp (dq hi)).sub (mem_disc.mp (dq zero_mem_delta))
    by_cases h : Price (-m) (q 0)
    · have w : m ≤ 100*m := by linarith [hr.nonneg]
      have a := hc.hol (q 0).1 aq.fst (fun _ hi => (d _ hi).fst.mono w)
      have b := chirp_arc hr hx α aq.fst h.fst (fun _ hi => (d _ hi).fst)
      refine (a.mul b).mul ?_
      exact hx.web.hol (α+ℓ*(q 0).1) (q 0).2
        (((Arc.const α).add ((Arc.const ℓ).mul aq.fst)).pair aq.snd)
        (fun _ hi => ⟨landed hr α (d _ hi).fst, (d _ hi).snd.mono w⟩)
    refine (Arc.const (0:KC)).congr (fun i hi => Eq.symm ?_)
    by_contra hn
    apply h
    rw [← sub_sub_cancel (q i) (q 0)]
    exact (paneSupp hr hx hc α hn).sub
      ((d _ hi).price.mono (by linarith [hr.nonneg]))

omit hr hx hc

theorem panePrice {a b : ℝ} (ha : Price a c) (hb : Price b x.U) (α : K) :
    Price (a+b) (x.tile ℓ α c) := fun q => by
  rw [Leaf.tile, chirp_tint]
  exact (((ha.apply _).mul (Price.phase _)).mul ((hb.apply _).apply _)).mono (by linarith)

structure Bank (r m : ℝ) (ℓ : K) (x : Leaf) : Prop where
  pitch : Pitch r m ℓ
  room : 10^9*m < r
  mild : x.Mild r m ℓ

namespace Bank

variable (g : Bank r m ℓ x)
include g

theorem slack : m ≤ 100*m := by linarith [g.pitch.nonneg]

theorem warp : WarpPitch r (100*m) ℓ :=
  ⟨g.pitch.move (by linarith [g.pitch.nonneg]) (by linarith [g.pitch.nonneg,g.room]),
    by linarith [g.pitch.nonneg,g.room]⟩

theorem post (α : K) : (x.post α).Mild (100*m) := (g.mild.post _).mono g.slack

variable {A S : Type} [Reps A S] {α : A → K}

theorem mast (ha : Lifts α) : Mast univ (100*m) (fun i => x.post (α i)) :=
  ⟨liftsOn_post_iff.mpr ⟨.const _,ha,(ha.post g.mild.carrier.ribbon.lifts).div (.const _)
    (fun _ _ => g.mild.carrier.valid.radius.ne_zero)⟩, fun _ _ => g.post _⟩

theorem stampL (ha : Lifts α) : Lifts (fun i => stamp ℓ x.g (α i)) :=
  ha.post (lifts_stamp g.mild.carrier.ribbon.lifts _)

include hc

theorem tile (a : K) : Band (100*m) (x.tile ℓ a c) :=
  bandPane g.pitch g.mild hc a

theorem cargo (ha : Lifts α) : Cargo univ (100*m) (fun i => x.tile ℓ (α i) c) :=
  ⟨((LiftsOn.fst .id |>.post ha).pair (.snd .id)).post (liftPane g.pitch g.mild hc),
    fun _ _ => tile hc g _⟩

theorem slotL : Lifts (fun h : K × Sp => x.slot ℓ h.1 c h.2) :=
  have a : Lifts (fun h : K × Sp => h.1) := .fst .id
  (g.stampL a).mul ((g.mast a).rayL g.warp (g.cargo hc a) (.snd .id) _)

theorem sliceL {v : Taper} (hv : Band m v) :
    Lifts (fun h : K × K × Sp => x.slice ℓ h.1 h.2.1 c v h.2.2) :=
  have a : Lifts (fun h : K × K × Sp => h.1) := .fst .id
  (g.stampL a).mul ((g.mast a).shotL g.warp (.const (hv.mono g.slack g.slack)) (g.cargo hc a)
    (.fst (.snd .id)) (.snd (.snd .id)) _)

end Bank

end Post.Warp
end

/-!
## Window identities

Averaging and blurring the longitude window commute with radiation synthesis.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]
variable [RibbonTheory]

open Set

namespace Bank

variable {r m : ℝ} {ℓ : K} {x : Leaf} (g : Bank r m ℓ x)

def listen (x : Leaf) (ℓ E φ v χ t : K) : KC :=
  let p := (t,φ,v)
  (K.sqrt (4*K.pi*E))⁻¹ • (KC.phase (winding x.hel * χ) *
    ((K.sqrt (2*K.pi))⁻¹ • (KC.phase (E*t) *
      (x.L.factor • (stamp ℓ x.g (x.L.shear p) * x.U (x.L.shear p) (x.L.transverse ℓ p))))))

theorem signal {z : Sp} (hz : z ≠ 0) : x.signal ℓ z =
    let w := polarWitness x.L.frm z
    integralZ volumeZ (listen x ℓ w.1.1 w.1.2.1 w.1.2.2 w.2) := by
  rw [Leaf.signal, Leaf.packet, Line.packOne, Line.pack, unradiation_apply _ _ _ hz]
  unfold hear listen
  simp only [Line.exposeFilm, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, integralZ_smul,
    integralZ_const_mul_c]

theorem listen_window (E φ v χ α t : K) (c : Taper) :
    listen ({ x with U := fun ψ => c (wrapAngle (ψ-α)/ℓ) • x.U ψ }) ℓ E φ v χ t =
      windup ℓ c (x.L.shear (t,φ,v)-α) * listen x ℓ E φ v χ t := by
  simp only [listen, windup, Pi.smul_apply, smul_eq_mul]
  simp only [mul_smul_comm]
  congr 3
  ring

include g

theorem lon (φ v : K) : Lifts (fun t => x.L.shear (t,φ,v)) :=
  (LiftsOn.const φ).sub ((LiftsOn.id.sub (.const _)).div (.const _)
    (fun _ _ => g.mild.carrier.valid.radius.ne_zero))

theorem listen_lifts (E φ v χ : K) : Lifts (listen x ℓ E φ v χ) := by
  have l := g.lon φ v
  have u : Lifts (fun t => x.L.transverse ℓ (t,φ,v)) :=
    lifts_arr2 (((LiftsOn.const _).sub .id).div (.const _)
      (fun _ _ => mul_ne_zero (abs_ne_zero.mpr g.mild.carrier.valid.radius.ne_zero)
        g.pitch.pos.ne')) (.const (v/ℓ))
  have s := (l.post (lifts_stamp g.mild.carrier.ribbon.lifts ℓ)).mul
    ((l.pair u).post g.mild.web.lifts)
  exact (LiftsOn.const _).smul ((LiftsOn.const _).mul ((LiftsOn.const _).smul
    (((LiftsOn.const E).mul .id).phase.mul ((LiftsOn.const _).smul s))))

theorem listen_price {E φ v χ t : K} (h : listen x ℓ E φ v χ t ≠ 0) : Price 0 t := by
  have hu : x.U (x.L.shear (t,φ,v)) (x.L.transverse ℓ (t,φ,v)) ≠ 0 := by
    intro e
    exact h (by simp [listen, e])
  have ht : Price (-m) ((x.L.τ-t)/(|x.L.β| * ℓ)) := g.mild.web.support _ _ hu 0
  have b := g.mild.carrier.valid.radius
  have d := ht.mul (b.price.abs.mul g.pitch.price.price)
  rw [div_mul_cancel₀ _ (mul_ne_zero (abs_ne_zero.mpr b.ne_zero) g.pitch.pos.ne')] at d
  rw [← sub_sub_cancel x.L.τ t]
  exact g.mild.carrier.valid.time.sub (d.mono (by linarith [g.pitch.nonneg, g.pitch.small]))

theorem window (z : Sp) :
    ∃ (p : K → K) (s : K → KC), Lifts p ∧ Lifts s ∧ (∀ t, s t ≠ 0 → Price 0 t) ∧
      ∀ α c, x.slot ℓ α c z = ∫ᶻ t, windup ℓ c (p t - α) * s t := by
  rcases eq_or_ne z 0 with rfl|hz
  · refine ⟨_,_,.const 0,.const 0,by simp,?_⟩
    simp [Leaf.slot, ray_at_zero]
  generalize hw : polarWitness x.L.frm z = w
  obtain ⟨⟨E,φ,v⟩,χ⟩ := w
  refine ⟨_,_,g.lon φ v,g.listen_lifts E φ v χ,fun _ => g.listen_price,?_⟩
  intro α c
  rw [g.mild.slot_eq_signal g.pitch.pos.ne', signal hz]
  dsimp only
  rw [hw]
  exact integralZ_congr (fun _ _ => listen_window ..)

theorem cross {c : Taper} (hc : Band m c) {p : K → K} (hp : Lifts p)
    {s : K → KC} (hs : Lifts s) (h : ∀ t, s t ≠ 0 → Price 0 t)
    {a : K → K} (ha : Lifts a) (μ : MeasureZ K) [μ.Finite] :
    (∫ᶻ u, (∫ᶻ t, windup ℓ c (p t-a u) * s t) ∂μ) =
      ∫ᶻ t, (∫ᶻ u, windup ℓ c (p t-a u) ∂μ) * s t := by
  rw [exchange 0]
  · simp only [integralZ_mul_const_c]
  · exact (((LiftsOn.id.snd.post hp).sub (LiftsOn.id.fst.post ha)).post
      (lifts_windup g.pitch hc)).mul (LiftsOn.id.snd.post hs)
  · exact fun _ _ _ hn => h _ (right_ne_zero_of_mul hn)

theorem avg {c : Taper} (hc : Band m c) (z : Sp) :
    (∫ᶻ α, x.slot ℓ α c z ∂circleZ) =
      (ℓ/(2*K.pi)) • (integralZ volumeZ c * x.signal ℓ z) := by
  obtain ⟨p,s,hp,hs,h,e⟩ := g.window z
  simp only [e]
  rw [g.cross hc hp hs h .id, ← g.mild.slot_one g.pitch.pos.ne' 0, e]
  simp only [windup_int g.pitch hc, smul_mul_assoc, integralZ_smul, integralZ_const_mul_c]
  simp [windup]

end Bank

variable {r m : ℝ} {ℓ : K}

section
variable (hr : Pitch r m ℓ) {c : Taper} (hc : Band m c)
include hr hc

theorem wind_shift (a : K) {t : K} (ht : Price (-m) t) :
    windup ℓ c (a-ℓ*t) = c (wrapAngle a/ℓ-t) := by
  have h := little hr ht
  by_cases k : High 0 (wrapAngle a)
  · rw [windup, sub_eq_add_neg, wrapAngle_add_of_high k h.neg, ← sub_eq_add_neg, sub_div,
      mul_div_cancel_left₀ _ hr.pos.ne']
  trans 0
  · by_contra hn
    have b := little hr (hc.support (wrapAngle (a-ℓ*t)/ℓ) hn)
    rw [mul_div_cancel₀ _ hr.pos.ne'] at b
    apply k
    rw [← sub_add_cancel a (ℓ*t), wrapAngle_add_of_high b h]
    exact b.add h
  · symm
    by_contra hn
    have b := (hc.support _ hn).add ht
    rw [sub_add_cancel] at b
    have d := little hr b
    rw [mul_div_cancel₀ _ hr.pos.ne'] at d
    exact k d

omit hr hc in
theorem edge {b t : K} (hb : Price (-m) b) (ht : t ∈ (boxZ (-b) b).set) :
    Price (-m) t := by
  rw [boxZ_set_k] at ht
  apply hb.of_abs_le
  exact abs_le.mpr ⟨le_trans (le_min (neg_le_neg (le_abs_self _))
    (neg_abs_le _)) ht.1, le_trans ht.2 (max_le (neg_le_abs _) (le_abs_self _))⟩

theorem wind_blur (p a : K) {b : K} (hb : Price (-m) b) :
    (∫ᶻ t in (-b)..b, windup ℓ c (p-(a+ℓ*t))) =
      windup ℓ (broaden b c) (p-a) := by
  conv_rhs => rw [windup, broaden]
  exact integralZ_congr (fun _ ht => by rw [← sub_sub, wind_shift hr hc _ (edge hb ht)])
end

namespace Bank

variable {x : Leaf} (g : Bank r m ℓ x) {c : Taper} (hc : Band m c)
include g hc

theorem blur {b : K} (hb : Price (-m) b) (α : K) (z : Sp) :
    (∫ᶻ t in (-b)..b, x.slot ℓ (α+ℓ*t) c z) = x.slot ℓ α (broaden b c) z := by
  obtain ⟨p,s,hp,hs,h,e⟩ := g.window z
  simp only [e]
  rw [g.cross hc hp hs h ((LiftsOn.const α).add ((LiftsOn.const ℓ).mul .id))]
  simp only [wind_blur g.pitch hc _ _ hb]

theorem slotLaw : x.SlotLaw m ℓ c where
  band_tile := g.tile hc
  transverse α t := by
    simp only [Leaf.tile]
    exact (g.mild.web.band _).const_mul _
  price_tile ha hb := panePrice ha hb
  lifts_tile := liftPane g.pitch g.mild hc
  lifts_slot := g.slotL hc
  avg := g.avg hc
  blur := g.blur hc

end Bank
end Post.Warp
end

/-!
## Combining longitude and fiber localization

On slot support, the eye angle doesn't see microscopic changes in the
reference longitude.
-/

section
namespace Post.Warp

open Pack ZoomCalc

variable [Zoom]

variable [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
  [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
variable [GenericTheory]
variable [RibbonTheory]

namespace Bank

variable {r m : ℝ} {ℓ : K} {x : Leaf} (g : Bank r m ℓ x) {c : Taper} (hc : Band m c)

theorem slice_eq (α θ : K) (v : Taper) (z : Sp) :
    x.slice ℓ α θ c v z =
      windup ℓ v (eyeAngle x.L.frm α z - θ) * x.slot ℓ α c z := by
  rw [Leaf.slice_eq]
  rfl

include g hc

theorem see {α : K} {z : Sp} (hz : x.slot ℓ α c z ≠ 0) :
    ∃ E φ v χ, 0 < E ∧ High 0 (φ-α) ∧ |v| < 1 ∧ z = cone x.L.frm E φ v χ := by
  have k : (x.post α).ray ℓ x.hel (x.tile ℓ α c) z ≠ 0 := by
    intro e
    exact hz (by rw [Leaf.slot, Pi.smul_apply, e, smul_zero])
  rcases eq_or_ne z 0 with rfl|ne
  · exact (k (ray_at_zero _)).elim
  obtain ⟨d,e,b,χ,hd,he,rfl⟩ := cover (p:=x.post α) g.pitch.pos ne
  rw [formula g.warp.toPitch (g.post _) (g.tile hc _) _ hd he] at k
  have h : (x.post α).spect (x.tile ℓ α c) d e b ≠ 0 := by
    intro h
    exact k (by simp [h])
  obtain ⟨pd,-,pb⟩ := spect_support (g.post _) (g.tile hc _) h
  exact ⟨_, α+ℓ*d, ℓ*b, χ, Ery_pos g.pitch.pos he,
    by rw [add_sub_cancel_left]; exact little g.warp.toPitch pd,
    tiny_one (little g.warp.toPitch pb), rfl⟩

omit g hc in
theorem close_eye {E φ v α : K} (he : 0 < E) (h : High 0 (φ-α)) (hv : |v| < 1)
    (σ : KS3) (χ θ : K) (w : Taper) :
    windup ℓ w (eyeAngle σ α (cone σ E φ v χ)-θ) = windup ℓ w (χ-θ) := by
  obtain ⟨k,hk,e⟩ := eye_cone σ he (tiny_pi h) hv χ
  rw [e, add_sub_right_comm, periodic_windup w _ hk]

theorem deck (w : Taper) (α θ : K) {k : K} (hk : IntK k) :
    x.slice ℓ (α+2*K.pi*k) (θ+K.pi*k) c w = x.slice ℓ α θ c w := by
  funext z
  rw [slice_eq, slice_eq, g.mild.periodic_slot g.pitch.pos.ne' α hk]
  rcases eq_or_ne (x.slot ℓ α c z) 0 with h|h
  · simp [h]
  obtain ⟨E,φ,v,χ,he,hφ,hv,rfl⟩ := g.see hc h
  rw [close_eye he hφ hv]
  have d := cone_deck x.L.frm E φ v (χ-K.pi*k) hk
  rw [sub_add_cancel] at d
  have h' : High 0 ((φ+2*K.pi*k)-(α+2*K.pi*k)) := by
    rwa [add_sub_add_right_eq_sub]
  rw [← d, close_eye he h' hv, show χ-K.pi*k-(θ+K.pi*k) = χ-θ-2*K.pi*k by ring,
    (periodic_windup w).sub_period _ hk]

theorem near {α β : K} (h : High 0 (β-α)) (θ : K) (w : Taper) (z : Sp) :
    x.slice ℓ β θ c w z =
      windup ℓ w (eyeAngle x.L.frm α z - θ) * x.slot ℓ β c z := by
  rw [slice_eq]
  rcases eq_or_ne (x.slot ℓ β c z) 0 with e|e
  · simp [e]
  obtain ⟨E,φ,v,χ,he,hφ,hv,rfl⟩ := g.see hc e
  have d := hφ.add h
  rw [sub_add_sub_cancel] at d
  rw [close_eye he hφ hv, close_eye he d hv]

theorem sliceLaw {w : Taper} (hw : Band m w) : x.SliceLaw m ℓ c w where
  lifts := g.sliceL hc hw
  deck := g.deck hc w
  periodic α θ k hk := by
    funext z
    dsimp only
    rw [slice_eq, slice_eq, ← sub_sub, (periodic_windup w).sub_period _ hk]
  blur {b} hb α θ z := by
    rw [slice_eq, ← g.blur hc hb, ← integralZ_const_mul_c]
    refine integralZ_congr (fun t ht => ?_)
    have h : High 0 (α+ℓ*t-α) := by simpa using little g.pitch (edge hb ht)
    rw [← wind_blur g.pitch hw _ _ hb, ← integralZ_mul_const_c]
    exact integralZ_congr (fun _ _ => g.near hc h _ _ _)

end Bank

end Post.Warp
end

open Pack ZoomCalc Post.Warp

theorem makeWarpTheory [IntegrationTheory] [FourierTheory] [KIPTheory] [PolarTheory]
    [ArcTheory] [ElemTheory] [PhaseTheory] [RotateTheory] [LinChangeTheory]
    [GenericTheory] [RibbonTheory] : WarpTheory where
  la hm _ hp := la hp hm
  law := law
  slot hr room _ hx _ hc := Bank.slotLaw ⟨hr,room,hx⟩ hc
  slice hr room _ hx _ _ hc hv := Bank.sliceLaw ⟨hr,room,hx⟩ hc hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeWarpTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
