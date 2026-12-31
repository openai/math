module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Sampling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Aim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice

/-!
# The mask registry

We issue slots and mask bumps of unit square mass, for a finite
collection of stamps. A slot uses just **one** circle; the lattice
labels have four components. This is the disjointness mechanism
addressed in ADS breact together with Fourier assignment; here it
allows the aiming prescription to allocate a full family of powers
without interference.

* `Registry`: badge and masks. The labels used are in a lattice box,
  with code by digit separation.
* `Console`: registry together with an eligible demand and a ray plan.
  Issues the chord and proves `Shaped`. Its `color` is the amplitude
  of the waveform (in demodulated variables); `bill` is the expected
  response. The average bill is exactly the kernel beam.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set Tuning

variable [Zoom]

/-- A normalized bump at price scale r on the circle. -/
structure Slip (r : ℝ) where
  pad : K → K
  width : UniformZ r pad
  price (t) : Price (-r) (pad t)
  periodic : PeriodicZ pad
  mass : ∫ᶻ t, pad t ^ 2 ∂unitZ = 1
  small (t) : pad t ≠ 0 → ∃ z, IntK z ∧ Price r (t+z)

theorem makeSlip [FourierTheory] [ElemTheory] [IntegrationTheory]
    (r : ℝ) (hr : 0 < r) : Nonempty (Slip r) := by
  let m := mon r
  have mp : 0 < m := mon_pos _
  let T := K.smoothTransition
  let f := fun x => T (1 + x/m) * T (1 - x/m)
  have small x (h : f x ≠ 0) : Price r x := by
    have h₁ := not_le.mp (mt K.smoothTransition.zero_of_nonpos (left_ne_zero_of_mul h))
    have h₂ := not_le.mp (mt K.smoothTransition.zero_of_nonpos (right_ne_zero_of_mul h))
    have : |x| / m ≤ 1 := by
      rw [← abs_of_pos mp, ← abs_div]
      exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
    exact Price.of_mon ((div_le_one mp).mp this)
  have price x : Price 0 (f x) :=
    ((Price.smoothTransition _).mul (.smoothTransition _)).mono (zero_add _).ge
  have ld : Lifts (fun x => x / m) := by
    rw [show _ = fun x => x * m⁻¹ from funext fun _ => div_eq_mul_inv ..]
    exact .mul .id (.const _)
  have lf : Lifts f :=
    .mul (.smoothTransition (.add (.const _) ld)) (.smoothTransition (.sub (.const _) ld))
  have sf : BoundSupportZ f := ⟨r,small⟩
  have hf x : Hol f (disc r x) := by
    have step y (hy : y ∈ disc r x) : High 0 (y/m - x/m) := by
      rw [← sub_div]
      exact ((mem_disc.mp hy).div (ExactPrice.mon _).low).mono (sub_self _).ge
    have hd : Hol (fun z => z / m) (disc r x) := by
      simp only [div_eq_mul_inv]; exact .mul .id (.const _)
    refine Hol.mul
      ((hol_smoothTransition (1+x/m)).comp (.add (.const _) hd) ?_)
      ((hol_smoothTransition (1-x/m)).comp (.sub (.const _) hd) ?_)
    · intro y hy
      rw [mem_disc, add_sub_add_left_eq_sub]
      exact step y hy
    · intro y hy
      rw [mem_disc, sub_sub_sub_cancel_left]
      exact (step y hy).sub_symm
  let M := ∫ᶻ x, f x ^ 2
  have nn x : 0 ≤ f x ^ 2 := sq_nonneg _
  have i : IntegrableZ (fun x => f x ^ 2) volumeZ :=
    (lf.pow 2).integrable_volumeZ ⟨r,fun x h => small x (fun h' => h (by simp [h']))⟩
  have low : Low (2*r) M := by
    have l₀ : Low 0 (f 0 ^ 2) := by
      simp [f,T]
      exact ExactPrice.one.low
    have card : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
    simpa only [card,Nat.cast_one,one_mul,add_zero] using
      volume_low i (fun x => (hf x).pow 2) nn (show r < 2*r by linarith) l₀
  let g := periodizeZ f
  have one t : ∃ z, CartInt z ∧ ∀ y, CartInt y → y ≠ z → f (t+y) = 0 := by
    by_cases h : ∀ y, CartInt y → f (t+y) = 0
    · exact ⟨_,.zero,fun y hy _ => h y hy⟩
    push Not at h
    obtain ⟨z,hz,n⟩ := h
    refine ⟨z,hz,fun y hy d => ?_⟩
    by_contra e
    apply integer_vector_low (hy.sub hz) (sub_ne_zero.mpr d)
    simpa using ((small _ e).sub (small _ n)).high hr
  have one' t : ∃ z, IntK z ∧ g t = f (t+z) := by
    obtain ⟨z,hz,h⟩ := one t
    exact ⟨z,cartInt_k.mp hz,(periodizeZ_apply ..).trans (gridZ_eq_single hz h)⟩
  have mass : ∫ᶻ t, g t ^ 2 ∂unitZ = M := by
    refine Eq.trans (integralZ_congr' fun t _ => ?_) (volumeZ_tile i).symm
    obtain ⟨z,hz,h⟩ := one t
    unfold g
    rw [periodizeZ_apply,gridZ_eq_single hz h,gridZ_eq_single hz]
    intro y hy d
    simp [h y hy d]
  have pos : 0 ≤ M := volumeZ_nonneg i nn
  have hol x : Hol g (disc r x) := by
    rw [show g = _ from funext (periodizeZ_apply f)]
    apply hol_integralZ
    · intro z _
      refine (hf (x+z)).comp (.add .id (.const z)) fun y hy => ?_
      rw [mem_disc, add_sub_add_right_eq_sub]
      exact hy
    · intro y _
      simpa only [add_comm y] using also_grid (translate_integrable (lf.integrable_volumeZ sf) y)
  refine ⟨(⟨fun t => M.sqrt⁻¹ * g t,⟨.mul (.const _) (lifts_periodizeZ lf sf),
    fun x => .mul (.const _) (hol x)⟩,?_,?_,?_,?_⟩ : Slip r)⟩
  · intro t
    obtain ⟨z,hz,e⟩ := one' t
    rw [e]
    exact (((low.sqrt pos).inv).mul (price _)).mono (by linarith only)
  · exact fun _ _ h => congrArg _ (periodicZ_periodizeZ lf sf _ _ h)
  · simp only [mul_pow,integralZ_const_mul, mass,inv_pow,K.sq_sqrt pos]
    exact inv_mul_cancel₀ low.ne_zero
  · intro t h
    obtain ⟨z,hz,e⟩ := one' t
    rw [e] at h
    exact ⟨z,hz,small _ (right_ne_zero_of_mul h)⟩

/-! ## Encoding -/

def zip (a : K) : ∀ {n : ℕ}, (Fin n → K) → K
  | 0, _ => 0
  | _+1, v => a * (v 0 + zip a (Fin.tail v))

section
variable {n : ℕ} {v w : Fin n → K}

theorem zip_price {p q : ℝ} (gap : p < q) (hp : 0 ≤ p) (hv : Price (-p) v) :
    High 0 (zip (mon q) v) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    have h := ih (v := Fin.tail v) (fun i => hv _)
    exact ((ExactPrice.mon _).price.mul
      ((hv.apply 0).add (h.price.mono (neg_nonpos.mpr hp)))).high (by linarith)

theorem zip_eq {p q : ℝ} (gap : p < q) (hp : 0 ≤ p) (hv : Price (-p) v) (hw : Price (-p) w)
    (iv : ∀ i, IntK (v i)) (iw : ∀ i, IntK (w i))
    (hz : High (n*q) (zip (mon q) v - zip (mon q) w)) :
    v = w := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [zip,zip, ←mul_sub,add_sub_add_comm] at hz
    have h := hz.div (ExactPrice.mon q).low
    rw [mul_div_cancel_left₀ _ (mon_pos q).ne',Nat.cast_succ,add_mul,one_mul,
      add_sub_cancel_right] at h
    have vt : Price (-p) (Fin.tail v) := fun _ => hv _
    have wt : Price (-p) (Fin.tail w) := fun _ => hw _
    have e : v 0 = w 0 := by
      by_contra d
      apply integer_low ((iv 0).sub (iw 0)) (sub_ne_zero.mpr d)
      have t := (zip_price gap hp vt).sub (zip_price gap hp wt)
      simpa only [add_sub_cancel_right] using
        (h.mono (mul_nonneg (Nat.cast_nonneg _) (le_trans hp gap.le))).sub t
    rw [e,sub_self,zero_add] at h
    exact funext <| Fin.cases e (congrFun (ih vt wt (fun _ => iv _) (fun _ => iw _) h))

theorem lifts_zip (a : K) : Lifts (zip a : (Fin n → K) → K) := by
  induction n with
  | zero => exact .const _
  | succ n ih =>
    exact .mul (.const _) (.add (.apply .id _) (ih.comp (.pi (fun i => .apply .id i.succ))
      (fun _ _ => trivial)))

end

section registry
variable [Request] [Design] [Forecast]
variable {ι : Type}

/-- Mask registry backed by a finite box of labels. -/
structure Registry (ι : Type) where
  y : Year
  j : Year.Rank
  stamp : ι ↪ ℕ
  aperture : ι → ℝ
  aperture_mem (i) : aperture i ∈ shelf y j
  slip : Slip (y.aim j 130000)

namespace Registry
variable (R : Registry ι)

abbrev box := R.y.aim R.j 120000
abbrev stampPrice := R.y.aim R.j 125000
abbrev slotPrice := R.y.aim R.j 130000

abbrev edge := (Cart.const (mon (-R.box)) : K4)
abbrev tray := gridBoxZ (-R.edge) R.edge

theorem box_price {k} (hk : k ∈ R.tray.set) : Price (-R.box) k := by
  rw [Cart.price_iff]
  intro i
  have a := hk.2.1 i
  have b := hk.2.2 i
  unfold edge at a b
  rw [map_neg,Pi.neg_apply,Cart.coord_const] at a
  rw [Cart.coord_const] at b
  exact Price.of_mon (abs_le.mpr ⟨a,b⟩)

theorem mem_tray {k : K4} (iz : CartInt k)
    (hk : Price (-RayPlan.feeRay R.y R.j) k) : k ∈ R.tray.set := by
  have h i : |Cart.coord k i| ≤ mon (-R.box) :=
    ((Cart.price_iff.mp hk i).high (by widthprice [])).abs_lt_mon.le
  refine ⟨iz,fun i => ?_,fun i => ?_⟩
  · rw [map_neg,Pi.neg_apply,edge,Cart.coord_const]
    exact (abs_le.mp (h i)).1
  · rw [edge,Cart.coord_const]
    exact (abs_le.mp (h i)).2

def item (i : ι) (k : K4) : Clock Key := roll (R.stamp i) k

theorem item_int (i) {k} (hk : k ∈ R.tray.set) (j) : IntK (R.item i k j) := by
  refine Fin.cases (.natCast _) (fun j => ?_) j
  rw [item,roll_succ]
  exact hk.1 ⟨j,()⟩

theorem item_price (i) {k} (hk : k ∈ R.tray.set) : Price (-R.box) (R.item i k) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (Price.natCast _).mono (by widthprice [])
  · rw [item,roll_succ]
    exact (R.box_price hk).apply j

def code (i : ι) (k : K4) : K := zip (mon R.stampPrice) (R.item i k)

theorem high_code (i) {k} (hk : k ∈ R.tray.set) : High 0 (R.code i k) :=
  zip_price (by widthprice []) (by widthprice []) (R.item_price i hk)

def badge : Badge ι where
  aperture := R.aperture
  slot i k := {t | k ∈ R.tray.set ∧ ∃ z, IntK z ∧ Price R.slotPrice (t+R.code i k+z)}

theorem good : Badge.Good R.y R.j R.badge := by
  refine ⟨?_,?_,fun h j => h.1.1 ⟨j,()⟩,fun h => R.box_price h.1,R.aperture_mem⟩
  · rintro i i' k k' t ⟨hk,z,hz,h⟩ ⟨hk',z',hz',h'⟩
    have p := h.sub h'
    rw [add_sub_add_comm,add_sub_add_left_eq_sub] at p
    have : z = z' := by
      by_contra d
      apply integer_low (hz.sub hz') (sub_ne_zero.mpr d)
      simpa only [add_sub_cancel_left] using (p.high (by widthprice [])).sub
        ((R.high_code i hk).sub (R.high_code i' hk'))
    subst z'
    rw [sub_self,add_zero] at p
    have e := zip_eq (by widthprice []) (by widthprice []) (R.item_price i hk)
      (R.item_price i' hk') (R.item_int i hk) (R.item_int i' hk') (p.high (by widthprice []))
    refine ⟨R.stamp.injective (Nat.cast_injective (R:=K) (congrFun e 0)),?_⟩
    simpa only [item,back_roll] using congrArg back e
  · rintro i k t u ⟨hk,z,hz,h⟩ hu
    refine ⟨hk,z,hz,?_⟩
    rw [add_right_comm t,add_right_comm _ u]
    exact h.add (hu.price.mono (by widthprice []))

variable (i : ι)

def mask (k : K4) (t : K) : K := R.slip.pad (t + R.code i k)

theorem price_mask k t : Price (-R.slotPrice) (R.mask i k t) := R.slip.price _

theorem hol_mask k t : Hol (R.mask i k) (disc R.slotPrice t) := by
  refine (R.slip.width.hol (t+R.code i k)).comp (.add .id (.const _)) fun x hx => ?_
  rw [mem_disc,add_sub_add_right_eq_sub]
  exact hx

theorem lifts_mask : Lifts (Function.uncurry (R.mask i)) := by
  have code : Lifts (R.code i) := by
    refine (lifts_zip _).comp (.pi (fun j => ?_)) (fun _ _ => trivial)
    refine Fin.cases (.const _) (fun j => ?_) j
    simp only [item,roll_succ]
    exact .apply .id j
  exact R.slip.width.lifts.comp (.add (.snd .id)
    (code.comp (.fst .id) (fun _ _ => trivial))) (fun _ _ => trivial)

theorem periodic_mask k : PeriodicZ (R.mask i k) := by
  intro t z h
  unfold mask
  rw [add_right_comm t, R.slip.periodic _ _ h]

theorem masked {k} (hk : k ∈ R.tray.set) {t} (hn : R.mask i k t ≠ 0) :
    t ∈ R.badge.slot i k := ⟨hk,R.slip.small _ hn⟩

theorem mass [IntegrationTheory] k u : ∫ᶻ t, R.mask i k (t+u) ^ 2 ∂unitZ = 1 := by
  simp only [mask,add_assoc]
  refine (unitZ_translate (f:=fun t => R.slip.pad t ^ 2) _
    (fun _ _ h => congrArg (· ^ 2) (R.slip.periodic _ _ h))
    (R.slip.width.lifts.pow 2)).trans R.slip.mass

end Registry

end registry

/-! ## Helpers for issuing the waveforms -/

open scoped Matrix ComplexConjugate

section

theorem wave_four (k x : K4) : waveZ k x = KC.wave (k ⬝ᵥ x) := by
  simp only [waveZ,pairZ_pi,pairZ_k,dotProduct]

theorem complexify_mul (A B : KMat 4 4) :
    complexify (A * B) = complexify A * complexify B := by
  ext i j : 1
  simp only [complexify,Matrix.mul_apply,Matrix.map_apply,KC.ofK_sum,KC.ofK_mul]

theorem trace_complexify (A : KMat 4 4) :
    (complexify A).trace = A.trace :=
  (KC.ofK_sum ..).symm

theorem quad_smul (c : KC) (A : KMat 4 4) (p : K4) :
    quadC (c • complexify A) p = c * (form A p p : KC) := by
  dsimp only [quadC,form]
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,KC.ofK_sum,KC.ofK_mul]
  rfl

/-- Complex through a real-valued coefficient with a lifting budget on support. -/
theorem lifts_mul_complex {X S : Type} [Reps X S] {U V : Set X} {f : X → KC} {g : X → K} {p}
    (hf : LiftsOn f U) (hg : LiftsOn g V)
    (hs : ∀ x ∈ U, f x ≠ 0 → x ∈ V) (hp : ∀ x ∈ V, Price p (g x)) :
    LiftsOn (fun x => f x * (g x : KC)) U := by
  have r := lifts_mul hf.re hg
    (fun x hx h => hs _ hx (fun h' => h (h' ▸ by simp))) hp
  have i := lifts_mul hf.im hg
    (fun x hx h => hs _ hx (fun h' => h (h' ▸ by simp))) hp
  refine (r.ofK.add (i.ofK.mul (.const KC.I))).congr fun x _ => ?_
  dsimp only
  rw [KC.ofK_mul,KC.ofK_mul,mul_right_comm _ _ KC.I,← add_mul,KC.re_add_im]

end

def signed (σ : Bool) (k : K4) := polarity σ • k

theorem signed_not (σ k) : signed (!σ) k = -signed σ k := by
  cases σ <;> simp [signed,polarity]

theorem signed_int (σ) {k} (h : CartInt k) : CartInt (signed σ k) := by
  cases σ
  · simpa [signed,polarity]
  · simpa [signed,polarity] using h.neg

theorem signed_price (σ) {k p} (h : Price p k) : Price p (signed σ k) := by
  cases σ
  · simpa [signed,polarity]
  · simpa [signed,polarity] using h.neg

theorem lifts_signed (σ) : Lifts (signed σ) := by
  unfold signed
  cases σ <;> simp only [polarity,neg_smul,one_smul]
  · exact .id
  · exact .neg .id

/-! ## Issuing chords -/

variable [Request] [Design] [Forecast]
variable {ρ ι : Type}

structure Console (ι ρ : Type) extends Registry ι where
  i : ι
  D : Demand ρ
  ok : Eligible y j (aperture i) D
  sc : Scale
  scale : Scale.Good y j sc
  P : RayPlan ρ
  plan : RayPlan.Good y j (aperture i) D sc P

namespace Console
variable (C : Console ι ρ)

abbrev ray := RayPlan.feeRay C.y C.j
abbrev ink := cost C.y C.j

section chords

def dye (σ : Bool) (θ : Clock Key) (x : Base ρ) (k : K4) : KC :=
  waveZ (signed σ k) (back θ) * ((C.mask C.i k (θ 0) * C.P.glow k x : K) : KC)

def color (σ : Bool) (θ : Clock Key) (x : Base ρ) : KC :=
  integralZ C.tray (C.dye σ θ x)

def chord : Chord ρ where
  wave σ z := C.color σ z.1 z.2 • complexify (C.P.fabric z.2)
  neutral := C.P.neutral

variable (σ : Bool)

theorem lifts_dye :
    Lifts (fun z : (Clock Key × Base ρ) × K4 => C.dye σ z.1.1 z.1.2 z.2) := by
  simp only [dye,wave_four]
  refine .mul (.wave (lifts_dot ?_ ?_)) (.ofK (.mul ?_ ?_))
  · exact (lifts_signed σ).comp (.snd .id) (fun _ _ => trivial)
  · exact .pi fun i => (.apply (.fst (.fst .id)) i.succ)
  · exact (C.lifts_mask _).comp
      (.pair (.snd .id) (.apply (.fst (.fst .id)) 0)) (fun _ _ => trivial)
  · exact C.plan.lifts.comp (.pair (.snd .id) (.snd (.fst .id))) (fun _ _ => trivial)

theorem periodic_dye (x) {k} (hk : k ∈ C.tray.set) :
    PeriodicZ (fun θ => C.dye σ θ x k) := by
  intro θ z hz
  have b : CartInt (back z) := cartInt_pi.mpr fun i => cartInt_pi.mp hz i.succ
  dsimp only [dye]
  rw [show back (θ+z) = back θ + back z from rfl, periodicZ_waveZ (signed_int σ hk.1) (back θ) _ b,
    Pi.add_apply,C.periodic_mask _ _ _ _ (cartInt_pi.mp hz 0)]

theorem periodic_color (x) : PeriodicZ (fun θ => C.color σ θ x) :=
  fun _ _ hz => integralZ_congr' fun _ hk => C.periodic_dye σ x hk _ _ hz

theorem dye_zero {x k} (h : C.P.glow k x = 0) (θ) : C.dye σ θ x k = 0 := by
  rw [dye,h,mul_zero,KC.ofK_zero,mul_zero]

theorem color_fade (θ) {x} (h : C.D.η x = 0) : C.color σ θ x = 0 :=
  (integralZ_congr' fun _ _ => C.dye_zero σ (C.plan.fades _ _ h) θ).trans (integralZ_zero _)

variable [IntegrationTheory]

theorem on_slot {k θ} (h : θ 0 ∈ C.badge.slot C.i k) (x) :
    C.color σ θ x = C.dye σ θ x k := by
  refine gridBoxZ_eq_single h.1 fun k' hk d => ?_
  have : C.mask C.i k' (θ 0) = 0 := by
    by_contra e
    exact d (C.good.disjoint (C.masked _ hk e) h).2
  rw [dye,this,zero_mul,KC.ofK_zero,mul_zero]

omit [IntegrationTheory] in
theorem off_slot {θ} (h : ∀ k, θ 0 ∉ C.badge.slot C.i k) (x) :
    C.color σ θ x = 0 := by
  refine (integralZ_congr' fun k hk => ?_).trans (integralZ_zero _)
  have : C.mask C.i k (θ 0) = 0 := by
    by_contra e
    exact h k (C.masked _ hk e)
  rw [dye,this,zero_mul,KC.ofK_zero,mul_zero]

open scoped ComplexConjugate in
theorem conj_color (θ x) : C.color (!σ) θ x = conj (C.color σ θ x) := by
  by_cases h : ∃ k, θ 0 ∈ C.badge.slot C.i k
  · obtain ⟨k,h⟩ := h
    rw [C.on_slot _ h,C.on_slot _ h,dye,dye,map_mul,conj_waveZ,KC.conj_ofK,signed_not]
  · push Not at h
    rw [C.off_slot _ h,C.off_slot _ h,map_zero]

theorem price_color (θ x) : Price (C.D.d/2 - C.ray - C.slotPrice) (C.color σ θ x) := by
  by_cases h : ∃ k, θ 0 ∈ C.badge.slot C.i k
  · obtain ⟨k,h⟩ := h
    rw [C.on_slot _ h,dye]
    exact ((Price.waveZ ..).mul
      ((C.price_mask _ _ _).mul (C.plan.price _ _)).ofK).mono (by widthprice [])
  · push Not at h
    rw [C.off_slot _ h]
    exact .zero

theorem hol_color [ElemTheory] (θ x) :
    Hol (Function.uncurry (C.color σ)) (disc C.ink θ ×ˢ disc C.D.w x) := by
  intro a ha stays
  apply arc_integralZ_finite
  · intro k hk
    simp only [dye,wave_four]
    have b : Arc (fun t => back (a t).1) := fun i => ha.fst.apply i.succ
    refine .mul ((arc_dot (.const _) b).wave ?_) (.ofK (.mul ?_ ?_))
    · intro t ht
      rw [←dotProduct_sub]
      have h := (mem_disc.mp (stays ht).1).sub_trans
        (mem_disc.mp (stays zero_mem_delta).1).sub_symm
      exact (price_dot (signed_price σ (C.box_price hk))
        (show Price C.ink _ from fun i => h.price.apply i.succ)).mono (by widthprice [])
    · refine C.hol_mask _ k (θ 0) (ha.fst.apply 0) (fun t ht => ?_)
      exact ((mem_disc.mp (stays ht).1).apply 0).mono (by widthprice [])
    · exact (C.plan.width k).hol _ ha.snd (fun _ ht => (stays ht).2)
  · intro t _
    exact (C.lifts_dye σ).comp (.pair (.const _) .id) (fun _ _ => trivial)

theorem mean_dye (x) {k} (hk : k ∈ C.tray.set) :
    ∫ᶻ θ, C.dye σ θ x k ∂unitZ = 0 := by
  by_cases hg : C.P.glow k x = 0
  · simp only [C.dye_zero σ hg,integralZ_zero]
  have ns : signed σ k ≠ 0 := by
    have := (C.plan.lit _ _ hg).ne_zero
    cases σ <;> simpa [signed,polarity]
  obtain ⟨Y,hY⟩ := exists_waveZ_neg_one ns
  have l : Lifts (fun θ => C.dye σ θ x k) :=
    (C.lifts_dye σ).comp (.pair (.pair .id (.const _)) (.const _)) (fun _ _ => trivial)
  apply neg_eq_self.mp
  rw [←integralZ_neg]
  refine (integralZ_congr' fun θ _ => ?_).trans
    (unitZ_translate (roll 0 Y) (C.periodic_dye σ x hk) l)
  rw [dye,dye,show back (θ + roll 0 Y) = back θ + back (roll 0 Y) from rfl,
    back_roll,waveZ_add_right,hY,mul_neg_one,Pi.add_apply,roll_head,add_zero,neg_mul]

variable [GenericTheory]

theorem lifts_color : Lifts (Function.uncurry (C.color σ)) :=
  LiftsOn.integralZ_finite ((C.lifts_dye σ).mono (subset_univ _))

theorem mean_color (x) : ∫ᶻ θ, C.color σ θ x ∂unitZ = 0 := by
  unfold color
  rw [integralZ_swap_finite]
  · exact (integralZ_congr' fun _ hk => C.mean_dye σ x hk).trans (integralZ_zero _)
  · exact (C.lifts_dye σ).comp (.pair (.pair (.fst .id) (.const _)) (.snd .id))
      (fun _ _ => trivial)

theorem mean_wave : Clock.mean (C.chord.wave σ) = 0 := by
  funext x
  let L : KC →ₗ[K] KM :=
    ((LinearMap.id : KC →ₗ[KC] KC).smulRight (complexify (C.P.fabric x))).restrictScalars K
  change ∫ᶻ θ, L (C.color σ θ x) ∂unitZ = 0
  rw [←map_integralZ,mean_color,map_zero]

omit [GenericTheory] [IntegrationTheory] in
theorem halo_of_color {θ x} (h : C.color σ θ x ≠ 0) : x ∈ C.D.halo :=
  ⟨x,mem_disc_self,mt (C.color_fade σ θ) h⟩

theorem lifts_wave : Lifts (C.chord.wave σ) := by
  refine LiftsOn.matrix fun a b => ?_
  have l : LiftsOn (fun t : Clock Key × Base ρ => C.P.fabric t.2 a b) (univ ×ˢ C.D.halo) :=
    (C.plan.fabric.well.lifts.comp (.snd .id) (fun _ h => h.2)).entry a b
  exact lifts_mul_complex (C.lifts_color σ) l (fun _ _ h => ⟨trivial,C.halo_of_color σ h⟩)
    (fun _ h => (C.plan.fabric.price _ h.2).entry a b)

omit [GenericTheory] in
theorem morph_wave (x t a d) :
    Morph (C.D.scene C.sc x.1) C.badge {C.i} (mark C.i (polarity σ)) x.2 t
      (fun Y => C.chord.wave σ (roll t Y, x) a d) := by
  have eq Y : C.chord.wave σ (roll t Y,x) a d =
      C.color σ (roll t Y) x * (C.P.fabric x a d : KC) := rfl
  simp only [eq]
  by_cases h : ∃ k, t ∈ C.badge.slot C.i k
  · obtain ⟨k,h⟩ := h
    have slot Y : (roll t Y) 0 ∈ C.badge.slot C.i k := h
    simp only [C.on_slot σ (slot _)]
    by_cases g : C.P.glow k x = 0
    · simp only [C.dye_zero σ g,zero_mul]
      exact Morph.zero
    refine .inr ⟨signed σ k,Paid.slot (mem_singleton _) _ h (C.plan.lit _ _ g),?_⟩
    intro y
    simp only [dye,back_roll,roll_head,waveZ_zero_right,one_mul,mul_assoc]
  · push Not at h
    have slot Y : ∀ k, (roll t Y) 0 ∉ C.badge.slot C.i k := h
    simp only [C.off_slot σ (slot _),zero_mul]
    exact Morph.zero

omit [IntegrationTheory] [GenericTheory] in
theorem rotated_wave {x y m r} (h : C.D.Rotated x y m r) θ :
    C.chord.wave σ (θ,y) = complexify m * C.chord.wave σ (θ,x) * (complexify m)ᵀ := by
  have e : C.color σ θ y = C.color σ θ x :=
    integralZ_congr' fun _ _ => by rw [dye,dye,C.plan.invariant _ _ _ _ h]
  dsimp only [chord]
  rw [e]
  by_cases h' : C.D.η x = 0
  · rw [C.color_fade σ θ h',zero_smul,zero_smul,mul_zero,zero_mul]
  rw [C.plan.rotates _ _ _ _ h h',complexify_mul,complexify_mul,Matrix.mul_smul,
    Matrix.smul_mul]
  rfl

variable [ElemTheory]

omit [GenericTheory] in
theorem hol_wave (θ x) :
    Hol (C.chord.wave σ) (disc C.ink θ ×ˢ disc C.D.w x) := by
  by_cases h : x ∈ C.D.halo
  · intro z hz stays a d
    exact (C.hol_color σ θ x hz stays).mul
      (C.plan.fabric.well.hol _ h hz.snd (fun _ ht => (stays ht).2) a d).ofK
  refine (Hol.const 0).congr fun z hz => ?_
  dsimp only [chord]
  rw [C.color_fade _ _ (by_contra fun e => h ⟨_,hz.2,e⟩),zero_smul]

theorem shaped :
    Shaped C.y C.j C.badge C.i C.sc C.D C.chord := by
  refine ⟨?_,?_,?_,fun b => C.lifts_wave b,fun b => C.hol_wave b,
    ?_,?_,?_,fun b => C.mean_wave b,
    fun _ _ _ _ _ => C.morph_wave ..,
    fun _ _ _ _ h σ θ => C.rotated_wave σ h θ,C.plan.symm_neutral,C.plan.width_neutral,
    C.plan.price_neutral,C.plan.support_neutral,C.plan.rotated_neutral⟩
  · intro σ t
    dsimp only [chord]
    by_cases h : C.color σ t.1 t.2 = 0
    · rw [h,zero_smul]
      exact Matrix.isSymm_zero
    exact ((C.plan.symmetric _ (C.halo_of_color σ h)).map _).smul _
  · intro σ θ x
    dsimp only [chord]
    rw [Matrix.mul_smul,Matrix.trace_smul,←complexify_mul,trace_complexify]
    by_cases h : C.color σ θ x = 0
    · rw [h,zero_smul]
    rw [C.plan.trace _ (C.halo_of_color σ h),KC.ofK_zero,smul_zero]
  · intro σ t a d
    change _ * KC.ofK _ = conj (_ * KC.ofK _)
    rw [C.conj_color,map_mul,KC.conj_ofK]
  · intro σ t
    dsimp only [chord]
    by_cases h : C.color σ t.1 t.2 = 0
    · rw [h,zero_smul]; exact .zero
    intro a d
    exact ((C.price_color ..).mul
      ((C.plan.fabric.price _ (C.halo_of_color σ h)).entry a d).ofK).mono (by widthprice [])
  · intro σ θ x h
    dsimp only [chord]
    rw [C.color_fade _ _ h,zero_smul]
  · intro σ x θ z hz
    dsimp only [chord]
    exact congrArg (· • _) (C.periodic_color σ x θ z hz)

end chords

/-! ## Expected bill

At a given demodulated clock point, there can be at most one
contribution. Later we compare this bill with the actual flux.
-/

variable (x : Base ρ) (p : K4)

abbrev duo (k) :=
  C.P.light C.D x p (C.D.carrier C.sc x k) + C.D.noise x * C.P.light C.D x p (C.D.u x)

def bill (θ : Clock Key) : K :=
  ∫ᶻ k, C.mask C.i k (θ 0)^2 * C.P.mix C.D C.sc x p k ∂C.tray

theorem bill_off {θ} (h : ∀ k, θ 0 ∉ C.badge.slot C.i k) :
    C.bill x p θ = 0 := by
  refine (integralZ_congr' fun k hk => ?_).trans (integralZ_zero _)
  have : C.mask C.i k (θ 0) = 0 := by
    by_contra e
    exact h k (C.masked _ hk e)
  simp [this]

theorem lifts_bill_term (hi : IntegrableZ (C.P.mix C.D C.sc x p) gridZ) (δ : Clock Key) :
    LiftsOn (fun z => C.mask C.i z.2 ((z.1 + δ) 0)^2 * C.P.mix C.D C.sc x p z.2)
      (univ ×ˢ C.tray.set) :=
  .mul (((C.lifts_mask _).comp
    (.pair (.snd .id) (.apply (.add (.fst .id) (.const _)) 0))
    (fun _ _ => trivial)).pow _)
    (hi.lifts.comp (.snd .id) (fun _ h => h.2.1))

variable [IntegrationTheory]

theorem bill_on {k θ} (h : θ 0 ∈ C.badge.slot C.i k) (σ) :
    (C.bill x p θ : KC) =
      2 * (C.color σ θ x * C.color (!σ) θ x) * (C.duo x p k : KC) := by
  have e : C.bill x p θ = C.mask C.i k (θ 0)^2 * C.P.mix C.D C.sc x p k := by
    refine gridBoxZ_eq_single h.1 fun k' hk d => ?_
    have : C.mask C.i k' (θ 0) = 0 := by
      by_contra e
      exact d (C.good.disjoint (C.masked _ hk e) h).2
    simp [this]
  rw [e,RayPlan.mix,←duo,C.on_slot _ h,C.on_slot _ h,dye,dye,signed_not,
    mul_mul_mul_comm (waveZ ..) _ (waveZ ..),←waveZ_add_left,add_neg_cancel,waveZ_zero_left]
  simp only [KC.ofK_ofNat,KC.ofK_mul,KC.ofK_pow]
  ring

theorem mask_mass k u :
    ∫ᶻ θ : Clock Key, C.mask C.i k (θ 0 + u) ^ 2 ∂unitZ = 1 := by
  let i : Cart.Index (Clock Key) := ⟨0,()⟩
  have eq z t : Cart.update z i t 0 = t := Cart.coord_update_same z i t
  rw [unitZ_update i]
  · simp only [eq,unitZ_const]
    exact C.mass ..
  · exact (((C.lifts_mask _).comp (.pair (.const _) (.add (.apply .id 0) (.const _)))
      (fun _ _ => trivial)).pow _)

variable [GenericTheory]

theorem lifts_bill (hi : IntegrableZ (C.P.mix C.D C.sc x p) gridZ) (δ : Clock Key) :
    Lifts (fun θ => C.bill x p (θ+δ)) :=
  LiftsOn.integralZ_finite (C.lifts_bill_term x p hi δ)

theorem mean_bill (hi : IntegrableZ (C.P.mix C.D C.sc x p) gridZ) (δ : Clock Key) :
    ∫ᶻ θ, C.bill x p (θ+δ) ∂unitZ = C.P.beam C.D C.sc x p := by
  unfold bill
  rw [integralZ_swap_finite]
  · simp only [integralZ_mul_const,Pi.add_apply,C.mask_mass,one_mul]
    symm
    refine gridZ_eq_gridBoxZ hi.lifts fun k hk h =>
      C.mem_tray hk (C.plan.small k x fun e => h ?_)
    simp [RayPlan.mix,e]
  · exact (C.lifts_bill_term x p hi δ).mono (fun _ h => ⟨trivial,h.2⟩)

end Console

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
