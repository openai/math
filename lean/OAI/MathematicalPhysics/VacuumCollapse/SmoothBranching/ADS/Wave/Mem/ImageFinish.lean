module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Frame.ImageLayer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder.StressAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Grid sums and body moments

Reflecting proof (ADS hcell). Collect true radiation moments in band
coordinates; control their errors and analyticity. Integrate in the
direction sphere for angular momentum.

Then finish the Image theorem: solution and response estimates with
different tiers of precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Frame
open ZoomCalc Pack
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

def dust (c : Flavor) (s : Seat) (lam : K) (z : Vars) (y φ : K) : K :=
  ∫ᶻ a, lam ^ satDeg a * fleck c s z a y φ ∂gridZ

def coat (c : Flavor) (s : Seat) (lam : K) (z : Vars) (y φ : K) : K :=
  (∑ i, weight lam i * daub false c s z i y φ) + dust c s lam z y φ

/-- Grid summation requires liftability on the integer words. We only
assert it at actual cells or after continuation from such cells. -/
def Legible (s : Seat) (z : Vars) : Prop :=
  ∀ (c : Flavor), c.Mild → ∀ y φ, LiftsOn (fun a => fleck c s z a y φ) gridZ.set

theorem power_lifts (lam : K) : LiftsOn (fun a => lam ^ satDeg a) gridZ.set :=
  liftsOn_pow_satDeg.comp (.pair (.const _) .id) (fun _ ha => gridZ_word.mp ha)

/-! ## Bounds and analytic continuation -/

section

variable {p : ℝ} {v : Bool}

private theorem grid_hem [IntegrationTheory] {f : K → Word → K}
    (hl : ∀ φ, LiftsOn (f φ) gridZ.set)
    (hp : ∀ a, Hem v 0 p (fun φ => f φ a))
    (hs : ∀ a, ¬Price 0 a → ∀ φ, f φ a = 0) :
    Hem v 0 p (fun φ => integralZ gridZ (f φ)) where
  val φ := by
    simpa using price_gridZ (p := 0) (hl φ) (fun a _ => (hp a).point φ)
      (fun a _ hn => by_contra fun h => hn (hs a h φ))
  lip hv _ φ ψ hd := by
    rw [← integralZ_sub]
    simpa using price_gridZ (p := 0) ((hl φ).sub (hl ψ)) (fun a _ => (hp a).lip hv hd)
      (fun a _ hn => by_contra fun h => hn (by rw [hs a h φ, hs a h ψ, sub_self]))

variable {s : Seat} {M : Meter} {lam : K} {z z' : Vars} {c : Flavor}

variable [PayloadTheory]

theorem Stage.fleck_short (h : Stage s M z) {a} (hn : ¬Price 0 a) (c y φ) :
    fleck c s z a y φ = 0 :=
  h.fleck_off (by_contra fun ha => hn (h.fit.shot ha).2.2.1.1.1.price) ..

theorem Stage.support (h : Stage s M z) {y} (hy : ¬Price (-toll) y) (lam c φ) :
    coat c s lam z y φ = 0 := by
  simp [coat,dust,h.daub_support _ _ _ _ hy,h.fleck_support _ _ _ hy]

variable [ArcTheory] [IntegrationTheory] [RibbonTheory]

theorem Trial.dust_hem (h : Trial s M z) (hl : Legible s z) (hp : Price 0 lam)
    (hc : c.Mild) (y) : Hem v 0 (M.r-5*toll) (dust c s lam z y) :=
  grid_hem (fun φ => (power_lifts lam).mul (hl c hc y φ))
    (fun a => (Hem.const (by simpa using hp.pow (satDeg a))).mul0 (h.fleck_hem hc a y))
    (fun _ hn _ => by rw [h.fleck_short hn, mul_zero])

variable [MoldTheory]

theorem Trial.canceled (h : Trial s M z) (hl : Legible s z) (hp : Price 0 lam)
    (hc : c.Mild) (hz : c.Canceled) (y) : Hem true 0 (M.r-5*toll) (coat c s lam z y) :=
  (Hem.sum (fun i _ => (Hem.const (weight_price hp i)).mul0 (h.daub_canceled hc hz i y))).add
    (h.dust_hem hl hp hc y)

/-- Aggregate comparison, allowing cost recovery by satellite weight. -/
theorem Trial.compare (h : Trial s M z) (hl : Legible s z) (hp : Price 0 lam)
    (ht : p ≤ M.r)
    (hf : ∀ i, ∃ q, Price (p-q) (weight lam i) ∧ Fade v s M z z' i q)
    (hc : c.Mild) (y) :
    Hem v 0 (p-7*toll) (fun φ => coat c s lam z y φ - stain c s lam z' y φ) := by
  simp only [coat,stain,add_sub_right_comm, ← Finset.sum_sub_distrib, ← mul_sub]
  refine .add (.sum fun i _ => ?_) ((h.dust_hem hl hp hc y).mono (by price [ht]))
  obtain ⟨_, hw, hfade⟩ := hf i
  exact ((Hem.const hw).mul (hfade.daub hc y)).mono (le_of_eq (by ring))

end

namespace Slide

variable [Through] [CoverTheory] [PayloadTheory] [ArcTheory] [IntegrationTheory]
  [RibbonTheory]
  {s : K → Seat} {M : K → Meter} {z : K → Vars} (h : Slide s M z)
  (hb : ∀ t ∈ delta, Trial (s t) (M t) (z t))

include h hb

theorem extend {r} (hr : 0 < r) (hl : ∀ t, Price r t → Legible (s t) (z t)) :
    ∀ t ∈ delta, Legible (s t) (z t) := by
  intro t ht c hc y φ
  refine continueLift (p := (M 0).r-5*toll)
    (fun a _ => h.fleck_arc hb c a y φ) ?_ hr (fun t hp => hl t hp c hc y φ) ht
  intro u hu a _
  rw [← (h.width _ hu).1]
  exact ((hb u hu).fleck_hem (v := true) hc a y).point φ

theorem coat_arc [MoldTheory] (hl : ∀ t ∈ delta, Legible (s t) (z t))
    {lam} (ha : Arc lam) {c : Flavor} (hc : c.Mild) (y φ) :
    Arc (fun t => coat c (s t) (lam t) (z t) y φ) := by
  have hw i : Arc (fun t => weight (lam t) i) := by
    simp only [weight]
    split
    · exact ha
    · exact .const _
  refine .add (.sum fun i _ => (hw i).mul (h.daub_arc false c i y φ))
    (arc_integralZ (fun a _ => (ha.pow _).mul (h.fleck_arc hb c a y φ)) (fun t ht => ?_))
  refine ((power_lifts _).mul (hl t ht c hc y φ)).integrable_gridZ ⟨0,fun a _ hn => ?_⟩
  exact by_contra fun he => hn (by rw [(hb _ ht).fleck_short he,mul_zero])

end Slide

/-! ## Actual readings -/

open Classical

theorem car_int (i) : IntWord (Stem.car i) := by
  intro j
  rw [Stem.car, Pi.single_apply]
  split <;> simp

theorem car_inj {i j} : Stem.car i = Stem.car j ↔ i = j := by
  refine ⟨fun h => by_contra fun hn => ?_,fun e => congrArg _ e⟩
  simpa [Stem.car, hn] using congrFun h i

theorem power_car (lam i) : lam ^ satDeg (Stem.car i) = weight lam i := by
  by_cases hi : i = 0
  · simp [hi,Stem.car,satDeg,not_half_int_one,weight,-one_div]
  · simp [hi,Ne.symm hi,Stem.car,satDeg,weight]

def pin (i : Clr) (x : K) (a : Word) : K := if a = Stem.car i then x else 0

theorem single_lifts (i) (x : K) :
    LiftsOn (pin i x) gridZ.set := by
  let c := Stem.car i
  let d (a : Word) := ∑ j, |a j - c j|
  have hl : LiftsOn d gridZ.set :=
    .sum fun j _ => ((LiftsOn.id.apply j).sub (.const _)).abs
  refine ((((LiftsOn.const 1).sub hl).max (.const 0)).mul (.const x)).congr (fun a ha => ?_)
  change max (1-d a) 0 * x = if a = c then x else 0
  split
  · next e => simp [e, d]
  next hn =>
    rw [max_eq_right, zero_mul]
    obtain ⟨j,hj⟩ : ∃ j, a j ≠ c j := by simpa [Function.ne_iff] using hn
    refine sub_nonpos.mpr (le_trans (b := |a j - c j|) ?_
      (Finset.single_le_sum (f := fun j => |a j - c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
    have h : IntK (a j-c j) := (gridZ_word.mp ha j).sub (car_int i j)
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hj) with h'|h'
    · rw [abs_of_neg h']
      simpa using IntK.zero.add_one_le h.neg (neg_pos.mpr h')
    · rw [abs_of_pos h']
      simpa using IntK.zero.add_one_le h h'

theorem single_integral [IntegrationTheory] (f : Word → K) (i) (x : K) :
    (∫ᶻ a, f a * pin i x a ∂gridZ) = f (Stem.car i) * x := by
  rw [gridZ_eq_single (gridZ_word.mpr (car_int i)) (fun _ _ h => by simp [pin,h])]; simp [pin]

def eta (s : Seat) (a : Word) : K :=
  s.β 1 + ∑ i, pin i (s.β i - s.β 1) a

theorem eta_car (s i) : eta s (Stem.car i) = s.β i := by
  simp [eta,pin,car_inj]

theorem eta_lifts (s) : LiftsOn (eta s) gridZ.set :=
  .add (.const _) (.sum fun _ _ => single_lifts ..)

namespace Sight

variable [Through] [CoverTheory] {s : Seat} {M : Meter} {p : ℝ}
  {lam : K} {z : Vars} (h : Sight s M p lam z)
local notation "x" => cell s lam z
include h

theorem plain [FitKit.Core] : (x).X.Plain := by
  have d := h.frame.view.deck
  exact h.fits.X.plain
    ⟨⟨d.tier.1.trans h.stop.aperture,h.opening.le⟩,
      ⟨false,d.valid.basic,le_rfl⟩,d.valid.fits,d.drop.mono h.stop.aperture⟩

theorem packet : LiftPacket (x).X gridZ.set :=
  h.fits.X.lifts.mono (fun _ ha => gridZ_word.mp ha)

variable [PayloadTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory]
  [MomentTheory] [ArcTheory] [IntegrationTheory]

theorem strata (c y φ a) :
    sense c s.ell (eta s a) s.frm ((x).X a) y φ =
      (∑ i, pin i (daub false c s z i y φ) a) + fleck c s z a y φ := by
  by_cases ha : Harm a
  · simp only [eta,pin,ite_eq_right (Ne.symm (ha _)),Finset.sum_const_zero,zero_add,add_zero]
    exact h.sense_fleck ha ..
  · obtain ⟨i,rfl⟩ : ∃ i, Stem.car i = a := by simpa [Harm] using ha
    have he : z.harm (Stem.car i) = 0 := by_contra fun hn => (h.fit.shot hn).1 i rfl
    simp [eta_car,h.sense_daub,h.fleck_off he,pin,car_inj]

theorem coat_eq (c y φ) : coat c s lam z y φ =
    ∫ᶻ a, lam ^ satDeg a * sense c s.ell (eta s a) s.frm ((x).X a) y φ ∂gridZ := by
  simp only [coat,dust,h.strata,mul_add,Finset.mul_sum,integralZ_add,integralZ_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [single_integral (fun a => lam ^ satDeg a),power_car]

theorem legible [GenericAPI.FubiniTheory] [FitKit.Core] : Legible s z := by
  intro c _ y φ
  have a := sense_lifts (fun a _ => h.plain.band a) h.packet s.frm c s.ell (eta_lifts s) y φ
  have b := LiftsOn.sum (s := Finset.univ)
    (fun i _ => single_lifts i (daub false c s z i y φ))
  exact (a.sub b).congr (fun _ _ => by simp only [h.strata,add_sub_cancel_left])

end Sight

/-! ## Globe moments

Besides the three readings we collect angular momentum densities,
including versions with the energy subtraction. They also suffice
for recovering all current components. -/

section

variable (x : Stem) (s : Seat)
open Matrix

def sprig (w : Fin 3 → K) (γ : K) (n : KS2) (a : Word) :=
  x.lam ^ satDeg a *
    (dirMomentum x.can.frm (x.X a) w n - γ * eta s a * dirEnergy x.can.frm (x.X a) n)

def glean (w : Fin 3 → K) (γ : K) (n : KS2) : K :=
  integralZ gridZ (sprig x s w γ n)

theorem energy_eq (n : KS2) : x.bodyρ n =
    ∫ᶻ a, x.lam ^ satDeg a * dirEnergy x.can.frm (x.X a) n ∂gridZ := rfl

theorem current_eq (n : KS2) (i) : x.bodyImpact n i =
    ∫ᶻ a, x.lam ^ satDeg a * dirImpact x.can.frm (x.X a) n i ∂gridZ := by
  simp only [Stem.bodyImpact,Bud.impact,budImpact,dirImpact,mulVec,dotProduct,Finset.mul_sum,
    ← integralZ_const_mul,← integralZ_sum]
  exact integralZ_congr' (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))

theorem contraction (n : KS2) (v : Fin 3 → K) : v ⬝ᵥ x.bodyImpact n =
    ∫ᶻ a, x.lam ^ satDeg a * (v ⬝ᵥ dirImpact x.can.frm (x.X a) n) ∂gridZ := by
  simp only [dotProduct,current_eq,← integralZ_const_mul,← integralZ_sum,Finset.mul_sum]
  exact integralZ_congr' (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))

theorem harvest : (∑ i, weight x.lam i * x.ears i) = x.σ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have nz : (1 : Clr) ≠ 0 := by
    intro he
    have h : 1 % Loom.nclr = 0 := congrArg Fin.val he
    rw [Nat.mod_eq_of_lt ((by decide : 1 < 8).trans_le Loom.nclr_ge)] at h
    contradiction
  have h : weight x.lam 1 = 1 := ite_eq_right nz
  rw [h,one_mul,Stem.ears,ite_eq_left rfl,sub_add]
  convert sub_zero _ using 2
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun _ hi => by
    rw [Stem.ears, ite_eq_right (Finset.ne_of_mem_erase hi)]
    rfl)

theorem eta_mass [IntegrationTheory] (hz : x.lam = 0) :
    (∫ᶻ a, (x.lam ^ satDeg a * waveMass (x.X a))*eta s a ∂gridZ) =
      s.massAxis x.ears := by
  let f a := x.lam ^ satDeg a * waveMass (x.X a)
  change (∫ᶻ a, f a * eta s a ∂gridZ) = _
  simp only [eta,mul_add,Finset.mul_sum,integralZ_add,integralZ_mul_const,integralZ_sum,
    single_integral]
  have e : integralZ gridZ f = x.σ := rfl
  rw [e, ← harvest, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  simp only [f,power_car,weight,ite_eq_left,hz,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hi),one_mul,one_mul]
  by_cases he : i = 1
  · simp [he,mul_comm]
  · rw [Stem.ears,ite_eq_right he,Stem.wave]
    ring

variable {x} (hx : x.X.Plain)
include hx

theorem glean_impact [ArcTheory] (n i) :
    x.bodyImpact n i = glean x s (cross3 n.1 (Pi.single i 1)) 0 n := by
  rw [current_eq,glean]
  exact integralZ_congr' (fun a _ => by
    rw [sprig,zero_mul,zero_mul,sub_zero, ← dirImpact_contract (hx.band a).band.holAt]
    simp)

variable [IntegrationTheory]

/-- Joint support for grid summation. -/
private theorem span {f : KS2 → Word → K} (hf : ∀ n a, x.X a = 0 → f n a = 0)
    (S : Set KS2) : SupportFamilyZ f S gridZ.set :=
  ⟨readZ.set,readZ.compact_set,fun _ h => h.1,fun n _ a _ hn =>
    (hx.short (fun he => hn (hf n a he))).mem_readZ⟩

theorem sprig_span (w γ) (S : Set KS2) :
    SupportFamilyZ (sprig x s w γ) S gridZ.set :=
  span hx (fun _ _ he => by simp [sprig,he,dirMomentum_zero,dirEnergy_zero]) S

variable [GenericAPI.FubiniTheory] [MomentTheory]

section

variable (S : Set KS2)

omit [IntegrationTheory] [GenericAPI.FubiniTheory] [MomentTheory] in
private theorem joint :
    LiftPacket (fun na => x.X na.2) (S.prod (gridZ (A := Word)).set) :=
  hx.lifts.comp (.pair (.snd (.fst .id)) (.snd .id)) (fun _ h => gridZ_word.mp h.2)

omit [IntegrationTheory] [GenericAPI.FubiniTheory] in
private theorem sun :
    LiftsOn (fun na => dirEnergy x.can.frm (x.X na.2) na.1) (S.prod (gridZ (A := Word)).set) :=
  energy_lifts (fun _ _ => hx.band _) (joint hx S) _ (.fst .id)

omit hx [IntegrationTheory] [GenericAPI.FubiniTheory] [MomentTheory] in
private theorem shadow (x : Stem) :
    LiftsOn (fun na => x.lam ^ satDeg na.2) (S.prod (gridZ (A := Word)).set) :=
  (power_lifts _).comp (.snd .id) (fun _ h => h.2)

theorem sprig_lifts (w γ) : LiftsOn (Function.uncurry (sprig x s w γ)) (S.prod (gridZ (A := Word)).set) :=
  (shadow S x).mul (.sub
    (momentum_lifts (fun _ _ => hx.band _) (joint hx S) _ _ (.fst .id))
    (.mul (.mul (.const _) ((eta_lifts s).comp (.snd .id) (fun _ h => h.2))) (sun hx S)))

end

theorem body_lifts : Lifts x.bodyρ :=
  LiftsOn.integralZ (f := fun n a => x.lam ^ satDeg a * dirEnergy x.can.frm (x.X a) n) ((shadow _ x).mul (sun hx _))
    (span hx (fun _ _ he => by rw [he,dirEnergy_zero,mul_zero]) _)

theorem glean_lifts (w γ) : Lifts (glean x s w γ) :=
  LiftsOn.integralZ (sprig_lifts s hx _ w γ) (sprig_span s hx w γ _)

omit [IntegrationTheory] [GenericAPI.FubiniTheory] in
theorem bodyΩ_eq (i) :
    x.bodyΩ i = ∫ᶻ a, x.lam ^ satDeg a *
      (kip2 (x.X a) (rang (x.can.frm.rotate *ᵥ Pi.single i 1) (x.X a))).re ∂gridZ := by
  simp only [Stem.bodyΩ,mulVec,dotProduct,transpose_apply,Bud.Ω,budPair,
    div_eq_mul_inv, ← integralZ_mul_const, ← integralZ_const_mul, ← integralZ_sum]
  refine integralZ_congr' fun a _ => ?_
  rw [kip_ang (hx.band a).ess.1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp
  ring

variable [GenericAPI.CompactTheory] [KAreaRender] [KAreaSym]

theorem glean_globe (hz : x.lam = 0) (i γ) :
    (∫ᶻ n, glean x s (Pi.single i 1) γ n ∂kProb2) =
      x.bodyΩ i - γ * s.massAxis x.ears := by
  simp only [glean,bodyΩ_eq hx,← eta_mass x s hz,← integralZ_const_mul,← integralZ_sub]
  rw [integralZ_swap (sprig_lifts s hx ..)
    ((sprig_span s hx ..).uncurry_of_compact kProb2.compact_set)]
  refine integralZ_congr' fun a _ => ?_
  simp only [sprig,integralZ_const_mul,integralZ_sub,
    momentum_globe _ (by norm_num) (hx.band a),energy_globe _ (by norm_num) (hx.band a),
    waveMass]
  ring

end

namespace Sight

variable [Through] [CoverTheory] {s : Seat} {M : Meter} {p : ℝ}
  {lam : K} {z : Vars} (h : Sight s M p lam z)
local notation "x" => cell s lam z
include h

variable [PayloadTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory]
  [MomentTheory] [ArcTheory] [IntegrationTheory]

theorem q : (x).bandQ s.ell = coat .q s lam z := by
  funext y φ
  rw [h.coat_eq]
  change s.ell/2 * (x).bodyρ _ = _
  rw [energy_eq, ← integralZ_const_mul]
  exact integralZ_congr' (fun _ _ => mul_left_comm ..)

theorem u : (x).bandU s.ell = coat .u s lam z := by
  funext y φ
  rw [h.coat_eq]
  change s.ell/2 * (east φ ⬝ᵥ (x).bodyImpact _) / radius (s.ell*y) = _
  rw [contraction, ← integralZ_const_mul, div_eq_inv_mul, ← integralZ_const_mul]
  exact integralZ_congr' (fun _ _ => by
    rw [mul_left_comm (s.ell/2),mul_left_comm, ← div_eq_inv_mul]; rfl)

theorem l : (x).bandL s.ell = coat .l s lam z := by
  funext y φ
  rw [h.coat_eq]
  change (x).bodyImpact _ 2 / 2 = _
  rw [current_eq, div_eq_inv_mul, ← integralZ_const_mul]
  exact integralZ_congr' (fun _ _ => by rw [mul_left_comm, ← div_eq_inv_mul]; rfl)

theorem a (w γ y φ) :
    s.ell/2 * glean (x) s w γ (KS2.longitude φ (s.ell*y)) = coat (.a w γ) s lam z y φ := by
  rw [h.coat_eq,glean, ← integralZ_const_mul]
  exact integralZ_congr' (fun _ _ => mul_left_comm ..)

end Sight

/-! ## Sharp support and analyticity -/

end Frame
end

section
namespace Frame
open ZoomCalc Pack

section
variable [Zoom]

theorem to_lon {ℓ : K} (he : ℓ ≠ 0) (n : KS2) :
    ∃ y φ, KS2.longitude φ (ℓ*y) = n ∧ n.1 2 = ℓ*y := by
  obtain ⟨φ,h⟩ := KS2.exists_longitude n
  refine ⟨ℓ⁻¹*n.1 2,φ,?_⟩
  rw [mul_inv_cancel_left₀ he]
  exact ⟨h,rfl⟩

theorem band_arc {f : K → KS2 → K} {ℓ} (he : ℓ ≠ 0)
    (ha : ∀ y φ, Arc (fun t => Angle.band (f t) ℓ y φ)) (n : KS2) :
    Arc (fun t => f t n) := by
  obtain ⟨y,φ,e,_⟩ := to_lon he n
  simpa only [Angle.band,e,inv_mul_cancel_left₀ (div_ne_zero he two_ne_zero)] using
    (Arc.const (ℓ/2)⁻¹).mul (ha y φ)

abbrev pole (i : Fin 3) : Fin 3 → K := Pi.single i 1

theorem price_pole (i) : Price 0 (pole i) := by
  intro j
  rw [pole, Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem price_vector (n : KS2) (i) : Price 0 (cross3 n.1 (pole i)) := by
  have h k j : Price 0 (n.1 k * pole i j) := by
    simpa using (KSph.price_zero n k).mul (price_pole i j)
  intro j
  fin_cases j <;> simp [cross3] <;> exact (h _ _).sub (h _ _)

end

variable [Request] [Design] [Block] [Loom]

theorem half_ne {s : Seat} {M} (h : s.Lit M) : s.ell/2 ≠ 0 :=
  div_ne_zero h.head.ell.ne_zero two_ne_zero

theorem area [GenericTheory] [IntegrationTheory] [KBridgeTheory]
    {s : Seat} {M} (h : s.Lit M) {f : KS2 → K} (hf : Lifts f)
    (hs : ∀ y φ, ¬Price (-toll) y → Angle.band f s.ell y φ = 0)
    {p} (hp : Price p (Angle.band f s.ell)) :
    Price (-(2*toll)+p) (integralZ kProb2 f) := by
  refine Cylinder.price_mass h.head.ell_pos ?_ (Price.mon _) hf (fun y φ hy => ?_) hp
  · exact (show |s.ell * mon (-(2*toll))| < 1 from mon_zero ▸
      ((h.head.ell.1.mul (Price.mon (-(2*toll)))).high (q := 0)
        (by price [funds h])).abs_lt_mon)
  · have hn : ¬Price (-toll) y :=
      fun he => hy.not_gt (he.high (by price [])).abs_lt_mon
    exact (mul_eq_zero.mp (hs y φ hn)).resolve_left (half_ne h)

variable [Through] [CoverTheory] [FitKit.Core]
  [PayloadTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory]
  [MomentTheory] [ArcTheory] [IntegrationTheory]

theorem Sight.support_sharp {s : Seat} {M : Meter} {lam : K} {z : Vars}
    (h : Sight s M M.r lam z) (n : KS2) :
    (cell s lam z).bodyρ n ≠ 0 ∨ (cell s lam z).bodyImpact n ≠ 0 → Price M.r (n.1 2) := by
  obtain ⟨y,φ,e,eh⟩ := to_lon h.head.ell.ne_zero n
  by_cases hy : Price 0 y
  · intro _
    rw [eh]
    simpa using h.head.ell.1.mul hy
  have hs c : coat c s lam z y φ = 0 := by
    simp [coat,dust,h.daub_sharp hy,h.fleck_sharp hy]
  have hm := half_ne h.toLit
  rintro (hn|hn)
  · have he := (congrFun (congrFun h.q y) φ).trans (hs .q)
    exact (hn (by simpa [Stem.bandQ, Angle.band, e, hm] using he)).elim
  · apply (hn _).elim
    funext i
    rw [glean_impact s h.plain]
    have he := (h.a (cross3 n.1 (Pi.single i 1)) 0 y φ).trans (hs _)
    rw [e] at he
    exact (mul_eq_zero.mp he).resolve_left hm

variable [GenericTheory] [RibbonTheory] [MoldTheory] [KBridgeTheory]

theorem Slide.film {s M z} (h : Slide s M z) {p : K → ℝ}
    (hs : ∀ t ∈ delta, Sight (s t) (M t) (p t) 0 (z t)) :
    Stem.Film (fun t => cell (s t) 0 (z t)) := by
  let x t := cell (s t) 0 (z t)
  have he := (h.stage _ zero_mem_delta).head.ell.ne_zero
  have coat_arc {c : Flavor} (hc : c.Mild) :=
    h.coat_arc (fun t ht => (hs t ht).toTrial) (fun t ht => (hs t ht).legible) (.const 0) hc
  have ha {w} (hw : Price 0 w) (n) :
      Arc (fun t => glean (x t) (s t) w 0 n) := by
    refine band_arc he (fun y φ =>
      (coat_arc (c := .a w 0) ⟨hw,.zero⟩ y φ).congr (fun t ht => ?_)) n
    simp only [← (hs t ht).a,(h.marks ht).1,Angle.band,x]
  constructor
  · intro n
    refine band_arc he (fun y φ => (coat_arc (c := .q) trivial y φ).congr
      (fun t ht => ?_)) n
    dsimp only
    rw [← (hs t ht).q, (h.marks ht).1]; rfl
  · exact fun n i => (ha (price_vector n i) n).congr
      fun t ht => (glean_impact (s t) (hs t ht).plain n i).symm
  · intro i
    refine (arc_integralZ_finite (μ := kProb2) (fun n _ => ha (price_pole i) n)
      (fun t ht => (glean_lifts (s t) (hs t ht).plain _ _).mono (Set.subset_univ _))).congr ?_
    intro t ht
    simpa using glean_globe (s t) (hs t ht).plain rfl i 0

/-! ## Axis error -/

end Frame
end

section
namespace Frame
open ZoomCalc Pack
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-- Subtracting axial energy reading. -/
def balance (s : Seat) (x : Stem) :=
  x.bodyΩ - Pi.single 2 (s.massAxis x.ears)

def flake (s : Seat) (x : Stem) (i) :=
  glean x s (pole i) (pole i 2)

/-- Basis test with cancellation. -/
abbrev strike (i : Fin 3) : Flavor := .a (pole i) (pole i 2)

omit [Loom] in
theorem mild (i) : (strike i).Mild := ⟨price_pole i,price_pole i 2⟩

variable [GenericTheory] [KBridgeTheory] [IntegrationTheory] [MomentTheory]

theorem balance_eq (s) {x : Stem} (hx : x.X.Plain) (hz : x.lam = 0) (i) :
    balance s x i = integralZ kProb2 (flake s x i) := by
  simp only [balance,Pi.sub_apply,flake]
  rw [glean_globe s hx hz,Pi.single_apply,pole,Pi.single_apply]
  simp only [eq_comm (a := i)]
  split <;> simp

namespace Sight

variable [Through] [CoverTheory] [FitKit.Core] [PayloadTheory] [Kinematics]
  [TubeTheory] [Pack.PolarTheory] [ArcTheory]
  {s : Seat} {M : Meter} {p : ℝ} {z : Vars} (h : Sight s M p 0 z)
include h

theorem area_data (i) :
    let x := cell s 0 z
    Lifts (flake s x i) ∧
      balance s x i = integralZ kProb2 (flake s x i) ∧
      Angle.band (flake s x i) s.ell = coat (strike i) s 0 z :=
  ⟨glean_lifts _ h.plain _ _,balance_eq _ h.plain rfl i,funext fun _ => funext fun _ => h.a ..⟩

theorem difference {q z'} (h' : Sight s M q 0 z') {b}
    (he : ∀ i, Price b (coat (strike i) s 0 z - coat (strike i) s 0 z')) :
    Price (-(2*toll)+b) (balance s (cell s 0 z) - balance s (cell s 0 z')) := by
  intro i
  obtain ⟨a,e,f⟩ := h.area_data i
  obtain ⟨a',e',f'⟩ := h'.area_data i
  rw [Pi.sub_apply,e,e', ← integralZ_sub]
  have g : Angle.band (fun n => flake s (cell s 0 z) i n - flake s (cell s 0 z') i n) s.ell =
      coat (strike i) s 0 z - coat (strike i) s 0 z' := by
    rw [← f, ← f']
    funext y φ
    exact mul_sub ..
  apply area h.toLit (a.sub a') _ (g ▸ he i)
  intro y φ hy
  simp only [g, Pi.sub_apply,h.support hy,h'.support hy,sub_self]

theorem snapshot [MoldTheory] [RibbonTheory] :
    Price (M.r-7*toll) (Frame.balance s (cell s 0 z)) := by
  intro i
  obtain ⟨a,e,f⟩ := h.area_data i
  rw [e,show M.r-7*toll = -(2*toll)+(M.r-5*toll) by ring]
  apply area h.toLit a
  · intro y φ hy; rw [f,h.support hy]
  · rw [f]; exact fun y => (h.canceled h.legible .zero (mild i) ⟨_,rfl⟩ y).val

end Sight

end Frame
end

/-!
## Image theorem

Reflecting proof (ADS hcell). Finish comparing the cell moments with
cell portraits. Compare responses via analytic continuation, before
differentiation.

* `Patchwork`: weighted band errors including Lipschitz.
* `portrait`: three precision comparisons. For the tilt term, linearize the
  improved ideal profile of the tilt by analytic extrapolation.
* `Piece.read`: identify actual readings near a solution in the chart;
  derivative gives packet-space tangent readings.
* `Piece.patchwork`: vary slightly for the purpose of estimating the
  tangent profile. At that scale the packet readings need not be analytic;
  work directly with the disintegrated moments in packet coordinates on
  a slide with a definite price gain even in Lipschitz norm. For a
  satellite, its activation weight already pays a smallness factor here.
* `Piece.print`: also estimate the angular momentum error by difference
  quotients between true readings in the tiny regime. This does not require
  integrating over the direction sphere after continuation.

-/

section
namespace Frame
open ZoomCalc Angle
open scoped KOrder

theorem Hem.ratio [Zoom] {f : K → K} {p} (h : Hem true 0 p f) (φ k) :
    Price p ((f (φ+k) - f φ)/k) := by
  by_cases he : k = 0
  · rw [he,div_zero]; exact .zero
  obtain ⟨q,hq⟩ := exists_exact he
  have hp : Price q (φ+k-φ) := by rw [add_sub_cancel_left]; exact hq.1
  rw [div_eq_mul_inv]
  exact ((h.lip rfl hp).mul hq.inv.1).mono (le_of_eq (by ring))

variable [Request] [Design] [Zoom]

/-- Positive-price comparison including Lipschitz. -/
structure Patchwork (ℓ : K) (f : KS2 → K) (g : K → K → K) : Prop where
  size : ℓ ≠ 0
  small : Price (3*toll) ℓ
  lifts : Lifts f
  actual : ∀ y φ, ¬Price (-toll) y → band f ℓ y φ = 0
  lead : ∀ y φ, ¬Price (-toll) y → g y φ = 0
  hem (y) : Hem true 0 (30*toll) (fun φ => band f ℓ y φ - g y φ)

namespace Patchwork
variable {ℓ : K} {f : KS2 → K} {g : K → K → K} (h : Patchwork ℓ f g)
include h

theorem support (n : KS2) (hn : f n ≠ 0) : |n.1 2| ≤ 1/2 := by
  obtain ⟨y,φ,e,hd⟩ := to_lon h.size n
  have hy : Price (-toll) y := by
    by_contra hk
    have he := h.actual y φ hk
    rw [band,e] at he
    exact mul_ne_zero (div_ne_zero h.size two_ne_zero) hn he
  rw [hd]
  have p : Price (3*toll + -toll) (ℓ*y + ℓ*y) :=
    (h.small.mul hy).add (h.small.mul hy)
  have two : (0 : K) < 2 := by norm_num
  rw [le_div_iff₀' two, ← mon_zero, ← abs_of_pos two, ← abs_mul, two_mul]
  exact (p.high (by price [])).abs_lt_mon.le

omit h in
private theorem lip {y : K} {b : K → K} (hb : Hem true 0 (30*toll) b)
    (hs : ¬Price (-(2*toll)) y → ∀ φ, b φ = 0) :
    Lip (mon toll / Angle.weight y) b := by
  have hp : 0 < Angle.weight y := by unfold Angle.weight; positivity
  have hp' := div_pos (mon_pos toll) hp
  by_cases hy : Price (-(2*toll)) y
  · have hw := ((Price.one.mono (by price [])).add hy.abs).pow 8
    have hbound {x : K} (hx : Price (30*toll) x) : |x| ≤ mon toll / Angle.weight y := by
      rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
      exact ((hx.mul hw).high (by norm_num; price [])).abs_lt_mon.le
    refine ⟨fun φ => hbound (hb.point φ), ?_⟩
    intro φ k
    by_cases he : k = 0
    · simp [he]
    rw [← div_le_iff₀ (abs_pos.mpr he), ← abs_div]
    exact hbound (hb.ratio φ k)
  · constructor
    · intro; rw [hs hy,abs_zero]; exact hp'.le
    · intro φ k; simp only [hs hy,sub_self,abs_zero]; positivity

theorem narrow {t : K} {p} (ht : ExactPrice p t) (hp : 0 ≤ p) (hd : p ≤ toll) :
    Pastiche (t*ℓ) (fun y => t • g (t*y)) f := by
  refine ⟨h.lifts,h.support,mon toll,(Price.mon _).high (by price []),fun y => ?_⟩
  have e : band f (t*ℓ) y - t • g (t*y) = fun φ => t * (band f ℓ (t*y) φ - g (t*y) φ) := by
    funext φ
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,band,band,
      mul_assoc,mul_left_comm t ℓ, mul_div_assoc, mul_assoc]
  rw [e]
  refine lip ((Hem.const (ht.1.mono hp)).mul0 (h.hem (t*y))) (fun hy φ => ?_)
  have hk : ¬Price (-toll) (t*y) := fun ha => hy (by
    rw [← inv_mul_cancel_left₀ ht.ne_zero y]; exact (ht.inv.1.mul ha).mono (by price [hd]))
  rw [h.actual _ _ hk,h.lead _ _ hk,sub_self,mul_zero]

theorem pastiche : Pastiche ℓ g f := by
  simpa using h.narrow ExactPrice.one le_rfl (by price [])

end Patchwork

end Frame
end

/-! ## Analytic scaling -/

section
namespace Frame
open ZoomCalc

section
variable [Zoom] {f : K → K} {m : K}

theorem dif_scale (hm : m ≠ 0) :
    difZ (fun t => f (t*m)) 0 m⁻¹ = difZ f 0 1 := by
  rw [← difZ_line]
  simp [hm]

theorem taylor [ArcTheory] {p q} (ha : Arc (fun t => f (t*m)))
    (hp : ∀ t ∈ delta, Price p (f (t*m)))
    (hm : m ≠ 0) (hi : Price q m⁻¹) (hq : 0 < q) :
    Price (p+2*q) (f 1 - f 0 - difZ f 0 1) := by
  have h := ha.hol
  have hd : Price q (m⁻¹-0) := by rwa [sub_zero]
  rw [delta_eq_disc] at h hp
  have e := h.price_sub_difZ_disc hp (hd.high hq) hd
  rw [sub_zero,sub_zero,dif_scale hm] at e
  simpa [hm] using e

end
end Frame
end

/-! ## Portrait at a solution -/

section
namespace Frame
open ZoomCalc Pack

variable [Request] [Design] [Block] [Loom]

theorem thread (b : Vars) (m : K) : Arc (fun t => (t*m) • b) := by
  refine Gauze.arc fun e => ?_
  simp only [e.smul]; exact (Arc.id.mul (.const _)).smul (.const _)

theorem fixed_slide {s : Seat} {M} {z : K → Vars}
    (h : ∀ t ∈ delta, Stage s M (z t)) (ha : Arc z) :
    Slide (fun _ => s) (fun _ => M) z :=
  ⟨h,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,.const _,ha,
    fun _ _ => by rw [sub_self]; exact .zero⟩

def tip (s : Seat) := s.resolvent true (-s.tilt)

variable [Through] {s : Seat} {M : Meter} (h : s.Lit M)
include h

local notation "z" => s.solve M
local notation "V" => floorVenue s M

omit [Through] in
theorem cash :
    1 ≤ M.r ∧ M.r ≤ M.sat ∧ M.sat ≤ auxTop ∧ M.a = a₁ ∧
    0 ≤ M.k ∧ 0 ≤ M.sig ∧ M.D ≤ M.r ∧ M.L ≤ M.D ∧ M.B ≤ M.L ∧
    100*M.H ≤ M.B ∧ 10000*M.H ≤ M.L ∧
    M.toll M.r ≤ toll/2 ∧ M.fee M.r ≤ toll/2 := by
  price [funds h, M.losses M.r]

omit [Through] in
theorem blank : Stage s M 0 := ⟨h,.zero,.zero⟩

variable [SolTheory]

theorem solution_ball : M.Ball (-toll) z :=
  h.head.resolution.ball.mono (by price [cash h])

theorem view : Sight s M M.r 0 z := by
  have r := h.head.resolution
  have b := solution_ball h
  have f := cash h
  have a := h.head.good.r.2
  exact {
    toLit := h
    fit := r.normal.1.toFit.mono a
    bright := b.bright.mono (by price [f])
    harm := b.harm.mono (by price [f])
    stop := ⟨h.ord ▸ h.head.toSound, le_rfl, a, r.normal.1⟩
    permit := ⟨.zero,fun h => (h rfl).elim⟩
  }

theorem tip_data :
    (V).Fit (tip s) ∧ M.Bright (M.D-toll) (tip s) := by
  have r := h.head.resolution
  have k := h.head.kernel (p := M.r) (lock := true) (rest := false)
    ⟨h.head.good.r,by simp [h.ord],by simp,by simp⟩
  have w : s.Pool M M.r false (-s.tilt) := ⟨r.tilt_fit.neg,by simp⟩
  exact ⟨(k.inv_pool w).1.mono h.head.good.r.2,
    (k.bright w r.tilt_clear.neg).mono (by price [cash h])⟩

theorem fade_D (i) : Fade false s M z 0 i M.D :=
  ⟨(view h).toStage,blank h,(cash h).2.2.2.2.2.2.1,
    by simpa [sub_eq_add_neg,add_comm] using (solution_ball h).light.price,
    by simp,by simp,by simp⟩

theorem fade_B (i) : Fade true s M z 0 i M.B := by
  have b : M.Bright (M.B-toll) (z-0) := by
    rw [sub_zero]
    exact (solution_ball h).bright.mono (by price [cash h])
  exact ⟨(view h).toStage,blank h,by price [cash h],b.price,
    fun _ => b,fun _ => le_rfl, fun _ => .inl .zero⟩

theorem tip_stage : Stage s M (tip s) :=
  ⟨h,(tip_data h).1,(tip_data h).2.mono (by price [cash h])⟩

theorem fade_R (i) : Fade false s M z (tip s) i M.R := by
  refine ⟨(view h).toStage,tip_stage h,min_le_left ..,?_,by simp,by simp,by simp⟩
  have hd := h.head.resolution.first.price
  rw [h.ord] at hd
  exact hd.mono (by price [cash h])

variable [ArcTheory] [IntegrationTheory] [RibbonTheory] [PayloadTheory] [MoldTheory]
  {c : Flavor} (hc : c.Mild)

-- Here g ranges over the three paint predictors

section
variable {g : K → Vars → K → K → K}
  (hg : ∀ {b}, Stage s M b → ∀ t, stain c s t b = g t b)
include hc hg

local notation "correction" =>
  fun y φ => difZ (fun t => g (t * 0) (t • tip s) y φ) 0 1

theorem sweep :
    Price (M.R-8*toll) (g 0 (tip s) - g 0 0 - correction) := by
  have a := cash h
  let m := mon (2*toll-M.D)
  have pm : ExactPrice (2*toll-M.D) m := .mon _
  have st : ∀ t ∈ delta, Stage s M ((t*m) • tip s) := by
    intro t ht
    exact ⟨h,(tip_data h).1.smul _,
      ((tip_data h).2.smul (ht.price.mul pm.1)).mono (le_of_eq (by ring))⟩
  intro y φ
  let f t := g (t*0) (t • tip s) y φ
  have ha : Arc (fun t => f (t*m)) :=
    ((fixed_slide st (thread _ _)).stain_arc
      (.const 0) c y φ).congr (fun _ ht => by simp only [f,mul_zero,hg (st _ ht)])
  have hp (t) (ht : t ∈ delta) : Price (-4*toll) (f (t*m)) := by
    simp only [f,mul_zero, ← hg (st t ht)]
    exact ((st t ht).stain_hem .zero hc y).point φ
  have he := taylor ha hp pm.ne_zero pm.inv.1 (by price [a])
  have e1 : f 1 = g 0 (tip s) y φ := by simp [f]
  have e0 : f 0 = g 0 0 y φ := by simp [f]
  rw [e1,e0] at he
  exact he.mono (by price [a])

variable [CoverTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory] [MomentTheory]
  [FitKit.Core] [GenericTheory]

theorem compare {v p b} (he : ∀ i, Fade v s M z b i p) (y) :
    Hem v 0 (p-7*toll) (fun φ => coat c s 0 z y φ - g 0 b y φ) := by
  rw [← hg (he 0).ideal]
  exact (view h).compare (view h).legible .zero (he 0).tier
    (fun i => ⟨_,by rw [sub_self]; exact weight_price .zero _,he i⟩) hc y

theorem estimate : ImageEstimate M (coat c s 0 z) (g 0 0) (correction) := by
  have a := cash h
  constructor
  · exact fun y => (compare h hc hg (fade_D h) y).val.mono (by price [a])
  · exact fun y φ k => ((compare h hc hg (fade_B h) y).ratio φ k).mono (by price [a])
  · rw [← sub_add_sub_cancel (coat c s 0 z) (g 0 (tip s)),add_sub_assoc]
    exact Price.add
      (fun y => (compare h hc hg (fade_R h) y).val.mono (by price [a]))
      ((sweep h hc hg).mono (by price [a]))

end

variable [CoverTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory] [MomentTheory]
  [FitKit.Core] [GenericTheory]

theorem woven : Patchwork s.ell (cell s 0 z).bodyρ (s.paint 0 0) := by
  have v := view h
  have a := cash h
  refine ⟨h.head.ell.ne_zero,h.head.ell.1.mono (by price [a]),body_lifts v.plain,?_,?_,?_⟩
  · change ∀ y φ, _ → (cell s 0 z).bandQ _ y φ = _
    rw [v.q]; exact fun _ _ hy => v.support hy ..
  · rw [← ((blank h).stains 0).1]
    exact fun _ _ hy => (blank h).stain_support hy ..
  · change ∀ y, Hem _ _ _ (fun φ => (cell s 0 z).bandQ _ y φ - _)
    rw [v.q]
    exact fun y => (compare h (c := .q) (g := s.paint) trivial
      (fun st t => (st.stains t).1) (fade_B h) y).mono
      (by price [a])

theorem portrait [KBridgeTheory] : s.Portrait M (cell s 0 z) := by
  have v := view h
  refine ⟨v.support_sharp,?_,?_,?_,(woven h).pastiche,v.snapshot.mono (by price [cash h])⟩
  · rw [v.q]; exact estimate h (c := .q) (g := s.paint) trivial (fun st t => (st.stains t).1)
  · rw [v.u]; exact estimate h (c := .u) (g := s.paintU) trivial (fun st t => (st.stains t).2.1)
  · rw [v.l]; exact estimate h (c := .l) (g := s.paintL) trivial (fun st t => (st.stains t).2.2)

end Frame
end

/-! ## Reading a physical variation -/

section
namespace Frame
open ZoomCalc

section
variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A]
  [PriceGroup A] [PriceSMul K A] {X : Type} [AddCommGroup X] [Module K X]
  {f : K → A} {x : A} {d : K}

omit [PriceGroup A] [PriceSMul K A] in
theorem rescale (h : HasDifZ (fun t => f (t*d)) 0 1 x) : HasDifZ f 0 d x := by
  rw [← hasDifZ_line_iff]; simpa using h

/-- Interpret chain rules tested along small rescalings of a path.
This also avoids needing any conventions about differentiability
in the target slope: formally, even if the direction difference did
not exist (so difZ returns a direction-independent default value),
comparing the two signs of the scaling would give zero throughout. -/
theorem two_signs {F : X → A} {b v : X} {a : K} (ha : a ≠ 0)
    (hp : HasDifZ (fun t => f (t*a)) 0 1 (difZ F b (a • v)))
    (hq : HasDifZ (fun t => f (t*(-a))) 0 1 (difZ F b ((-a) • v))) :
    HasDifZ f 0 1 (difZ F b v) := by
  have h := (rescale hp).dir_smul a⁻¹
  rw [smul_eq_mul, inv_mul_cancel₀ ha] at h
  by_cases he : ∃ y, HasDifZ F b v y
  · obtain ⟨y,hy⟩ := he
    rw [(hy.dir_smul a).difZ,inv_smul_smul₀ ha] at h
    rwa [hy.difZ]
  have E {u : K} (hu : u ≠ 0) : difZ F b (u • v) = difZ F b v := by
    have hn : ¬∃ y, HasDifZ F b (u • v) y := by
      rintro ⟨y,hy⟩
      have hd := hy.dir_smul u⁻¹
      rw [inv_smul_smul₀ hu] at hd
      exact he ⟨_,hd⟩
    rw [difZ,dite_eq_right hn,difZ,dite_eq_right he]
  rw [E ha] at hp h
  rw [E (neg_ne_zero.mpr ha)] at hq
  have hz : difZ F b v = 0 := by
    have hn := (rescale hp).dir_smul (-1)
    rw [neg_one_smul,neg_one_smul] at hn
    have ht : (2:K) • difZ F b v = 0 :=
      (two_smul _ _).trans (neg_eq_iff_add_eq_zero.mp (hn.difZ.symm.trans (rescale hq).difZ))
    rw [← inv_smul_smul₀ (two_ne_zero' K) (difZ F b v), ht, smul_zero]
  rwa [hz,smul_zero,← hz] at h

end

variable [Request] [Design] [Block] [Loom] [Through]

/-- Inlay application, bundled to group hypotheses. -/
structure Piece where
  s : Seat
  M : Meter
  lit : s.Lit M
  lam : K
  y : Vars
  b : Vars
  info : s.Inlay M lam y b

namespace Piece
variable (P : Piece)

abbrev z := P.s.solve P.M
abbrev x : Stem := cell P.s 0 P.z
def l (t : K) := t*P.lam
def next (t : K) := P.z + t • P.y
def project (t : K) := cell P.s (P.l t) (P.next t)
def v := P.s.whiff P.z (P.lam,P.y)

theorem project_zero : P.project 0 = P.x := by simp [project,l,next,x]

def movement (t : K) := (P.project t).toBud

variable [SolTheory]

theorem hot : P.s.Hot false P.M.r P.M.sat P.z :=
  P.lit.ord ▸ P.lit.head.resolution.toHot

variable [ReleaseTheory]

theorem flicker : P.s.Flicker false auxTop P.z P.lam P.y :=
  ReleaseTheory.flicker P.hot P.lit.head.good.r.2 le_rfl P.info.fit
    fun he => ⟨P.info.active he,P.lit.head.good.sat.2⟩

theorem ready : P.x.Ready false auxTop :=
  (ReleaseTheory.ember P.hot).ready.up P.lit.head.good.r.2 le_rfl

variable [HighCellarTheory] [WhiskLaw]

private theorem chain (a : K) (ha : Price 1001 a) :
    let w t := P.movement (t*a)
    let u := a • P.v
    HasDifZ (fun t => (w t).ρ) 0 1 (P.x.dρ u) ∧
    HasDifZ (fun t => (P.x.put (w t)).ears) 0 1 (P.x.dEars u) ∧
    HasDifZ (fun t => (w t).Ω) 0 1 (P.x.dΩ u) := by
  intro w u
  have zero : w 0 = P.x.toBud := by simp [w,movement,P.project_zero]
  have h : Price (-1) (P.lam,P.y) :=
    (P.info.price.mono (by norm_num)).pair (P.info.bright.price.mono (by price [cash P.lit]))
  obtain ⟨hd,ha,hf,hp⟩ := P.flicker.path a ((ha.smul h).mono (by norm_num))
  change HasDifZ w 0 1 u at hd
  have hc := HighCellarTheory.chain P.ready.deck le_rfl (z := w) hf ha hp hd
  have ho := WhiskLaw.chain P.ready.deck le_rfl (z := w) hf ha hp hd
  have hr := hc.ρ
  have he := hc.ears P.x
  rw [zero] at hr he ho
  exact ⟨hr,he,ho⟩

theorem read :
    HasDifZ (fun t => (P.project t).ρ) 0 1 (P.x.dρ P.v) ∧
    HasDifZ (fun t => (P.project t).ears) 0 1 (P.x.dEars P.v) ∧
    HasDifZ (fun t => (P.project t).Ω) 0 1 (P.x.dΩ P.v) := by
  obtain ⟨r,e,o⟩ := P.chain _ (Price.mon _)
  obtain ⟨r',e',o'⟩ := P.chain _ (Price.mon _).neg
  have a := (mon_pos 1001).ne'
  exact ⟨two_signs a r r',two_signs a e e',two_signs a o o'⟩

def change := P.x.bodyRead (P.x.dρ P.v)

omit [WhiskLaw] in
theorem clear : Lifts P.change :=
  (rotate_lifts P.x.can.frm).post
    (((HighCellarTheory.variations P.ready le_rfl).dρ P.flicker.fits).reg.lifts.mono subset_kThick)

theorem change_eq (y φ) :
    Angle.band P.change P.s.ell y φ =
      difZ (fun t => (P.project t).bandQ P.s.ell y φ) 0 1 :=
  ((P.read.1.apply (KS2.rotate P.x.can.frm (KS2.longitude φ (P.s.ell*y)))).const_smul
    (P.s.ell/2)).difZ.symm

open scoped Matrix

theorem debt :
    HasDifZ (fun t => balance P.s (P.project t)) 0 1
      ((KS3.rotate P.x.can.frm)ᵀ *ᵥ P.x.dΩ P.v -
        Pi.single 2 (P.s.massAxis (P.x.dEars P.v))) := by
  have h : HasDifZ (fun t => P.s.massAxis (P.project t).ears) 0 1
      (P.s.massAxis (P.x.dEars P.v)) :=
    .sum fun i _ => (P.read.2.1.apply i).const_smul (P.s.β i)
  exact (P.read.2.2.linear (Matrix.mulVecLin (KS3.rotate P.x.can.frm)ᵀ)).sub
    (h.linear (LinearMap.single K (fun _ => K) (2 : Fin 3)))

end Piece
end Frame
end

/-! ## Continuation to estimate an insertion -/

section
namespace Frame
open ZoomCalc Pack

variable [Request] [Design] [Block]

/-- Step size for reading a derivative. The reading may see carrier
displacement of order one; we only suppress its quadratic feedback
at a small positive price. -/
abbrev pitch := mon (100*toll)

theorem stride {t : K} (ht : t ∈ delta) : Price (100*toll) (t*pitch) := by
  simpa only [zero_add] using ht.price.mul (Price.mon (100*toll))

theorem pitch_ne : pitch ≠ 0 := (mon_pos _).ne'

variable [Loom]

theorem blur_smul {b : Vars} {i q} (h : b.Blur i q) (t : K) : (t • b).Blur i q where
  m j φ := (Hol.const t).smul (h.m j φ)
  f j φ := (Hol.const t).smul (h.f j φ)
  u j y φ := (Hol.const t).smul (h.u j y φ)

namespace Piece

variable (P : Piece) {t : K} (ht : Price (100*toll) t)

include ht

theorem occ : Price (100*toll) (P.l t) :=
  (ht.mul P.info.price).mono (by simp)

theorem bright : P.M.Bright (90*toll) (t • P.b) := by
  have a := cash P.lit
  rw [← sub_sub_cancel P.y P.b]
  exact (((P.info.bright.sub (P.info.leading.mono (by price [a]))).smul ht)).mono (by price [a])

theorem ideal : Stage P.s P.M (t • P.b) :=
  ⟨P.lit,P.info.b_fit.smul _,(P.bright ht).mono (by price [])⟩

variable [Through] [SolTheory]

theorem trial : Trial P.s P.M (P.next t) := by
  have v := view P.lit
  have a := cash P.lit
  exact {
    toLit := P.lit
    fit := v.fit.add (P.info.fit.smul _)
    bright := v.bright.add ((P.info.bright.smul ht).mono (by price [a]))
    harm := v.harm.add ((ht.smul P.info.ball.harm).mono (by price [a]))
  }

theorem fade (i) :
    ∃ q, Price (170*toll-q) (weight (P.l t) i) ∧
      Fade true P.s P.M (P.next t) (t • P.b) i q := by
  have a := cash P.lit
  have e : P.M.Bright (170*toll) (P.next t - t • P.b) := by
    rw [next,add_sub_assoc, ← smul_sub]
    exact ((solution_ball P.lit).bright.mono (by price [a])).add
      ((P.info.leading.smul ht).mono (by price [a]))
  have k {q} (hq : q ≤ 170*toll) :
      (P.M.Bright (q-toll) (t • P.b) ∨ (q ≤ a₀/2 ∧ (t • P.b).Blur i (1-a₀/2))) →
      Fade true P.s P.M (P.next t) (t • P.b) i q := by
    have d := e.mono (q := q-toll) (by price [hq])
    exact fun h => ⟨(P.trial ht).toStage,P.ideal ht,by price [hq,a],
      d.price,fun _ => d,fun _ => by price [hq,a],fun _ => h⟩
  unfold weight
  by_cases hi : i=0
  · simp only [ite_eq_left hi]
    exact ⟨70*toll,(P.occ ht).mono (le_of_eq (by ring)),
      k (by price []) (.inl ((P.bright ht).mono (by price [])))⟩
  · simp only [ite_eq_right hi]
    exact ⟨_, by rw [sub_self]; exact .one,
      k le_rfl (.inr ⟨by price [],blur_smul (P.info.blur i hi) _⟩)⟩

omit ht

theorem tiny (ht : Price 3 t) :
    Sight P.s P.M auxTop (P.l t) (P.next t) := by
  have a := cash P.lit
  have e := ht.mono (q := 100*toll) (by price [])
  have h := P.trial e
  have g := P.lit.head.good
  have b : P.M.Ball (-P.M.H) (P.next t) :=
    ((solution_ball P.lit).mono (by price [a])).add
      ((P.info.ball.smul ht).mono (by price [a]))
  exact ⟨h, ⟨P.hot.toSound,g.r.2,le_rfl,g.ball_visit h.fit b⟩,
    (P.occ e).high (by price []),
    fun hn => ⟨P.info.active (right_ne_zero_of_mul hn),g.sat.2⟩⟩

theorem slide :
    Slide (fun _ => P.s) (fun _ => P.M) (fun t => P.next (t*pitch)) := by
  refine fixed_slide (fun _ ht => ((P.trial (stride ht)).toStage)) (Gauze.arc fun e => ?_)
  simp only [next,e.add]
  exact (Arc.const _).add (e.arc (thread _ _))

omit [Through] [SolTheory] in
theorem dummy :
    Slide (fun _ => P.s) (fun _ => P.M) (fun t => (t*pitch) • P.b) :=
  fixed_slide (fun _ ht => P.ideal (stride ht)) (thread _ _)

theorem trials (t) (ht : t ∈ delta) : Trial P.s P.M (P.next (t*pitch)) :=
  P.trial (stride ht)

omit [Through] [SolTheory] in
theorem l_arc : Arc (fun t => P.l (t*pitch)) :=
  (Arc.id.mul (.const _)).mul (.const _)

variable [CoverTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory] [MomentTheory]
  [FitKit.Core] [GenericTheory]
  [PayloadTheory] [ArcTheory] [IntegrationTheory] [RibbonTheory]

theorem page : ∀ t ∈ delta, Legible P.s (P.next (t*pitch)) :=
  P.slide.extend P.trials (by norm_num : (0:ℝ) < 3)
    fun t ht => (P.tiny ((ht.mul (Price.mon _)).mono (by price []))).legible

variable [MoldTheory] [ReleaseTheory] [HighCellarTheory] [WhiskLaw]

theorem patchwork : Patchwork P.s.ell P.change (P.s.traceQ P.lam P.b) := by
  have a := cash P.lit
  refine ⟨P.lit.head.ell.ne_zero,P.lit.head.ell.1.mono (by price [a]),P.clear,?_,?_,?_⟩
  · intro y φ hy
    rw [P.change_eq, difZ_congr (g := fun _ => 0) ?_, (HasDifZ.const _).difZ]
    refine eventually_nhdsZ_iff.mpr ⟨3,fun t ht => ?_⟩
    have v := P.tiny (show Price 3 t by simpa using ht)
    exact (congrFun (congrFun v.q y) φ).trans (v.support hy ..)
  · intro y φ hy
    rw [Seat.traceQ, difZ_congr (g := fun _ => 0) ?_, (HasDifZ.const _).difZ]
    refine eventually_nhdsZ_iff.mpr ⟨100*toll,fun t ht => ?_⟩
    have v := P.ideal (show Price (100*toll) t by simpa using ht)
    exact (congrFun (congrFun (v.stains _).1.symm y) φ).trans (v.stain_support hy ..)
  intro y
  let f φ t := coat .q P.s (P.l t) (P.next t) y φ
  let g φ t := P.s.paint (P.l t) (t • P.b) y φ
  have hf φ : Arc (fun t => f φ (t*pitch)) :=
    P.slide.coat_arc P.trials P.page P.l_arc (c := .q) trivial y φ
  have hg φ : Arc (fun t => g φ (t*pitch)) :=
    (P.dummy.stain_arc P.l_arc .q y φ).congr
      (fun _ ht => congrFun (congrFun ((P.ideal (stride ht)).stains _).1 y) φ)
  have hb : ∀ t ∈ disc 0 (0:K), Hem true 0 (170*toll-7*toll)
      (fun φ => f φ (t*pitch) - g φ (t*pitch)) := by
    rw [← delta_eq_disc]
    intro t ht
    have he := stride ht
    simp only [g,← ((P.ideal he).stains _).1]
    exact (P.trials t ht).compare (P.page _ ht) ((P.occ he).mono (by price []))
      (by price [a]) (P.fade he) (c := .q) trivial y
  have hd := Hem.deriv (F := fun φ t => f φ (t*pitch) - g φ (t*pitch))
    (fun φ => delta_eq_disc ▸ ((hf φ).sub (hg φ)).hol) hb
    (ExactPrice.mon (100*toll)).inv.price
  apply (hd.mono (by price [])).change
  intro φ
  rw [(((hf φ).hasDifZ zero_mem_delta pitch⁻¹).sub
      ((hg φ).hasDifZ zero_mem_delta pitch⁻¹)).difZ,
    dif_scale pitch_ne,dif_scale pitch_ne,P.change_eq]
  exact congrArg (· - difZ (g φ) 0 1) (difZ_congr
    (eventually_nhdsZ_iff.mpr ⟨3,fun t ht => congrFun (congrFun
      (P.tiny (show Price 3 t by simpa using ht)).q.symm y) φ⟩) 1)

variable [KBridgeTheory]

theorem print : P.s.Print P.M P.x P.v P.lam P.b := by
  have a := cash P.lit
  refine ⟨P.patchwork.pastiche,fun t ht =>
    P.patchwork.narrow ht (by price [a]) (by price [a]), ?_⟩
  intro he
  have zero (t) : P.l t = 0 := by simp [l,he]
  apply P.debt.limZ.price
  simp only [smul_eq_mul,mul_one,zero_add]
  refine eventually_puncturedZ_zero_iff.mpr ⟨3,?_⟩
  intro t ht hn
  obtain ⟨q,hq⟩ := exists_exact hn
  have v := P.tiny ht
  have v' := P.tiny (t := 0) .zero
  rw [project,project,zero,zero]
  rw [zero] at v v'

  let u := t*pitch⁻¹
  have hu : Price (q + -(100*toll)) u := hq.1.mul (ExactPrice.mon _).inv.1
  have hu' : u ∈ delta := hu.high (by price [hq.price_iff.mp ht])
  have k i : Price (P.M.r-5*toll + (q+ -(100*toll)))
      (coat (strike i) P.s 0 (P.next t) - coat (strike i) P.s 0 (P.next 0)) := by
    intro y φ
    have hp := P.slide.coat_arc P.trials P.page (.const 0) (mild i) y φ
    have e := hp.price_sub (fun r hr =>
      ((P.trials r hr).canceled (P.page _ hr) .zero (mild i) ⟨_,rfl⟩ y).point φ)
      hu' zero_mem_delta (show Price (q+ -(100*toll)) (u-0) by rwa [sub_zero])
    rwa [show u*pitch = t from inv_mul_cancel_right₀ pitch_ne _,zero_mul] at e
  exact (hq.inv.1.smul (v.difference v' k)).mono (by price [a])

end Piece
end Frame
end

section
open ZoomCalc Pack Mem.Frame

theorem providesImage [Request] [Design] [Block] [Loom] [Through]
    [SolTheory] [ReleaseTheory] [HighCellarTheory] [WhiskLaw]
    [ArcTheory] [IntegrationTheory] [RibbonTheory] [PayloadTheory] [MoldTheory]
    [CoverTheory] [Kinematics] [TubeTheory] [Pack.PolarTheory] [MomentTheory]
    [FitTheory] [GenericTheory]
    [KBridgeTheory] : Image where
  portrait h := Frame.portrait h
  inlay {s M lam y b} h i := Piece.print ⟨s,M,h,lam,y,b,i⟩
  film h w f b a e :=
    Slide.film ⟨fun t ht => (view (h t ht)).toStage,w,f,b,a,e⟩ (fun t ht => view (h t ht))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.providesImage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
