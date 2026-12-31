module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Quill

/-!
# Comparing diagonal energies on a ruling

The real-part comparison in `fray` is quantitative in a height parameter.
It works without normalizing either test vector. On non-opposite rulings
we get a small **two-sided** error locally, by comparing to averages on
the central torus. On opposite rulings we use contraction, almost saturated
by the central slots at narrow angles; at wider angles the latter gain a
strictly positive margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

/-!
## Diagonal mixing: contraction and coherent phase

For a narrow mixing angle the highly oscillatory input permits
a simple coherent phase approximation. Estimate in energy by
holomorphic-motion bounds (arcs over K) **after pairing**;
we can impose the phase at the test angle inside the whole arc.
This avoids bandwidth losses from converting pointwise bounds
to integrated ones.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}
variable [DispatchTheory] {b : Twin}
variable [AFTheory] [AFCutTheory] {L : K}

/-! ## Fiber contraction -/

private theorem hel_entry (θ φ) (i) (x y : KC) :
    (weight θ • x + off θ φ i * y).abs^2 ≤
    K.cos (θ/2)^2 * x.abs^2 + K.sin (θ/2)^2 * y.abs^2 := by
  have c := sq_nonneg (K.cos (θ/2))
  have s := sq_nonneg (K.sin (θ/2))
  have k := K.sin_sq_add_cos_sq (θ/2)
  refine le_trans ?_ ((convexOn_pow (𝕜 := K) 2).2 (Set.mem_Ici.mpr (KC.abs_nonneg x))
    (Set.mem_Ici.mpr (KC.abs_nonneg y)) c s (by rwa [add_comm]))
  apply pow_le_pow_left₀ (KC.abs_nonneg _)
  refine (KC.abs_add_le ..).trans ?_
  rw [KC.smul_def,KC.abs_mul,KC.abs_mul,KC.abs_ofK]
  have le (x : K) (h : x^2 ≤ 1) : |x|^8 ≤ x^2 := by
    rw [show 8 = 2*4 from rfl,pow_mul,sq_abs]
    exact pow_le_of_le_one (sq_nonneg _) h (by decide)
  apply add_le_add
  · refine mul_le_mul_of_nonneg_right ?_ (KC.abs_nonneg _)
    rw [weight,abs_pow]
    exact le _ (by karith [k,s])
  · refine mul_le_mul_of_nonneg_right ?_ (KC.abs_nonneg _)
    rw [off,KC.abs_pow,mixB,KC.smul_def,KC.abs_mul,KC.abs_ofK,
      KC.abs_phase,mul_one]
    exact le _ (by karith [k,c])

theorem hel_contract (θ φ) (v : HH) :
    knorm (mixHel θ φ v)^2 ≤ knorm v^2 := by
  have p := add_le_add (hel_entry θ φ 0 (v 1 0) (v 0 1))
    (hel_entry θ φ 1 (v 0 1) (v 1 0))
  change knorm (rotHel false θ φ v)^2 ≤ _
  rw [knorm_sq,knorm_sq]
  simp only [pairZ_pi,Fin.sum_univ_two,hel]
  simp only [← knorm_sq,knorm_kc]
  rw [add_assoc, ← add_assoc _ _ ( _ ^ 2)]
  conv_rhs => rw [add_assoc, ← add_assoc _ _ (_ ^ 2)]
  apply add_le_add (le_refl _)
  apply add_le_add _ (le_refl _)
  rw [add_comm]
  refine p.trans ?_
  karith [congrArg (· * ((v 0 1).abs^2 + (v 1 0).abs^2)) (K.sin_sq_add_cos_sq (θ/2))]

private def sidePay (a : Twin) (z : Duo) : K :=
  (kip (a z) (dyed a z)).re

private theorem pay (a z) : sidePay a z = dye z * knorm (a z)^2 := by
  rw [sidePay,dyed,kip_real_right,KC.smul_re,kip_re,knorm_sq]

private theorem pay_soft (ha : SoftZ a) : SoftZ (sidePay a) :=
  (ha.bilinear (dyed_soft ha) kipLinear).re

private theorem absorb (ha : SoftZ a) (θ φ) :
    knorm (kip2 a (mix (dyed a) θ φ)) ≤ (kip2 a (dyed a)).re := by
  let M := mixPt θ φ
  have o : KOrth M := pt_orth false θ φ
  let f := sidePay a
  obtain ⟨_,b⟩ := pay_soft ha
  have i := b.softZ.integrableZ
  have j := (o.band_comp b).softZ.integrableZ
  rw [kip2,kip2,re_integralZ]
  change knorm _ ≤ integralZ volumeZ f
  have e : integralZ volumeZ f = ∫ᶻ z, (1/2) * (f z + f (M z)) := by
    rw [integralZ_const_mul,integralZ_add,o.integralZ_comp i]; karith
  rw [e,mix_dyed]
  apply knorm_int_le (ha.bilinear (dyed_soft (rot_soft false ha θ φ)) kipLinear).integrableZ
    ((i.add j).mul_left (.const _))
  intro z _
  have d : dye (M z) = dye z := by simp [dye,M,detSq_mixPt]
  let w := mixHel θ φ (a (M z))
  change knorm (kip (a z) (dye z • w)) ≤ _
  rw [Function.comp_apply,pay,pay,d,← mul_add,mul_left_comm,kip_real_right,knorm_kc,
    KC.smul_def,KC.abs_mul,KC.abs_ofK,abs_of_nonneg (dye_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((kip_abs_le ..).trans ?_) (dye_nonneg _)
  have l : knorm w ^ 2 ≤ knorm (a (M z)) ^ 2 := hel_contract ..
  karith [l,sq_nonneg (knorm (a z) - knorm w)]

theorem hue_contract (hx : SoftZ x) (hy : SoftZ y) (θ) :
    |(hue x y x y θ).re| ≤ (hue x y x y 0).re := by
  rw [hue_zero,hue_eq hx hy hx hy]
  apply (KC.abs_re_le_abs _).trans
  rw [← knorm_kc]
  refine (knorm_int_le ((tint_lifts hx hy hx hy θ).integrableZ _)
    (LiftsOn.const _).integrableZ (fun φ _ => absorb (soft_pair hx hy) θ φ)).trans ?_
  rw [integralZ_const,circleZ_mass,one_smul]; exact le_refl _

/-! ## Moving the phase -/

def currentPlane (i j : Side) (z : Duo) : Duo :=
  (plane i z.1,plane j z.2)

def mark (i j : Side) (θ φ : K) (z : Duo) : K :=
  pairZ (currentPlane i j z) (mixPt θ φ z - z)

theorem mark_lifts {A R : Type} [Reps A R] {f : A → Duo}
    {p : A → K} (lp : Lifts p) (lf : Lifts f) (i j θ) :
    Lifts (fun a => mark i j θ (p a) (f a)) :=
  (((free_plane i).lifts lf.fst).pair ((free_plane j).lifts lf.snd)).pairZ
    ((pt_lifts false (.const θ) lp lf).sub lf)

theorem demod_pair (hx : Bird s i x) (hy : Bird s j y) (z : Duo) :
    Hol (fun w => KC.phase (-pairZ (currentPlane i j z) w) • pair x y w) (disc s z) := by
  intro w a m i' j'
  have u := (hx.demod z.1).arc a.fst (fun _ h => (mem_disc.mp (m h)).fst)
  have v := (hy.demod z.2).arc a.snd (fun _ h => (mem_disc.mp (m h)).snd)
  simp only [currentPlane,pairZ_prod,Pi.smul_apply,smul_eq_mul,pair,neg_add,KC.phase_add]
  simp_rw [mul_mul_mul_comm (KC.phase _) (KC.phase _)]
  exact (u i').mul (v j')

private theorem mixed_hol (hx : Bird s i x) (hy : Bird s j y)
    {z} (pz : Price (-p⋆) z) (c φ : K) :
    Hol (fun θ => KC.phase (c - mark i j θ φ z) • mix (pair x y) θ φ z)
      (disc (p⋆+s) 0) := by
  have le : 0 ≤ p⋆+s := by karith [p_bounds.1,hx.lower]
  have loc {θ : K} (h : θ ∈ disc 0 0) : (θ,φ) ∈ disc 0 (0,φ) := by
    refine (mem_disc.mp h).pair ?_
    simp
  have A : Hol (fun θ => mixPt θ φ z) (disc 0 0) :=
    fun θ a m => pt_arc false a (.const φ) (.const z)
      (fun _ h => ((mem_disc.mp (m h)).sub_trans (mem_disc.mp (m zero_mem_delta)).sub_symm).price)
      (by simp)
  have go θ (h : θ ∈ disc (p⋆+s) 0) : mixPt θ φ z ∈ disc s z := by
    have t := A.high_sub_disc (fun θ _ => (pt_orth false θ φ).free.price pz)
      (High.mono h le) mem_disc_self h
    have g : mixPt 0 φ z = z := pt_zero false φ z
    simpa only [mem_disc,g,sub_zero,neg_add_cancel_left] using t
  have D := (demod_pair hx hy z).comp (A.mono (fun _ h => High.mono h le)) go
  let k := c + pairZ (currentPlane i j z) z
  refine (((hel_hol false 0 φ).comp
    ((Hol.id.pair (.const φ)).pair D)
    (fun _ h => ⟨loc (High.mono h le),trivial⟩)).linear
    (smulBilinearZ KC HH (KC.phase k))).congr ?_
  intro θ _
  dsimp only
  rw [(hel_linear false θ φ).map_smul]
  change KC.phase k • (_ : HH) = _
  rw [smul_smul,← KC.phase_add,mark,pairZ_sub_right, sub_sub_eq_add_sub,← sub_eq_add_neg]
  rfl

private def arcPay (i j : Side) (x y : Rad) (θ φ ψ : K) (z : Duo) : KC :=
  KC.phase (mark i j θ φ z - mark i j ψ φ z) *
    kip (feather x y z) (mix (pair x y) ψ φ z)

private theorem arc_int (hx : SoftZ x) (hy : SoftZ y) (i j θ φ ψ) :
    IntegrableZ (arcPay i j x y θ φ ψ) volumeZ := by
  have l (p) := mark_lifts (.const φ) .id i j p
  exact ((feather_soft hx hy).bilinear (rot_soft false (soft_pair hx hy) ψ φ)
    kipLinear).integrableZ.mul_left (((l θ).sub (l ψ)).phase.restrict _)

section
variable (hx : Bird s i x) (hy : Bird s j y)
include hx hy

private theorem arc_hol (θ φ) :
    Hol (fun ψ => integralZ volumeZ (arcPay i j x y θ φ ψ)) (disc (p⋆+s) 0) := by
  apply hol_integralZ _ (fun _ _ => arc_int hx.soft hy.soft ..)
  intro z _
  unfold arcPay
  by_cases n : feather x y z = 0
  · simp only [n,kip_zero_left,mul_zero]
    exact .const _
  have p := hx.pair_price hy (right_ne_zero_of_smul n)
  exact ((mixed_hol hx hy p (mark i j θ φ z) φ).linear
    (kipLinear (feather x y z))).congr (fun _ _ => kip_smul_right ..)

private theorem arc_price (px : Bill 0 x) (py : Bill 0 y) (θ φ ψ) :
    Price 0 (integralZ volumeZ (arcPay i j x y θ φ ψ)) := by
  have u := bill_feather hx hy px py
  have v := (px.paired py).swung ψ φ
  rw [show (0:ℝ) = (0+2*0)/2 by norm_num]
  apply (u.saving Set.univ).CS v.int_sq v.price_sq (arc_int hx.soft hy.soft ..)
    (fun _ _ => trivial)
  intro z
  rw [arcPay,knorm_kc,KC.abs_mul,KC.abs_phase,one_mul]
  exact kip_abs_le ..

end

/-- Weighted diagonal observable. -/
def gaze (a : Twin) (g : Duo → KC) : KC :=
  ∫ᶻ z, knorm (a z)^2 • g z

def sigil (i j : Side) (θ φ : K) (z : Duo) : KC :=
  dye z • KC.phase (mark i j θ φ z)

private theorem arc_zero (i j x y θ φ) :
    integralZ volumeZ (arcPay i j x y θ φ 0) = gaze (pair x y) (sigil i j θ φ) := by
  apply integralZ_congr; intro z _
  dsimp only
  have e : mix (pair x y) 0 φ = pair x y := (compressed false).zero φ (pair x y)
  have m : mixPt 0 φ z = z := pt_zero false φ z
  have k : mark i j 0 φ z = 0 := by rw [mark,m,sub_self,pairZ_zero_right]
  rw [arcPay,e,k,sub_zero,feather,dyed,kip_real_left,kip_self,sigil,
    mul_smul_comm, mul_comm, knorm_sq,← KC.smul_def,smul_comm]

private theorem arc_self (i j x y θ φ) :
    integralZ volumeZ (arcPay i j x y θ φ θ) = tint x y x y θ φ := by
  rw [tint,feather,mix_dyed,← adj_dyed]
  unfold arcPay
  simp only [kip2,sub_self,KC.phase_zero,one_mul,feather]

/-- Approximate the (single-angle) diagonal by the phase on the ruling.
No error proportional to losses from a supremum-bound argument. -/
theorem berry (hx : Bird s i x) (hy : Bird s j y)
    (px : Bill 0 x) (py : Bill 0 y) (pt : Price t θ) (gt : p⋆+s < t) (φ) :
    Price (t - (p⋆+s)) (tint x y x y θ φ - gaze (pair x y) (sigil i j θ φ)) := by
  rw [← arc_zero,← arc_self i j,← zero_add t]
  exact (arc_hol hx hy θ φ).price_sub_disc
    (fun ψ _ => arc_price hx hy px py θ φ ψ)
    (by rw [mem_disc,sub_zero]; exact pt.high gt) mem_disc_self
    (by simpa using pt)

theorem sigil_lifts (i j θ φ) : Lifts (sigil i j θ φ) :=
  dye_lifts.smul (mark_lifts (.const φ) .id i j θ).phase

theorem prism_gaze (d x y) :
    prism d x y x y = gaze (pair x y) (fun z => d z) := by
  rw [prism_twin]
  simp only [kip_self,gaze,knorm_sq,KC.smul_def]
  exact integralZ_congr (fun _ _ => mul_comm ..)

theorem hue_contact (x y) :
    hue x y x y 0 = gaze (pair x y) (fun z => dye z) := by
  rw [hue_zero,← prism_gaze]; rfl

theorem freePlane (i j) : FreeLin (currentPlane i j) where
  add _ _ := Prod.ext ((free_plane i).add ..) ((free_plane j).add ..)
  smul _ _ := Prod.ext ((free_plane i).smul ..) ((free_plane j).smul ..)
  price h := ⟨(free_plane i).price h.fst,(free_plane j).price h.snd⟩

theorem mark_eq (i j θ φ z) :
    mark i j θ φ z =
      (K.cos (θ/2)-1)*pairZ (currentPlane i j z) z +
      K.sin (θ/2)*pairZ (currentPlane i j z) (rotJ false φ z) := by
  change pairZ _ (rotPt false .. - z) = _
  rw [pt,pairZ_sub_right,pairZ_add_right,pairZ_smul_right,pairZ_smul_right,
    sub_mul,one_mul,add_sub_right_comm]

private theorem opposite_zero (j φ z) :
    pairZ (currentPlane (mate j) j z) (rotJ false φ z) = 0 := by
  have e : pairZ (plane (mate j) z.1) (back false φ z.2) =
      pairZ z.1 (plane j (back false φ z.2)) := by
    rw [pairZ_eq_re,pairZ_eq_re]
    exact congrArg KC.re (spIP_plane ..)
  have f : plane j (back false φ z.2) = back false φ (plane j z.2) :=
    plane_spC _ _ _
  rw [f,pairZ_comm z.1,pair_back] at e
  rw [rotJ_eq,pairZ_prod]
  dsimp only [currentPlane]
  rw [pairZ_neg_right,e,pairZ_comm,neg_add_cancel]

variable {d e : Duo → KC}

theorem gaze_diff (pa : Bill 0 a) (ld : Lifts d) (le : Lifts e)
    (h : ∀ z, a z ≠ 0 → Price q (d z - e z)) :
    Price q (gaze a d - gaze a e) := by
  rw [← add_zero q,gaze,gaze,← integralZ_sub]
  refine rate_int ?_ pa.int_sq (fun _ _ => sq_nonneg _) ?_ (by simpa using pa.price_sq)
  · exact (pa.int_sq.smul_right (ld.restrict _)).sub (pa.int_sq.smul_right (le.restrict _))
  intro z _ p hp
  rw [← smul_sub]
  by_cases n : a z = 0
  · rw [n,knorm_zero]; simp
  rw [add_comm]
  exact hp.smul (h z n)

theorem coherent (hx : Brood (mate j) x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (pt : Price t θ) (gt : p⋆ < t) :
    Price (t-p⋆) (hue x y x y θ - hue x y x y 0) := by
  let d (z : Duo) : KC := dye z
  have e : hue x y x y 0 = integralZ circleZ (fun _ => gaze (pair x y) d) := by
    rw [hue_contact,integralZ_const,circleZ_mass,one_smul]
  rw [e,hue_eq hx.soft hy.soft hx.soft hy.soft,← integralZ_sub]
  apply price_circleZ (((tint_lifts hx.soft hy.soft hx.soft hy.soft _).sub (.const _)).restrict _)
  intro φ _
  have h := berry hx.toBird hy.toBird px py pt (by simpa using gt) φ
  rw [add_zero] at h
  refine h.sub_trans (gaze_diff (px.paired py) (sigil_lifts ..) dye_lifts.ofK ?_)
  intro z n
  have pz := hx.pair_price hy.toBird n
  have m : Price (t-p⋆) (mark (mate j) j θ φ z - 0) := by
    rw [sub_zero,mark_eq,opposite_zero,mul_zero,add_zero]
    zprice [((freePlane (mate j) j).price pz).pairZ pz,price_cos_err pt,gt]
  have h := (dye_price pz).smul m.phase_sub
  rw [zero_add,KC.phase_zero,smul_sub, show dye z • (1:KC) = dye z by rw [KC.smul_def,mul_one]] at h
  exact h

theorem pleasant (hx : Brood (mate j) x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (low : Low 0 (hue x y x y 0).re) (pos : 0 < (hue x y x y 0).re) (gt : p⋆ < t) :
    Low 0 (current t x y x y).re ∧ 0 < (current t x y x y).re := by
  rw [current_eq hx.soft hy.soft hx.soft hy.soft,wash,re_integralZ]
  simp only [KC.smul_re]
  apply positive_wash (by linarith [p_bounds.1]) gt
    (hue_lifts hx.soft hy.soft hx.soft hy.soft).re low pos
  · exact fun θ _ => (abs_le.mp (hue_contract hx.soft hy.soft θ)).1
  · rintro θ _ ⟨_,l,h⟩
    have d := (coherent hx hy px py h l).sub_symm.re
    rw [KC.sub_re] at d
    rw [← sub_half (hue x y x y 0).re,sub_le_comm]
    zprice +sign [d,low,l,pos]
  · intro θ g n
    have h : hue x y x y θ ≠ 0 := fun e => n (by rw [e,KC.zero_re])
    obtain ⟨_,_,_,-,m,s⟩ := hue_shine hx.soft hy.soft hx.soft hy.soft g h
    simpa only [sub_zero] using s.small hx.toBird hy.toBird (mate_ne j) (hy.offset m)

end

/-!
## Reference comparisons
-/

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastNest
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}
variable [DispatchTheory] {b : Twin}
variable [AFTheory] [AFCutTheory] {L : K}

/-! ## Averages on the ruling tori -/

variable {d : Sp → KC} {c : K}

/-- Slowly varying observable in one slot. -/
structure Placid (q : ℝ) (d : Sp → KC) : Prop where
  lifts : Lifts d
  slow : ∀ {z w}, Price (-p⋆) z → Price (-0.95) (z-w) → Price q (d z - d w)

/-- Read an observable on a slot. -/
def watch (x : Rad) (d : Sp → KC) : KC := ∫ᶻ z, knorm (x z)^2 • d z

/-- Average in a periodic parameter. -/
def tip (c b : K) (d : Sp → KC) (z : Sp) : KC :=
  ∫ᶻ ψ, d (yaw (c*ψ) (b*ψ) z) ∂circleZ

theorem Placid.turn (h : Placid q d) (c b) : Placid q (tip c b d) where
  lifts := LiftsOn.integralZ_finite
    ((lifts_yaw ((LiftsOn.const c).mul LiftsOn.id.snd)
      ((LiftsOn.const b).mul LiftsOn.id.snd) LiftsOn.id.fst).post h.lifts)
  slow {z w} hz diff := by
    unfold tip; rw [← integralZ_sub]
    have l (z : Sp) : LiftsOn (fun ψ => d (yaw (c*ψ) (b*ψ) z)) circleZ.set :=
      (lifts_yaw ((LiftsOn.const c).mul .id)
        ((LiftsOn.const b).mul .id) (.const z)).post h.lifts
    refine price_circleZ ((l z).sub (l w)) ?_
    intro ψ _
    have o := (orth_yaw (c*ψ) (b*ψ)).free
    exact h.slow (o.price hz) (by rw [← o.sub]; exact o.price diff)

theorem watch_tip (hx : Bird s i x) (px : Bill 0 x) (h : Lifts d) (c b) :
    watch x d = watch x (tip c b d) := by
  rw [watch,watch,(mean_orth circleZ_mass (fun ψ => yaw (c*ψ) (b*ψ))
    (fun _ => orth_yaw _ _)
    (lifts_yaw ((LiftsOn.const c).mul LiftsOn.id.fst)
      ((LiftsOn.const b).mul LiftsOn.id.fst) LiftsOn.id.snd)
    (px.int_sq.smul_right (h.restrict _))).2]
  simp only [hx.norm_yaw,integralZ_smul,tip]

theorem tip_lock (h : Lifts d) (c b) (z)
    (p : PeriodicAngle (fun ψ => yaw (c*ψ) (b*ψ) z)) (θ) :
    tip c b d (yaw (c*θ) (b*θ) z) = tip c b d z := by
  unfold tip
  simpa only [mul_add,yaw_add] using circleZ_translate θ (p.post d)
    ((lifts_yaw ((LiftsOn.const c).mul .id)
      ((LiftsOn.const b).mul .id) (.const z)).post h)

def revel (d : Sp → KC) : Sp → KC := tip 2 0 (tip 0 1 d)

private theorem perLong (z) : PeriodicAngle (fun ψ => yaw (2*ψ) (0*ψ) z) := by
  simp only [yaw,zero_mul,phase_zero,spindle,show ∀ ψ : K, 2*ψ/2 = ψ by intro; karith]
  exact (PeriodicAngle.cos.smul (.const z)).add (PeriodicAngle.sin.smul (.const _))

private theorem perPhase (z) : PeriodicAngle (fun ψ => yaw (0*ψ) (1*ψ) z) := by
  simp only [yaw,zero_mul,one_mul,phase_eq_spC,KS3.az_zero,spin_one]
  exact PeriodicAngle.phase.post (fun a => spC a z)

theorem revel_yaw (h : Placid q d) (z φ θ) :
    revel d (yaw φ θ z) = revel d z := by
  have e := tip_lock ((h.turn 0 1).lifts) 2 0 (yaw 0 θ z) (perLong _) (φ/2)
  rw [show 2*(φ/2) = φ by karith,zero_mul,← yaw_add,add_zero,zero_add] at e
  rw [revel,e]
  apply integralZ_congr; intro ψ _
  dsimp only
  have k := tip_lock h.lifts 0 1 (yaw (2*ψ) 0 z) (perPhase _) θ
  rw [one_mul,zero_mul,← yaw_add,zero_add,add_zero] at k
  rw [zero_mul,← yaw_add,add_zero,zero_add,k]

theorem revel_watch (hx : Bird s i x) (px : Bill 0 x) (h : Placid q d) :
    Price q (watch x d - knorm2 x^2 • revel d (locus i 0 0 0)) := by
  have k : Placid q (revel d) := (h.turn _ _).turn _ _
  have e : knorm2 x^2 = ∫ᶻ z, knorm (x z)^2 := by
    simp only [knorm_sq,← px.int.knorm2_sq]
  rw [← add_zero q,watch_tip hx px h.lifts 0 1,
    watch_tip hx px (h.turn 0 1).lifts 2 0,e,← integralZ_smul_const]
  change Price _ (watch x (revel d) - _)
  rw [watch,← integralZ_sub]
  refine rate_int ((px.int_sq.smul_right (k.lifts.restrict _)).sub
    (px.int_sq.smul_right (.const _))) px.int_sq (fun _ _ => sq_nonneg _) ?_
    (by simpa using px.price_sq)
  intro z _ p hp
  rw [← smul_sub]
  by_cases n : x z = 0
  · rw [n,knorm_zero]; simp
  obtain ⟨φ,α,m⟩ := (hx.dwell n).near
  rw [add_comm,← revel_yaw h (locus i 0 0 0) φ α,← locus_yaw]
  exact hp.smul (k.slow (hx.dwell n).cost.price m)

/-- Test a slot against a central one, allowing a mass ratio. -/
structure Scale (i : Side) (x u : Rad) (c : K) : Prop where
  bird : Bird 0.95 i x
  brood : Brood i u
  px : Bill 0 x
  pu : Bill 0 u
  nonneg : 0 ≤ c
  cost : Price 0 c
  mass : knorm2 x^2 = c * knorm2 u^2

theorem compare_watch (r : Scale i x u c) (h : Placid q d) :
    Price q (watch x d - c • watch u d) := by
  refine (revel_watch r.bird r.px h).sub_trans ?_
  rw [r.mass,mul_smul,← smul_sub,← zero_add q]
  exact r.cost.smul (revel_watch r.brood.toBird r.pu h).sub_symm

variable {g : Duo → KC}

private theorem gaze_slice (px : Bill 0 x) (py : Bill 0 y) (l : Lifts g) :
    IntegrableZ (fun w => knorm (y w)^2 • watch x (fun z => g (z,w))) volumeZ ∧
    gaze (pair x y) g = ∫ᶻ w, knorm (y w)^2 • watch x (fun z => g (z,w)) := by
  have e := (px.paired py).int_sq.smul_right (l.restrict _)
  have k : (fun w => knorm (y w)^2 • watch x (fun z => g (z,w))) =
      fun w => ∫ᶻ z, knorm (pair x y (z,w))^2 • g (z,w) := by
    funext w
    rw [watch,← integralZ_smul]
    apply integralZ_congr; intro z _
    dsimp only
    rw [show pair x y (z,w) = comb (x z) (y w) from rfl, knorm_comb, mul_comm, mul_pow,mul_smul]
  rw [k,gaze,← volume_swap e,volumeZ_prod (int_swap e)]
  exact ⟨int_inner (int_swap e),rfl⟩

structure Still (q : ℝ) (g : Duo → KC) : Prop where
  lifts : Lifts g
  slow : ∀ {z w}, Price (-p⋆) z → Price (-0.95) (z-w) → Price q (g z - g w)

theorem compare_gaze (r : Scale i x u c) (hy : Bird s j y) (py : Bill 0 y)
    (h : Still q g) :
    Price q (gaze (pair x y) g - c • gaze (pair u y) g) := by
  obtain ⟨j,e⟩ := gaze_slice r.px py h.lifts
  obtain ⟨k,f⟩ := gaze_slice r.pu py h.lifts
  rw [← add_zero q,e,f,← integralZ_smul,← integralZ_sub]
  refine rate_int (j.sub (k.smul_left (.const _))) py.int_sq (fun _ _ => sq_nonneg _) ?_
    (by simpa using py.price_sq)
  intro w _ p hp
  rw [smul_comm c,← smul_sub]
  by_cases n : y w = 0
  · rw [n,knorm_zero]; simp
  rw [add_comm]
  refine hp.smul (compare_watch r ⟨(LiftsOn.id.pair (.const w)).post h.lifts,?_⟩)
  intro z v hz d
  exact h.slow (hz.pair (hy.dwell n).cost.price)
    ⟨d,show Price _ (w-w) by simp⟩

/-! ## Slow observables -/

private theorem rlog_close {a b : K} (h : Price q (a-b)) :
    Price q (a.rlog - b.rlog) := by
  by_cases pa : Price q a
  · exact pa.rlog.sub (pa.landed h.sub_symm).rlog
  obtain ⟨p,c⟩ := exists_exact (show a ≠ 0 from fun e => pa (e ▸ Price.zero))
  have lt : p < q := not_le.mp fun le => pa (c.price.mono le)
  have k := (hol_rlog c.low).price_sub_disc
    (fun _ d => (c.price.landed (mem_disc.mp d).price).rlog)
    mem_disc_self (mem_disc.mpr (h.sub_symm.high lt)) h
  rwa [add_sub_cancel_left] at k

private def glaze (L : K) : K :=
  K.log (8/plank^2) / 2 + L - K.real Bessel.eulerJ - 1

private theorem glaze_eq (L z) :
    frost L z = dye z * glaze L + (dye z).rlog / 2 := by
  have e : K.log ((2*K.sqrt (detSq z))^2) = K.log (8/plank^2 * dye z) := by
    congr 1
    rw [mul_pow,K.sq_sqrt (detSq_nonneg z),dye,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ plank_pos.ne')]
    karith
  rw [frost_eq,K.rlog,glaze]
  by_cases n : dye z = 0
  · simp [n]
  rw [K.log_pow,K.log_mul (div_ne_zero (by norm_num) (pow_ne_zero _ plank_pos.ne')) n] at e
  push_cast at e
  rw [show K.log (2*K.sqrt (detSq z)) = (K.log (8/plank^2) + K.log (dye z))/2 by karith [e]]
  karith

private theorem polynomial_close {d : Duo → K}
    (h : Hol d Set.univ) (p : ∀ {z}, Price (-p⋆) z → Price (-0.01) (d z))
    {z w} (hz : Price (-p⋆) z) (e : Price (-0.95) (z-w)) :
    Price 0.01 (d z - d w) :=
  ((h.mono (Set.subset_univ _)).price_sub_disc
    (fun _ m => p (hz.landed (mem_disc.mp m).price)) mem_disc_self
    (mem_disc.mpr (e.sub_symm.high (by karith [p_bounds.1]))) e).mono (by karith [p_bounds.1])

private theorem dye_close {z w} (hz : Price (-p⋆) z) (e : Price (-0.95) (z-w)) :
    Price 0.01 (dye z - dye w) :=
  polynomial_close dye_hol (fun h => (dye_price h).mono (by norm_num)) hz e

theorem frost_still (h : Price 0 L) : Still 0.01 (fun z => frost L z) where
  lifts := (frost_lifts L).ofK
  slow hz e := by
    rw [← KC.ofK_sub,glaze_eq,glaze_eq,add_sub_add_comm,← sub_mul,← sub_div]
    have p : Price 0 (glaze L) := by unfold glaze; zprice [h,Price.log (8/plank^2)]
    have d := dye_close hz e
    zprice [p,d,rlog_close d]

theorem sigil_still (h : Price (2*p⋆ - 0.01) θ) (i j φ) :
    Still 0.01 (sigil i j θ φ) where
  lifts := sigil_lifts ..
  slow {z w} hz e := by
    have f := freePlane i j
    have m : Price 0.01 (mark i j θ φ z - mark i j θ φ w) := by
      refine polynomial_close
        (fun _ a _ => (f.arc a).bilinear (((pt_orth false θ φ).free.arc a).sub a) pairZLinear)
        ?_ hz e
      intro S p
      have d := f.price p
      have s : Price (2*p⋆ - 0.01) (K.sin (θ/2)) := Price.sin_of (by zprice [h])
      rw [mark_eq]
      zprice [d.pairZ p,d.pairZ ((kOrth_rotJ false φ).free.price p),price_cos_err h,s,p_bounds.1]
    rw [sigil,sigil]
    have d := (dye_price hz).smul m.phase_sub
    rw [smul_sub,zero_add] at d
    refine d.sub_trans ?_
    rw [← sub_smul, ← add_zero (0.01 : ℝ)]
    exact (dye_close hz e).smul (Price.phase _)

/-! ## One-sided errors -/

/-- A one-sided cost estimate. -/
def Net (q : ℝ) (a : K) : Prop := ∃ e, Price q e ∧ a ≤ e

namespace Net

variable {a₁ b₁ : K}

theorem of (h : Price q a₁) : Net q a₁ := ⟨_,h,le_rfl⟩

theorem zero : Net q 0 := of Price.zero

theorem down (h : Net q a₁) (le : b₁ ≤ a₁) : Net q b₁ :=
  let ⟨_,p,d⟩ := h
  ⟨_,p,le.trans d⟩

theorem nonpos (h : a₁ ≤ 0) : Net q a₁ := zero.down h

theorem add (h : Net q a₁) (g : Net q b₁) : Net q (a₁+b₁) :=
  let ⟨_,p,d⟩ := h
  let ⟨_,p',d'⟩ := g
  ⟨_,p.add p',add_le_add d d'⟩

theorem mono (h : Net q a₁) (le : s ≤ q) : Net s a₁ :=
  let ⟨_,p,d⟩ := h; ⟨_,p.mono le,d⟩

theorem price (h : Net q a₁) (ha : 0 ≤ a₁) : Price q a₁ :=
  let ⟨_,p,d⟩ := h; p.of_le ha d

theorem mul (h : Net q a₁) (p : Price 0 c) (hc : 0 ≤ c) : Net q (c*a₁) :=
  let ⟨_,p',d⟩ := h; ⟨_,(zero_add q) ▸ p.mul p',mul_le_mul_of_nonneg_left d hc⟩

theorem stream {f : K → K} (l : LiftsOn f flood.set)
    (h : ∀ θ ∈ flood.set, Net q (θ * f θ)) :
    Net q (integralZ flood f) := by
  have m := l.max (.const 0)
  refine ⟨_,price_flood m ?_,
    integralZ_mono l.integrableZ m.integrableZ (fun _ _ => le_max_left ..)⟩
  intro θ g
  rw [smul_eq_mul]
  rcases le_total (f θ) 0 with d|d
  · rw [max_eq_right d,mul_zero]; exact Price.zero
  rw [max_eq_left d]
  exact (h θ g).price (mul_nonneg (flood_set ▸ g).1 d)

theorem sum {ι : Type} {f : ι → K} {s : Finset ι}
    (h : ∀ i ∈ s, Net q (f i)) : Net q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s n ih =>
    rw [Finset.sum_insert n]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ e => h _ (Finset.mem_insert_of_mem e))

end Net

/-! ## Near-angle comparison -/

private theorem scaled_err (p : Price 0 c) {y z : KC} (h : Price q (y-z)) :
    Price q (c • y - c • z) := by
  rw [← smul_sub,← zero_add q]
  exact p.smul h

private theorem broad (h : Brood i x) : Bird 0.95 i x := h.mono (by norm_num) le_rfl

theorem real_err {y z : KC} (h : Price q (y - c • z)) :
    Price q (y.re - c*z.re) := by
  simpa only [KC.sub_re,KC.smul_re] using h.re

variable {r : ℝ} (R : Scale i x u c) (hy : Brood j y) (py : Bill 0 y)
include R hy py

theorem compare_hue (small : Price (2*p⋆ - 0.01) θ) :
    Price 0.01 (hue x y x y θ - c • hue u y u y θ) := by
  have sx := R.px.soft
  have su := R.pu.soft
  rw [hue_eq sx hy.soft sx hy.soft,hue_eq su hy.soft su hy.soft,
    ← integralZ_smul,← integralZ_sub]
  apply price_circleZ (((tint_lifts sx hy.soft sx hy.soft _).sub
    ((LiftsOn.const c).smul (tint_lifts su hy.soft su hy.soft _))).restrict _)
  intro φ _
  have err (x) (h : Bird 0.95 i x) (p : Bill 0 x) :=
    (berry h (broad hy) p py small (by karith [p_bounds.1]) φ).mono
      (show 0.01 ≤ _ by karith [p_bounds.1])
  exact (err _ R.bird R.px).sub_trans
    ((compare_gaze R hy.toBird py (sigil_still small i j φ)).sub_trans
      (scaled_err R.cost (err _ (broad R.brood) R.pu).sub_symm))

private theorem compare_root (hr : Height r) :
    Price (r/500) ((hue x y x y 0).re - c*(hue u y u y 0).re) :=
  (real_err (compare_hue R hy py Price.zero)).mono (by karith [hr.2])

theorem compare_near (hr : Height r) (small : Price (billow r i j) θ) :
    Net (r/500) ((hue x y x y θ).re - c*(hue u y u y θ).re) := by
  by_cases e : i = mate j
  · subst i
    have h := (coherent R.brood hy R.pu py small (hr.billow ..)).mono
      (show r/500 ≤ _ by rw [billow,ite_eq_left rfl]; karith [hr.1])
    have p : Price (r/500) ((hue x y x y 0).re - c*(hue u y u y θ).re) :=
      (compare_root R hy py hr).sub_trans (by
        simpa only [KC.sub_re,KC.smul_re] using (scaled_err R.cost h.sub_symm).re)
    exact ⟨_,p, sub_le_sub_right (abs_le.mp (hue_contract R.px.soft hy.soft θ)).2 _⟩
  rw [billow,ite_eq_right e] at small
  exact .of ((real_err (compare_hue R hy py small)).mono (by karith [hr.2]))

theorem compare_pen (hr : Height r) :
    Net (r/500) ((integralZ flood (pen (billow r i j) (hue x y x y))).re -
      c*(integralZ flood (pen (billow r i j) (hue u y u y))).re) := by
  let t := billow r i j
  rw [re_integralZ,re_integralZ,← integralZ_const_mul,← integralZ_sub]
  apply Net.stream ((pen_lifts R.px.soft hy.soft R.px.soft hy.soft t).re.sub
    ((LiftsOn.const c).mul (pen_lifts R.pu.soft hy.soft R.pu.soft hy.soft t).re))
  intro θ g
  have n : Net (r/500)
      ((θ*nearD t θ)*((hue x y x y θ).re - c*(hue u y u y θ).re)) := by
    by_cases z : nearD t θ = 0
    · rw [z,mul_zero,zero_mul]; exact .zero
    exact (compare_near R hy py hr (near_price g z)).mul (near_rate t g)
      (mul_nonneg (flood_set ▸ g).1 (near_nonneg t g))
  have k := ((fold_rate g).mul (compare_root R hy py hr)).neg
  rw [zero_add] at k
  refine (n.add (.of k)).down (le_of_eq ?_)
  simp only [pen,KC.sub_re,KC.smul_re,t]
  karith

theorem compare_haven (hr : Height r) (hl : Price 0 L) :
    Net (r/500) ((haven (billow r i j) L x y x y).re - c*(haven (billow r i j) L u y u y).re) := by
  rw [haven_eq R.px.soft hy.soft R.px.soft hy.soft,
    haven_eq R.pu.soft hy.soft R.pu.soft hy.soft,
    KC.add_re,KC.add_re,mul_add,add_sub_add_comm,prism_gaze,prism_gaze]
  refine Net.add (.of ?_) (compare_pen R hy py hr)
  exact (real_err (compare_gaze R hy.toBird py (frost_still hl))).mono (by karith [hr.2])

/-- Offset on the central reference state. -/
def margin (r : ℝ) (i j : Side) (u y : Rad) : K :=
  if i = mate j then (current (billow r i j) u y u y).re else 0

/-- One-sided diagonal comparison including the gain on opposite rulings.
There `pleasant` gives a positive lower bound for the margin whenever
the reference contact is substantial. -/
theorem fray (hr : Height r) (hl : Price 0 L) (hi : HighFly r i x) :
    Net (r/500) ((quill L x y x y).re - c*(quill L u y u y).re + c*margin r i j u y) := by
  have m : Price (r/500) (margin r i j u y - (current (billow r i j) u y u y).re) := by
    unfold margin
    split
    · rw [sub_self]; exact Price.zero
    next n =>
      rw [zero_sub]
      exact (wide_gain R.pu py R.pu py hr R.brood.toBird hy
        (fun e => (n e).elim) R.brood.rad.2 hy.rad.2).re.neg
  have wx := wide_gain R.px py R.px py hr R.bird hy (fun _ => hi) R.bird.rad.2 hy.rad.2
  refine (((compare_haven R hy py hr hl).add (.of wx.re)).add
    ((Net.of m).mul R.cost R.nonneg)).down (le_of_eq ?_)
  simp only [haven,KC.sub_re]
  karith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
