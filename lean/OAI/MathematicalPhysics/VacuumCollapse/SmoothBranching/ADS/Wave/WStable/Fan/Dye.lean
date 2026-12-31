module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Nest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Acct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix

/-!
# The polar mixer, before integrating

We record coherent localization and incidence estimates for a single mixing.
No support losses except a subpower thickening for determinant multiplication.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-! ## Elaboration helpers

Here and in further internal Fan estimates:
* we use uniform lists of ambient contracts corresponding to the
  local construction, rather than minimizing them at each lemma;
* we can locally open FastNest to cache some composite instances for speed.
-/

section
namespace FastNest

open Pack ZoomCalc

variable [Zoom]

local macro "pkg " A:term:max : command => `(
  scoped instance : AddCommGroup $A := inferInstance
  scoped instance : AddCommMonoid $A := inferInstance
  scoped instance : Module K $A := inferInstance
  scoped instance : Prices $A := inferInstance
  scoped instance : Arcs $A := inferInstance
  scoped instance : Cart $A := inferInstance
  scoped instance : RepsCart $A _ := inferInstance
  )

pkg Sp
pkg Duo
pkg (Duo × Duo)
pkg Hel
pkg HH

local macro "ket " A:term:max : command => `(
  scoped instance : Module KC $A := inferInstance
  scoped instance : UnitaryCart $A := inferInstance
  scoped instance : IsScalarTower K KC $A := inferInstance
  )

ket Hel
ket HH

end FastNest
end

/-!
## Generic slots of the fan

Rather than keep extensive channel bookkeeping during interaction
estimates we use slots with just symmetry and localization. This file
also records support-related savings under rotation for such slots.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate FastNest

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}

/-- Slot at width s on ruling i. Coarse torus localization plus
width-s localization in defect. -/
structure Bird (s : ℝ) (i : Side) (x : Rad) : Prop where
  lower : 0 ≤ s
  upper : s ≤ 0.95
  rad : ess x
  az : ∃ k, ∀ a : K, KC.phase (a*k) • rspin (KS3.az a) x = x
  nest {Z : Zond} : eye x Z ≠ 0 → Nest 0.95 i Z
  offset {Z : Zond} : eye x Z ≠ 0 → Price (-s) (defect i Z)

/-- Slot of minimum width at the ground torus. -/
structure Brood (i : Side) (x : Rad) : Prop extends Bird 0 i x where
  home {Z : Zond} : eye x Z ≠ 0 → Nest 0 i Z

/-- Away from a ruling plane (a lower bound on oscillator radius). -/
def HighFly (s : ℝ) (i : Side) (x : Rad) : Prop :=
  ∀ ⦃Z⦄, eye x Z ≠ 0 → Low (-s) (defect i Z)

/-- Away from a ground torus. -/
def Flown (s : ℝ) (i : Side) (x : Rad) : Prop :=
  ∀ ⦃Z⦄, Nest s i Z → eye x Z = 0

theorem HighFly.flown (h : HighFly t i x) (lt : s < t) : Flown s i x :=
  fun _ n => by by_contra ne; zprice [n.offset,h ne,lt]

theorem Bird.soft (h : Bird s i x) : SoftZ x := h.rad.1

theorem Bird.mono (h : Bird s i x) (le : s ≤ t) (hi : t ≤ 0.95) : Bird t i x :=
  { h with lower := h.lower.trans le, upper := hi, offset := fun ne =>
      (h.offset ne).mono (neg_le_neg le) }

theorem Bird.dwell (h : Bird s i x) (ne : x z ≠ 0) : Dwell 0.95 i z :=
  let ⟨_,n,d⟩ := eye_of_primal h.soft ne
  (h.nest n).toDwell.move (d.mono (by norm_num))

theorem Brood.dwell (h : Brood i x) (ne : x z ≠ 0) : Dwell 0 i z :=
  let ⟨_,n,d⟩ := eye_of_primal h.soft ne
  (h.home n).toDwell.move (d.mono (by norm_num))

theorem Bird.clear (h : Bird s i x) (ne : i ≠ j) : HighFly p⋆ j x :=
  fun _ n => (h.nest n).cross ne

theorem Bird.demod (h : Bird s i x) (z) :
    Hol (fun u => KC.phase (-pairZ (plane i z) u) • x u) (disc s z) := by
  apply hol_demod h.lower h.soft
  intro W n d
  exact (h.offset n).sub_trans (by
    rw [← (free_plane _).sub]; zprice [(free_plane i).price d.sub_symm,h.lower])

def orbit (a : K) (W : Zond) : Zond :=
  (spin (KS3.az a) W.1,spin (KS3.az a) W.2)

theorem orth_orbit (a) : KOrth (orbit a) := by
  intro V W
  simp only [orbit,pairZ_prod,kOrth_spin _ _ _]

private theorem Bird.az_eq (h : Bird s i x) (a) :
    ∃ c, (fun z => x (spin (KS3.az a) z)) = KC.phase c • x := by
  obtain ⟨k,hk⟩ := h.az
  refine ⟨a*k,?_⟩
  funext z
  have d := congrFun (hk a) (spin (KS3.az a) z)
  rw [Pi.smul_apply, rspin, ← spin_mul, inv_mul_cancel, spin_one] at d
  exact d.symm

theorem Bird.norm_az (h : Bird s i x) (a z) :
    knorm (x (spin (KS3.az a) z)) = knorm (x z) := by
  obtain ⟨c,hc⟩ := h.az_eq a
  have e := congrFun hc z
  rw [e,Pi.smul_apply,knorm_smul,KC.abs_phase,one_mul]

theorem Bird.norm_orbit (h : Bird s i x) (a Z) :
    knorm (eye x (orbit a Z)) = knorm (eye x Z) := by
  obtain ⟨c,hc⟩ := h.az_eq a
  rw [orbit, ← eye_orth (kOrth_spin _) h.soft,hc,eye_smul,Pi.smul_apply,
    knorm_smul,KC.abs_phase,one_mul]

theorem Bird.norm_phase (h : Bird s i x) (a z) :
    knorm (x (phase a z)) = knorm (x z) := by
  unfold knorm
  rw [pairZ_pi,pairZ_pi]
  simp only [h.rad.2 a z, ← knorm_sq, knorm_kc,
    KC.abs_mul, KC.abs_phase,one_mul]

theorem Bird.norm_yaw (h : Bird s i x) (a b z) :
    knorm (x (yaw a b z)) = knorm (x z) := by
  rw [yaw,h.norm_phase,h.norm_az]

private theorem Bird.awake (h : Bird s i x) {a b} (ne : x (yaw a b z) ≠ 0) :
    x z ≠ 0 := by
  rw [← knorm_pos,← h.norm_yaw a b]
  exact knorm_pos.mpr ne

private theorem turn_short {a b : K} (ha : a ∈ Set.Icc (0:K) 1) (hb : b ∈ Set.Icc (0:K) 1) :
    |a-b| ≤ K.pi/2 := by
  have h := K.abs_sin_le_abs (K.pi/2)
  rw [K.sin_pi_div_two, abs_one, abs_of_pos (half_pos K.pi_pos)] at h
  exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩).trans h

theorem turn_half {a b : K} (ha : a ∈ Set.Icc (0:K) 1) (hb : b ∈ Set.Icc (0:K) 1)
    (h : Price t (K.sin ((a-b)/2))) : Price t (a-b) := by
  have d : |(a-b)/2| ≤ K.pi/2 := by
    rw [abs_div,abs_of_pos (show (0:K)<2 from zero_lt_two)]
    exact (half_le_self (abs_nonneg _)).trans (turn_short ha hb)
  zprice [h.of_sin d]

theorem Brood.sparing (h : Brood i x) (px : Bill 0 x) (z₀ : Sp) :
    Saving (fun z => knorm (x z)^2) (p⋆+p⋆) {z | x z ≠ 0 ∧ Price 0 (z-z₀)} := by
  let S := {z | x z ≠ 0 ∧ ∃ a, Price 0 (yaw 0 a z - z₀)}
  have half : Saving (fun z => knorm (x z)^2) p⋆ S := by
    rw [← zero_add p⋆]
    apply (px.saving Set.univ).step (fun t => yaw t 0) (fun _ => orth_yaw _ _)
      (lifts_yaw LiftsOn.id.fst (.const _) LiftsOn.id.snd)
      (by simp [h.norm_yaw]) (fun _ _ _ => trivial)
    rintro z a ha b hb ⟨ne,u,d⟩ ⟨-,v,e⟩
    rw [← yaw_add,zero_add] at d e
    have pos := h.dwell (h.awake ne)
    apply turn_half ha hb
    simpa using pos.oriented.yaw_arc pos.cost (d.sub_trans e.sub_symm)
  apply half.step (yaw 0) (fun _ => orth_yaw _ _)
    (lifts_yaw (.const _) LiftsOn.id.fst LiftsOn.id.snd) (by simp [h.norm_yaw])
    (fun _ _ hw => ⟨h.awake hw.1,_,hw.2⟩)
  rintro z a ha b hb ⟨ne,d⟩ ⟨-,e⟩
  have near := d.sub_trans e.sub_symm
  simp only [yaw,KS3.az_zero,spin_one] at near
  apply Price.of_sin (turn_short ha hb)
  simpa using phase_arc (h.dwell (h.awake ne)).cost.low near

def glint (x : Rad) (Z : Zond) (z : Sp) : K := knorm (seed Z z) * knorm (x z)

theorem bill_seed (Z : Zond) : Bill 0 (seed Z) :=
  ⟨soft_seed Z, by rw [seed,softZ_kVac.knorm2_weylShift,knorm2_kVac]; exact Price.one⟩

theorem glint_nonneg (x Z z) : 0 ≤ glint x Z z :=
  mul_nonneg (knorm_nonneg _) (knorm_nonneg _)

theorem glint_int (px : Bill 0 x) (Z) : IntegrableZ (glint x Z) volumeZ :=
  (int_knorm (bill_seed Z).int).mul (int_knorm px.int)

theorem normK (a : K) : knorm a = |a| := by
  apply (sq_eq_sq₀ (knorm_nonneg _) (abs_nonneg _)).mp
  rw [knorm_sq,pairZ_k,sq_abs,pow_two]

theorem Brood.glint_price (h : Brood i x) (px : Bill 0 x) (Z) :
    Price p⋆ (integralZ volumeZ (glint x Z)) := by
  rw [show p⋆ = ((p⋆+p⋆) + 2*0)/2 by ring]
  refine (h.sparing px Z.1).CS (bill_seed Z).int_sq (bill_seed Z).price_sq
    (glint_int px Z) ?_ ?_
  · intro z ne
    unfold glint at ne
    rw [mul_ne_zero_iff,Ne,knorm_eq_zero,Ne,knorm_eq_zero] at ne
    exact ⟨ne.2,seed_price ne.1⟩
  · intro z
    rw [normK,abs_of_nonneg (glint_nonneg ..),mul_comm]
    exact le_refl _

/-! ## Fit supplies these slots -/

variable [Rotor] [FixtureTheory] {k : K} {b : Bool}

theorem Fit.bird (hx : Fit s i k b x) (lo : 0 ≤ s) (hi : s ≤ 0.95) (hk : GoodK k) :
    Bird s i x := by
  obtain ⟨d,pos⟩ := FixtureTheory.slim lo hi hk hx
  rw [Slim, face] at d
  rw [face] at pos
  refine ⟨lo,hi,hx.ess,⟨_,hx.axial⟩,?_,fun n => (d _ n).2⟩
  intro Z n
  obtain ⟨φ,α,c⟩ := pos Z n
  exact ⟨⟨by norm_num,le_rfl,φ,α,(c.mono (neg_le_neg hi)).sub_trans (locus_sub i hk φ α)⟩,
    (d Z n).2.mono (neg_le_neg hi)⟩

theorem Fit.brood (hx : Fit 0 i 0 b x) : Brood i x := by
  have hi : (0 : ℝ) ≤ 0.95 := by norm_num
  have h := hx.bird le_rfl hi .zero
  obtain ⟨-,pos⟩ := FixtureTheory.slim le_rfl hi .zero hx
  rw [face] at pos
  exact ⟨h,fun n => ⟨⟨le_rfl,hi,pos _ n⟩,h.offset n⟩⟩

end

/-!
## Polar mixer
-/

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate FastNest

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open Pack.Mixer Pack.Mixer.Sweep

variable {s t : ℝ} {i j : Side} {x y u v : Rad} {z w : Sp} {Z W : Zond}
variable {q : ℝ} {C D : Zond} {a : Twin} {θ ψ φ : K}

/-- Normalized determinant weight. -/
def dye (z : Duo) : K := plank^2 * (detSq z / 2)

/-- Multiply by normalized determinant weight. -/
def dyed (a : Twin) (z) := dye z • a z

/-- Cost-free when inputs are in the bird slots. -/
def feather (x y : Rad) := dyed (pair x y)

theorem dye_nonneg (z) : 0 ≤ dye z :=
  mul_nonneg (sq_nonneg _) (div_nonneg (detSq_nonneg _) zero_le_two)

theorem dye_price {z} (h : Price (-p⋆) z) : Price 0 (dye z) := by
  unfold dye; zprice [price_detSq h,plank_price]

theorem dye_lifts : Lifts dye := by
  unfold dye
  simp only [div_eq_mul_inv]
  exact (.mul (.const _) (lifts_detSq.mul (.const _)))

theorem dye_hol : Hol dye Set.univ := by
  unfold dye
  simp only [div_eq_mul_inv]
  exact (.mul (.const _) (hol_detSq.mul (.const _)))

theorem complex_act {B : Type} [AddCommGroup B] [Module K B] [Module KC B]
    [IsScalarTower K KC B] (r : K) (v : B) :
    (r : KC) • v = r • v := IsScalarTower.algebraMap_smul KC _ _

theorem dyed_coe (a) : dyed a = fun z => (dye z : KC) • a z :=
  funext fun _ => (complex_act ..).symm

theorem dye_clear (a : Twin) : ClearGlass 0 a (fun z => dye z) :=
  ⟨le_rfl,dye_lifts.ofK,fun _ _ _ _ _ _ =>
    (dye_hol.mono (Set.subset_univ _)).linear (Algebra.linearMap K KC)⟩

theorem dyed_soft (ha : SoftZ a) : SoftZ (dyed a) := by
  rw [dyed_coe]
  exact (dye_clear _).soft ha

theorem feather_soft (hx : SoftZ x) (hy : SoftZ y) :
    SoftZ (feather x y) := dyed_soft (soft_pair hx hy)

theorem mix_dyed (a θ φ) : mix (dyed a) θ φ = dyed (mix a θ φ) := by
  funext z
  let l := IsLinearMap.mk' _ (mixHel_linear θ φ)
  have e := l.map_smul_of_tower (dye z) (a (mixPt θ φ z))
  simp only [dyed,mix,dye,detSq_mixPt]
  exact e

theorem Bill.swung (ha : Bill q a) (θ φ) : Bill q (mix a θ φ) :=
  ⟨rot_soft false ha.soft θ φ,(compressed false).price_norm ha.soft ha.price θ φ⟩

theorem Bill.paired (hx : Bill 0 x) (hy : Bill 0 y) : Bill 0 (pair x y) :=
  ⟨soft_pair hx.soft hy.soft,by rw [knorm2_pair hx.soft hy.soft]; zprice [hx.price,hy.price]⟩

theorem Bird.pair_price (hx : Bird s i x) (hy : Bird t j y) {u} (ne : pair x y u ≠ 0) :
    Price (-p⋆) u :=
  let ⟨n,m⟩ := pair_ne_zero ne
  ⟨(hx.dwell n).cost.price, (hy.dwell m).cost.price⟩

theorem bill_feather (hx : Bird s i x) (hy : Bird t j y) (px : Bill 0 x) (py : Bill 0 y) :
    Bill 0 (feather x y) := by
  rw [← zero_add (0:ℝ)]
  apply (px.paired py).via (feather_soft hx.soft hy.soft)
  intro u n h
  unfold feather dyed
  by_cases ne : pair x y u = 0
  · rw [ne,smul_zero]; exact Price.zero
  exact (dye_price (hx.pair_price hy ne)).smul h

/-- Two-slot coherent kernel in natural order. -/
def film (a : Twin) (Z W : Zond) : HH := eye a (turn (Z,W))

theorem film_pair (hx : SoftZ x) (hy : SoftZ y) (Z W) :
    film (pair x y) Z W = comb (eye x Z) (eye y W) := eye_pair hx hy _

theorem film_support (hx : SoftZ x) (hy : SoftZ y) (ne : film (feather x y) Z W ≠ 0) :
    (∃ V, eye x V ≠ 0 ∧ Price 0 (Z-V)) ∧
    (∃ V, eye y V ≠ 0 ∧ Price 0 (W-V)) := by
  rw [film,feather,dyed_coe] at ne
  obtain ⟨V,n,d⟩ := (dye_clear _).recoil (soft_pair hx hy) ne
  obtain ⟨n,m⟩ := eye_pair_support hx hy n
  rw [neg_zero] at d
  have r := orth_turn.free.price d.sub_symm
  exact ⟨⟨_,n,r.fst⟩,⟨_,m,r.snd⟩⟩

/-- Delocalization gives a sup bound on coherent kernels with ground inputs. -/
theorem film_small (hx : Brood i x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (Z W) : Price (p⋆+p⋆) (film (feather x y) Z W) := by
  rw [film,eye]
  apply price_tensor (glint_int px Z) (hx.glint_price px Z) (glint_nonneg x Z)
    (glint_int py W) (hy.glint_price py W) (glint_nonneg y W)
  · exact ((soft_seed _).conj.smul (feather_soft hx.soft hy.soft)).integrableZ
  intro z w r h
  rw [seed_prod,feather,dyed]
  by_cases ne : pair x y (z,w) = 0
  · rw [ne,smul_zero,smul_zero]; exact Price.zero
  have p := dye_price (hx.pair_price hy.toBird ne)
  rw [smul_comm, show pair x y (z,w) = comb (x z) (y w) from rfl]
  apply p.smul
  rw [← price_knorm_iff,knorm_smul,knorm_comb,KC.abs_conj,KC.abs_mul,
    mul_mul_mul_comm,← knorm_kc,← knorm_kc]
  exact h

/-- Mix both position and momentum. -/
def combiner (θ φ : K) (w : Zond × Zond) :=
  turn (mixPt θ φ (turn w).1, mixPt θ φ (turn w).2)

theorem combiner_zero (φ w) : combiner 0 φ w = w := by
  change turn (rotPt false _ _ _,rotPt false _ _ _) = _
  rw [pt_zero,pt_zero]; rfl

theorem combiner_add (θ ψ φ w) :
    combiner (θ+ψ) φ w = combiner θ φ (combiner ψ φ w) := by
  show turn (rotPt false _ _ _,rotPt false _ _ _) = _
  rw [pt_add,pt_add]; rfl

theorem combiner_eq (θ φ a) :
    combiner θ φ a =
      (K.cos (θ/2) • a.1 + twScale (-conj (mixB θ φ)) a.2,
        twScale (mixB θ φ) a.1 + K.cos (θ/2) • a.2) := by
  rw [combiner,mixPt_spinor,mixPt_spinor]; rfl

theorem film_mix (ha : SoftZ a) (C D θ φ) :
    film (mix a θ φ) C D =
    mixHel θ φ (film a (combiner θ φ (C,D)).1 (combiner θ φ (C,D)).2) := by
  let L := IsLinearMap.mk' _ (mixHel_linear θ φ)
  change eye (fun z => L (a (rotPt false θ φ z))) _ = _
  rw [eye_linear (fun z => a (rotPt false θ φ z)),eye_orth (pt_orth _ _ _) ha]
  rfl

theorem mix_small (hx : Brood i x) (hy : Brood j y) (px : Bill 0 x) (py : Bill 0 y)
    (θ φ C D) : Price (p⋆+p⋆) (film (mix (feather x y) θ φ) C D) := by
  rw [film_mix (feather_soft hx.soft hy.soft)]
  exact hel_price false (film_small hx hy px py _ _) θ φ

/-- Near a coherent center. -/
def Glimpse (x : Rad) (Z : Zond) : Prop := ∃ V, eye x V ≠ 0 ∧ Price 0 (Z-V)

theorem Glimpse.of_eye (ne : eye x Z ≠ 0) : Glimpse x Z :=
  ⟨_,ne,by rw [sub_self]; exact Price.zero⟩

theorem Glimpse.move (h : Glimpse x Z) (d : Price 0 (W-Z)) : Glimpse x W :=
  let ⟨_,n,c⟩ := h
  ⟨_,n,d.sub_trans c⟩

theorem Glimpse.nest (h : Glimpse x Z) (hx : Bird s i x) : Nest 0.95 i Z :=
  let ⟨_,n,c⟩ := h
  (hx.nest n).move (c.mono (by norm_num))

theorem Glimpse.offset (h : Glimpse x Z) (hx : Bird s i x) :
    Price (-s) (defect i Z) := by
  obtain ⟨_,n,c⟩ := h
  exact (hx.offset n).landed (by
    rw [← (free_defect i).sub]
    exact ((free_defect i).price c).mono (neg_nonpos.mpr hx.lower))

theorem Glimpse.home (h : Glimpse x Z) (hx : Brood i x) : Nest 0 i Z :=
  let ⟨_,n,c⟩ := h
  (hx.home n).move (c.mono (by norm_num))

/-- Support incidence of one mixing; the two outputs are C and D. -/
structure Shine (x y : Rad) (θ φ : K) (C D : Zond) : Prop where
  gate : Gate θ
  front : Glimpse x (combiner θ φ (C,D)).1
  back : Glimpse y (combiner θ φ (C,D)).2

theorem shine (hx : SoftZ x) (hy : SoftZ y) (g : Gate θ)
    (ne : film (mix (feather x y) θ φ) C D ≠ 0) :
    Shine x y θ φ C D := by
  rw [film_mix (feather_soft hx hy)] at ne
  let v := combiner θ φ (C,D)
  have n : film (feather x y) v.1 v.2 ≠ 0 := by
    intro e
    rw [e, (mixHel_linear θ φ).map_zero] at ne
    exact ne rfl
  exact ⟨g,(film_support hx hy n).1,(film_support hx hy n).2⟩

theorem Gate.knob (h : Gate θ) (φ) :
    (mixB (-θ) φ).abs = K.sin (θ/2) := by
  rw [mixB, KC.smul_def, KC.abs_mul, KC.abs_phase, mul_one, KC.abs_ofK,
    neg_div,K.sin_neg,abs_neg,abs_of_nonneg h.sin]

namespace Shine

variable (h : Shine x y θ φ C D)
include h

local notation "V" => (combiner θ φ (C,D))

theorem first : Joint θ (-conj (mixB (-θ) φ)) V.2 V.1 C := by
  refine ⟨h.gate,by rw [KC.abs_neg,KC.abs_conj,h.gate.knob],?_⟩
  have e := combiner_eq (-θ) φ V
  rw [← combiner_add,neg_add_cancel,combiner_zero,neg_div,K.cos_neg] at e
  rw [add_comm]
  exact congrArg Prod.fst e

theorem second : Joint θ (mixB (-θ) φ) V.1 V.2 D := by
  refine ⟨h.gate,h.gate.knob _,?_⟩
  have e := combiner_eq (-θ) φ V
  rw [← combiner_add,neg_add_cancel,combiner_zero,neg_div,K.cos_neg] at e
  exact congrArg Prod.snd e

end Shine

theorem mixPt_tiny {z} (p : Price (-p⋆) z) (small : Price p⋆ θ) (φ) :
    Price 0 (mixPt θ φ z - z) := by
  change Price 0 (rotPt false θ φ z - z)
  rw [pt,add_sub_right_comm]
  nth_rw 2 [← one_smul K z]
  rw [← sub_smul]
  have u := (kOrth_rotJ false φ).free.price p
  have r : Price p⋆ (K.sin (θ/2)) := Price.sin_of (by zprice [small])
  zprice [p,u,r,price_cos_err small,p_bounds.1]

theorem combiner_tiny {v} (p : Price (-p⋆) v) (small : Price p⋆ θ) (φ) :
    Price 0 (combiner θ φ v - v) :=
  let t := orth_turn.free.price p
  let d := mixPt_tiny t.fst small φ
  let e := mixPt_tiny t.snd small φ
  ⟨⟨d.fst,e.fst⟩,⟨d.snd,e.snd⟩⟩

namespace Shine

variable (h : Shine x y θ φ C D)
include h

section Transit

variable (hx : Bird s i x) (hy : Bird t j y)
include hx hy

theorem price : Price (-p⋆) C :=
  h.first.price (h.back.nest hy).price (h.front.nest hx).price

theorem side {k} (hd : Nest 0.95 k D) : j = k :=
  h.second.side (h.front.nest hx) (h.back.nest hy) hd

theorem small (ne : i ≠ j) (hd : Price (-t) (defect j D)) : Price (p⋆-t) θ :=
  h.second.small ne (h.front.nest hx) (h.back.offset hy) hd

theorem direct (small : Price p⋆ θ) : Glimpse x C :=
  h.front.move (by simpa only [sub_self] using
    h.first.movement (h.back.nest hy).price (h.front.nest hx).price small)

theorem adjust (g : Gate ψ) (d : Price p⋆ (ψ-θ)) : Shine x y ψ φ C D := by
  have p : Price (-p⋆) (combiner θ φ (C,D)) :=
    ⟨(h.front.nest hx).price,(h.back.nest hy).price⟩
  have t := combiner_tiny p d φ
  rw [← combiner_add,sub_add_cancel] at t
  exact ⟨g,h.front.move t.fst,h.back.move t.snd⟩

end Transit

theorem propagate (hx : Bird s i x) (hy : Bird s j y)
    (hd : Price (-s) (defect j D)) :
    Price (-s) (defect i C) :=
  h.second.propagate h.first (h.front.nest hx) (h.back.nest hy)
    (h.front.offset hx) (h.back.offset hy) hd

theorem nest (hx : Brood i x) (hy : Brood j y)
    (lo : 0 ≤ s) (hi : s ≤ 0.95) (small : Price (p⋆-s) θ) :
    Nest s i C :=
  ((h.front.home hx).weaken lo hi).move
    ((h.first.movement (h.back.home hy).price (h.front.home hx).price small).mono (by linarith))

variable (hx : Brood i x) (hy : Brood j y) (ne : i ≠ j)
include hx hy ne

theorem lat {W} (g : Shine x y ψ φ C W) : Price p⋆ (θ-ψ) := by
  simpa only [sub_zero] using h.first.latitude ne.symm g.first
    (h.back.home hy) (h.front.home hx) (g.back.home hy) (g.front.home hx)

theorem width₂ {W} (g : Shine x y ψ φ C W) (ht : 0 ≤ t) (low : Low t θ) :
    Price (-t) (D-W) :=
  let k := g.adjust hx.toBird hy.toBird h.gate (h.lat hx hy ne g)
  h.first.span ne.symm k.first h.second k.second
    (h.back.home hy) (h.front.home hx) (k.back.home hy) (k.front.home hx) ht low

theorem width₁ {W} (g : Shine x y ψ φ W D) (ht : 0 ≤ t) (low : Low t θ) :
    Price (-t) (C-W) :=
  let k := g.adjust hx.toBird hy.toBird h.gate (by
    simpa only [sub_zero] using h.second.latitude ne g.second
      (h.front.home hx) (h.back.home hy) (g.front.home hx) (g.back.home hy))
  h.second.span ne k.second h.first k.first
    (h.front.home hx) (h.back.home hy) (k.front.home hx) (k.back.home hy) ht low

end Shine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
