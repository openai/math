module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Twine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra

/-!
# Primary columns and their scalar estimates

Extract carrier equilibrium equations, compute the exact detuning and
pass between the phase-decorated local columns and full physical interactions.
Detuning affects the Hessian through a small-rank operator supported
on low axial frequencies.

Augment the direct analysis by exchange and anti-linear bounds.
All use energy units on emitted slots. Also control the unrestricted
outer leakage of the anti-linear part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

/-!
## Carriers and their equilibrium

Pass the primary packet equation to physical-side band coordinates.
Work with the ordered kernel; interactions exchanging rulings
at the wrong slot vanish identically.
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

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

/-! ## Placing carriers -/

def label (i : Side) : Word := Stem.car (clr i)

theorem label_here (i) : label i (clr i) = 1 := Pi.single_eq_same ..

theorem label_zero (i) : label i 0 = 0 := Pi.single_eq_of_ne (clr_ne_zero i).symm _

theorem dot_label (α : Word) (i) : α ⬝ᵥ label i = α (clr i) := by
  simp [label, Stem.car]

private theorem carrier_row (i) : pose.can.row false (label i) = row i 0 := by
  have t : pose.can.time (label i) = pose.T i.1 := by
    refine Canopy.avg_eq _ _ (fun e => ?_) ?_
    · have h := label_here i
      rw [e,Pi.zero_apply] at h
      exact zero_ne_one h
    · intro j n
      have : j = clr i := by_contra fun ne => n (Pi.single_eq_of_ne ne _)
      subst j
      exact color_clr _ _
  have pts (φ) : pose.can.f (clr i) φ = f i / plume^2 := color_clr _ _
  simp only [Canopy.row,row,line,freq,t,Bool.false_eq_true,↓reduceIte,add_zero]
  congr 1
  · funext φ
    rw [Canopy.F,Finset.sum_eq_single (clr i),label_here,one_mul,pts]
    · exact (eq_div_iff (by zprice [beta_price i])).mpr ((mul_comm ..).trans (f_eq i))
    · intro j _ ne; rw [label, Stem.car, Pi.single_eq_of_ne ne, zero_mul]
    · simp
  · funext φ
    rw [Canopy.G,Finset.sum_eq_single (clr i),label_here,one_mul,impact,pts,f_eq]
    · intro j _ ne; rw [label, Stem.car, Pi.single_eq_of_ne ne, zero_mul,zero_mul]
    · simp

theorem half_phase (i k) : KC.phase (K.pi * freq i k) = KC.phase (K.pi*k) := by
  have h := (omega_even i).wave_eq_one
  rw [KC.wave, show 2*K.pi*(omega i/2) = K.pi*omega i by karith] at h
  rw [freq,mul_add,KC.phase_add,h,one_mul]

private theorem axis_X (i) (t : K) :
    KC.phase (t*freq i 0) • rspin (KS3.az t) (X i) = X i := by
  have e := congrFun (PrimeLaws.axial t) (label i)
  rw [Sheaf.turn,Sheaf.act,dot_label,Pi.smul_apply,Pose.wind,color_clr] at e
  rw [freq,add_zero]
  exact e

theorem flip_X (i) : rflip (X i) = X i := PrimeLaws.fits.flip _

theorem carrier (i) : Fit 0 i 0 true (X i) where
  tube := by
    obtain ⟨a,b,h,k,e⟩ := PrimeLaws.fits.tube (label i) _ le_rfl (.inl (label_zero i))
    rw [PrimeLaws.can,carrier_row] at h k
    rw [add_zero,show X i = a+b from e]
    exact h.add k
  axial := axis_X i
  parity := by
    have a := axis_X i K.pi
    rw [half_phase,mul_zero,KC.phase_zero,one_smul] at a
    simp only [rf,flip_X,a,shade,↓reduceIte,one_smul]

theorem Fit.band (hx : Fit s i k b x) (lo : 0 ≤ s) (hi : s ≤ 0.95) (hk : GoodK k) :
    RadBand 20 x :=
  (hx.tube.rad (FixtureTheory.tuned lo hi i hk).row).mono (by karith [hi,p_bounds.2])

theorem Fit.flip (hx : Fit s i k b x) :
    rflip x = shade b • KC.phase (K.pi*k) • x := by
  have a := hx.axial K.pi
  rw [half_phase] at a
  have inj (r : KS3) : Function.Injective (rspin r) := by
    intro u v e
    funext z
    simpa only [rspin, ← spin_mul, inv_mul_cancel,spin_one] using congrFun e (spin r z)
  apply inj (KS3.az K.pi)
  change rf x = shade b • KC.phase (K.pi*k) • rspin _ x
  rw [hx.parity,a]

theorem brood_X (i) : Brood i (X i) := (carrier i).brood

theorem band_X (i) : RadBand 20 (X i) :=
  (carrier i).band le_rfl (by norm_num) GoodK.zero

theorem Fit.spin (hx : Fit s i k b x) (t) :
    rspin (KS3.az t) x = KC.phase (-(t*freq i k)) • x := by
  conv_rhs => rhs; rw [← hx.axial t]
  rw [smul_smul,← KC.phase_add,neg_add_cancel,KC.phase_zero,one_smul]

theorem rang_X (i) : rang stem.w (X i) = (stem.w 2 * omega i) • X i := by
  have w : stem.w = (stem.w 2) • arr3 0 0 1 := by
    have e : (Pi.single 2 1 : Fin 3 → K) = arr3 0 0 1 := by
      funext j; fin_cases j <;> simp [arr3]
    rw [PrimeLaws.w,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,e]
  have d := hasDifZ_rspin (brood_X i).soft stem.w
  let r := stem.w 2 * omega i
  have spin (t : K) :
      rspin (KS3.exp ((t/2) • stem.w)) (X i) = KC.phase (-(t*r)) • X i := by
    rw [w,smul_smul,div_mul_eq_mul_div,KS3.exp_az,(carrier i).spin,freq,add_zero,mul_assoc]
  simp only [spin] at d
  have a := (((HasDifZ.id (x := (0:K)) (v := 1)).mul (.const r)).neg).phase
  funext z j
  have e := (((d.apply z).apply j).difZ).symm.trans (a.mul (.const (X i z j))).difZ
  simp only [Pi.smul_apply,smul_eq_mul,zero_mul,one_mul,add_zero,neg_zero,KC.phase_zero,
    mul_zero,KC.ofK_neg,mul_neg,neg_mul] at e
  apply mul_left_cancel₀ KC.I_ne_zero
  rw [Pi.smul_apply,Pi.smul_apply,KC.smul_def]
  rw [← mul_assoc]
  exact neg_injective e

/-! ## Summing in the color lattice -/

private theorem car_injective : Function.Injective Stem.car := by
  intro a b e
  by_contra ne
  have h := congrFun e a
  rw [Stem.car,Stem.car,Pi.single_eq_same,Pi.single_eq_of_ne ne] at h
  exact one_ne_zero h

theorem label_injective : Function.Injective label :=
  car_injective.comp clr_injective

theorem label_int (i) : CartInt (label i) := by
  refine cartInt_pi.mpr fun j => ?_
  rw [label,Stem.car,Pi.single_apply,cartInt_k]
  split
  · exact IntK.one
  · exact IntK.zero

theorem sat_label (i) : satDeg (label i) = 0 := by rw [satDeg,ite_eq_left (label_zero i)]

theorem grid
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : Word → A}
    (h : ∀ w, stem.X w = 0 → f w = 0) :
    integralZ gridZ f = ∑ i, f (label i) := by
  classical
  let g i w := if w = label i then f w else 0
  have e w : f w = ∑ i, g i w := by
    by_cases z : stem.X w = 0
    · simp [g,h w z]
    obtain ⟨i,eq⟩ := PrimeLaws.carrier w z
    rw [show w = label i from eq]
    simp [g,label_injective.eq_iff]
  calc integralZ gridZ f = ∑ i, integralZ gridZ (g i) := by rw [← integralZ_sum]; exact integralZ_congr (fun w _ => e w)
       _ = _ := Finset.sum_congr rfl fun i _ => by
         rw [gridZ_eq_single (label_int i) (fun _ _ n => ite_eq_right n)]
         exact ite_eq_left rfl

private theorem mass_zero : waveMass 0 = 0 := by rw [waveMass,kip2_zero_left,KC.zero_re]

theorem σ_sum : stem.σ = ∑ i, waveMass (X i) := by
  rw [Bud.σ,budMass,grid]
  · simp only [sat_label,pow_zero,one_mul]; rfl
  · intro w z; simp [z,mass_zero]

private theorem color_mass (j) :
    Pose.color (fun i => waveMass (X i)) j =
      (if j = 0 then stem.lam else 1) * waveMass (stem.wave j) := by
  by_cases h : j ∈ Set.range clr
  · obtain ⟨i,rfl⟩ := h
    rw [ite_eq_right (clr_ne_zero i),one_mul,color_clr]
    rfl
  have z : stem.wave j = 0 := by
    by_contra n
    obtain ⟨i,e⟩ := PrimeLaws.carrier _ n
    exact h ⟨i,(car_injective e).symm⟩
  rw [color_off _ _ h,z,mass_zero,mul_zero]

theorem mass_X (i) : waveMass (X i) = pose.energy i := by
  rw [← color_clr pose.energy i,← Pose.ears,← PrimeLaws.ears,Stem.ears]
  split
  next e =>
    rw [σ_sum,← sum_color]
    simp only [← color_mass]
    rw [← e,← Finset.add_sum_erase _ _ (Finset.mem_univ (clr i)),
      add_sub_cancel_right,color_clr]
  · rfl

theorem σ_price : Price 0 stem.σ := by
  rw [σ_sum]
  simp only [mass_X]
  exact Price.sum (fun _ _ => (energy_price PrimeLaws.valid _).price)

/-! ## Selecting ordered interactions -/

theorem Bird.nice (hx : Bird s i x) : RadNice x :=
  let ⟨p,h⟩ := hx.soft
  ⟨max p (-p⋆), h.mono (le_max_left ..) (le_max_left ..), hx.rad.2,
    fun _ n => (hx.dwell n).cost.low.mono (le_max_right ..)⟩

theorem crossed {l}
    (hx : Bird s i x) (hy : Bird t j y) (hv : Bird r l v)
    (ne : j ≠ l) (L) : afOrder L x y v = 0 := by
  by_contra n
  have h := (afOrder_laws.ess hx.nice hy.nice hv.soft L).1
  exact ne (quill_side hx hy h hv
    (show quill L x y _ v ≠ 0 from smul_ne_zero (pow_ne_zero _ plank_pos.ne')
      (mt h.integrableZ.kip2_self_eq_zero.mp n)))

private def seedMix (i j l : Side) : Rad := stem.X (label j + label l - label i)

private theorem chosen (i j l : Side) :
    afOrder 0 (X j) (X l) (seedMix i j l) =
      if i = j then afOrder 0 (X i) (X l) (X l) else 0 := by
  rw [seedMix]
  split
  · subst j; rw [add_sub_cancel_left]; rfl
  next ne =>
    by_cases z : stem.X (label j + label l - label i) = 0
    · rw [z]; simpa using afOrder_add_thd 0 (X j) (X l) 0 0
    obtain ⟨d,e⟩ := PrimeLaws.carrier _ z
    rw [e]
    apply crossed (brood_X j).toBird (brood_X l).toBird (brood_X d).toBird
    rintro rfl
    change _ = label l at e
    rw [sub_eq_iff_eq_add,add_comm (label l)] at e
    exact ne (label_injective (add_right_cancel e).symm)

private theorem afG_sum (i) :
    afG stem.lam stem.X (label i) = ∑ j, ∑ l, af 0 (X j) (X l) (seedMix i j l) := by
  funext z
  simp only [Finset.sum_apply,afG,afLog]
  rw [grid]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [grid]
    · refine Finset.sum_congr rfl fun l _ => ?_
      have d : satDeg (label j + label l - label i) = 0 := by
        simp [satDeg,label_zero]
      rw [afGap,d,sat_label,sat_label,sat_label,
        show (0+0+0-0 : ℕ)/2 = 0 from rfl,pow_zero,one_smul]
      rfl
    · intro w h
      have e (x y) : af 0 x 0 y = 0 := by simpa using af_add_snd 0 x 0 0 y
      rw [h,e,Pi.zero_apply,smul_zero]
  · intro w h
    have e (x y) : af 0 0 x y = 0 := by simpa using af_add_fst 0 0 0 x y
    simp only [h,e,Pi.zero_apply,smul_zero,integralZ_zero]

theorem aq (i) :
    afG stem.lam stem.X (label i) = ∑ j, afOrder 0 (X i) (X j) (X j) := by
  let f j l := if i = j then afOrder 0 (X i) (X l) (X l) else 0
  have expand (j l) :
      af 0 (X j) (X l) (seedMix i j l) = (2:KC)⁻¹ • (f j l + f l j) := by
    have e : seedMix i j l = seedMix i l j := by rw [seedMix,seedMix,add_comm]
    rw [af_eq_order (carrier j).ess (carrier l).ess,chosen,e,chosen]
  rw [afG_sum]
  simp only [expand,← Finset.smul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm,← two_smul KC,inv_smul_smul₀ two_ne_zero]
  simp [f]

theorem equilibrium_zero (i) :
    kin 0 i (X i) + ∑ j, afOrder 0 (X i) (X j) (X j) = 0 := by
  have e := congrFun PrimeLaws.packet (label i)
  rw [Bud.G,aq,dotProduct_comm,dot_label,
    show stem.X (label i) = X i from rfl, rang_X] at e
  rw [kin,speed,add_smul,sub_add_eq_sub_sub,sub_right_comm]
  dsimp only [pot]
  simp only [zero_mul,sub_zero]
  rw [add_comm,← add_sub_assoc,← add_sub_assoc]
  exact e

end

/-!
## Energy-momentum correction

Contact factorization for ordered interactions, exact dependence on
log detuning, and its cancellation on equilibrium carriers.
Rotational selection for the rank terms it produces.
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

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

abbrev Sky := KS2 → K

def coord (j : Fin 3) : Sky := fun n => n.1 j

def factor (p : Sky) (z : Sp) := erg z * p (Pack.dir z)

def wind (p : Sky) : Rad →ₗ[KC] Rad where
  toFun x z := factor p z • x z
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c x := funext fun z => smul_comm _ c (x z)

theorem wind_eq (p : Sky) (x) :
    wind p x = mADens (fun n => p n) x := by
  funext z
  rw [mADens,complex_act,smul_smul]
  rfl

theorem wind_one (x) : wind 1 x = mADens 1 x := by
  rw [wind_eq]; simp; rfl

theorem wind_kip (p : Sky) (x y) :
    kip2 x (wind p y) = kip2 (wind p x) y :=
  integralZ_congr fun _ _ => (kip_real_right ..).trans (kip_real_left ..).symm

private theorem wind_pair (p : Sky) (x y z) :
    pair (wind p x) (wind p y) z =
      (factor p z.1 * factor p z.2) • pair x y z := by
  funext i j
  simp only [pair,wind, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    KC.smul_def,KC.ofK_mul]
  exact mul_mul_mul_comm ..

def pull (v : Rad) : Twin →ₗ[KC] Rad where
  toFun a := contract a v
  map_add' _ _ := contract_add_left ..
  map_smul' _ _ := contract_smul_left ..

theorem pull_pair (x y v) : pull v (pair x y) = kip2 v y • x :=
  contract_pair ..

def key (x y : Rad) : Twin := weightOp (fun z => detSq z / 2) (pair x y)

theorem key_eq (x y) :
    key x y = pair (wind 1 x) (wind 1 y) -
      ∑ j, pair (wind (coord j) x) (wind (coord j) y) := by
  funext z
  simp only [key,weightOp,Pi.sub_apply,Finset.sum_apply,wind_pair,← Finset.sum_smul,
    ← sub_smul,factor, Pi.one_apply,mul_one]
  congr 1
  rw [detSq,normSq_spdet]
  simp_rw [mul_mul_mul_comm (erg z.1) (coord _ _) (erg z.2),← Finset.mul_sum]
  unfold dotProduct coord
  karith

def bell (x y v : Rad) : Rad := pull v (key x y)

theorem bell_eq (x y v) :
    bell x y v = kip2 v (wind 1 y) • wind 1 x -
      ∑ j, kip2 v (wind (coord j) y) • wind (coord j) x := by
  simp only [bell,key_eq,map_sub,map_sum,pull_pair]

theorem af_L (L x y v) :
    afOrder L x y v = afOrder 0 x y v + L • bell x y v := by
  have e : afOrderOp L (pair x y) = afOrderOp 0 (pair x y) + L • key x y := by
    funext z
    simp only [afOrderOp,Pi.add_apply,Pi.smul_apply,key,weightOp,smul_smul]
    rw [add_right_comm _ (_ • mixFM _ _), ← add_smul]
    rw [show afWeight L z = afWeight 0 z + L*(detSq z/2) by unfold afWeight; karith]
  rw [afOrder,e]
  change pull v _ = _
  rw [map_add,(pull v).map_smul_of_tower]
  rfl

theorem hue_bell (hx : SoftZ x) (hy : SoftZ y) :
    hue x y x y 0 = plank^2 • kip2 x (bell x y y) := by
  rw [hue_zero,← kip2_contract (feather_soft hx hy).lifts hx hy]
  have e : feather x y = plank^2 • key x y := by
    funext z
    simp only [feather,dyed,dye,key,weightOp,Pi.smul_apply,smul_smul]
  rw [e]
  change kip2 x (pull y _) = _
  rw [(pull y).map_smul_of_tower,kip2_real_right]; rfl

theorem kip_mass (x) : kip2 x (wind 1 x) = waveMass x := by
  apply KC.ext
  · rw [KC.ofK_re,wind_one]; rfl
  rw [KC.ofK_im,kip2,im_integralZ]
  have e z : (kip (x z) (wind 1 x z)).im = 0 := by
    change (kip _ ((factor 1 z) • x z)).im = _
    rw [kip_real_right,kip_self,KC.smul_im,KC.ofK_im,mul_zero]
  simp only [e,integralZ_zero]

theorem reg_coord (j) : RegularZ 0 (coord j) Set.univ :=
  ⟨LiftsOn.id.ksph_val.apply _,fun _ _ _ a _ => a j⟩

variable {p : Sky}

theorem wind_band (hs : 0 ≤ s) (h : RegularZ s p Set.univ) (hx : RadBand s x) :
    RadBand (2*s) (wind p x) := by
  rw [wind_eq]
  exact dens_laws.act_rad hs h.ofK hx

theorem wind_soft (h : SmoothZ p Set.univ) (hx : RadNice x) : SoftZ (wind p x) :=
  let ⟨_,h⟩ := h
  let ⟨_,k⟩ := hx
  (wind_band (le_max_left ..) (h.weaken (le_max_of_le_right (le_max_left ..)))
    (k.mono (le_max_of_le_right (le_max_right ..)))).ess.1

theorem wind_flip (h : SmoothZ p Set.univ) (hx : RadNice x) :
    wind (fun n => p (-n)) (rflip x) = rflip (wind p x) := by
  rw [wind_eq,wind_eq]; exact (act_transport hx).dens_rflip h.ofK

theorem wind_spin (h : SmoothZ p Set.univ) (hx : RadNice x) (r) :
    wind (p ∘ KS2.rotate r⁻¹) (rspin r x) = rspin r (wind p x) := by
  rw [wind_eq,wind_eq]; exact (act_transport hx).dens_rspin h.ofK r

theorem wind_at (p : Sky) (x z) : wind p x z = (erg z * p (Pack.dir z)) • x z := rfl

theorem kip_even (hx : RadNice x) (ev : rflip x = x) (j) :
    kip2 x (wind (coord j) x) = 0 := by
  have h : SmoothZ (coord j) Set.univ := ⟨_,reg_coord j⟩
  have k := rflip_laws.kip hx.ess.1 (wind_soft h hx)
  rw [← wind_flip h hx,ev] at k
  have e : wind (fun n => coord j (-n)) x = -wind (coord j) x := by
    funext z; rw [wind_at,Pi.neg_apply,wind_at]
    have e n : coord j (-n) = -coord j n := rfl
    rw [e,mul_neg,neg_smul]
  rw [e,kip2_neg_right] at k
  exact neg_eq_self.mp k

theorem bell_even (hy : RadNice y) (ev : rflip y = y) (x) :
    bell x y y = waveMass y • wind 1 x := by
  simp only [bell_eq,kip_even hy ev,kip_mass,complex_act,zero_smul,
    Finset.sum_const_zero,sub_zero]

theorem kin_eq (L i x) :
    kin L i x = wind (pot L) x - speed i • x := by rw [kin,wind_eq]

theorem kin_L (L i x) :
    kin L i x = kin 0 i x - L • stem.σ • wind 1 x := by
  rw [kin_eq,kin_eq,sub_right_comm]
  congr 1
  funext z
  simp only [Pi.sub_apply,Pi.smul_apply,wind_at,smul_smul,← sub_smul,pot,
    zero_mul,sub_zero,Pi.one_apply,mul_one]
  congr 1
  karith

theorem diagonal_stable (L i x) :
    kin L i x + ∑ j, afOrder L x (X j) (X j) =
      kin 0 i x + ∑ j, afOrder 0 x (X j) (X j) := by
  have e j : afOrder L x (X j) (X j) =
      afOrder 0 x (X j) (X j) + L • waveMass (X j) • wind 1 x := by
    rw [af_L,bell_even (brood_X j).nice (flip_X j)]
  simp only [e,Finset.sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul,← σ_sum]
  rw [kin_L]; abel

theorem equilibrium (L i) :
    kin L i (X i) + ∑ j, afOrder L (X i) (X j) (X j) = 0 :=
  (diagonal_stable ..).trans (equilibrium_zero i)

private theorem rank_sum (k b v i) :
    rank k b v i 1 - ∑ l : Fin 3, rank k b v i (fun n => n.1 l) =
      (∑ j, bell (X i) (emit k b v j) (X j)) + ∑ j, bell (X i) (X j) (echo k b v j) := by
  simp only [rank,Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 3)),← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have e l x := (wind_eq (coord l) x).symm
  unfold coord at e
  simp only [e,← wind_one,bell_eq,wind_kip,add_smul,Finset.sum_add_distrib]
  exact add_sub_add_comm ..

private theorem send_base (L k b v i) :
    send L k b v i = plank •
      ((kin 0 i (emit k b v i) + ∑ j, afOrder 0 (emit k b v i) (X j) (X j)) +
        (∑ j, afOrder L (X i) (emit k b v j) (X j)) +
         ∑ j, afOrder L (X i) (X j) (echo k b v j)) := by
  rw [send,act,anti,← smul_add,Finset.sum_add_distrib,← add_assoc,diagonal_stable]

theorem detune (L k b v i) :
    send L k b v i = send 0 k b v i +
      (L*plank) • (rank k b v i 1 - ∑ j : Fin 3, rank k b v i (fun n => n.1 j)) := by
  rw [send_base,send_base,mul_comm,mul_smul,← smul_add,rank_sum]
  simp only [af_L L,Finset.sum_add_distrib,← Finset.smul_sum]
  rw [smul_add L]
  congr 1
  abel

/-! ## Sidebands beyond first order -/

private theorem cos_gt {θ : K} (h : |θ| < K.pi) : -1 < θ.cos := by
  have d : |K.pi/2 - |θ|/2| ≤ K.pi/2 := abs_le.mpr
    ⟨by karith [h,K.pi_pos],by karith [abs_nonneg θ]⟩
  replace d := K.abs_le_two_abs_sin d
  rw [K.sin_pi_div_two_sub] at d
  have n : K.cos (|θ|/2) ≠ 0 := by
    intro z
    rw [z,abs_zero] at d
    karith [d,le_abs_self (K.pi/2 - |θ|/2),h]
  have e : (2*(|θ|/2)).cos = θ.cos := by
    rw [show 2*(|θ|/2)=|θ| by karith]
    rcases abs_choice θ with g|g
    · rw [g]
    · rw [g,K.cos_neg]
  rw [← e,K.cos_two_mul]
  karith [K.sin_sq_add_cos_sq (|θ|/2),sq_pos_of_ne_zero n]

private def skyTurn (p : Sky) (θ : K) : Sky := p ∘ KS2.rotate (KS3.az θ)⁻¹

private def First (p : Sky) : Prop :=
  SmoothZ p Set.univ ∧ ∀ θ : K, |θ| < K.pi →
    ∃ c : K, -2 < c ∧ ∀ n, skyTurn p θ n + skyTurn p (-θ) n = c * p n

private theorem first_one : First 1 :=
  ⟨.const _,fun _ _ => ⟨2,by norm_num,fun _ => show 1+1=(2:K)*1 by norm_num⟩⟩

private theorem first_coord (j) : First (coord j) := by
  refine ⟨⟨_,reg_coord j⟩,fun θ h => ⟨if j = 2 then 2 else 2*θ.cos,?_,?_⟩⟩
  · split
    · norm_num
    · karith [cos_gt h]
  intro n
  simp only [skyTurn,coord,Function.comp_apply,KS2.rotate,← KS3.az_neg,neg_neg,KS3.az_matrix,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  fin_cases j <;> simp [arr3,K.cos_neg,K.sin_neg] <;> karith

variable {k' : K} {b' : Bool}

private theorem turn_kip (hp : First p) (hy : RadNice y)
    (a : Fit s i k b x) (d : Fit t i k' b' y) (θ)
    (e : KC.phase (θ*(k-k')) = -1) :
    kip2 x (wind (skyTurn p θ) y) = -kip2 x (wind p y) := by
  have h := (rspin_laws (KS3.az θ)).kip a.ess.1 (wind_soft hp.1 hy)
  rw [← wind_spin hp.1 hy,a.spin,d.spin,map_smul,kip2_smul_left,kip2_smul_right,
    KC.conj_phase,← mul_assoc,← KC.phase_add,neg_neg,← sub_eq_add_neg,← mul_sub,
    freq,freq,add_sub_add_left_eq_sub,e,neg_one_mul] at h
  rw [← h,neg_neg]; rfl

private theorem kip_far (hp : First p) (hy : RadNice y)
    (a : Fit s i k b x) (d : Fit t i k' b' y) (h : 1 < |k-k'|) :
    kip2 x (wind p y) = 0 := by
  let θ := K.pi/(k-k')
  have l : 0 < |k-k'| := zero_lt_one.trans h
  have e : KC.phase (θ*(k-k')) = -1 := by
    rw [div_mul_cancel₀ _ (abs_pos.mp l),KC.phase_pi]
  have f := turn_kip hp hy a d θ e
  have g := turn_kip hp hy a d (-θ) (by rw [neg_mul,KC.phase_neg,e,inv_neg,inv_one])
  have t : |θ| < K.pi := by
    rw [abs_div, abs_of_pos K.pi_pos]
    exact (div_lt_iff₀ l).mpr (lt_mul_of_one_lt_right K.pi_pos h)
  obtain ⟨c,l,w⟩ := hp.2 _ t
  have m : wind (skyTurn p θ) y + wind (skyTurn p (-θ)) y = c • wind p y := by
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,wind_at,← add_smul,← mul_add,w,smul_smul]
    rw [mul_left_comm]
  have v : (c+2) • kip2 x (wind p y) = 0 := by
    rw [add_smul,two_smul,← kip2_real_right,← m,kip2_add_right,f,g,← neg_add,neg_add_cancel]
  exact (smul_eq_zero.mp v).resolve_left (by intro z; karith [l,z])

theorem perched (hk : GoodK k) (b v i) :
    Fit 0.95 i k b (emit k b v i) :=
  FixtureTheory.emit_low (by norm_num) le_rfl hk _ (fun j _ => FixtureTheory.size_price j) i

private theorem rank_far (hp : First p) (hk : GoodK k) (h : 1 < |k|) (b v i) :
    rank k b v i (fun n => p n) = 0 := by
  rw [rank,Finset.sum_eq_zero,zero_smul]
  intro j _
  have d := perched hk b v j
  have n := (d.bird (by norm_num) le_rfl hk).nice
  have f : Fit 0.95 j (-k) b (echo k b v j) := perched hk.neg ..
  rw [← wind_eq,← wind_kip,
    kip_far hp n (carrier j) d (by simpa using h),
    kip_far hp (brood_X j).nice f (carrier j) (by simpa using h),add_zero]

theorem send_fixed (L) (hk : GoodK k) (h : 1 < |k|) (b) : send L k b = send 0 k b := by
  funext v i
  have e₁ : rank k b v i 1 = 0 := by
    have a : (fun n => ((1:Sky) n : KC)) = 1 := funext fun _ => KC.ofK_one
    rw [← a]
    exact rank_far first_one hk h b v i
  rw [detune,e₁,Finset.sum_eq_zero,sub_zero,smul_zero,add_zero]
  exact fun j _ => rank_far (first_coord j) hk h b v i

theorem H_fixed (L) (hk : GoodK k) (h : 1 < |k|) (b) : H L k b = H 0 k b := by
  funext v
  rw [H,send_fixed _ hk h, send_fixed _ hk.neg (by simpa using h)]
  rfl

end

/-!
## Absolute phases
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

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

def slot1 (L : K) (y v : Rad) : Rad →ₗ[KC] Rad where
  toFun x := afOrder L x y v
  map_add' _ _ := afOrder_add_fst ..
  map_smul' _ _ := afOrder_smul_fst ..

def slot2 (L : K) (x v : Rad) : Rad →ₗ[KC] Rad where
  toFun y := afOrder L x y v
  map_add' _ _ := afOrder_add_snd ..
  map_smul' _ _ := afOrder_smul_snd ..

private def slot3 (L : K) (x y : Rad) : Rad →ₗ⋆[KC] Rad where
  toFun v := afOrder L x y v
  map_add' _ _ := afOrder_add_thd ..
  map_smul' _ _ := afOrder_smul_thd ..

/-- Attach phases and add. -/
def bloom (θ : Side → KC) : (Side → Rad) →ₗ[KC] Rad where
  toFun f := ∑ i, θ i • f i
  map_add' _ _ := by simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' z _ := by simp only [Pi.smul_apply, RingHom.id_apply, smul_comm _ z, Finset.smul_sum]

variable {f g d : Side → Rad} {θ : Side → KC}

theorem order12 (θ L f g v) :
    afOrder L (bloom θ f) (bloom θ g) v =
      ∑ i, ∑ j, θ i • θ j • afOrder L (f i) (g j) v := by
  change slot1 L _ _ (∑ i, θ i • f i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,← Finset.smul_sum]
  change _ • slot2 L (f i) v (∑ j, θ j • g j) = _
  simp only [map_sum,map_smul]; rfl

theorem bloom_order (hθ : ∀ i, (θ i).abs = 1)
    (hf : ∀ i, Bird s i (f i)) (hg : ∀ i, Bird t i (g i))
    (hd : ∀ i, Bird r i (d i)) (L) :
    afOrder L (bloom θ f) (bloom θ g) (bloom θ d) =
      bloom θ (fun i => ∑ j, afOrder L (f i) (g j) (d j)) := by
  rw [order12]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum]
  refine congrArg (θ i • ·) (Finset.sum_congr rfl fun j _ => ?_)
  change θ j • slot3 L (f i) (g j) (∑ l, θ l • d l) = _
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [map_smulₛₗ,smul_smul,KC.mul_conj,← KC.sq_abs,hθ,one_pow,KC.ofK_one,one_smul]
    rfl
  intro l _ n
  rw [map_smulₛₗ]
  change _ • afOrder _ _ _ _ = _
  rw [crossed (hf i) (hg j) (hd l) n.symm,smul_zero]

theorem bloom_ess (θ) (h : ∀ i, Bird s i (f i)) : ess (bloom θ f) :=
  ess.sum (fun i _ => (h i).rad.smul _)

theorem X_bird (i) : Bird 0 i (X i) := (brood_X i).toBird

theorem pack_ess (θ) : ess (pack θ) := bloom_ess _ X_bird

theorem packed_order (θ L v) :
    af L (pack θ) (pack θ) v = afOrder L (pack θ) (pack θ) v := by
  rw [af_eq_order (pack_ess θ) (pack_ess θ),← two_smul KC,inv_smul_smul₀ two_ne_zero]

def spinSum (θ : Side → KC) : (Side → Rad) →ₗ[KC] Rad where
  toFun f := ∑ i, speed i • θ i • f i
  map_add' _ _ := by simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' z _ := by simp only [Pi.smul_apply, RingHom.id_apply, smul_comm _ z, Finset.smul_sum]

theorem bloom_kin (θ L f) :
    wind (pot L) (bloom θ f) - spinSum θ f =
      bloom θ (fun i => kin L i (f i)) := by
  change wind _ (∑ i, θ i • f i) - ∑ i, _ = _
  rw [map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [kin_eq,map_smul,smul_sub,smul_comm (θ i)]

variable (hθ : ∀ i, (θ i).abs = 1)
include hθ

theorem equilibrium_pack (L) :
    af L (pack θ) (pack θ) (pack θ) + mADens (fun n => pot L n) (pack θ) =
      ∑ i, speed i • θ i • X i := by
  rw [packed_order,← sub_eq_zero,add_comm,← wind_eq]
  change wind _ (bloom θ X) + afOrder L (bloom θ X) (bloom θ X) (bloom θ X) - spinSum θ X = 0
  rw [add_sub_right_comm,bloom_kin,bloom_order hθ X_bird X_bird X_bird,← map_add]
  exact (congrArg (bloom θ) (show _ = 0 from funext (equilibrium L))).trans (map_zero _)

private theorem positive_response (hf : ∀ i, Bird s i (f i)) (L) :
    bloom θ (act L f) = plank •
      ((2:K) • af L (bloom θ f) (pack θ) (pack θ) +
        (wind (pot L) (bloom θ f) - spinSum θ f)) := by
  change _ = plank • ((2:K) • af L _ (bloom θ X) (bloom θ X) + _)
  have two (x : Rad) : (2:K) • x = (2:KC) • x := by rw [two_smul,two_smul]
  rw [bloom_kin,af_eq_order (bloom_ess _ hf) (bloom_ess _ X_bird),
    two,smul_inv_smul₀ two_ne_zero,bloom_order hθ hf X_bird X_bird,
    bloom_order hθ X_bird hf X_bird,← map_add,← map_add,← (bloom θ).map_smul_of_tower]
  refine congrArg _ (funext fun i => ?_)
  rw [act,Pi.smul_apply,Pi.add_apply,Pi.add_apply,Finset.sum_add_distrib,add_comm (kin _ _ _)]

private theorem negative_response (hf : ∀ i, Bird s i (f i)) (L) :
    bloom θ (anti L f) = plank • af L (pack θ) (pack θ) (bloom θ f) := by
  rw [packed_order]
  change _ = plank • afOrder L (bloom θ X) (bloom θ X) (bloom θ f)
  rw [bloom_order hθ X_bird X_bird hf,← (bloom θ).map_smul_of_tower]
  rfl

omit hθ in
theorem emit_bird (hk : GoodK k) (b v i) : Bird 0.95 i (emit k b v i) :=
  (perched hk b v i).bird (by norm_num) le_rfl hk

theorem respond (hk : GoodK k) (L b v w)
    (pos : emit k b w = send L k b v)
    (neg : echo k b w = send L (-k) b (sharp v)) :
    let x := pack θ
    let y := join θ k b v
    join θ k b w =
      plank • ((2:K) • af L y x x + af L x x y + mADens (fun n => pot L n) y -
        joinSpeed θ k b v) := by
  dsimp only
  let f := emit k b v
  let g := echo k b v
  have d : echo (-k) b (sharp v) = f := by rw [echo,neg_neg,FixtureTheory.sharp_sharp]
  change _ = act L f + anti L g at pos
  change _ = act L g + anti L (echo _ _ _) at neg
  rw [d] at neg
  have hf : ∀ i, Bird 0.95 i (f i) := emit_bird hk b v
  have hg : ∀ i, Bird 0.95 i (g i) := emit_bird hk.neg b _
  change bloom θ (emit k b w + echo k b w) = plank • (_ - spinSum θ (f+g))
  rw [pos,neg,show join θ k b v = bloom θ (f+g) from rfl,← wind_eq]
  simp only [map_add,af_add_fst,af_add_thd, positive_response hθ hf,
    negative_response hθ hg,positive_response hθ hg, negative_response hθ hf]
  rw [← smul_add,← smul_add plank,← smul_add,smul_add (2:K)]
  congr 1
  abel

end

/-!
## Lipschitz and hol estimates for angular potentials

The inherited angular potential can have nontrivial fine structure.
For diagonal comparison we use the separate gradient bound.
For exact localization in radius we use controlled hol disks
on unit scales in oscillator space.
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

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

variable [KGeom] [KSphCalc]
variable {p : Sky} {q : ℝ}

private theorem curve_grad (hp : RegularZ s p Set.univ) {g : K → KS2} {a w}
    (d : HasDifZ (fun t => (g t).1) a 1 w) :
    HasDifZ (fun t => p (g t)) a 1 (w ⬝ᵥ KS2.grad p (g a)) := by
  rw [KS2.grad,dotProduct_comm,kcross3_dot,dotProduct_comm]
  exact (hp.hol _ trivial).hasDifZ_comp_ks2 d

theorem sky_lip (hp : RegularZ s p Set.univ) (cost : Price 0 (KS2.grad p))
    {m n : KS2} (h : Price q (n.1 - m.1)) (pos : 0 < q) :
    Price q (p n - p m) := by
  let z (t : K) := m.1 + t • (n.1 - m.1)
  let g t := KSph.toSph (z t)
  let V t := (g t).1
  have inc : Set.Icc (0:K) 1 ⊆ disc (-q) 0 := by
    intro t ht
    rw [mem_disc,sub_zero]
    exact (Price.one.of_le ht.1 ht.2).high (neg_neg_of_pos pos)
  have sz : ∀ t ∈ disc (-q) 0, ExactPrice 0 (z t) := by
    intro t ht
    rw [mem_disc,sub_zero] at ht
    apply (exactPrice_ksph_val m).add
    zprice [ht,h]
  have H : Hol V (disc (-q) 0) :=
    (hol_toSph 2 0).comp
      ((Hol.const _).add (Hol.id.smul (.const _))) sz
  have l : LiftsOn g (Set.Icc 0 1) :=
    liftsOn_toSph.comp ((.const _ : LiftsOn _ _).add (LiftsOn.id.smul (.const _)))
      (fun _ ht => (sz _ (inc ht)).ne_zero)
  obtain ⟨t,ht,e⟩ := mean_valueZ zero_lt_one (l.post hp.liftsOn)
    (fun _ ht => curve_grad hp (HolAt.hasDifZ ⟨_, H.center (inc (Set.Ioo_subset_Icc_self ht))⟩ 1))
  have a : g 0 = m := by simp [g,z,KSph.toSph_val_self]
  have b : g 1 = n := by simp [g,z,KSph.toSph_val_self]
  rw [b,a,sub_zero,mul_one] at e
  have d := H.price_difZ_disc (fun _ _ => (exactPrice_ksph_val _).price)
    (inc (Set.Ioo_subset_Icc_self ht)) Price.one
  rw [e,dotProduct]
  refine Price.sum (fun i _ => ?_)
  simpa using (d i).mul ((cost (g t)) i)

theorem lifts_factor (hp : Lifts p) : Lifts (factor p) := by
  refine ⟨fun x => lifts_erg.model x * hp.model (liftsOn_dir.model x),
    fun z _ x h => ?_⟩
  by_cases n : z ≠ 0
  · exact (lifts_erg.models trivial h).mul (hp.models trivial (liftsOn_dir.models n h))
  have a := (lifts_erg.models trivial h).mul
    (hp.models trivial (KSph.reads_of (liftsOn_dir.model x)))
  rw [factor,not_ne_iff.mp n]
  rw [not_ne_iff.mp n] at a
  simpa [erg] using a

theorem hol_factor (hp : RegularZ p⋆ p Set.univ) {z} (hz : Low (-p⋆) z) :
    Hol (factor p) (disc 0 z) := by
  refine (hol_erg.mono (Set.subset_univ (disc 0 z))).mul ((hp.hol (Pack.dir z) trivial).comp
    ((hol_dir hz).mono (disc_anti (by karith [p_bounds.1]))) ?_)
  rintro w ⟨r,lt,h⟩
  exact (price_sub_dir hz h.sub_symm).sub_symm.high (by karith [lt])

theorem reg_pot (L) : RegularZ p⋆ (pot L) Set.univ :=
  PrimeLaws.pot.reg.sub (.const _)

theorem pot_price (h : Price 0 L) : Price 0 (pot L) := by
  intro n; rw [pot]; zprice [PrimeLaws.pot_price n,h,σ_price]

theorem pot_lip (L) {n m : KS2} (h : Price q (n.1-m.1)) (pos : 0 < q) :
    Price q (pot L n - pot L m) := by
  rw [pot,pot,sub_sub_sub_cancel_right]
  exact sky_lip PrimeLaws.pot.reg PrimeLaws.pot_grad h pos

theorem pot_cost (h : Price 0 L) {z} (hz : Price q z) : Price (2*q) (factor (pot L) z) := by
  rw [factor, ← add_zero (2*q)]; exact (price_erg.mpr hz).mul (pot_price h _)

theorem factor_lip (h : Price 0 L) {z w} (hz : Price (-p⋆) z) (d : Price (-0.95) (z-w)) :
    Price (0.01-2*p⋆) (factor (pot L) z - factor (pot L) w) := by
  by_cases l : Low (0.01-p⋆) z
  · have hw := hz.landed (d.sub_symm.mono (by karith [p_bounds.1]))
    have a := pot_lip L (price_sub_dir l d) (by karith [p_bounds.1])
    simp only [factor]
    rw [show ∀ a b c d : K, a*b-c*d = a*(b-d)+(a-c)*d by intros; karith]
    zprice [pot_price h (Pack.dir w),price_sub_erg hz hw d,a,price_erg.mpr hz,p_bounds.1]
  have z := (not_low_iff.mp l).price
  exact ((pot_cost h z).sub (pot_cost h (z.landed (d.sub_symm.mono
    (by karith [p_bounds.1]))))).mono (by karith)

/-- Scaling to match the block units. -/
def drift (L : K) (i : Side) : Rad →ₗ[KC] Rad :=
  plank • (wind (pot L) - speed i • LinearMap.id)

def driftRate (L : K) (i : Side) (z : Sp) :=
  plank * (factor (pot L) z - speed i)

theorem drift_eq (L i x) : drift L i x = plank • kin L i x := by rw [kin_eq]; rfl

theorem drift_at (L i x z) : drift L i x z = driftRate L i z • x z := by
  rw [drift_eq,kin_eq,driftRate,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,wind_at]
  rw [factor,← sub_smul,smul_smul]

theorem drift_kip (L i x y) : kip2 x (drift L i y) = kip2 (drift L i x) y := by
  apply integralZ_congr; intro z _
  dsimp only
  rw [drift_at,drift_at,kip_real_right,kip_real_left]

theorem lifts_drift (L i) : Lifts (driftRate L i) :=
  (LiftsOn.const _).mul ((lifts_factor (reg_pot L).liftsOn).sub (.const _))

theorem drift_placid (h : Price 0 L) (i) :
    Placid 0.01 (fun z => driftRate L i z) where
  lifts := (lifts_drift ..).ofK
  slow hz d := by
    rw [← KC.ofK_sub,driftRate,driftRate,← mul_sub,sub_sub_sub_cancel_right]
    zprice [plank_price,factor_lip h hz d]

theorem drift_shine (hx : Bird s i x) (hu : SoftZ u)
    (n : kip2 u (drift L i x) ≠ 0) : Brush 0 x u := by
  rw [show drift L i x = fun z => (driftRate L i z : KC) • x z by
    funext z; rw [drift_at,complex_act]] at n
  refine brush_glass hx.soft hu ⟨le_rfl,(lifts_drift ..).ofK,?_⟩ n
  intro r hr z w nz d
  have hw : Low (-p⋆) w := by zprice [d,(hx.dwell nz).cost,p_bounds.1]
  have m := (hol_factor (reg_pot L) hw).mono (disc_anti hr.le)
  exact fun _ a h => ((Arc.const _).mul ((m a h).sub (.const _))).ofK

private theorem drift_watch (L i x) :
    kip2 x (drift L i x) = watch x (fun z => driftRate L i z) := by
  apply integralZ_congr; intro z _
  dsimp only
  rw [drift_at,kip_real_right,kip_self,knorm_sq,KC.smul_def,KC.smul_def,mul_comm]

theorem compare_drift {c} (R : Scale i x u c) (h : Price 0 L) :
    Price 0.01 (kip2 x (drift L i x) - c • kip2 u (drift L i u)) := by
  rw [drift_watch,drift_watch]
  exact compare_watch R (drift_placid h i)

/-! ## Scale-free ground slots -/

theorem Fit.smul (hx : Fit s i k b x) (c : KC) : Fit s i k b (c • x) where
  tube := hx.tube.smul _
  axial t := (smul_comm _ c (rspin (KS3.az t) x)).trans (by rw [hx.axial])
  parity := by rw [rf_smul,hx.parity,smul_comm]

theorem Fit.scale (hx : Fit s i k b x) (c : K) : Fit s i k b (c • x) := by
  rw [← complex_act]; exact hx.smul _

def wing (i : Side) : Rad := plume⁻¹ • X i

theorem X_eq (i) : X i = plume • wing i :=
  (smul_inv_smul₀ plume_pos.ne' _).symm

theorem wingFit (i) : Fit 0 i 0 true (wing i) := (carrier i).scale _

theorem wingBrood (i) : Brood i (wing i) := (wingFit i).brood

theorem wingBand (i) : RadBand 20 (wing i) :=
  (wingFit i).band le_rfl (by norm_num) GoodK.zero

theorem wingMass (i) : plank * waveMass (wing i) = pose.energy i := by
  rw [← mass_X,X_eq,waveMass,waveMass,← wind_one,← wind_one,
    (wind 1).map_smul_of_tower,kip2_real_left,kip2_real_right,
    smul_smul,KC.smul_re,plank,pow_two]

private theorem norm_mass (hx : Bird s i x) :
    Price q (knorm2 x^2) ↔ Price q (plank * waveMass x) := by
  have e := hx.soft.integrableZ
  let f z := knorm (x z)^2
  let d z := plank * erg z
  have n : IntegrableZ f volumeZ :=
    (int_knorm e).comp (LiftsOn.id.pow 2) (show (0:K)^2=0 by norm_num)
  have m := n.mul_left (((LiftsOn.const plank).mul lifts_erg).restrict _)
  have p z (h : f z ≠ 0) : ExactPrice 0 (d z) := by
    have ne : x z ≠ 0 := fun e => h (by simp [f,e])
    have c := (hx.dwell ne).cost
    unfold d
    zprice [price_erg.mpr c.price,low_erg.mpr c.low,plank_price]
  have s : knorm2 x^2 = ∫ᶻ z, f z := by simp only [e.knorm2_sq,f,knorm_sq]
  have t : plank * waveMass x = ∫ᶻ z, d z * f z := by
    rw [waveMass,← wind_one,kip2,re_integralZ,← integralZ_const_mul]
    apply integralZ_congr; intro z _
    dsimp only [f,d]
    rw [wind_at,Pi.one_apply,mul_one,kip_real_right,KC.smul_re,kip_re,
      knorm_sq,mul_assoc]
  rw [s,t]
  constructor
  · intro h; rw [← zero_add q]
    refine rate_int m n (fun _ _ => sq_nonneg _) ?_ h
    intro z _ t k
    by_cases h : f z = 0
    · rw [h,mul_zero]; exact Price.zero
    exact (p _ h).price.mul k
  · intro h; rw [← zero_add q]
    refine rate_int n m (fun _ _ =>
      mul_nonneg (mul_nonneg plank_pos.le (erg_nonneg _)) (sq_nonneg _)) ?_ h
    intro z _ t k
    by_cases h : f z = 0
    · rw [h]; exact Price.zero
    change Price _ (d z * f z) at k
    zprice [k,p z h]

private theorem raw_cost (hx : Bird s i x) (e : ExactPrice (2*q) (plank * waveMass x)) :
    ExactPrice q (knorm2 x) := by
  have h : ExactPrice (2*q) (knorm2 x^2) :=
    ⟨(norm_mass hx).mpr e.price,fun ⟨_,d,p⟩ => e.low ⟨_,d,(norm_mass hx).mp p⟩⟩
  zprice [h]

theorem X_size (i) : ExactPrice p⋆ (knorm2 (X i)) :=
  raw_cost (X_bird i) (by rw [mass_X]; zprice [plank_price,energy_price PrimeLaws.valid i])

theorem wingCost (i) : ExactPrice 0 (knorm2 (wing i)) :=
  raw_cost (wingBrood i).toBird (by
    rw [wingMass,mul_zero]; exact energy_price PrimeLaws.valid i)

theorem wingBill (i) : Bill 0 (wing i) :=
  ⟨(wingBrood i).soft,(wingCost i).price⟩

theorem wingContact (i j) :
    hue (wing i) (wing j) (wing i) (wing j) 0 =
      (pose.energy i * pose.energy j : K) := by
  have ev := (wingFit j).flip
  simp [shade] at ev
  rw [hue_bell (wingBrood i).soft (wingBrood j).soft,
    bell_even (wingBrood j).nice ev,kip2_real_right,kip_mass,smul_smul,
    KC.smul_def,← KC.ofK_mul,← wingMass,← wingMass]
  congr 1
  karith

/-! ## The direct channel -/

theorem order_k1 (c : K) (L x y v) :
    afOrder L (c • x) y v = c • afOrder L x y v :=
  (slot1 L y v).map_smul_of_tower ..

theorem order_k2 (c : K) (L x y v) :
    afOrder L x (c • y) v = c • afOrder L x y v :=
  (slot2 L x v).map_smul_of_tower ..

theorem order_k3 (c : K) (L x y v) :
    afOrder L x y (c • v) = c • afOrder L x y v := by
  rw [← complex_act,afOrder_smul_thd,KC.conj_ofK,complex_act]

def direct (L : K) (i : Side) (x : Rad) : Rad :=
  drift L i x + plank • ∑ j, afOrder L x (X j) (X j)

theorem direct_wing (L i) : direct L i (wing i) = 0 := by
  rw [direct,wing,(drift L i).map_smul_of_tower,drift_eq]
  simp only [order_k1,← Finset.smul_sum]
  rw [smul_comm plank,← smul_add,← smul_add,equilibrium,smul_zero,smul_zero]

theorem plank_sq : plank * (plume * plume) = plank^2 := by rw [← pow_two,sq]; simp [plank,pow_two]

theorem direct_kip (L i x u) :
    kip2 u (direct L i x) = kip2 u (drift L i x) + ∑ j, quill L x (wing j) u (wing j) := by
  rw [direct,kip2_add_right,kip2_real_right,kip2_sum_right,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [X_eq,order_k2,order_k3,smul_smul,kip2_real_right,smul_smul,plank_sq]
  rfl

private theorem drift_sep (L i x u) :
    kip2 u (drift L i x) = plank • kip2 u (wind (pot L) x) -
      (plank*speed i) • kip2 u x := by
  rw [drift_eq,kin_eq,kip2_real_right,kip2_sub_right,kip2_real_right,smul_sub,smul_smul]

private theorem wind_price (h : Price 0 L) (hx : Bird s i x)
    (px : Bill 0 x) (pu : Bill 0 u) :
    Price 0 (plank • kip2 u (wind (pot L) x)) := by
  have w : Bill (2*(-p⋆)+0) (wind (pot L) x) := by
    apply px.via (wind_soft ⟨_,reg_pot L⟩ hx.nice)
    intro z t g
    rw [wind_at]
    by_cases n : x z = 0
    · rw [n,smul_zero]; exact Price.zero
    exact (pot_cost h (hx.dwell n).cost.price).smul g
  zprice [plank_price,pu.kip w]

theorem speed_price (i) : Price 0 (plank * speed i) := by
  let x := wing i
  have e := direct_kip 0 i (wing i) x
  rw [direct_wing,kip2_zero_right,drift_sep,sub_add_eq_add_sub,eq_comm,
    sub_eq_zero,eq_comm] at e
  have b := (wingBrood i).toBird
  have p := wingBill i
  have h : Price 0 ((plank*speed i) • kip2 x x) := by
    rw [show x = wing i from rfl,e]
    exact (wind_price Price.zero b p p).add (.sum fun j _ =>
      quill_price Price.zero b (wingBrood j).toBird p (wingBill j) p (wingBill j))
  rw [show x = wing i from rfl,p.int.kip2_self,KC.smul_def,← KC.ofK_mul] at h
  zprice [wingCost i,h]

theorem drift_price (h : Price 0 L) (hx : Bird s i x)
    (px : Bill 0 x) (pu : Bill 0 u) :
    Price 0 (kip2 u (drift L i x)) := by
  rw [drift_sep]
  exact (wind_price h hx px pu).sub (by zprice [speed_price i,pu.kip px])

private theorem earnings (i) (hr : Height r) (qpos : 0 < q) :
    mon q * knorm2 (wing i)^2 ≤ ∑ j, margin r i j (wing i) (wing j) := by
  have mm : Function.Involutive mate := by intro i; simp [mate]
  rw [Finset.sum_eq_single_of_mem (mate i) (Finset.mem_univ _)]
  · suffices e : ∀ j, i = mate j →
        mon q * knorm2 (wing i)^2 ≤ margin r i j (wing i) (wing j) from
      e _ (mm i).symm
    rintro j rfl
    have v := PrimeLaws.valid
    have contact := wingContact (mate j) j
    obtain ⟨l,p⟩ := pleasant (wingBrood (mate j)) (wingBrood j) (wingBill _) (wingBill _)
      (by rw [contact,KC.ofK_re]; zprice [energy_price v (mate j),energy_price v j])
      (by rw [contact,KC.ofK_re]; exact mul_pos (energy_pos v _) (energy_pos v _))
      (hr.billow (mate j) j)
    rw [margin,ite_eq_left rfl]
    zprice +sign [l,p,wingCost (mate j),qpos]
  intro j _ ne
  have h : i ≠ mate j := by rintro rfl; exact ne (mm j).symm
  rw [margin,ite_eq_right h]

/-- Gap in the direct channel for positive height.
We can demand any subpower margin in the one-sided estimate. -/
theorem revenue (hr : Height r) (h : Price 0 L) (hx : Bird 0.95 i x)
    (px : Bill 0 x) (hi : HighFly r i x) (qpos : 0 < q) :
    Net (r/500) ((kip2 x (direct L i x)).re + mon q * knorm2 x^2) := by
  let c := knorm2 x^2 / knorm2 (wing i)^2
  have R : Scale i x (wing i) c :=
    ⟨hx,wingBrood i,px,wingBill i,div_nonneg (sq_nonneg _) (sq_nonneg _),
      by unfold c; zprice [wingCost i,px.price],
      (div_mul_cancel₀ _ (pow_ne_zero _ (wingCost i).ne_zero)).symm⟩
  let m := ∑ j, margin r i j (wing i) (wing j)
  have e : Net (r/500)
      ((kip2 x (direct L i x)).re - c * (kip2 (wing i) (direct L i (wing i))).re + c*m) := by
    simp only [direct_kip,KC.add_re,KC.re_sum]
    rw [mul_add,add_sub_add_comm,add_assoc]
    apply Net.add (.of ((real_err (compare_drift R h)).mono (by karith [hr.2])))
    unfold m
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Net.sum fun j _ => fray R (wingBrood j) (wingBill j) hr h hi
  rw [direct_wing,kip2_zero_right,KC.zero_re,mul_zero,sub_zero] at e
  rw [R.mass,mul_left_comm]
  exact e.down (by gcongr; exact earnings i hr qpos)

end

/-!
## Column estimates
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

variable [DispatchTheory] [AFTheory] [AFCutTheory]
  [Rotor] [FixtureTheory] [MomentTheory] [TubeTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}
variable [KGeom] [KSphCalc]

theorem grounded (L i j u v) :
    plank • kip2 u (afOrder L (X i) (X j) v) = quill L (wing i) (wing j) u v := by
  simp only [X_eq,order_k1,order_k2,kip2_real_right]
  rw [smul_smul plume,smul_smul,plank_sq]
  rfl

theorem outer_leak (L) {θ : Side → KC} (hθ : ∀ i, (θ i).abs = 1)
    (hu : ess u) (hv : ess v) (pu : Price 0 (knorm2 u)) (pv : Price 0 (knorm2 v))
    (perp : ∀ k, GoodK k → ∀ b v, Core v → kip2 (join θ k b v) u = 0) :
    High 0.05 (kip2 u (af L (pack θ) (pack θ) v)) := by
  have away (i) : Flown 0.91 i u := by
    intro Z h
    rw [← face]
    obtain ⟨_,_,d⟩ := h.near
    exact FixtureTheory.exclusion hθ hu perp h.offset d
  have c (i) : Price 0 (θ i) := by zprice [show Price 0 (θ i).abs by rw [hθ]; exact Price.one]
  rw [packed_order,show pack θ = bloom θ X from rfl,order12]
  simp only [kip2_sum_right,kip2_smul_right]
  refine ⟨0.06,by norm_num,.sum fun i _ => .sum fun j _ => ?_⟩
  have h := floated_outer (wingBill i) (wingBill j) (show Bill 0 u from ⟨hu.1,pu⟩)
    (show Bill 0 v from ⟨hv.1,pv⟩) (wingBrood i) (wingBrood j) hu.2 hv.2 (away i) L
  rw [← grounded,KC.smul_def] at h
  zprice [c i,c j,h,plank_price,p_bounds.2]

abbrev Fleet := Side → Rad

def brushIP (u x : Fleet) := ∑ i, kip2 (u i) (x i)

/-- Proxy dropping exchange, wide, and anti-linear responses. -/
def lee (r : ℝ) (L : K) (x : Fleet) (i : Side) : Rad :=
  direct L i (x i) -
    ∑ j, plank^2 • wide_order (mon (billow r i j)) (x i) (wing j) (wing j)

def exchangeTerm (L : K) (x u : Fleet) (i j : Side) :=
  quill L (wing i) (x j) (u i) (wing j)

/-! ## Scalar expansions -/

theorem kip_anti (L) (x u : Fleet) (i) :
    kip2 (u i) (anti L x i) =
      ∑ j, quill L (wing i) (wing j) (u i) (x j) := by
  simp only [anti,kip2_real_right,kip2_sum_right,Finset.smul_sum,grounded]

theorem kip_act (L) (x u : Fleet) (i) :
    kip2 (u i) (act L x i) =
      kip2 (u i) (direct L i (x i)) + ∑ j, exchangeTerm L x u i j := by
  rw [act,Finset.sum_add_distrib,← add_assoc,smul_add,kip2_add_right,direct,drift_eq,
    ← smul_add,kip2_real_right _ plank (∑ j, afOrder L (X i) (x j) (X j)),
    kip2_sum_right,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [X_eq,order_k1,order_k3,kip2_real_right]
  rw [smul_smul plume,smul_smul,plank_sq]; rfl

theorem kip_lee_cost (r L) (x : Fleet) (i) (hx : SoftZ (x i)) (hu : SoftZ u) :
    kip2 u (lee r L x i) =
      kip2 u (direct L i (x i)) - ∑ j, current (billow r i j) (x i) (wing j) u (wing j) := by
  rw [lee,kip2_sub_right,kip2_sum_right]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [kip2_real_right,current_box hx (wingBrood j).soft hu (wingBrood j).soft]; rfl

theorem kip_lee (r L) (x : Fleet) (i) (hx : SoftZ (x i)) (hu : SoftZ u) :
    kip2 u (lee r L x i) =
      kip2 u (drift L i (x i)) + ∑ j, haven (billow r i j) L (x i) (wing j) u (wing j) := by
  simp only [kip_lee_cost r L x i hx hu,direct_kip,haven,Finset.sum_sub_distrib,
    ← add_sub_assoc]

/-! ## Symmetry -/

theorem quill_swap (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (L) :
    quill L x y u v = quill L y x v u := by
  unfold quill; rw [afO_swap hx hy hu hv]

theorem quill_conj (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (L) :
    conj (quill L x y u v) = quill L u v x y := by
  simp only [quill,KC.smul_def,map_mul,KC.conj_ofK,afO_conj hx hy hu hv]

theorem direct_conj (hx : SoftZ x) (hu : SoftZ u) (L i) :
    conj (kip2 u (direct L i x)) = kip2 x (direct L i u) := by
  rw [direct_kip,direct_kip,map_add,kip2_conj_symm,← drift_kip,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => quill_conj hx (wingBrood j).soft hu (wingBrood j).soft L

theorem current_conj (hx : SoftZ x) (hy : SoftZ y) (hu : SoftZ u) (hv : SoftZ v) (t) :
    conj (current t x y u v) = current t u v x y := by
  rw [current_box hx hy hu hv,current_box hu hv hx hy]
  simp only [KC.smul_def,map_mul,KC.conj_ofK,
    (DispatchTheory.wideLaws (mon_pos t)).adj hx hy hu hv]

variable {f g : Fleet}

def Quiet (f : Fleet) : Prop := ∀ i, SoftZ (f i)

theorem anti_symm (hf : Quiet f) (hg : Quiet g) (L) :
    brushIP g (anti L f) = brushIP f (anti L g) := by
  simp only [brushIP,kip_anti]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    quill_swap (wingBrood i).soft (wingBrood j).soft (hg i) (hf j) L

theorem act_symm (hf : Quiet f) (hg : Quiet g) (L) :
    conj (brushIP g (act L f)) = brushIP f (act L g) := by
  simp only [brushIP,kip_act,Finset.sum_add_distrib,map_add,map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => direct_conj (hf i) (hg i) L i
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have a := (wingBrood i).soft
    have b := (wingBrood j).soft
    rw [exchangeTerm,quill_conj a (hf j) (hg i) b,quill_swap (hg i) b a (hf j)]
    rfl

theorem lee_symm (hf : Quiet f) (hg : Quiet g) (r L) :
    conj (brushIP g (lee r L f)) = brushIP f (lee r L g) := by
  rw [brushIP,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kip_lee_cost _ _ _ _ (hf i) (hg i),kip_lee_cost _ _ _ _ (hg i) (hf i),map_sub,
    direct_conj (hf i) (hg i),map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    current_conj (hf i) (wingBrood j).soft (hg i) (wingBrood j).soft _

/-! ## Bounds -/

structure Aloft (f : Fleet) : Prop where
  bird (i : Side) : Bird 0.95 i (f i)
  bill (i : Side) : Bill 0 (f i)

def Lofty (r : ℝ) (f : Fleet) : Prop := ∀ i, HighFly r i (f i)

theorem Aloft.quiet (h : Aloft f) : Quiet f := fun i => (h.bird i).soft

section
variable (hf : Aloft f) (hg : Aloft g)
include hf hg

theorem anti_bound (h : Price 0 L) : Price 0 (brushIP g (anti L f)) := by
  simp only [brushIP,kip_anti]
  exact .sum fun i _ => .sum fun j _ =>
    quill_price h (wingBrood i).toBird (wingBrood j).toBird
      (wingBill i) (wingBill j) (hg.bill i) (hf.bill j)

theorem act_bound (h : Price 0 L) : Price 0 (brushIP g (act L f)) := by
  simp only [brushIP,kip_act,direct_kip,exchangeTerm]
  refine .sum fun i _ => .add (.add (drift_price h (hf.bird i) (hf.bill i) (hg.bill i)) ?_) ?_
  · exact .sum fun j _ => quill_price h (hf.bird i) (wingBrood j).toBird
      (hf.bill i) (wingBill j) (hg.bill i) (wingBill j)
  · exact .sum fun j _ => quill_price h (wingBrood i).toBird (hf.bird j)
      (wingBill i) (hf.bill j) (hg.bill i) (wingBill j)

theorem lee_bound (h : Price 0 L) (r) : Price 0 (brushIP g (lee r L f)) := by
  refine Price.sum fun i _ => ?_
  rw [kip_lee _ _ _ _ (hf.quiet i) (hg.quiet i)]
  exact (drift_price h (hf.bird i) (hf.bill i) (hg.bill i)).add (.sum fun j _ =>
    haven_price h (hf.bird i) (wingBrood j).toBird
      (hf.bill i) (wingBill j) (hg.bill i) (wingBill j) _)

theorem anti_gain (hr : Height r) (hi : Lofty r f) (L) :
    Price (r/500) (brushIP g (anti L f)) := by
  rw [anti_symm hf.quiet hg.quiet]
  simp only [brushIP,kip_anti]
  exact .sum fun i _ => .sum fun j _ => floated_high (wingBill i) (wingBill j)
    (hf.bill i) (hg.bill j) (wingBrood i) (wingBrood j)
    (hf.bird i).rad.2 (hg.bird j).rad.2 hr (hi i) _

theorem anti_very (hi : Lofty 0.92 f) (L) :
    Price 2.06 (brushIP g (anti L f)) := by
  rw [anti_symm hf.quiet hg.quiet]
  simp only [brushIP,kip_anti]
  exact .sum fun i _ => .sum fun j _ => floated_outer (wingBill i) (wingBill j)
    (hf.bill i) (hg.bill j) (wingBrood i) (wingBrood j)
    (hf.bird i).rad.2 (hg.bird j).rad.2 ((hi i).flown (by norm_num)) _

theorem exchange_gain (hr : Height r) (hi : Lofty r f) (L i) :
    Price (r/500) (∑ j, exchangeTerm L f g i j) := by
  refine .sum fun j _ => ?_
  rw [exchangeTerm,quill_swap (wingBill i).soft (hf.quiet j) (hg.quiet i) (wingBill j).soft]
  exact exchange (hf.bill j) (wingBill i) (wingBill j) (hg.bill i) hr
    (hf.bird j) (wingBrood i) (hi j) (wingBrood j) (hg.bird i).rad.2 _

theorem lee_gain (hr : Height r) (hi : Lofty r f) (L) :
    Price (r/500) (brushIP g (act L f) - brushIP g (lee r L f)) := by
  rw [brushIP,brushIP,← Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  rw [kip_act,kip_lee_cost _ _ _ _ (hf.quiet i) (hg.quiet i),
    sub_sub_eq_add_sub,add_sub_right_comm,add_sub_cancel_left]
  exact (exchange_gain hf hg hr hi L i).add (.sum fun j _ =>
    wide_gain (hf.bill i) (wingBill j) (hg.bill i) (wingBill j)
      hr (hf.bird i) (wingBrood j) (fun _ => hi i) (hg.bird i).rad.2 (wingBrood j).rad.2)

end

theorem act_gap (hf : Aloft f) (hr : Height r) (hi : Lofty r f)
    (h : Price 0 L) {q : ℝ} (pos : 0 < q) :
    Net (r/500) ((brushIP f (act L f)).re + mon q * (brushIP f f).re) := by
  simp only [brushIP,kip_act,KC.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Net.sum fun i _ => ?_
  rw [(hf.bill i).int.kip2_self,KC.ofK_re,KC.add_re,add_right_comm]
  exact (revenue hr h (hf.bird i) (hf.bill i) (hi i) pos).add (.of
    (exchange_gain hf hf hr hi L i).re)

theorem lee_shine (hf : ∀ i, Bird s i (f i)) (hg : Quiet g) (hr : Height r)
    (n : brushIP g (lee r L f) ≠ 0) :
    ∃ i, Brush 0 (f i) (g i) := by
  obtain ⟨i,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  refine ⟨i,?_⟩
  rw [kip_lee _ _ _ _ (hf i).soft (hg i)] at n
  by_cases d : kip2 (g i) (drift L i (f i)) = 0
  · rw [d,zero_add] at n
    obtain ⟨j,_,n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact haven_still (hf i) (wingBrood j) (hg i) (wingBrood j) (hr.billow ..).le n
  exact drift_shine (hf i) (hg i) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan
