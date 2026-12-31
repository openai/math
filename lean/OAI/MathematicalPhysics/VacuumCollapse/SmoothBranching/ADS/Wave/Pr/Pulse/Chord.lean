module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse.Angle

/-!
# A chord of the half-cylinder

The scalar square of a column Maxwell system uses bare cylinder
frame derivatives and the conformal potential. We prove the
corresponding scalar wave representation from angular averages,
over a two-sided cone. At this stage both ends are kept: the cone
sees a jump in the normal derivative at reflection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI]
  [Collar.Theory] [KmanTheory] [KBridgeTheory] [ZoomTheory] [Zoom]

def Q {A : Type} [AddCommGroup A] [Module K A] [Prices A]
    (i : X4) (f : KV 4 → A) (y) := difZ f y ((Hyp.frame y).col i)

abbrev S {A : Type} [AddCommGroup A] [Module K A] [Prices A] (i : X3) :=
  Q (A:=A) i.succ

variable {p : ℝ} {y : KV 4}

theorem reg_frame (hp : 0 ≤ p) : RegularZ p Hyp.frame kTube :=
  (Road.deck_id hp).frame.mono subset_kThick

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A]
  [Arcs A] [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {f g : KV 4 → A}

theorem reg_Q (h : RegularZ p f kTube) (hp : 0 ≤ p) (i) :
    RegularZ p (Q i f) kTube :=
  RegularZ.difZ_self h (.pi fun j => (reg_frame hp).entry j i)

theorem Q_bracket (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : y ∈ kTube) (i j) :
    Q i (Q j f) y - Q j (Q i f) y =
      ∑ k, K.real (bracketE i j k) • Q k f y := by
  let g := f ∘ KESU.stereo
  have e : g ∘ KESU.unstereo = f := by simp [g, Function.comp_def, KESU.stereo_unstereo]
  have d (x) (hx : x ∈ kBall p y) (k) :
      kEderiv k g (KESU.unstereo x) = Q k f x := by
    rw [Hyp.kEderiv_unstereo _,e]
    · rfl
    · rw [e]
      exact ⟨p,h.thick.hol x ⟨_,m,hx⟩⟩
  have t (i j) : Q i (Q j f) y = kEderiv i (kEderiv j g) (KESU.unstereo y) := by
    have u : (kEderiv j g ∘ KESU.unstereo) =ᶠ[nhdsZ y] Q j f :=
      (show ∀ᶠ x in nhdsZ y, x ∈ kBall p y from disc_mem_nhdsZ _).mono fun x m => d x m _
    have w : HolAt (Q j f) y := ⟨p,(reg_Q h hp _).hol _ m⟩
    rw [Hyp.kEderiv_unstereo (w.congr u.symm), difZ_congr u]
    rfl
  rw [t,t,kEderiv_comm (f:=g) _ _ (((regularZ_stereo_iff hp).mpr h).smoothZ)
    (KESU.mapsTo_unstereo m)]
  simp_rw [d y mem_kBall]

theorem Q_time (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : y ∈ kTube) (i) :
    Q 0 (Q i f) y = Q i (Q 0 f) y := by
  rw [← sub_eq_zero, Q_bracket h hp m]
  simp [bracketE]

theorem S_comm (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : y ∈ kTube) (i : X3) :
    S i (S (i+1) f) y - S (i+1) (S i f) y = (-2:K) • S (i+2) f y := by
  have t : K.real 2 = 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num]
    simp; norm_num
  rw [Q_bracket h hp m]
  simp only [Fin.sum_univ_succ,bracketE,Fin.cases_succ,Fin.cases_zero]
  fin_cases i <;> simp +decide [eps3,cross3,S,t]

def Interior (x : KV 4) := x ∈ kTube ∧ z x ≠ 0

theorem dense_disk (d : y ∈ kTube) (p) : ∃ x ∈ disc p y, Interior x := by
  let u : K := mon (max p 0 + 1)
  have a : 0 < u := mon_pos _
  have b : u < 1 := by
    have c : High 0 u := by unfold u; zprice [le_max_right p 0]
    simpa [abs_of_pos a] using c.abs_lt (show Low 0 (1:K) by zprice [])
  have c : ((1-u) • ksp y) ⬝ᵥ ((1-u) • ksp y) < 1 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul,smul_eq_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left d (by nlinarith)).trans_lt (by nlinarith)
  refine ⟨ktx (y 0) ((1-u) • ksp y), ?_, ?_, ?_⟩
  · change High p (ktx _ _ - y)
    nth_rw 3 [← ktx_ksp y]
    rw [← ktx_sub, sub_self, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub]
    refine High.ktx .zero ?_
    have m : Price 0 (ksp y) := deck_price (subset_kThick d)
    unfold u
    zprice [m,le_max_left p 0]
  · change ksp (ktx _ _) ⬝ᵥ ksp (ktx _ _) ≤ 1
    rw [ksp_ktx]
    exact c.le
  · simpa [Ne,FG.z_eq_zero, show tail = @ksp _ 3 by rfl] using c.ne

theorem Interior.around (d : Interior y) : ∀ᶠ x in nhdsZ y, Interior x := by
  have h : HolAt z y := ⟨0,(Road.deck_id le_rfl).boundary.hol y (subset_kThick d.1)⟩
  have a : 0 < z y := lt_of_le_of_ne ((kTube_iff y).mp d.1) (Ne.symm d.2)
  obtain ⟨p,l⟩ := exists_low d.2
  filter_upwards [h.contAtZ.tendsto (disc_mem_nhdsZ p)] with x e
  change High p (z x - z y) at e
  have b := (abs_lt.mp (e.abs_lt l)).1
  rw [abs_of_pos a] at b
  have c : 0 < z x := by linarith
  exact ⟨(kTube_iff x).mpr c.le,c.ne'⟩

theorem extend_tube (h : RegularZ p f kTube) (k : RegularZ p g kTube)
    (e : ∀ x, Interior x → f x = g x)
    (m : y ∈ kTube) : f =ᶠ[nhdsZ y] g := by
  obtain ⟨x,t,d⟩ := dense_disk m p
  have w := (h.hol x d.1).eqOn_disc_of_eventuallyEq (k.hol x d.1) (d.around.mono e)
  rw [disc_eq t] at w
  exact w.eventuallyEq_of_mem (disc_mem_nhdsZ _)

/-- Spatially central scalar wave operator. -/
def bell (f : KV 4 → A) (y) :=
  Q 0 (Q 0 f) y - ∑ i, S i (S i f) y + f y

theorem reg_bell (h : RegularZ p f kTube) (hp : 0 ≤ p) :
    RegularZ p (bell f) kTube :=
  ((reg_Q (reg_Q h hp _) hp _).sub (.sum fun _ _ => reg_Q (reg_Q h hp _) hp _)).add h

/-- Record the derivative of a regular expression. -/
structure Tune (p : ℝ) (i : X4) (y : KV 4) (f : KV 4 → A) (b : A) : Prop where
  reg : RegularZ p f kTube
  derivative : HasDifZ f y ((Hyp.frame y).col i) b

namespace Tune
variable {i : X4} {b c : A}

theorem mk' (h : RegularZ p f kTube) (m : y ∈ kTube) (i) :
    Tune p i y f (Q i f y) :=
  ⟨h,(show HolAt f y from ⟨_,h.hol y m⟩).hasDifZ _⟩

theorem add (h : Tune p i y f b) (k : Tune p i y g c) :
    Tune p i y (fun x => f x + g x) (b+c) := ⟨h.reg.add k.reg,h.derivative.add k.derivative⟩

theorem sub (h : Tune p i y f b) (k : Tune p i y g c) :
    Tune p i y (fun x => f x - g x) (b-c) := ⟨h.reg.sub k.reg,h.derivative.sub k.derivative⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → KV 4 → A} {b : ι → A}
    (h : ∀ j, Tune p i y (f j) (b j)) :
    Tune p i y (fun x => ∑ j, f j x) (∑ j, b j) :=
  ⟨.sum (fun j _ => (h j).reg),.sum fun j _ => (h j).derivative⟩

theorem scale (h : Tune p i y f b) (a : K) :
    Tune p i y (fun x => a • f x) (a • b) :=
  ⟨.smul (.const a) h.reg,h.derivative.const_smul _⟩

theorem read (h : Tune p i y f b) : Q i f y = b := h.derivative.difZ

theorem matched (h : Tune p i y f b) (k : Tune p i y g c)
    (m : y ∈ kTube) (e : ∀ x ∈ kTube, f x = g x) : b = c := by
  rw [← h.read, ← k.read]
  exact difZ_congr (extend_tube h.reg k.reg (fun x d => e x d.1) m) _

end Tune

theorem sum_tri {B : Type} [AddCommMonoid B] (i : X3) (f : X3 → B) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  fin_cases i <;> simp [Fin.sum_univ_three] <;> abel

@[simp] theorem tri11 (i : X3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
@[simp] theorem tri12 (i : X3) : i + 1 + 2 = i := by fin_cases i <;> rfl
@[simp] theorem tri21 (i : X3) : i + 2 + 1 = i := by fin_cases i <;> rfl
@[simp] theorem tri22 (i : X3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

theorem bell_S (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : y ∈ kTube) (i : X3) :
    bell (S i f) y = S i (bell f) y := by
  have g j := reg_Q h hp j
  have d j k l := Tune.mk' (reg_Q (g l) hp k) m j
  have r := ((d i.succ 0 0).sub (Tune.sum fun j : X3 => d i.succ j.succ j.succ)).add
    (Tune.mk' h m _)
  have s (j k : X3) := ((d j.succ k.succ (k+1).succ).sub (d j.succ _ _)).matched
    ((Tune.mk' (g _) m _).scale _) m (fun x t => S_comm h hp t k)
  refine Eq.trans ?_ r.read.symm
  rw [S,bell,sum_tri i,sum_tri i,(d 0 0 i.succ).matched (d ..) m
    (fun x t => Q_time h hp t i.succ), Q_time (g _) hp m]
  have a := s (i+1) i
  have b := s (i+2) (i+2)
  have c := S_comm (g (i+1).succ) hp m i
  have e := S_comm (g (i+2).succ) hp m (i+2)
  simp only [tri21,tri22,S] at b c e ⊢
  linear_combination (norm := abel) a - b + c - e

end

/-! ## Track geometry -/

abbrev wall : K := K.pi / 2

def radius (r : K) := r.sin / (1 + r.cos)

section
variable {s r : K}

theorem span : (0:K) < wall := div_pos K.pi_pos (by norm_num)

theorem half_turn (h : r ∈ latitudes) : r ≤ K.pi :=
  h.2.trans K.pi_div_two_mem_Icc.2

theorem nat_sin (h : r ∈ latitudes) : 0 ≤ r.sin :=
  K.sin_nonneg_of_nonneg_of_le_pi h.1 (half_turn h)

theorem nat_cos (h : r ∈ latitudes) : 0 ≤ r.cos := by
  have a : (K.pi / 2 - r) ∈ latitudes :=
    ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  simpa [← K.cos_pi_div_two_sub] using nat_sin a

theorem den_pos (h : r ∈ latitudes) : 0 < 1 + r.cos := add_pos_of_pos_of_nonneg one_pos (nat_cos h)

theorem region (h : r ∈ latitudes) : radius r ∈ radiusSet :=
  ⟨div_nonneg (nat_sin h) (den_pos h).le, (div_le_one (den_pos h)).mpr
    ((le_abs_self _).trans (r.abs_sin_le_one.trans (le_add_of_nonneg_right (nat_cos h))))⟩

theorem polar_point (t r n) : polarTip t r n = point t (radius r) n := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp [polarTip,KESU.stereo,vecT,point,KSph.stereo, KSph.denom, KS3.val_polar,radius]
    fin_cases i <;> simp +decide [packQ,arr4,KSph.sign] <;> ring

theorem d_rad (m : r ∈ latitudes) :
    HasDifZ radius r 1 (1+r.cos)⁻¹ := by
  have a : HasDifZ (fun x => x) r 1 1 := .id
  have d := a.sin.div ((HasDifZ.const 1).add a.cos) (den_pos m).ne'
  refine (show (1+r.cos)⁻¹ = _ from ?_).symm ▸ d
  field_simp [(den_pos m).ne']
  linear_combination -r.sin_sq_add_cos_sq

theorem rad_sin (m : r ∈ latitudes) : radius r * (1+r.cos) = r.sin :=
  div_mul_cancel₀ _ (den_pos m).ne'

theorem rad_sq (m : r ∈ latitudes) : radius r ^ 2 = (1-r.cos)/(1+r.cos) := by
  unfold radius
  field_simp [(den_pos m).ne']
  linear_combination r.sin_sq_add_cos_sq

theorem factor_rad (m : r ∈ latitudes) (n : KS2) :
    Collar.factor (radius r • n.val) = 1+r.cos := by
  rw [Collar.factor,← krad_sq, krad_smul,KSph.krad_val,mul_one,sq_abs,
    div_eq_iff (by positivity),rad_sq m]
  field_simp [(den_pos m).ne']
  ring

theorem time_frame (x : KV 4) : (Hyp.frame x).col 0 = ktx 1 0 := by
  ext i; cases i using Fin.cases <;> simp [Hyp.frame, Collar.border,Collar.block, Collar.put]

theorem frame_ray (m : r ∈ latitudes) (t n) (i : X3) :
    (Hyp.frame (polarTip t r n)).col i.succ =
      (r.cos / (1+r.cos)) • Pi.single i.succ 1 +
      (n.val i * radius r ^ 2) • ktx 0 n.val +
      radius r • ktx 0 (kRframe i n) := by
  rw [Hyp.frame,Hyp.axes,z,polar_point,
    show tail (point t (radius r) n) = _ from ksp_ktx t _,factor_rad m]
  ext j
  cases j using Fin.cases with
  | zero => simp [Collar.border,Collar.block, Collar.put]
  | succ j =>
    have c : Hyp.crossMat (radius r • n.val) i j = radius r * kRframe i n j := by
      fin_cases i <;> fin_cases j <;>
        simp +decide [Hyp.crossMat, Collar.spin,kRframe,cross3]
    simp [Collar.border,Collar.block, Collar.put,Collar.nn, c, Matrix.vecMulVec_apply,
      Matrix.one_apply,Pi.single_apply,
      inv_smul_smul₀ (den_pos m).ne']
    split <;> ring

theorem unit_vec (n : KS2) : ∑ i, n.val i * n.val i = 1 := n.property

theorem n_turn (n : KS2) (i) : ∑ j, n.val j * kRframe j n i = 0 := by
  fin_cases i <;> simp +decide [Fin.sum_univ_three,kRframe,cross3] <;> ring

theorem n_frame (m : r ∈ latitudes) (t n) :
    (∑ i : X3, n.val i • (Hyp.frame (polarTip t r n)).col i.succ) =
      (1+r.cos)⁻¹ • ktx 0 n.val := by
  simp_rw [frame_ray m]
  ext j
  cases j using Fin.cases with
  | zero => simp [Finset.sum_apply]
  | succ j =>
    simp [Finset.sum_apply,Finset.sum_add_distrib,Pi.single_apply]
    rw [rad_sq m]
    have u := unit_vec n
    have v := n_turn n j
    rw [Fin.sum_univ_three] at u v; simp only [Fin.sum_univ_three]
    linear_combination ((1-r.cos)/(1+r.cos)*n.val j) * u + radius r * v

def path (t s r : K) := polarTip (t+s*r) r

theorem path_mem (m : r ∈ latitudes) (t s n) : path t s r n ∈ kTube := by
  rw [path, polar_point]
  exact point_mem (region m) _ _

@[simp] theorem center_path (t s n) : path t s 0 n = ktx t 0 := by
  simp [path,polar_point,point,radius]

theorem d_path (m : r ∈ latitudes) (t s n) :
    let y := path t s r n
    HasDifZ (fun a => path t s a n) r 1
      ((1+r.cos)⁻¹ • ktx 0 n.val + s • (Hyp.frame y).col 0) := by
  intro y
  simp_rw [time_frame,path,polar_point,point]
  rw [← ktx_smul, ← ktx_smul, ← ktx_add]
  simpa using d_ktx ((HasDifZ.const t).add ((HasDifZ.const s).mul (HasDifZ.id (x:=r) (v:=1))))
    ((d_rad m).smul (.const n.val))

variable {f : KV 4 → K}

def along (f : KV 4 → K) (t s r : K) (n : KS2) :=
  (1+r.cos)⁻¹ * dir f (path t s r n) n.val

theorem along_eq (h : RegularZ p f kTube) (m : r ∈ latitudes) (t s n) :
    along f t s r n = ∑ i, n.val i * S i f (path t s r n) := by
  have a := room h (path_mem m t s n)
  rw [along, ← smul_eq_mul, ← a.difZ_dir_smul, ← n_frame m (t+s*r), a.difZ_dir_sum]
  simp_rw [a.difZ_dir_smul]; rfl

theorem d_track (h : RegularZ p f kTube) (m : r ∈ latitudes) (t s n) :
    HasDifZ (fun a => f (path t s a n)) r 1
      (along f t s r n + s * Q 0 f (path t s r n)) := by
  have b := room h (path_mem m t s n)
  have d := (d_path m t s n).comp b
  rw [b.difZ_dir_add,b.difZ_dir_smul,b.difZ_dir_smul] at d
  exact d

theorem mute (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : r ∈ latitudes) (t s i) :
    Hush fun n =>
      let y := path t s r n
      r.sin * S i f y - n.val i * (r.sin * along f t s r n + 2*r.cos*f y) := by
  refine ((Hush.scale (radial_force h hp (region m) (t+s*r) i) r.cos).sub
    (Hush.scale (turn_mean h hp (region m) (t+s*r) i) (-r.sin))).by ?_
  intro n
  dsimp only [along,S,Q,path]
  rw [frame_ray m,polar_point]
  have b := room h (point_mem (region m) (t+s*r) n)
  simp only [dir,b.difZ_dir_add,b.difZ_dir_smul,op,part,smul_eq_mul]
  rw [show ktx 0 (radius r • kRframe i n) = radius r • ktx 0 (kRframe i n) by
        rw [← ktx_smul, mul_zero],b.difZ_dir_smul, smul_eq_mul]
  rw [rad_sq m]
  unfold radius
  ring

/-- An incoming derivative evaluated on an outgoing cone (and vice versa). -/
def pick (f : KV 4 → K) (t s r : K) (n : KS2) :=
  let y := path t s r n
  r.cos * f y + r.sin * ((∑ i, n.val i * S i f y) - s * Q 0 f y)

theorem hit (h : RegularZ p f kTube) (hp : 0 ≤ p) (hs : Sign s)
    (m : r ∈ latitudes) (t) :
    mean (fun n => difZ (fun a => pick f t s a n) r 1) =
      mean (fun n => -(r.sin * bell f (path t s r n))) := by
  rw [mean,mean, ← sub_eq_zero, ← integralZ_sub]
  have a i := reg_Q h hp i
  refine ((Hush.sum fun i => mute (a i.succ) hp m t s i).scale (-1)).by ?_
  intro n
  have e : HasDifZ (fun a => a) r 1 1 := .id
  have d : HasDifZ (fun a => pick f t s a n) r 1 _ :=
    (e.cos.mul (d_track h m t s n)).add (e.sin.mul
      ((HasDifZ.sum (s:=Finset.univ) (fun (i : X3) _ =>
        (HasDifZ.const (n.val i)).mul (d_track (a i.succ) m t s n))).sub
        ((HasDifZ.const s).mul (d_track (a 0) m t s n))))
  rw [d.difZ,along_eq h m,along_eq (a 0) m]
  simp only [bell,S, Q_time h hp (path_mem m t s n)]
  simp only [Fin.sum_univ_three,mul_one,zero_mul,zero_add]
  repeat rw [Fin.sum_univ_three]
  have l : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  linear_combination -r.sin * Q 0 (Q 0 f) (path t s r n) * l

theorem den_price (m : r ∈ latitudes) : ExactPrice 0 (1+r.cos) := by
  have b : Low 0 (1+r.cos) :=
    fun ⟨_,h,d⟩ => (show Low 0 (1:K) by zprice [])
      ⟨_,h,d.of_le one_pos.le (le_add_of_nonneg_right (nat_cos m))⟩
  zprice [b]

theorem den_thick (m : r ∈ latitudes) {x : K} (d : High 0 (x-r)) :
    ExactPrice 0 (1+x.cos) := by
  obtain ⟨q,h,f⟩ := d
  rw [← sub_add_cancel x.cos r.cos, add_left_comm]
  zprice [den_price m,h,f.cos_sub]

theorem reg_rad : RegularZ 0 radius latitudes :=
  (regularZ_sin.mono (Set.subset_univ _)).div
    ((RegularZ.const 1).add (regularZ_cos.mono (Set.subset_univ _)))
    fun _ ⟨_,m,d⟩ => den_thick m d

theorem radius_diff (hp : 0 ≤ p) (m : r ∈ latitudes) {x : K} (d : High p (x-r)) :
    High p (radius x - radius r) := by
  have a := den_price m
  have b := den_thick m (d.mono hp)
  rw [radius,radius,
    show x.sin / _ - r.sin / _ =
      (x.sin - r.sin - (x.cos-r.cos) * r.sin / (1+r.cos)) / (1+x.cos) by
        field_simp [a.ne_zero,b.ne_zero]; ring]
  obtain ⟨q,h,f⟩ := d
  zprice [a,b,f.sin_sub,f.cos_sub,h]

abbrev bearings := latitudes ×ˢ (Set.univ : Set KS2)

theorem reg_bearing {A R : Type} [Arcs A] [Reps A R] {f : K → A}
    (h : RegularZ 0 f latitudes) (hp : 0 ≤ p) :
    RegularZ p (fun x : K × KS2 => f x.1) bearings :=
  (h.weaken hp).comp RegularZ.id'.fst (fun _ m => m.1) fun _ _ _ e => (mem_kBall_prod.mp e).1

theorem reg_track {A R : Type} [Arcs A] [Reps A R] {f : KV 4 → A}
    (h : RegularZ p f kTube) (hp : 0 ≤ p) (hs : Sign s) (t) :
    RegularZ p (fun x : K × KS2 => f (path t s x.1 x.2)) bearings := by
  refine h.comp ?_ (fun _ m => path_mem m.1 _ _ _) ?_
  · simp_rw [path,polar_point]
    exact reg_ktx (.add (.const t) (.mul (.const s) RegularZ.id'.fst))
      (.smul (reg_bearing reg_rad hp) (reg_direction hp _))
  · intro x m y e
    obtain ⟨a,b⟩ := mem_kBall_prod.mp e
    change High p (_ - _)
    simp only [path,polar_point,point]
    rw [← ktx_sub, add_sub_add_left_eq_sub,
      ← mul_sub, ← sub_add_sub_cancel _ (radius x.1 • y.2.val) (radius x.1 • x.2.val),
      ← sub_smul, ← smul_sub]
    change High p (y.1-x.1) at a
    change High p (y.2.val-x.2.val) at b
    refine High.ktx ?_ ?_
    · rcases hs with rfl|rfl <;> zprice [a]
    · zprice [radius_diff hp m.1 a,p_r (region m.1),exactPrice_ksph_val y.2,b]

theorem reg_pick (h : RegularZ p f kTube) (hp : 0 ≤ p) (hs : Sign s) (t) :
    RegularZ p (Function.uncurry (pick f t s)) bearings :=
  let d i := reg_track (reg_Q h hp i) hp hs t
  ((reg_bearing (regularZ_cos.mono (Set.subset_univ _)) hp).mul
    (reg_track h hp hs t)).add
      ((reg_bearing (regularZ_sin.mono (Set.subset_univ _)) hp).mul
        ((RegularZ.sum fun _ _ => ((reg_direction hp _).apply _).mul (d _)).sub
          ((RegularZ.const s).mul (d 0))))

def halfChord (B : KV 4 → K) (t s : K) :=
  ∫ᶻ r in 0..wall, mean fun n => r.sin * B (path t s r n)

theorem pick_read (h : RegularZ p f kTube) (hp : 0 ≤ p) (hs : Sign s) (t) :
    halfChord (bell f) t s + mean (pick f t s wall) = f (ktx t 0) := by
  have a := ((reg_bearing (regularZ_sin.mono (Set.subset_univ _)) hp).mul
    (reg_track (reg_bell h hp) hp hs t)).neg
  have b := mean_primitive span.le (reg_pick h hp hs t)
    (g:=fun r => mean fun n => -(r.sin * bell f (path t s r n)))
    (.integralZ_finite a.liftsOn)
    (fun r m => hit h hp hs (Set.Ioo_subset_Icc_self m) t)
  have c : mean (pick f t s 0) = f (ktx t 0) := by unfold mean pick; simp [integralZ_const]
  rw [c] at b
  simp only [mean, integralZ_neg] at b
  unfold halfChord mean
  linarith

/-! ## Facing walls -/

def east (t : K) (n : KS2) := ktx (t+wall) n.val
def west (t : K) (n : KS2) := ktx (t-wall) (-n.val)

theorem end_path (t s n) : path t s wall n = ktx (t+s*wall) n.val := by
  simp [path,polar_point,wall,point,radius]

@[simp] theorem end_east (t n) : path t 1 wall n = east t n := by
  simp [end_path,east]

@[simp] theorem end_west (t n) : path t (-1) wall (-n) = west t n := by
  simp [end_path,west,sub_eq_add_neg]; rfl

theorem rim : wall ∈ latitudes := ⟨span.le, le_rfl⟩

theorem east_mem (t n) : east t n ∈ kTube := by rw [← end_east]; exact path_mem rim ..

theorem west_mem (t n) : west t n ∈ kTube := by rw [← end_west]; exact path_mem rim ..

theorem rim_frame (t) (n : KS2) (i : X3) :
    (Hyp.frame (ktx t n.val)).col i.succ =
      n.val i • ktx 0 n.val + ktx 0 (kRframe i n) := by
  simpa [polar_point,point,radius,wall] using frame_ray rim t n i

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A]
  [Arcs A] [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  {v : KV 4 → A}

def jump (v : KV 4 → A) (t n) := v (east t n) - v (west t n)

def Matches (v : KV 4 → A) : Prop := ∀ t n, v (east t n) = v (west t n)

def strain (v : KV 4 → A) (t : K) (n : KS2) :=
  difZ v (east t n) (ktx 0 n.val) - difZ v (west t n) (ktx 0 n.val)

theorem q0_matches (h : RegularZ p v kTube) (m : Matches v) : Matches (Q 0 v) := by
  intro t n
  have d : HasDifZ (fun x => x) t 1 1 := .id
  have e : HasDifZ (fun x => east x n) t 1 (ktx 1 0) := by
    simpa using! d_ktx (d.add (.const wall)) (.const n.val)
  have w : HasDifZ (fun x => west x n) t 1 (ktx 1 0) := by
    simpa using! d_ktx (d.sub (.const wall)) (.const (-n.val))
  have b (x) (t : x ∈ kTube) : HolAt v x := ⟨_,h.hol x t⟩
  rw [Q,time_frame,Q,time_frame,← (e.comp (b _ (east_mem ..))).difZ,
    ← (w.comp (b _ (west_mem ..))).difZ]
  exact difZ_congr (Eventually.of_forall fun _ => m _ n) _

theorem jump_S (h : RegularZ p v kTube) (m : Matches v) (t n i) :
    jump (S i v) t n = n.val i • strain v t n := by
  have a (n) : HolAt v (east t n) := ⟨_,h.hol _ (east_mem ..)⟩
  have b (n) : HolAt v (west t n) := ⟨_,h.hol _ (west_mem ..)⟩
  have d := pivot (x:=n.val) (v:=kRframe i n) (by rw [KSph.krad_val]; norm_num)
    (dot_kcross3_right _ _)
  rw [KSph.krad_val,inv_one,one_smul] at d
  have e : difZ v (east t n) (ktx 0 (kRframe i n)) =
      difZ v (west t n) (ktx 0 (-kRframe i n)) := by
    have x := ((d_ktx (.const (t+wall)) d).comp (a _)).difZ
    have y := ((d_ktx (.const (t-wall)) d.neg).comp (b _)).difZ
    rw [KSph.toSph_val_self] at x y
    exact x.symm.trans ((difZ_congr (Eventually.of_forall fun _ => m t _) _).trans y)
  have w : (Hyp.frame (west t n)).col i.succ =
      n.val i • ktx 0 n.val + ktx 0 (-kRframe i n) := by
    refine (rim_frame (t-wall) (-n) i).trans ?_
    have c : kRframe i (-n) = -kRframe i n := by
      ext j
      fin_cases j <;> simp [kRframe,show (-n).val = -n.val from rfl,cross3] <;> ring
    rw [c,show (-n).val = -n.val from rfl,
      show ktx 0 (-n.val) = -ktx 0 n.val by
        ext j; cases j using Fin.cases <;> simp]
    simp
  unfold jump S Q strain
  rw [w, show (Hyp.frame (east t n)).col i.succ = _ from rim_frame _ n i,
    (a n).difZ_dir_add,(a n).difZ_dir_smul,(b n).difZ_dir_add,(b n).difZ_dir_smul,
    e,add_sub_add_right_eq_sub,smul_sub]

end

/-- Duhamel functional with specified normal derivative strain. -/
def chord (t : K) (B : KV 4 → K) (D : KS2 → K) :=
  (halfChord B t 1 + halfChord B t (-1) + mean D) / 2

theorem chord_read (h : RegularZ p f kTube) (hp : 0 ≤ p) (m : Matches f) (t) :
    chord t (bell f) (strain f t) = f (ktx t 0) := by
  have l : Lifts (pick f t (-1) wall) :=
    (reg_pick h hp (.inr rfl) t).liftsOn.comp (.pair (.const wall) .id) fun _ _ => ⟨rim,trivial⟩
  have e : mean (strain f t) = mean (pick f t 1 wall) + mean (pick f t (-1) wall) := by
    rw [mean,mean,mean,← mean_neg l, ← integralZ_add]
    refine congrArg (integralZ kProb2) (funext fun n => ?_)
    have a (i) : S i f (east t n) = n.val i * strain f t n + S i f (west t n) :=
      sub_eq_iff_eq_add.mp (jump_S h m t n i)
    simp only [pick,end_east,end_west,q0_matches h m t n,a,
      show (-n).val = -n.val from rfl, Pi.neg_apply]
    rw [show K.sin wall = 1 from K.sin_pi_div_two, show K.cos wall = 0 from K.cos_pi_div_two,
      Fin.sum_univ_three,Fin.sum_univ_three]
    have u := unit_vec n
    rw [Fin.sum_univ_three] at u
    linear_combination -strain f t n * u
  rw [chord,e]
  linear_combination pick_read h hp (.inl rfl) t / 2 + pick_read h hp (.inr rfl) t / 2

def shine : KC →ₗ[K] K where
  toFun := KC.re
  map_add' := by simp
  map_smul' := by simp

abbrev Scalar := KV 4 → KC

variable {v : Scalar}

theorem real_dif (h : RegularZ p v kTube) (m : y ∈ kTube) (d) :
    difZ (fun x => (v x).re) y d = (difZ v y d).re :=
  let a : HolAt v y := ⟨_,h.hol _ m⟩
  ((a.hasDifZ d).linear shine).difZ

theorem real_QQ (h : RegularZ p v kTube) (hp : 0 ≤ p) (m : y ∈ kTube) (i j) :
    Q i (Q j (fun x => (v x).re)) y = (Q i (Q j v) y).re :=
  (difZ_congr (extend_tube (reg_Q h.re hp j) (reg_Q h hp j).re
    (fun _ e => real_dif h e.1 _) m) _).trans (real_dif (reg_Q h hp j) m _)

theorem box_lat : (boxZ 0 wall).set = latitudes := by rw [boxZ_set_k]; exact Set.uIcc_of_le span.le

theorem chord_real (h : RegularZ p v kTube) (hp : 0 ≤ p) (m : Matches v)
    {t} {B : KV 4 → K} {D : KS2 → K}
    (b : ∀ x ∈ kTube, B x = (bell v x).re) (d : ∀ n, D n = (strain v t n).re) :
    chord t B D = (v (ktx t 0)).re := by
  have r := chord_read h.re hp (fun t n => congrArg KC.re (m t n)) t
  have c : D = strain (fun x => (v x).re) t := by
    ext n
    rw [d,strain,strain,real_dif h (east_mem ..),real_dif h (west_mem ..)]
    simp
  have e s : halfChord B t s = halfChord (bell fun x => (v x).re) t s := by
    apply integralZ_congr
    rw [box_lat]
    intro x u
    refine integralZ_congr fun n _ => ?_
    have a := path_mem u t s n
    simp [b _ a,bell,S,real_QQ h hp a, Fin.sum_univ_three]
  rw [← r,c,chord,e,e]
  rfl

/-! ## Driven Maxwell column

We twist the field so the two wall values match. This entails the
zeroth order term in the driven system. Our charge combines scalar
divergence source and vector curl source.

Two shortcuts streamline wave representation:
* For a matched field the normal derivative strain on the facing
  walls is read off from the charge. This applies in succession to
  spatial derivatives as long as the charges match.
* The operator producing the scalar wave source uses the other
  Maxwell factor, including a gradient term on the divergence
  source. This makes the flat ribbon calculation particularly simple.
-/

abbrev Column := X3 → Scalar

def spinCurl (v : Column) (i) (x) :=
  S (i+1) (v (i+2)) x - S (i+2) (v (i+1)) x

def density (v : Column) (x) := ∑ i, S i (v i) x

def charge (v : Column) (i) (x) :=
  Q 0 (v i) x + KC.I * (spinCurl v i x + v i x)

def force (d : Scalar) (c : Column) (i) (x) :=
  Q 0 (c i) x - KC.I * (spinCurl c i x + c i x) - S i d x

theorem Tune.imag {i b} (h : Tune p i y v b) :
    Tune p i y (fun x => KC.I * v x) (KC.I * b) :=
  ⟨(RegularZ.const _).mul h.reg,by
    simpa using! (HasDifZ.const KC.I).mul h.derivative⟩

structure Radio (p : ℝ) (v : Column) (d : Scalar) (c : Column) : Prop where
  cost : 0 ≤ p
  carrier (i) : RegularZ p (v i) kTube
  reg_d : RegularZ p d kTube
  reg_c (i) : RegularZ p (c i) kTube
  matched (i) : Matches (v i)
  density_eq (x) (m : x ∈ kTube) : d x = density v x
  charge_eq (x) (m : x ∈ kTube) (i) : c i x = charge v i x
  md : Matches d
  mc (i) : Matches (c i)
  dmd (j) : Matches (S j d)
  dmc (j i) : Matches (S j (c i))

theorem reg_force {d : Scalar} {c : Column}
    (b : RegularZ p d kTube) (a : ∀ i, RegularZ p (c i) kTube) (hp : 0 ≤ p) (i) :
    RegularZ p (force d c i) kTube :=
  ((reg_Q (a _) hp _).sub
    ((RegularZ.const _).mul (((reg_Q (a _) hp _).sub (reg_Q (a _) hp _)).add (a _)))).sub
    (reg_Q b hp _)

end

namespace Radio
variable {v : Column} {d : Scalar} {c : Column} (r : Radio p v d c)
include r

theorem edge (j i) : RegularZ p (Q j (v i)) kTube := reg_Q (r.carrier _) r.cost _

theorem wave (m : y ∈ kTube) (i) : bell (v i) y = force d c i y := by
  have a j k l := Tune.mk' (r.edge k l) m j
  have dc j i := (Tune.mk' (r.reg_c i) m j).matched
    ((a _ _ _).add (((a _ _ _).sub (a _ _ _)).add (Tune.mk' (r.carrier _) m _)).imag)
    m (fun x m => r.charge_eq x m i)
  have dd := (Tune.mk' r.reg_d m i.succ).matched
    (Tune.sum fun k : X3 => a i.succ k.succ k) m r.density_eq
  have b := S_comm (r.carrier (i+1)) r.cost m i
  have e := S_comm (r.carrier (i+2)) r.cost m (i+2)
  simp only [force,spinCurl,S,dc,dd,r.charge_eq y m,charge,bell,sum_tri i,
    show ∀ k j, Q 0 (Q j (v k)) y = _ from fun k j => Q_time (r.carrier k) r.cost m j]
  simp only [tri11,tri12,tri21,tri22]
  simp only [S,tri21,tri22,Algebra.smul_def,map_neg,map_ofNat] at b e
  linear_combination (norm := ring_nf) b - e
  rw [KC.I_sq]
  ring

end Radio

/-- Linearity on the regular carrier space. -/
structure Receiver (p : ℝ) (F : Scalar → KC) : Prop where
  respects {v w} : (∀ x ∈ kTube, v x = w x) →
    RegularZ p v kTube → RegularZ p w kTube → F v = F w
  add {v w} : RegularZ p v kTube → RegularZ p w kTube →
    F (fun x => v x + w x) = F v + F w
  scale {v} : RegularZ p v kTube → ∀ b, F (fun x => b * v x) = b * F v

section
variable {F : Scalar → KC} {v w : Scalar} {t : K} {n : KS2}

theorem Receiver.jump (t n) : Receiver p (fun v => Pulse.jump v t n) where
  respects e _ _ := by rw [Pulse.jump,Pulse.jump,e _ (east_mem ..),e _ (west_mem ..)]
  add _ _ := by unfold Pulse.jump; ring
  scale _ _ := by unfold Pulse.jump; ring

theorem Receiver.step (h : Receiver p F) (hp : 0 ≤ p) (i) :
    Receiver p (fun v => F (Q i v)) where
  respects e a b :=
    h.respects (fun _ m => ((Tune.mk' a m _).matched (Tune.mk' b m _) m e))
      (reg_Q a hp _) (reg_Q b hp _)
  add a b := by
    rw [← h.add (reg_Q a hp _) (reg_Q b hp _)]
    exact h.respects (fun _ m => ((Tune.mk' a m _).add (Tune.mk' b m _)).read)
      (reg_Q (a.add b) hp _) ((reg_Q a hp _).add (reg_Q b hp _))
  scale a b := by
    rw [← h.scale (reg_Q a hp _)]
    refine h.respects (fun x m => ?_) (reg_Q ((RegularZ.const b).mul a) hp _)
      ((RegularZ.const b).mul (reg_Q a hp _))
    simpa [Q] using! ((HasDifZ.const b).mul (Tune.mk' a m i).derivative).difZ

/-- Relation exported at a receiver. -/
structure Heard (p : ℝ) (F : Scalar → KC) (v : Scalar) (c : KC) : Prop where
  reg : RegularZ p v kTube
  value : F v = c

variable {b c : KC}

theorem Heard.add (r : Receiver p F) (h : Heard p F v b) (k : Heard p F w c) :
    Heard p F (fun x => v x + w x) (b+c) :=
  ⟨h.reg.add k.reg,by rw [r.add h.reg k.reg,h.value,k.value]⟩

theorem Heard.scale (r : Receiver p F) (h : Heard p F v b) (c) :
    Heard p F (fun x => c * v x) (c*b) :=
  ⟨(RegularZ.const _).mul h.reg,by rw [r.scale h.reg,h.value]⟩

theorem Heard.sub (r : Receiver p F) (h : Heard p F v b) (k : Heard p F w c) :
    Heard p F (fun x => v x - w x) (b-c) := by
  simpa [sub_eq_add_neg] using h.add r (k.scale r (-1))

theorem Heard.transfer (r : Receiver p F) (h : Heard p F v b) (k : RegularZ p w kTube)
    (e : ∀ x ∈ kTube, w x = v x) : F w = b :=
  (r.respects e k h.reg).trans h.value

theorem Receiver.swap (r : Receiver p F) (hp : 0 ≤ p) (h : RegularZ p v kTube)
    (e : ∀ i, F (Q i v) = 0) (i j) : F (Q i (Q j v)) = F (Q j (Q i v)) := by
  let b l := algebraMap K KC (K.real (bracketE i j l))
  have a l : Heard p F (Q l v) 0 := ⟨reg_Q h hp _,e _⟩
  have s : Heard p F (fun x => ∑ l, b l * Q l v x) (∑ l, b l * 0) := by
    simp only [Fin.sum_univ_four]
    exact (((a _).scale r _).add r ((a _).scale r _) |>.add r ((a _).scale r _)).add r
      ((a _).scale r _)
  have d u w : Heard p F (Q u (Q w v)) (F (Q u (Q w v))) :=
    ⟨reg_Q (a _).reg hp _,rfl⟩
  rw [← sub_eq_zero, ← ((d ..).sub r (d ..)).value,
    s.transfer r (((d ..).reg).sub (d ..).reg)
      (fun x m => by simp only [Q_bracket h hp m,Algebra.smul_def,b])]
  simp

theorem Matches.silent (h : Matches v) (t n) : jump v t n = 0 :=
  sub_eq_zero.mpr (h t n)

end

def needle (n : KS2) (i : X3) := algebraMap K KC (n.val i)

def pull (n : KS2) (d : KC) (c : X3 → KC) (i) :=
  needle n i * d + KC.I * (needle n (i+1) * c (i+2) - needle n (i+2) * c (i+1))

namespace Radio
variable {v : Column} {d : Scalar} {c : Column} (r : Radio p v d c)
include r

/-- Read strain when the jump at one derivative of a matched
field can be detected by a linear receiver applied to the
derivatives of our original field. -/
theorem sense {t n} {g : Column} {F : Scalar → KC}
    (a : Receiver p F) (h : ∀ i, RegularZ p (g i) kTube)
    (m : ∀ i, Matches (g i))
    (e : ∀ i, F (v i) = 0)
    (j : ∀ i k, F (Q k (v i)) = jump (Q k (g i)) t n)
    (i) : strain (g i) t n = pull n (F d) (fun l => F (c l)) i := by
  let σ i := strain (g i) t n
  have edge k i : Heard p F (S k (v i)) (needle n k * σ i) := by
    refine ⟨r.edge _ _, (j i k.succ).trans ?_⟩
    exact (jump_S (h i) (m i) t n k).trans (Algebra.smul_def ..)
  have u i : Heard p F (Q 0 (v i)) 0 :=
    ⟨r.edge _ _,(j ..).trans ((q0_matches (h i) (m i)).silent ..)⟩
  have z i : Heard p F (v i) 0 := ⟨r.carrier _,e _⟩
  have dd : F d = ∑ k, needle n k * σ k := by
    refine Heard.transfer a ?_ r.reg_d r.density_eq
    unfold density
    simp only [Fin.sum_univ_three]
    exact ((edge ..).add a (edge ..)).add a (edge ..)
  have cc i := ((u i).add a ((((edge ..).sub a (edge ..)).add a (z i)).scale a KC.I)).transfer a
    (r.reg_c i) (fun x m => r.charge_eq x m i)
  have b : ∑ k, needle n k * needle n k = 1 := by
    simp_rw [needle, ← map_mul, ← map_sum]
    rw [unit_vec,map_one]
  change σ i = _
  rw [sum_tri i] at b dd
  simp only [pull,dd,cc,tri11,tri12,tri21,tri22]
  linear_combination (norm := ring_nf) -σ i * b
  rw [KC.I_sq]; ring

theorem soft (t n i) : strain (v i) t n = 0 := by
  rw [r.sense (Receiver.jump t n) r.carrier r.matched (fun i => (r.matched i).silent ..)
    (fun _ _ => rfl)]
  simp [pull,r.md.silent, show ∀ i, jump (c i) t n = 0 from fun i => (r.mc i).silent ..]

omit r in
theorem match_q {w : Scalar} (h : RegularZ p w kTube) (m : Matches w)
    (z : ∀ t n, strain w t n = 0) (j) : Matches (Q j w) := by
  cases j using Fin.cases with
  | zero => exact q0_matches h m
  | succ j =>
    intro t n
    rw [← sub_eq_zero, ← jump,jump_S h m,z,smul_zero]

theorem match_first (j i) : Matches (Q j (v i)) :=
  match_q (r.carrier _) (r.matched _) (fun _ _ => r.soft ..) _

omit r in
theorem match_all {w : Scalar} (h : RegularZ p w kTube) (m : Matches w)
    (s : ∀ i, Matches (S i w)) (j) : Matches (Q j w) :=
  Fin.cases (motive:=fun j => Matches (Q j w)) (q0_matches h m) s j

theorem soft_first (t n j i) : strain (Q j (v i)) t n = 0 := by
  have J := Receiver.jump (p:=p) t n
  have z j i := (r.match_first j i).silent t n
  have a := r.sense (J.step r.cost j) (r.edge j) (r.match_first j) (z j)
    (t:=t) (n:=n)
    (fun i k => J.swap r.cost (r.carrier i) (fun k => z k i) j k) i
  have h i := (match_all (r.reg_c i) (r.mc i) (fun k => r.dmc k i) j).silent t n
  simpa [pull,h,(match_all r.reg_d r.md r.dmd j).silent] using a

theorem match_second (j k i) : Matches (Q j (Q k (v i))) :=
  match_q (r.edge _ _) (r.match_first _ _) (fun _ _ => r.soft_first ..) _

theorem hard (t n j k i) : strain (Q j (Q k (v i))) t n =
    pull n (jump (Q j (Q k d)) t n) (fun l => jump (Q j (Q k (c l))) t n) i := by
  have J := Receiver.jump (p:=p) t n
  have F := J.step r.cost j
  have z j k i := (r.match_second j k i).silent t n
  refine r.sense (F.step r.cost k) (fun _ => reg_Q (r.edge _ _) r.cost _) (r.match_second j k)
    (z j k) (fun i l => ?_) i
  exact (F.swap r.cost (r.carrier i) (fun l => z j l i) k l).trans
    (J.swap r.cost (r.edge k i) (fun l => z l k i) j l)

theorem ring (t i) :
    chord t (fun x => (force d c i x).re) 0 = (v i (ktx t 0)).re :=
  chord_real (r.carrier _) r.cost (r.matched _) (fun _ m => by rw [r.wave m])
    fun n => by simp [r.soft]

theorem bell_s (k i) (m : y ∈ kTube) :
    bell (S k (v i)) y = S k (force d c i) y := by
  rw [bell_S (r.carrier _) r.cost m]
  exact (Tune.mk' (reg_bell (r.carrier i) r.cost) m _).matched
    (Tune.mk' (reg_force r.reg_d r.reg_c r.cost _) m _) m (fun _ m => r.wave m i)

theorem bell_ss (j k i) (m : y ∈ kTube) :
    bell (S j (S k (v i))) y = S j (S k (force d c i)) y := by
  rw [bell_S (r.edge k.succ i) r.cost m]
  exact (Tune.mk' (reg_bell (r.edge _ _) r.cost) m _).matched
    (Tune.mk' (reg_Q (reg_force r.reg_d r.reg_c r.cost _) r.cost _) m _) m
      (fun _ m => r.bell_s k i m)

theorem ring_twice (t j k i) :
    chord t (fun x => (S j (S k (force d c i)) x).re)
      (fun n => (pull n (jump (S j (S k d)) t n) (fun l => jump (S j (S k (c l))) t n) i).re) =
    (S j (S k (v i)) (ktx t 0)).re :=
  chord_real (reg_Q (r.edge _ _) r.cost _) r.cost (r.match_second _ _ _)
    (fun _ m => by rw [r.bell_ss j k i m]) fun _ => congrArg KC.re (r.hard ..).symm

end Radio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Pulse
