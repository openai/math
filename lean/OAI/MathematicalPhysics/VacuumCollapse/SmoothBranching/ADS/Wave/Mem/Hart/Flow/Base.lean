module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow.API

/-!
# Active branch

Reflecting, ADS §hmem. Implement the continuation step for the active
species. Canonical frame from averaging in longitude. We compare outputs
by lifting along a segment and preventing escape from a chart.

Define `branch` (fill in the satellite from Static). Still focusing
on the active problem here. Also stress and perturbation consequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

open scoped OClear ZoomCalc.KGrow

variable [Zoom]

variable [Engine]

-- We carry the Engine assumption through the analysis for convenience,
-- including some elementary lemmas.

set_option linter.unusedSectionVars false

variable {primary : Bool} {p q : Pairing} {c : Parameters} {i : Species} {δ : K}
variable {α R : Type} [Reps α R] {s : Set α}

/-! ## The averaged chamber -/

def base (primary : Bool) (p : Pairing) : Pairing where
  R := p.R
  f i _ := if i ∈ present primary then integralZ circleZ (p.f i) else 0
  m i _ := if i ∈ active primary then integralZ circleZ (p.m i) else 0

theorem base_f (p : Pairing) (hi : i ∈ present primary) (ψ) :
    (base primary p).f i ψ = integralZ circleZ (p.f i) := ite_eq_left hi

theorem base_m (p : Pairing) (hi : i ∈ active primary) (ψ) :
    (base primary p).m i ψ = integralZ circleZ (p.m i) := ite_eq_left hi

theorem base_uniform (primary p) : (base primary p).Uniform primary where
  freq _ _ _ := rfl
  mass _ _ _ := rfl

theorem base_spun (h : p.Uniform primary) : Spun primary 0 (base primary p) p where
  radius := rfl
  mass {i} hi ψ := by
    rw [base_m _ hi, show p.m i = fun _ => p.m i 0 from funext (h.mass i hi), circleZ_const]
  freq {i} hi ψ := by
    have m := present_of_active hi
    rw [base_f _ m, show p.f i = fun _ => p.f i 0 from funext (h.freq i m), circleZ_const]

theorem base_shift (h : p.Sound primary) (t : K) :
    base primary (p.shift t) = base primary p := by
  unfold base Pairing.shift
  congr 1
  · funext i ψ
    split
    · exact circleZ_translate t (h.mass ‹_›).periodic (h.mass ‹_›).lifts
    · rfl
  · funext i ψ
    split
    · exact circleZ_translate t (h.freq ‹_›).periodic (h.freq ‹_›).lifts
    · rfl

theorem base_doublet (R F G) :
    base true (.doublet R F G) = .doublet R F G := by
  simp only [base, Pairing.doublet, circleZ_const]
  congr 1
  · funext i ψ
    split <;> rfl
  · funext i ψ
    cases i <;> simp [present, active]

theorem circle_range {f : K → K} {x y} (l : Lifts f)
    (r : ∀ t, x ≤ f t ∧ f t ≤ y) :
    x ≤ integralZ circleZ f ∧ integralZ circleZ f ≤ y := by
  rw [← circleZ_const x, ← circleZ_const y]
  exact ⟨integralZ_mono (circle_int (.const _)) (circle_int l) fun t _ => (r t).1,
    integralZ_mono (circle_int l) (circle_int (.const _)) fun t _ => (r t).2⟩

theorem circle_off {f : K → K} {x δ} (l : Lifts f)
    (r : ∀ t, |f t - x| ≤ δ) :
    |integralZ circleZ f - x| ≤ δ := by
  rw [← circleZ_const x, ← integralZ_sub, abs_le]
  exact circle_range (l.sub (.const _)) (fun t => abs_le.mp (r t))

theorem base_distant (h : c.Distant p) : c.Distant (base false p) := by
  have sat := circle_range (h.freq .sat).lifts fun t => ⟨(h.tuned t).sat_lo, (h.tuned t).sat_hi⟩
  refine ⟨h.radius, fun _ => .const _, fun ψ => ⟨?_, ?_, ?_⟩, fun _ _ => .const _, ?_, ?_⟩
  · intro i hi
    rw [base_f _ (present_false _), div_eq_mul_inv, ← integralZ_mul_const]
    exact circle_off ((h.freq i).lifts.mul (.const _))
      fun t => by simpa [← div_eq_mul_inv] using (h.tuned t).freq i hi
  · rw [base_f _ sat_present]; exact sat.1
  · rw [base_f _ sat_present]; exact sat.2
  · intro b
    rw [← h.total b]
    exact Finset.sum_congr rfl fun i hi => by
      simp [base, (Finset.mem_filter.mp hi).1, circleZ_const]
  · obtain ⟨z, hz, r⟩ := h.close
    exact ⟨z, hz, fun i hi ψ => by rw [base_m _ hi]; exact circle_off (h.mass i hi).lifts (r i hi)⟩

theorem base_allowed (h : Allowed c primary p) : Allowed c primary (base primary p) := by
  cases primary
  · exact base_distant h
  · obtain ⟨R,F,G,rfl,l⟩ := h
    exact ⟨R,F,G,base_doublet ..,l⟩

theorem mean_off {f : K → K} (l : Lifts f) (r : ∀ t, f t - f 0 ≲ₖ[haze] tol) (ψ) :
    integralZ circleZ f - f ψ ≲ₖ[haze] tol := by
  rw [← circleZ_const (f ψ), ← integralZ_sub, ← circleZ_const tol]
  exact circle_bound (l.sub (.const _)) (.const _) (fun _ => tol_pos.le)
    fun t => by simpa using (r t).sub (r ψ)

theorem close_base (hc : c.Fits) (k : Allowed c primary p) : Close primary (base primary p) p tol := by
  have h := k.sound hc
  refine ⟨(base_allowed k).sound hc,h, by simp [base, KBound.zero], ?_, ?_⟩
  · intro i hi ψ
    rw [base_m _ hi]
    exact mean_off (h.mass hi).lifts (fun t => (h.mass_near hi t).up) ψ
  · intro i hi ψ
    rw [base_f _ (present_of_active hi)]
    exact mean_off (h.freq (present_of_active hi)).lifts (fun t => by kgrow [h.freq_near hi t, h.f hi 0]) ψ

theorem base_joint {p : α → Pairing} (l : Pairing.Joint p s primary) :
    Pairing.Joint (fun a => base primary (p a)) s primary where
  radius := l.radius
  freq i hi := by simp_rw [base_f _ hi]; oclear [l.freq i hi]
  mass i hi := by simp_rw [base_m _ hi]; oclear [l.mass i hi]

/-! ## Brief geometry of Allowed -/

theorem slow_shift {f : K → K} (h : Slow f) (t) : Slow (fun ψ => f (ψ+t)) where
  lifts := by oclear [h.lifts]
  periodic := h.periodic.translate _
  half ψ := by rw [add_right_comm, h.half]
  lip := by
    obtain ⟨L,r⟩ := h.lip
    exact ⟨L, fun x y => by simpa using r (x+t) (y+t)⟩

theorem distant_shift (h : c.Distant p) (t) : c.Distant (p.shift t) where
  radius := h.radius
  freq i := slow_shift (h.freq i) t
  tuned ψ := h.tuned (ψ+t)
  mass i hi := slow_shift (h.mass i hi) t
  total b := (Finset.sum_congr rfl fun i hi =>
    let a := h.mass i (Finset.mem_filter.mp hi).1
    circleZ_translate t a.periodic a.lifts).trans (h.total b)
  close := by
    obtain ⟨z,hz,r⟩ := h.close
    exact ⟨z,hz,fun i hi ψ => r i hi (ψ+t)⟩

theorem allowed_shift (h : Allowed c primary p) (t) : Allowed c primary (p.shift t) := by
  cases primary
  · exact distant_shift h t
  · obtain ⟨R,F,G,rfl,k⟩ := h
    exact ⟨R,F,G,rfl,k⟩

def speed (f : K → K) : K :=
  Classical.epsilon fun L => ∀ x y, |f x - f y| ≤ L * |x-y|

theorem speed_est {f : K → K} (h : Slow f) {L} (le : speed f ≤ L) (t ψ) :
    f (ψ+t) - f ψ ≲ₖ[haze] L*t := by
  have k : |f (ψ+t) - f ψ| ≤ speed f * |t| := by
    simpa [speed] using Classical.epsilon_spec h.lip (ψ+t) ψ
  kgrow [k.trans (mul_le_mul_of_nonneg_right le (abs_nonneg _))]

theorem close_speed (hc : c.Fits) (k : Allowed c primary p) :
    ∃ L, 1 ≤ L ∧ ∀ t, Close primary (p.shift t) p (L*t) := by
  obtain ⟨x,hx⟩ := (Set.finite_range (fun i => speed (p.m i))).bddAbove
  obtain ⟨y,hy⟩ := (Set.finite_range (fun i => speed (p.f i))).bddAbove
  have l := k.sound hc
  exact ⟨max 1 (max x y),le_max_left ..,fun t =>
    ⟨(allowed_shift k t).sound hc,l,by simp [Pairing.shift,KBound.zero],
      fun hi => speed_est (l.mass hi)
        (le_max_of_le_right (le_max_of_le_left (hx ⟨_,rfl⟩))) t,
      fun hi => speed_est (l.freq (present_of_active hi))
        (le_max_of_le_right (le_max_of_le_right (hy ⟨_,rfl⟩))) t⟩⟩

theorem moving (hc : c.Fits) (k : Allowed c primary p) : Moving primary p := by
  obtain ⟨L,h,m⟩ := close_speed hc k
  exact ⟨L, zero_lt_one.trans_le h, fun t => ⟨_,.shift,m t⟩⟩

def mix (x y t : K) := (1-t)*x + t*y

def between (p q : Pairing) (t : K) : Pairing where
  R := mix p.R q.R t
  f i ψ := mix (p.f i ψ) (q.f i ψ) t
  m i ψ := mix (p.m i ψ) (q.m i ψ) t

theorem mix_same (x t) : mix x x t = x := by unfold mix; ring

section
variable {x y u v t : K} (ht : t ∈ Set.Icc (0:K) 1)

include ht in
theorem mix_le (hx : x ≤ u) (hy : y ≤ v) : mix x y t ≤ mix u v t :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

include ht in
theorem mix_range (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    mix x y t ∈ Set.Icc u v :=
  ⟨by simpa [mix_same] using mix_le ht hx.1 hy.1, by simpa [mix_same] using mix_le ht hx.2 hy.2⟩

include ht in
theorem mix_bound (hx : |x| ≤ u) (hy : |y| ≤ u) :
    |mix x y t| ≤ u := abs_le.mpr (mix_range ht (abs_le.mp hx) (abs_le.mp hy))

theorem mix_sub (x y u v t) :
    mix x y t - mix u v t = mix (x-u) (y-v) t := by unfold mix; ring

include ht in
theorem slow_mix {f g : K → K} (h : Slow f) (k : Slow g) :
    Slow (fun ψ => mix (f ψ) (g ψ) t) where
  lifts := by unfold mix; oclear [h.lifts,k.lifts]
  periodic := (h.periodic.pair k.periodic).post (fun x => mix x.1 x.2 t)
  half ψ := by rw [h.half,k.half]
  lip := by
    obtain ⟨x,hx⟩ := h.lip
    obtain ⟨y,hy⟩ := k.lip
    exact ⟨max x y, fun a b => by
      rw [mix_sub]
      exact mix_bound ht
        ((hx a b).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)))
        ((hy a b).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)))⟩

theorem mix_weight (k : Kit) (x y t o) :
    k.weight (mix x y t) o = mix (k.weight x o) (k.weight y o) t := by
  unfold mix Kit.weight; split <;> ring

theorem mix_frac (k : Kit) (x y t i) :
    k.frac (mix x y t) i = mix (k.frac x i) (k.frac y i) t := by
  cases i <;> simp only [Kit.frac,Kit.mainFrac,mix_weight] <;> unfold mix <;> ring

include ht
theorem mix_tuned {f g} (h : c.kit.Tuned f) (k : c.kit.Tuned g) :
    c.kit.Tuned (fun i => mix (f i) (g i) t) := by
  have m := mix_range ht ⟨h.sat_lo,h.sat_hi⟩ ⟨k.sat_lo,k.sat_hi⟩
  refine ⟨fun i hi => ?_, m.1,m.2⟩
  convert mix_bound ht (h.freq i hi) (k.freq i hi) using 2
  unfold mix; ring

theorem between_distant (h : c.Distant p) (k : c.Distant q) :
    c.Distant (between p q t) where
  radius := by simp [between,h.radius,k.radius,mix_same]
  freq i := slow_mix ht (h.freq i) (k.freq i)
  tuned ψ := mix_tuned ht (h.tuned ψ) (k.tuned ψ)
  mass i hi := slow_mix ht (h.mass i hi) (k.mass i hi)
  total b := by
    simp_rw [between,mix,integralZ_add,integralZ_const_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h.total,k.total]
    exact mix_same ..
  close := by
    obtain ⟨x,hx,r⟩ := h.close
    obtain ⟨y,hy,s⟩ := k.close
    refine ⟨_,mix_bound ht hx hy, fun i hi ψ => ?_⟩
    simp only [between,mix_frac,mix_sub]
    exact mix_bound ht (r i hi ψ) (s i hi ψ)

theorem between_allowed (h : Allowed c primary p) (k : Allowed c primary q) :
    Allowed c primary (between p q t) := by
  cases primary
  · exact between_distant ht h k
  · obtain ⟨R,F,G,rfl,H⟩ := h
    obtain ⟨S,d,e,rfl,U⟩ := k
    refine ⟨_,_,_,?_,mix_range ht H.radius U.radius,mix_range ht H.narrow U.narrow,
      mix_range ht H.broad U.broad⟩
    unfold between Pairing.doublet
    congr 1
    · funext i ψ; exact mix_same ..
    · funext i ψ; dsimp; split
      · rfl
      · split
        · rfl
        · exact mix_same ..

theorem mix_close (d : x-y ≲ₖ[haze] δ) : mix x y t - x ≲ₖ[haze] δ := by
  rw [show mix x y t - x = -(t*(x-y)) by unfold mix; ring]
  kgrow [d,ht.1,ht.2]

theorem between_close (hc : c.Fits) (h : Allowed c primary p) (k : Allowed c primary q)
    (d : Close primary p q δ) : Close primary (between p q t) p δ :=
  ⟨(between_allowed ht h k).sound hc,d.left,mix_close ht d.radius,
    fun hi ψ => mix_close ht (d.mass hi ψ),fun hi ψ => mix_close ht (d.freq hi ψ)⟩

end

theorem between_zero (p q) : between p q 0 = p := by simp [between,mix]
theorem between_one (p q) : between p q 1 = q := by simp [between,mix]

theorem between_joint (h : p.Sound primary) (k : q.Sound primary) (s : Set K) :
    Pairing.Joint (between p q) s primary where
  radius := by simp only [between,mix]; oclear
  freq i hi := by simp only [between,mix]; oclear [(h.freq hi).lifts,(k.freq hi).lifts]
  mass i hi := by simp only [between,mix]; oclear [(h.mass hi).lifts,(k.mass hi).lifts]

/-! ## Active branch -/

def builder : Bool → Pairing → States := Classical.choose Static.API.build

theorem built : Static.Builder builder := Classical.choose_spec Static.API.build

def start (primary : Bool) (p : Pairing) := builder primary (base primary p)

def shoot (primary : Bool) (p : Pairing) :=
  output primary (base primary p) p (start primary p)

structure Data (c : Parameters) (primary : Bool) (p : Pairing) : Prop where
  fit : c.Fits
  allow : Allowed c primary p

namespace Data

variable (h : Data c primary p)
include h

theorem shift (t) : Data c primary (p.shift t) := ⟨h.fit,allowed_shift h.allow t⟩

theorem sound : p.Sound primary := h.allow.sound h.fit

theorem frame : Frame primary (base primary p) p (start primary p) where
  base := built.solves ((base_allowed h.allow).sound h.fit) (base_uniform ..)
  close := close_base h.fit h.allow
  moving := moving h.fit h.allow

theorem shoot_back : Backdrop primary p (shoot primary p) := h.frame.backdrop

theorem shoot_shift (t) : Turned primary t (shoot primary p) (shoot primary (p.shift t)) := by
  have k := (h.shift t).frame
  simp only [shoot,start,base_shift h.sound] at k ⊢
  exact h.frame.turned k .shift

end Data

structure Family (c : Parameters) (primary : Bool) (p : α → Pairing) (s : Set α) : Prop where
  joint : Pairing.Joint p s primary
  data : ∀ a ∈ s, Data c primary (p a)

namespace Family

variable {p : α → Pairing} (h : Family c primary p s)
include h

theorem cov_start : CoveredOn primary 0 (fun a => start primary (p a)) s := by
  intro i hi
  have b a ha := (h.data a ha).frame.base
  refine ⟨?_,fun x hx => ((b _ hx.1).good hi _).band⟩
  have l := built.joint (base_joint h.joint) (fun a ha => (b a ha).sound)
    (fun a ha => (b a ha).uniform) i hi
  exact (l.comp (f := fun x : (α × K) × Y => (x.1.1,x.2)) (by oclear)
    (fun x hx => ⟨hx.1.1,trivial⟩)).congr fun x hx =>
    congrFun ((b _ hx.1.1).const hi _).symm _

theorem cov_shoot : CoveredOn primary 0 (fun a => shoot primary (p a)) s :=
  cov_output (fun a ha => (h.data a ha).frame) (base_joint h.joint) h.joint h.cov_start

end Family

/-! Comparison by connecting through segments. -/

theorem leap {g : K → K} (l : LiftsOn g (Set.Icc 0 1)) (z : g 0 = 0)
    (nn : 0 ≤ g 1) (b : g 1 ≲ₖ[haze] 1)
    (either : ∀ t ∈ Set.Icc (0:K) 1, g t ≺ₖ[haze] 1 → g t ≲ₖ[haze] δ) :
    g 1 ≲ₖ[haze] δ := by
  by_contra n
  have e : 1 ≲ₖ[haze] g 1 := by
    by_contra m
    exact n (either 1 ⟨zero_le_one,le_rfl⟩ (by kgrow [m]))
  have sm : δ ≺ₖ[haze] 1 := by kgrow [n,b]
  let x := K.sqrt (|δ| + tol)
  have s : x ≺ₖ[haze] 1 := by unfold x; kgrow [sm,tol_haze]
  have d : δ ≺ₖ[haze] x := by unfold x; kgrow [sm,tol_pos]
  have pos : 0 ≤ x := K.sqrt_nonneg _
  have r : x ∈ Set.uIcc (g 0) (g 1) := Set.mem_uIcc_of_le (z.symm ▸ pos)
    (by kgrow [nn,e,s])
  rw [← Set.uIcc_of_le zero_le_one] at l
  obtain ⟨t,ht,q⟩ := intermediate_valueZ l r
  rw [Set.uIcc_of_le zero_le_one] at ht
  have f := either t ht
  rw [q] at f
  kgrow [d,f s]

theorem Data.caps_shoot (h : Data c primary p) (k : Data c primary q)
    (d : Close primary p q δ) (j) :
    Caps primary j δ (shoot primary p - shoot primary q) := by
  let n := max 8 j
  let g := fun t => gauge primary n (shoot primary (between p q t) - shoot primary p)
  have fam : Family c primary (between p q) (Set.Icc 0 1) :=
    ⟨between_joint h.sound k.sound _, fun _ ht => ⟨h.fit,between_allowed ht h.allow k.allow⟩⟩
  have l : LiftsOn g (Set.Icc 0 1) :=
    lifts_gauge (cov_sub fam.cov_shoot h.shoot_back.cov.const) n
  have a := h.shoot_back
  have b := k.shoot_back
  have r := (b.caps n).sub (a.caps n)
  have s : g 1 ≲ₖ[haze] δ := by
    refine leap l (by simp [g,between_zero,gauge_zero]) ?_ ?_ ?_
    · simpa [g,between_one] using gauge_nn r.cov n
    · simpa [g,between_one] using r.gauge
    intro t ht m
    have f := fam.data t ht
    have g' := f.shoot_back
    exact (h.frame.local_gap g' f.frame.aligned (le_max_left ..) m
      (gauge_caps ((g'.caps n).sub (a.caps n)).cov (g'.cyclic.sub a.cyclic) _)
      (between_close ht h.fit h.allow k.allow d)).gauge
  simp only [g,between_one] at s
  exact ((gauge_caps r.cov (b.cyclic.sub a.cyclic) n).weaken s).symm.down (le_max_right ..)

/-- Active output with arbitrary choices outside the active set. -/
structure Sprout (c : Parameters) (primary : Bool) (p : Pairing) (w : States) : Prop
    extends Data c primary p where
  shoot_eq {i : Species} : i ∈ active primary → w i = shoot primary p i

theorem Data.sprout (h : Data c primary p) : Sprout c primary p (shoot primary p) :=
  ⟨h,fun _ => rfl⟩

variable {w v : States}

namespace Sprout

variable (h : Sprout c primary p w)
include h

theorem op (i ψ u) :
    p.op primary w i ψ u = p.op primary (shoot primary p) i ψ u := by
  unfold Pairing.op Pairing.potential
  exact Finset.sum_congr rfl fun i hi => by rw [h.shoot_eq (Finset.mem_filter.mp hi).1]

theorem aligned : Aligned primary w :=
  ⟨fun hi ψ => by rw [h.shoot_eq hi]; exact h.frame.aligned.phase hi ψ⟩

theorem back : Backdrop primary p w where
  good hi := by rw [h.shoot_eq hi]; exact h.shoot_back.good hi
  lifts hi := by rw [h.shoot_eq hi]; exact h.shoot_back.lifts hi
  sound := h.sound
  cyclic := ⟨fun hi => by rw [h.shoot_eq hi]; exact h.shoot_back.cyclic.val hi⟩
  half hi := by rw [h.shoot_eq hi]; exact h.shoot_back.half hi
  station hi ψ := by
    rw [Pairing.cost,h.op,h.shoot_eq hi]
    exact h.shoot_back.station hi ψ

theorem unmod (u : p.Uniform primary) : Unmod primary p w where
  toActiveShape := h.back.toActiveShape
  sound := h.sound
  uniform := u
  const hi ψ := by
    simp only [h.shoot_eq hi,shoot,h.frame.uniform (base_spun u) hi]
    exact h.frame.base.const hi ψ
  real hi := by
    rw [h.shoot_eq hi,shoot,h.frame.uniform (base_spun u) hi]
    exact h.frame.base.real hi
  station := h.back.station

theorem turned {t} (k : Sprout c primary (p.shift t) v) : Turned primary t w v :=
  ⟨fun hi ψ => by rw [h.shoot_eq hi,k.shoot_eq hi]; exact (h.shoot_shift t).eq hi ψ⟩

theorem nearby (k : Sprout c primary q v) (d : Close primary p q δ) :
    Nearby primary p q w v δ :=
  ⟨h.back,k.back,d,fun j => ⟨((h.back.caps j).sub (k.back.caps j)).cov,fun hi ψ => by
    rw [Pi.sub_apply,h.shoot_eq hi,k.shoot_eq hi]
    exact (h.caps_shoot k.toData d j).at_angle hi ψ⟩⟩

theorem mobile : ∃ L, Mobile primary p w L := by
  obtain ⟨L,l,m⟩ := close_speed h.fit h.allow
  exact ⟨L,Mobile.of h.back l fun t =>
    let k := (h.shift t).sprout
    ⟨_,_,.shift,h.turned k,h.nearby k (m t).symm⟩⟩

theorem stable : Stable primary p w := by
  have b := Data.sprout ⟨h.fit,base_allowed h.allow⟩
  have s := Stable.unmod (b.unmod (base_uniform ..))
  have d := b.nearby h h.frame.close
  have r := s.near d tol_haze
  exact ⟨r,h.mobile,d.gap tol_haze s.toFirm r s.gap⟩

end Sprout

theorem Family.patch {p : α → Pairing} {w : α → States}
    (h : Family c primary p s)
    (k : ∀ a ∈ s, Sprout c primary (p a) (w a)) :
    Patch primary p w s where
  joint := h.joint
  firm a ha := (k a ha).stable.toFirm
  cov i hi := ⟨(h.cov_shoot i hi).lifts.congr (fun _ hx =>
    congrFun (congrFun ((k _ hx.1.1).shoot_eq hi).symm _) _),
    fun _ hx => ((k _ hx.1).back.good hi _).band⟩

/-! ## Final choice, including passive species -/

def orbiter (p : Pairing) (ψ : K) : Orbital :=
  Classical.epsilon fun w => ∃ e, Static.SatelliteOK p (shoot false p) ψ w e

def branch (primary : Bool) (p : Pairing) : States :=
  fun i => if i ∈ active primary then shoot primary p i else orbiter p

def team : Crew := crew branch

theorem branch_active (p : Pairing) (hi : i ∈ active primary) :
    branch primary p i = shoot primary p i := ite_eq_left hi

theorem branch_sat (p : Pairing) :
    branch false p .sat = orbiter p := ite_eq_right (sat_inactive _)

namespace Data

variable (h : Data c primary p)
include h

theorem output_ok : Sprout c primary p (branch primary p) :=
  ⟨h,branch_active _⟩

theorem stable : Stable primary p (branch primary p) := h.output_ok.stable

theorem unmod (u : p.Uniform primary) : Unmod primary p (branch primary p) :=
  h.output_ok.unmod u

theorem turned (t) : Turned primary t (branch primary p) (branch primary (p.shift t)) :=
  h.output_ok.turned (h.shift t).output_ok

theorem near (k : Data c primary q) (d : Close primary p q δ) :
    Nearby primary p q (branch primary p) (branch primary q) δ :=
  h.output_ok.nearby k.output_ok d

end Data

theorem eigen_cost {e : K} {u : States} {ψ : K}
    (unit : kip2 (u i ψ) (u i ψ) = 1)
    (l : p.op primary u i ψ (u i ψ) = e • u i ψ) :
    p.cost primary u i ψ = e := by
  rw [Pairing.cost,l,← kc_smul,kip2_smul_right,unit]
  simp

theorem Data.sat (h : Data c false p) (ψ : K) :
    Static.SatelliteOK p (branch false p) ψ (branch false p .sat ψ)
      (p.cost false (branch false p) .sat ψ) := by
  have l : ∃ e, Static.SatelliteOK p (shoot false p) ψ (branch false p .sat ψ) e := by
    rw [branch_sat]
    exact Classical.epsilon_spec (Static.API.satellite h.sound h.shoot_back.toActiveShape ψ)
  have center : p.center false (branch false p) ψ = p.center false (shoot false p) ψ :=
    Finset.sum_congr rfl fun i hi => by rw [branch_active _ (Finset.mem_filter.mp hi).1]
  obtain ⟨e,s⟩ := l
  have station := (h.output_ok.op .sat ψ _).trans s.station
  rw [eigen_cost s.good.unit station]
  refine ⟨s.good,s.phase,station,center.symm ▸ s.cost,?_⟩
  intro j v a b
  rw [h.output_ok.op]
  exact s.elevated j a b

namespace Data
variable (h : Data c primary p)
include h

theorem good (hi : i ∈ present primary) (ψ) : GoodShape i (branch primary p i ψ) := by
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact h.stable.good a ψ
  · exact (h.sat ψ).good

theorem station : p.Stationary primary (branch primary p) := by
  intro i hi ψ
  refine ⟨(h.good hi ψ).unit,?_⟩
  rcases present_cases hi with a|⟨rfl,rfl⟩
  · exact h.stable.station a ψ
  · exact (h.sat ψ).station

theorem close (k : Data c primary q) (d : p.Near q primary δ) : Close primary p q δ :=
  .of_near d h.sound k.sound

theorem transOK {r : ℝ} {u : States} (a : Pin) (hr : Bandwidth r)
    (hu : ActiveWave primary r u) : TransOK team primary p r u a :=
  h.stable.transOK (fun {t _} d =>
    let k := h.shift t
    ⟨_,_,k.stable,.shift,h.turned t,h.near k (h.close k d)⟩) hr hu a

end Data

namespace Family
variable {p : α → Pairing} (h : Family c primary p s)
include h

theorem sheet : Patch primary p (fun a => branch primary (p a)) s :=
  h.patch fun a ha => (h.data a ha).output_ok

theorem stable : ∀ a ∈ s, Stable primary (p a) (branch primary (p a)) :=
  fun a ha => (h.data a ha).stable

end Family

/-! ## Perturbation and stress -/

theorem kit_data (hc : c.Fits) {f z} (hf : c.kit.Tuned f) (hz : |z| ≤ c.margin) :
    Data c false (c.kit.uniform f z) :=
  ⟨hc,Parameters.Distant.uniform hf hz⟩

theorem Nearby.shape (d : Nearby primary p q w v δ) (hi : i ∈ active primary) (ψ) :
    SchwartzCap haze δ (w i ψ - v i ψ) :=
  schwartzCap_iff_sob.mpr ⟨(d.left.good hi ψ).band.sub (d.right.good hi ψ).band,
    fun j => ((d.caps j).at_angle hi ψ).bound⟩

theorem perturbs
    (d : Nearby false p q (branch false p) (branch false q) tol)
    (h : Unmod false q (branch false q))
    (m : ∀ i ∈ active false, ∀ ψ, p.m i ψ - q.m i 0 ≲ₖ tol) :
    Perturb team p q where
  mass := m _
  shape hi ψ := by
    simp only [team,crew]
    rw [← h.const hi ψ]
    exact d.shape hi ψ
  potential b {t} ψ {v} ht l hv j := by
    let s : Wide t := ⟨ht,l⟩
    have k := (Spun.uniform (t:=ψ) h.uniform).potential (.unmod h) (.unmod h) b t 0 v
    rw [zero_add] at k
    simp only [team,crew]
    rw [k]
    exact (d.close.potential s s (by rw [sub_self]; exact .zero)
      (d.left.caps _) (d.right.caps _) d.left.unit d.right.unit (d.caps _)
      ⟨hv,.refl _⟩ b ψ).bound

theorem perturb (hc : c.Fits) (l : c.Distant p) :
    ∃ f z, c.kit.Tuned f ∧ |z| ≤ c.margin ∧ Perturb team p (c.kit.uniform f z) := by
  have h : Data c false p := ⟨hc,l⟩
  obtain ⟨z,hz,r⟩ := l.close
  have m (i) (hi : i ∈ active false) (ψ) : p.m i ψ - c.kit.frac z i ≲ₖ tol := by kgrow [r i hi ψ]
  have k := kit_data hc (l.tuned 0) hz
  refine ⟨_,z,l.tuned 0,hz,perturbs (h.near k ?_) (k.unmod (.kit ..)) m⟩
  refine ⟨h.sound,k.sound, by simp [l.radius,Kit.uniform,KBound.zero],fun hi ψ => (m _ hi ψ).up,?_⟩
  intro i hi ψ
  change p.f i ψ - p.f i 0 ≲ₖ[haze] tol
  kgrow [h.sound.freq_near hi ψ,h.sound.f hi 0]

theorem frac_lifts (k : Kit) (i) : Lifts (fun z => k.frac z i) := by
  have wt (o) : Lifts (fun z => k.weight z o) := by
    unfold Kit.weight
    split <;> oclear
  cases i <;> simp only [Kit.frac,Kit.mainFrac] <;> oclear

theorem kit_family (hc : c.Fits) :
    Family c false (Function.uncurry c.kit.uniform)
      ({f | c.kit.Tuned f} ×ˢ {z | |z| ≤ c.margin}) := by
  refine ⟨⟨.const _,?_,?_⟩,fun _ hx => kit_data hc hx.1 hx.2⟩
  · intro i _
    simp only [Function.uncurry,Kit.uniform]
    oclear
  · intro i _
    simp only [Function.uncurry,Kit.uniform]
    oclear [frac_lifts c.kit i]

theorem liftStress (hc : c.Fits) :
    LiftsOn (Function.uncurry (team.stress c.kit))
      ({f | c.kit.Tuned f} ×ˢ {z | |z| ≤ c.margin}) :=
  (kit_family hc).sheet.response (kit_family hc).stable

theorem tiny (hc : c.Fits) {z} (hz : |z| ≤ c.margin) : z ≺ₖ 1 := by
  kgrow [hc.margin,hz]

theorem stress (hc : c.Fits) {f z} (hf : c.kit.Tuned f) (hz : |z| ≤ c.margin) :
    mu * team.stress c.kit f z - Static.pressure c.kit ≺ₖ 1 :=
  have h := (kit_data hc hf hz).unmod (.kit ..)
  Static.API.stress hc.kit hf (tiny hc hz) h (response h)

theorem secant (hc : c.Fits) {f z z'} (hf : c.kit.Tuned f)
    (hz : |z| ≤ c.margin) (hz' : |z'| ≤ c.margin) (ne : z ≠ z') :
    mu * (team.stress c.kit f z - team.stress c.kit f z') -
      Static.pressureSlope c.kit * (z - z') ≺ₖ z - z' :=
  have h := (kit_data hc hf hz).unmod (.kit ..)
  have k := (kit_data hc hf hz').unmod (.kit ..)
  Static.API.secant hc.kit hf (tiny hc hz) (tiny hc hz') ne h k (response h) (response k)

theorem doublet (hc : c.Fits) {r f g} (h : Initial r f g) :
    DoubletOK (branch true (.doublet r f g)) (K.sqrt (g/f)) :=
  have d : Data c true (.doublet r f g) := ⟨hc,r,f,g,rfl,h⟩
  h.ratio ▸ Static.API.doublet (d.unmod (.doublet ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
