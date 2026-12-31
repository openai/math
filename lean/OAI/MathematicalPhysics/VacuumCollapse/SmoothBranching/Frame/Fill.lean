module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Carry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Floquet

/-!
# Construction and uniqueness of the aligned frame

Carry constructed periodic fibers fixing slots through contact
degree 2. Through any point of such a fiber, local slot solutions
stay in the fibers. Thus the fixed coefficients have derivatives
given by the slot equations at any point of the fiber.

We extend this property inductively to higher degrees. The new
coefficients, divided by the longitudinal scale, solve scalar
equations with unique periodic solutions. To see the affine law
on the fiber and identify the rates, we use the instantaneous
triangular response: in high-degree directions, precomposition
coordinates just divide by that scale.

This also proves uniqueness, since any alignment with matching
normalizations starts in the same low fibers, and thus must match
all higher coefficients by the same scalar argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ} {g : Met} {r : Rates}

def evo (a : ℕ) (g : Met) (r : Rates) : Evolution (Slot a) :=
  ode {p | Good g p.1 p.2} (Function.uncurry (field g r))

lemma Good.eventually {p : ℝ × Slot a} (h : Good g p.1 p.2) :
    ∀ᶠ q in 𝓝 p, Good g q.1 q.2 := by
  have hc : ContinuousAt (fun q => q.2.pt q.1) p :=
    (Slot.cd_pt (k := 0) contDiffAt_snd contDiffAt_fst).continuousAt
  filter_upwards [continuousAt_snd.eventually h.ok.eventually, hc.eventually h.reg.eventually,
    hc.eventually (h.cd.eventually (by generalize a+2 = n; simp))] with q h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

lemma Good.cd_field {p : ℝ × Slot a} (h : Good g p.1 p.2) (ha : 1 ≤ a) (r : Rates) :
    ContDiffAt ℝ 1 (Function.uncurry (field g r)) p := by
  have hf := cd_field_fixed (x := p) (n := 1) ha r contDiffAt_fst contDiffAt_snd
    h.ok h.reg.sliced (h.cd.of_le (Nat.cast_le.mpr (by omega)))
  simpa only [Nat.cast_one] using! hf

lemma evo_good (ha : 1 ≤ a) (g : Met) (r : Rates) : (evo a g r).Good :=
  ode_good_of_contDiffOn (isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually h)
    (fun _ h => (Good.cd_field h ha r).contDiffWithinAt)

lemma arc_flow (ha : 2 ≤ a) (g : Met) (r : Rates) (t : ℝ) (x : Slot a) :
    Arc g r ((evo a g r).life t x) ((evo a g r).flow t x) :=
  have h := evo_good (le_trans (by decide) ha) g r
  ⟨ha, (h.isPreconnected_life _ _).convex, fun _ ht => (h.sol_flow t x _ ht).1,
    fun _ ht => (h.sol_flow t x _ ht).2.hasDerivAt ((h.isOpen_life t x).mem_nhds ht)⟩

namespace Same

variable {n : ℕ} {x y : Slot a}

lemma diff_zero (h : Same n y x) : Same n (y - x) 0 :=
  fun _ hi => sub_eq_zero.mpr (h _ hi)

lemma line_zero (hx : Same n x 0) (hy : Same n y 0) (z : ℝ) :
    Same n (line x y z) 0 := by
  intro i hi
  change x i + z * y i = 0
  rw [hx i hi, hy i hi]; simp

lemma c_eq (hx : Same n x y) (hn : 2 ≤ n) : x.c = y.c :=
  hx .scale (le_trans (by simp [Mode.degree]) hn)

open Slot in
lemma pre (hx : Same 2 x 0) (ha : 1 ≤ a) (y : Slot a) :
    y.pre x = y.c⁻¹ • x := by
  have hb : x.B = 0 := funext fun i => hx (.move i) (by simp [Mode.degree])
  have hm : x.A = 0 := by ext i j; exact hx (.mat i j) le_rfl
  have hs : x.spin = 0 := hx .spin (by simp [Mode.degree])
  apply Slot.ext
  · funext θ
    rw [pre_P _ _ ha, (lin_P θ).map_smul]
    simp [Slot.y, hb, hm, div_eq_inv_mul]
  · rw [pre_c, div_eq_inv_mul]; rfl
  · rw [pre_B, lin_B.map_smul, hb, Matrix.mulVec_zero, smul_zero]
  · rw [pre_A, lin_A.map_smul, hm, mul_zero, smul_zero]
  · rw [pre_spin, lin_spin.map_smul, hs, smul_zero]

lemma pre_deriv {u v : Slot a} (hx : Same 2 x 0) (hv : Same 2 v 0)
    (ha : 1 ≤ a) (hy : y.OK) :
    v = y.c • y.preDot x u v + u.c • y.pre x := by
  have hd := hd_line y u
  have ho : (line y u 0).OK := by simpa
  have hp := (lin_hasDerivAt Slot.lin_c hd).smul (Slot.hd_pre ho ha hd (hd_line x v))
  rw [Frame.line_zero, Frame.line_zero] at hp
  refine (hd_line x v).unique (hp.congr_of_eventuallyEq ?_)
  filter_upwards [hd.continuousAt.eventually ho.eventually] with t ht
  change _ = (line y u t).c • (line y u t).pre (line x v t)
  rw [(hx.line_zero hv t).pre ha, smul_inv_smul₀ ht.c_pos.ne']

end Same

lemma Mode.previous {i j : Mode a} (hi : 2 < i.degree) (hj : i.level < j.level) :
    j.degree < i.degree := by
  cases j with
  | ang m => cases i <;> simp only [degree, level] at * <;> omega
  | _ => exact lt_of_le_of_lt (by simp [degree]) hi

lemma Test.raw (b : Test a) (hk : b.k = 0) {n : ℕ} (hn : 2 ≤ n)
    (hw : Same n b.w 0) (hv : Same 2 b.v 0) {i : Mode a} (hi : i.degree = n + 1) :
    b.v i = (i.rate b.r + b.u.c / b.s.c) * b.w i := by
  have hz : b.z = b.s.c⁻¹ • b.w := (hw.mono hn).pre b.valid.one_le _
  have ht := b.triangular hk i (fun j hj => by
    have hd := Mode.previous (by omega) hj
    rw [hz, Pi.smul_apply, hw j (by omega), Pi.zero_apply, smul_zero])
  have hp : b.v = b.s.c • b.row + b.u.c • b.z :=
    (hw.mono hn).pre_deriv hv b.valid.one_le b.ok
  rw [hp, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, ht, hz, Pi.smul_apply]
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp [b.ok.c_pos.ne']

namespace Target

variable {P : ℝ} {e : Phase} {d : Rates} (T : Target a P g e r d)

structure Lift (n : ℕ) (s : ℝ → Slot a) : Prop where
  bound : 2 ≤ n
  zero (t) (i : Mode a) (hi : n < i.degree) : s t i = 0
  low (t) : Same 2 (s t) (T.low t)
  deriv {t} {x} (hx : Same n x (s t)) (i : Mode a) (hi : i.degree ≤ n) :
    HasDerivAt (fun u => s u i) (field g r t x i) t
  periodic : Function.Periodic s P
  unique {s'} (h : Aligned P g r s') (he : Frame.seam s' = e) (hd : (s' 0).norms = d) (t) :
    Same n (s' t) (s t)

include T

lemma start : ∃ s, T.Lift 2 s := by
  let s : ℝ → Slot a := fun t i => if i.degree ≤ 2 then T.low t i else 0
  have hs (t) : Same 2 (s t) (T.low t) := fun _ hi => ite_eq_left hi
  refine ⟨s, le_rfl, fun _ _ hi => ite_eq_right (not_le.mpr hi), hs, ?_, ?_,
    fun h he hd t => (T.forced h he hd t).trans (hs t).symm⟩
  · intro t x hx i hi
    have hl := hx.trans (hs _)
    have hf := evo_good T.red.valid.one_le g r
    have h₀ : t ∈ (evo a g r).life t x := hf.lives_refl (T.good hl)
    have ha := arc_flow T.red.valid.two_le g r t x
    have hh := ha.deriv _ h₀
    rw [Evolution.flow_self] at hh
    refine (hasDerivAt_pi.mp hh i).congr_of_eventuallyEq ?_
    filter_upwards [(hf.isOpen_life t x).mem_nhds h₀] with u hu
    rw [hs u i hi]
    exact (T.stays ha h₀ (by rw [Evolution.flow_self]; exact hl) hu i hi).symm
  · intro t; funext i; simp only [s, T.low_periodic t]

namespace Lift

variable {T} {n : ℕ} {s : ℝ → Slot a} (h : T.Lift n s) {t : ℝ} {x : Slot a}

include h

lemma good (hx : Same n x (s t)) : Good g t x :=
  T.good ((hx.mono h.bound).trans (h.low _))

lemma good_self (t) : Good g t (s t) := h.good (Same.refl _ _)

lemma field_same (hx : Same n x (s t)) :
    Same n (field g r t x) (field g r t (s t)) :=
  fun i hi => (h.deriv hx i hi).unique (h.deriv (Same.refl _ _) i hi)

lemma continuous : Continuous s := by
  refine continuous_pi fun i => ?_
  rcases le_or_gt i.degree n with hi | hi
  · exact continuous_iff_continuousAt.mpr fun _ =>
      (h.deriv (Same.refl _ _) i hi).continuousAt
  · simp [fun t => h.zero t i hi, continuous_const]

lemma c_ne (t) : (s t).c ≠ 0 := (h.good_self t).ok.c_pos.ne'

lemma c_deriv (t) : HasDerivAt (fun u => (s u).c) (field g r t (s t)).c t :=
  h.deriv (Same.refl _ _) .scale (le_trans (by simp [Mode.degree]) h.bound)

lemma affine (hx : Same n x (s t)) {i : Mode a} (hi : i.degree = n + 1) :
    field g r t x i = field g r t (s t) i +
      (i.rate r + (field g r t (s t)).c / (s t).c) * x i := by
  let w := x - s t
  let ℓ := line (s t) w
  let d₀ := (i.rate r + (field g r t (s t)).c / (s t).c) * x i
  have hw : Same n w 0 := hx.diff_zero
  have hwi : w i = x i := by simp [w, h.zero t i (by omega)]
  have hℓ (z) : Same n (ℓ z) (s t) := by
    intro j hj
    simp [ℓ, line, hw j hj]
  have hd (z) : HasDerivAt (fun z => field g r t (ℓ z) i) d₀ z := by
    have hg := h.good (hℓ z)
    have hz : HasDerivAt ℓ w z := by
      simpa only [one_smul] using! ((hasDerivAt_id' z).smul_const w).const_add (s t)
    let b := Test.homogeneous T.red.valid hg w
    have hd : HasDerivAt (fun z => field g r t (ℓ z)) b.v z :=
      path_deriv (g := fun _ => g) (k := 0) T.red.valid.one_le hg
        (hg.cd1.comp (z, _) contDiffAt_snd) (.of_forall fun _ => hasDerivAt_const ..) hz
        (hasDerivAt_const z r)
    have hv : Same 2 b.v 0 := by
      intro j hj
      apply (hasDerivAt_pi.mp hd j).unique
      exact (hasDerivAt_const z (field g r t (s t) j)).congr_of_eventuallyEq
        (.of_forall fun y => h.field_same (hℓ y) j (hj.trans h.bound))
    have he : b.v i = d₀ := calc
      _ = (i.rate r + (field g r t (ℓ z)).c / (ℓ z).c) * w i :=
        b.raw rfl h.bound hw hv hi
      _ = _ := by rw [(h.field_same (hℓ z)).c_eq h.bound, (hℓ z).c_eq h.bound, hwi]
    exact he ▸ hasDerivAt_pi.mp hd i
  have hh (z) : HasDerivAt (fun y => field g r t (ℓ y) i - y * d₀) 0 z := by
    simpa only [one_mul, sub_self] using! (hd z).sub ((hasDerivAt_id' z).mul_const d₀)
  have he := is_const_of_deriv_eq_zero (fun z => (hh z).differentiableAt)
    (fun z => (hh z).deriv) 1 0
  have he₁ : ℓ 1 = x := by simp [ℓ, line, w]
  have he₀ : ℓ 0 = s t := line_zero _ _
  rw [he₁, he₀, one_mul, zero_mul, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

lemma periodic_rhs : Function.Periodic (fun t => field g r t (s t)) P := by
  intro t
  dsimp only
  rw [← (h.good_self (t+P)).field_shift T.red.valid.one_le r, T.red.shift_eq, h.periodic t]

lemma high {i : Mode a} (hi : i.degree = n + 1) : ∃ y : ℝ → ℝ,
    Function.Periodic y P ∧
    (∀ t x, Same n x (s t) → x i = y t → HasDerivAt y (field g r t x i) t) ∧
    (∀ s', Aligned P g r s' → Frame.seam s' = e → (s' 0).norms = d → ∀ t, s' t i = y t) := by
  let f t := field g r t (s t) i / (s t).c
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hd := Good.cd_field (p := (t, s t)) (h.good_self t) T.red.valid.one_le r
    exact (continuousAt_pi.mp (hd.continuousAt.comp (f := fun u => (u, s u))
      (continuousAt_id.prodMk h.continuous.continuousAt)) i).div
        (h.c_deriv t).continuousAt (h.c_ne t)
  have hp : Function.Periodic f P := by
    intro t
    have hh : field g r (t+P) (s (t+P)) = field g r t (s t) := h.periodic_rhs t
    unfold f; rw [hh, h.periodic t]
  have hr : i.rate r ≠ 0 := by
    refine mt T.red.valid.rate_zero_iff.mp ?_
    have := h.bound
    cases i <;> simp [Mode.degree, Mode.neutral] at hi ⊢ <;> omega
  obtain ⟨y, hy, hpy⟩ := Scalar.periodic_exists hf hp hr T.red.pos
  refine ⟨fun t => y t * (s t).c, fun t => by dsimp only; rw [hpy t, h.periodic t], ?_, ?_⟩
  · intro t x hx he
    have heq : field g r t x i =
        (i.rate r * y t + f t) * (s t).c + y t * (field g r t (s t)).c := by
      rw [h.affine hx hi, he]
      unfold f; field_simp [h.c_ne]; ring
    rw [heq]
    exact (hy t).mul (h.c_deriv t)
  · intro s' hs' he hd
    have hz : Scalar (i.rate r) f (fun t => s' t i / (s t).c) := by
      intro t
      have hh := (hasDerivAt_pi.mp (hs'.hasDerivAt t) i).div (h.c_deriv t) (h.c_ne t)
      have heq : i.rate r * (s' t i / (s t).c) + f t =
          (field g r t (s' t) i * (s t).c - s' t i * (field g r t (s t)).c) / (s t).c ^ 2 := by
        rw [h.affine (h.unique hs' he hd t) hi]
        unfold f; field_simp [h.c_ne]; ring
      rw [heq]; exact hh
    have hs0 : s P = s 0 := by simpa using h.periodic 0
    rw [hy.per_unique hz hr T.red.pos (by simpa using hpy 0) (by rw [hs'.zeroP, hs0])]
    intro t
    exact (div_mul_cancel₀ _ (h.c_ne t)).symm

lemma step : ∃ v, T.Lift (n + 1) v := by
  choose y hp hd hu using (fun (i : Mode a) hi => h.high (i := i) hi)
  let v : ℝ → Slot a := fun t i => if hi : i.degree = n + 1 then y i hi t else s t i
  have hs (t) : Same n (v t) (s t) := by intro i hi; exact dite_eq_right (by omega)
  have he (t) (i : Mode a) (hi : i.degree = n+1) : v t i = y i hi t := dite_eq_left hi
  refine ⟨v, h.bound.trans (Nat.le_succ _), ?_,
    fun t => ((hs t).mono h.bound).trans (h.low t), ?_, ?_, ?_⟩
  · intro t i hi
    exact (dite_eq_right (ne_of_gt hi)).trans (h.zero t i (by omega))
  · intro t x hx i hi
    have hx' := (hx.mono (Nat.le_succ _)).trans (hs _)
    rcases hi.eq_or_lt with hi' | hi'
    · simp only [fun u => he u i hi']
      exact hd i hi' t x hx' ((hx i hi).trans (he t i hi'))
    · have hi'' : i.degree ≤ n := by omega
      simp only [fun u => hs u i hi'']
      exact h.deriv hx' i hi''
  · intro t
    funext i
    unfold v
    split
    · exact hp i _ t
    · rw [h.periodic t]
  · intro s' h' he' hd' t i hi
    rcases hi.eq_or_lt with hi' | hi'
    · rw [he t i hi']
      exact hu i hi' s' h' he' hd' t
    · have hi'' : i.degree ≤ n := by omega
      rw [hs t i hi'']
      exact h.unique h' he' hd' t i hi''

end Lift

lemma reach (n : ℕ) (hn : 2 ≤ n) : ∃ s, T.Lift n s := by
  induction n, hn using Nat.le_induction with
  | base => exact T.start
  | succ _ _ ih => obtain ⟨_, h⟩ := ih; exact h.step

lemma solve : ∃! s : ℝ → Slot a,
    Aligned P g r s ∧ Frame.seam s = e ∧ (s 0).norms = d := by
  have ha := T.red.valid.two_le
  obtain ⟨s, h⟩ := T.reach a ha
  have bound (i : Mode a) : i.degree ≤ a := by
    cases i with
    | ang m => exact Taylor.mem_through.mp m.property
    | _ => simp only [Mode.degree]; omega
  refine ⟨s, ⟨⟨T.red.pos, T.red.periodic, T.red.valid, h.periodic, h.good_self, ?_⟩,
    T.seam (h.low _)⟩, ?_⟩
  · exact fun t => hasDerivAt_pi.mpr fun i => h.deriv (Same.refl _ _) i (bound i)
  · rintro s' ⟨h', he', hd'⟩
    funext t i
    exact h.unique h' he' hd' t i (bound i)

end Target

variable {P : ℝ} {e : Phase} {d : Rates}

lemma Red.slots (h : Red a P g e r) (hr : RayReg P g e (a + 2 : ℕ)) (hd : d.normsOK) :
    Aligned P g r (readSlots a P g e d) ∧ seam (readSlots a P g e d) = e ∧
      (readSlots a P g e d 0).norms = d := by
  have T : Target a P g e (read a P g e) d := ⟨h.present, hr, hd⟩
  rw [← h.read_eq]
  exact Classical.epsilon_spec T.solve.exists

lemma Slot.hd_dilate {s : ℝ → Slot a} {t : ℝ} {u : Slot a} (hs : HasDerivAt s u t) (d : Rates) :
    HasDerivAt (fun t => (s t).dilate d) (u.dilate d.pure) t := by
  have hc := cdDiff (cd_dilate (contDiffAt_id (x := s t)) (contDiffAt_const (c := d)))
  have hf := along hc hs rfl
  refine hf.congr_deriv (ext_X (funext fun x => ?_) ?_)
  · have hd := lin_hasDerivAt (lin_X x) hf
    simp only [id_eq, dilate_X] at hd
    rw [dilate_X]
    exact hd.unique (lin_hasDerivAt (lin_X (d.speed * x)) hs)
  · have hd := lin_hasDerivAt lin_spin hf
    simp only [id_eq, dilate_spin] at hd
    rw [dilate_spin, show d.pure.ω = 0 from rfl, add_zero]
    exact hd.unique ((lin_hasDerivAt lin_spin hs).add_const d.ω)

lemma Slot.OK.dilate_ray {x : Slot a} (hx : x.OK) (hd : d.normsOK) :
    (x.dilate d).ray = rescale d.κ⁻¹ x.ray := by
  rw [Slot.ray, dilate_X, mul_zero, normal, hx.dilate_q hd, mul_zero, dilate_c, mul_inv_rev,
    mul_smul]
  rfl

namespace Aligned

variable {s : ℝ → Slot a} (h : Aligned P g r s)
include h

lemma unique {s' : ℝ → Slot a} {r' : Rates} (h' : Aligned P g r' s')
    (he : seam s' = seam s) (hn : (s' 0).norms = (s 0).norms) :
    s' = s := by
  obtain rfl := h.red.unique (he ▸ h'.red)
  have T : Target a P g (seam s) r' (s 0).norms :=
    ⟨h.red, h.rayReg, (h.ok 0).normsOK⟩
  exact T.solve.unique ⟨h', he, hn⟩ ⟨h, rfl, rfl⟩

lemma readSlots_eq : readSlots a P g (seam s) (s 0).norms = s := by
  obtain ⟨ha, he, hn⟩ := h.red.slots h.rayReg (h.ok 0).normsOK
  exact h.unique ha he hn

lemma dilate (hd : d.normsOK) : Aligned P g r (fun t => (s t).dilate d) :=
  ⟨h.pos, h.periodic_g, h.valid, fun t => congrArg (fun x => x.dilate d) (h.periodic t),
    fun t => (h.good t).dilate hd, fun t => by
      rw [(h.good t).field_dilate h.one_le hd]; exact Slot.hd_dilate (h.hasDerivAt t) _⟩

lemma readSlots_dilate (hd : d.normsOK) :
    readSlots a P g (seam s) d = fun t => (s t).dilate (d.ratio (s 0).norms) := by
  have hs := (h.ok 0).normsOK
  have hr := hd.ratio hs
  have he := (h.dilate hr).readSlots_eq
  have hp : 0 < (d.ratio (s 0).norms).κ := hr 0
  unfold seam at he
  rw [(h.ok 0).dilate_ray hr, normed_rescale (inv_pos.mpr hp), Slot.norms_dilate,
    hs.combine_ratio] at he
  exact he

lemma cd_of_reg {k : ℕ} (hr : RayReg P g (seam s) (a + k : ℕ)) :
    ContDiff ℝ (k + 1 : ℕ) s := by
  induction k with
  | zero => simpa using h.cd₁
  | succ k ih =>
    have hc : ContDiff ℝ k.succ s := ih fun _ ht =>
      (hr _ ht).of_le (Nat.cast_le.mpr (by omega))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (h.hasDerivAt t).differentiableAt, ?_, ?_⟩
    · generalize k.succ = m; simp
    · have hg (t) : ContDiffAt ℝ (k.succ + a : ℕ) g ((s t).pt t) := by
        rw [Nat.add_comm, h.pt]; exact h.red.reg hr t
      rw [show deriv s = _ from funext fun t => (h.hasDerivAt t).deriv]
      exact contDiff_iff_contDiffAt.mpr fun t => cd_field_fixed h.one_le r contDiffAt_id
        hc.contDiffAt (h.ok t) (h.good t).reg.sliced (hg t)

lemma results : AlignedFacts P g r s where
  red := h.red
  rayReg := h.rayReg
  pt := h.pt
  ray_eq t := (h.carry t).2
  pRay_eq := h.pRay_eq
  pCol := h.pCol
  spin := h.spin
  cd := by simpa using h.cd_of_reg (k := 2) h.rayReg
  cd_of_reg := h.cd_of_reg
  readSlots_eq := h.readSlots_eq
  unique := h.unique
  dilate := h.dilate
  readSlots_dilate := h.readSlots_dilate
  nsmul hn :=
    ⟨nsmul_pos h.pos hn.ne', periodic_tx_nsmul h.periodic_g _, h.valid, h.periodic.nsmul _,
      h.good, h.hasDerivAt⟩

end Aligned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
