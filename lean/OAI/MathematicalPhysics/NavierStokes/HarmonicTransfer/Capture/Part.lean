module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.PotentialsAndGrowthUnits
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CaptureActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LoopCone


open OAI.Analysis.AsymptoticField SeparatedParameters
open StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Filter
open scoped Topology

namespace HarmonicTransfer.Capture
open Analysis.AsymptoticField MovingLoop Meridian
variable [Scale]

open scoped FastNormed FastCol FastAv
section

/-! ## Rate and stream scale -/

def rad (x : Pt) := csqrt (1 + 2 * x.1 + x.2 ^ 2)

variable [Score]

/-- Axial velocity unit on our shell. -/
def unit (x : Pt) := rad x ^ voice

/-- Flux (stream) scale. -/
abbrev bill (x) := unit x * rad x ^ 2
/-- Characteristic local rate. -/
abbrev rate (x) := unit x / rad x

section aux
omit [Score]

lemma pow_n (r : ℝ) (n : ℕ) : (cpowN r) ^ n = cpowN (n * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← cpowN_add, Nat.cast_succ, add_mul, one_mul]

lemma rad_sq {x : Pt} (hx : 0 ≤ x.1) : rad x ^ 2 = 1 + 2 * x.1 + x.2 ^ 2 :=
  sq_csqrt (by positivity)

lemma rad_one {x : Pt} (hx : 0 ≤ x.1) : 1 ≤ rad x := by
  apply le_of_sq_le_sq _ (csqrt_nonneg _)
  rw [one_pow, sq_csqrt (by positivity)]
  rw [add_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma rad_pos {x : Pt} (hx : 0 ≤ x.1) : 0 < rad x := zero_lt_one.trans_le (rad_one hx)

lemma rad_shell {x : Pt} (hx : 0 ≤ x.1) : x ∈ shell (rad x) := by
  constructor <;> ctrop [rad_sq hx, hx]

lemma pow_high {a : 𝓡} (h : 1 ≼ₐ a) (n : ℕ) : 1 ≼ₐ a ^ n := by simpa using Arch.pow h n

lemma pow_ladder {a : 𝓡} (h : 1 ≼ₐ a) {m n : ℕ} (le : m ≤ n) : a ^ m ≼ₐ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add]
  simpa using Arch.mul (Arch.refl (a ^ m)) (pow_high h k)

end aux

variable [Params]

/-- Model's cap meets the guard at an affordable crossing radius. -/
class Sea where
  degree : ℕ
  cap : Cap.Shape degree
  high : voice < degree
  pos : 0 < Ex.crossing degree
  sub : Ex.crossing degree < Ex.Rc
  major : Ex.Rc ≤ 2 * Ex.crossing degree
  cheap : (voice + 2 : ℝ) * Ex.crossing degree ≤ 1

variable [Sea]

def wall := crossing Sea.degree
/-- Slow rate of weakening. -/
def mild := weaken Sea.degree
def fee := wall ^ (voice + 2)
def ζ := cpowN (Ex.weaken Sea.degree / 16)

/-- Ratio of cap scale to command scale on the shell. -/
def ratio (x) := (rad x / wall) ^ (Sea.degree - voice)

theorem wall_pos : 0 < wall := cpowN_pos _
theorem fee_pos : 0 < fee := pow_pos wall_pos _
theorem ζ_pos : 0 < ζ := cpowN_pos _
theorem mild_pos : 0 < mild := cpowN_pos _
theorem mild_eq : mild = ζ ^ 16 := by
  unfold mild ζ
  rw [pow_n, weaken]
  congr 1
  norm_num
  ring

theorem ζ_small : ‖ζ‖ < 1 :=
  (norm_cpowN _).trans_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (neg_neg_of_pos Sea.pos) (by positivity)) (by norm_num)))

theorem ζ_neg : ζ ≺ₐ 1 := by ctrop (mode := fine) [ζ_small]

theorem one_lt_wall : 1 < ‖wall‖ :=
  (Real.one_lt_exp_iff.mpr Sea.pos).trans_eq (norm_cpowN _).symm

theorem wall_big : 1 ≺ₐ wall := by ctrop (mode := fine) [one_lt_wall]

/-- Even at the shell where our strong gain estimate starts,
flux scale is negligible compared to crossing **radius**. -/
theorem wall_above : (ζ⁻¹ ^ 100) ^ (voice + 2) ≺ₐ wall := by
  rw [ζ, ← cpowN_neg, pow_n, pow_n]
  have e : ((voice + 2 : ℕ) : ℝ) * (↑(100 : ℕ) * -(Ex.weaken Sea.degree / 16)) =
      Ex.crossing Sea.degree / 16 := by
    push_cast
    rw [Ex.weaken]
    field_simp
  rw [e, wall, crossing]
  have p := Sea.pos
  ctrop (mode := fine) [lin% p]

theorem fee_upper : fee ≤ emissionTimescale := by
  rw [fee, wall, crossing, pow_n, emissionTimescale, cpowN_le]
  push_cast
  exact Sea.cheap

variable [Session]

omit [Params] [Sea] [Session] in
theorem bill_pow (x) : bill x = rad x ^ (voice + 2) := (pow_add ..).symm

-- Bundles of facts for the growth tactic
theorem costs :
    0 < fee ∧ 0 < wall ∧ 0 < ζ ∧ mild = ζ ^ 16 ∧ ζ ≺ₐ 1 ∧
    ζ⁻¹ ^ 200 ≺ₐ wall ∧ wall ^ 100 ≼ₐ fee := by
  refine ⟨fee_pos, wall_pos, ζ_pos, mild_eq, ζ_neg, ?_,
    pow_ladder (by ctrop [wall_big]) ((by decide : 100 ≤ 200).trans
      (Session.big.trans (Nat.le_add_right ..)))⟩
  have e := pow_ladder (a := ζ⁻¹ ^ 100) (by ctrop [ζ_neg, ζ_pos]) (Nat.le_add_left 2 voice)
  ctrop [wall_above, e]

omit [Params] [Sea] in
theorem bills {x : Pt} (hx : 0 ≤ x.1) :
    1 ≤ rad x ∧ 1 ≤ unit x ∧ rad x ^ 2 ≼ₐ unit x ∧ x.1 ≼ₐ rad x ^ 2 ∧ x.2 ≼ₐ rad x :=
  ⟨rad_one hx, one_le_pow₀ (rad_one hx), pow_ladder (Arch.of_le zero_le_one (rad_one hx))
    ((by decide : 2 ≤ 200).trans Session.big), rad_shell hx⟩

/-- Neighborhood where we analyze the dynamics, all the way out to
the valuation radius wall. -/
structure Zone (x : Pt) : Prop where
  valid : 0 ≤ x.1
  radius : ‖rad x‖ ≤ ‖wall‖

namespace Zone

variable {x : Pt}
omit [Session]

theorem positive (hx : Zone x) : 0 < rad x := rad_pos hx.valid
theorem inside (hx : Zone x) : x ∈ shell (rad x) := rad_shell hx.valid
theorem ratio_pos (hx : Zone x) : 0 < ratio x :=
  pow_pos (div_pos hx.positive wall_pos) _

theorem ratio_unit (hx : Zone x) : ‖ratio x‖ ≤ 1 := by
  rw [ratio, norm_pow, norm_div]
  exact pow_le_one₀ (by positivity) ((div_le_one (norm_pos_iff.mpr wall_pos.ne')).mpr hx.radius)

theorem ratio_small (_hx : Zone x) (h : rad x ≺ₐ wall) : ratio x ≺ₐ 1 := by
  have p : rad x / wall ≺ₐ 1 := by ctrop [h]
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt Sea.high).ne'
  rw [ratio, e, pow_succ]
  ctrop [p, Arch.pow_unit (by ctrop [p] : rad x / wall ≼ₐ 1) k]

theorem inner (_hx : Zone x) (h : ratio x ≼ₐ 1) : rad x ≼ₐ wall := by
  by_contra hne
  have p : 1 ≺ₐ rad x / wall := by ctrop [hne, wall_pos]
  have j : (rad x / wall) ^ 1 ≼ₐ ratio x := pow_ladder (by ctrop [p]) (Nat.sub_pos_of_lt Sea.high)
  ctrop [p, j, h]

theorem edge (hx : Zone x) (h : ‖wall‖ ≤ ‖rad x‖) : ζ ≺ₐ ratio x := by
  have : ‖ratio x‖ = 1 := by
    rw [ratio, norm_pow, norm_div, hx.radius.antisymm h,
      div_self (norm_ne_zero_iff.mpr wall_pos.ne'), one_pow]
  ctrop (mode := fine) [ζ_small, this]

theorem tiny (_hx : Zone x) (h : ζ ^ 100 * rad x ≼ₐ 1) : bill x ≺ₐ wall := by
  rw [bill_pow]
  have le : rad x ≼ₐ ζ⁻¹ ^ 100 := by ctrop [h, ζ_pos]
  ctrop [wall_above, Arch.pow le (voice + 2)]

theorem within (hx : Zone x) :
    ζ * rad x ≺ₐ wall ∧ ζ * bill x ≺ₐ fee ∧ ζ * ratio x ≺ₐ 1 := by
  have j : ‖bill x‖ ≤ ‖fee‖ := by
    rw [bill_pow, fee, norm_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx.radius _
  refine ⟨?_, ?_, ?_⟩
  · ctrop (mode := fine) [ζ_small, hx.radius, wall_pos]
  · ctrop (mode := fine) [ζ_small, j, fee_pos]
  · ctrop (mode := fine) [ζ_small, hx.ratio_unit]

end Zone

/-! ## Cap profiles -/

def lens : Pt → Pt := dil Rc⁻¹
/-- Unmodulated cap velocity profile. -/
def lid : Profile := fun y => Rc * Sea.cap.F (lens y)
def spin : Profile := fun y => Sea.cap.spin (lens y)

omit [Session]

omit [Score] [Sea] in
theorem rc_pos : 0 < Rc := cpowN_pos _

theorem rc_upper : Rc ≤ wall ^ 2 := by
  rw [Rc, wall, crossing, pow_n, cpowN_le]
  push_cast
  exact Sea.major

def room := lens ⁻¹' Cap.page

omit [Score] [Sea] in
lemma lens_regular : Regular lens := by unfold lens dil; fun_prop

omit [Score] [Sea] in
lemma room_open : IsOpen room :=
  Cap.op_page.preimage (show Continuous lens by unfold lens dil; fun_prop)

lemma lid_reg : RegularOn lid room :=
  (RegularOn.const _).mul (Sea.cap.reg_F.comp (lens_regular.mono (subset_univ _)) (fun _ h => h))

-- Scale of the cap: agrees with guard scale exactly at crossing.
private lemma balance {x : Pt} :
    Rc * (Cap.base * (Rc⁻¹ * rad x) ^ Sea.degree) = ratio x * unit x := by
  have e : Rc * Cap.base * Rc⁻¹ ^ Sea.degree = wall⁻¹ ^ (Sea.degree - voice) := by
    rw [Rc, Cap.base, wall, crossing, ← cpowN_neg, ← cpowN_neg,
      pow_n, pow_n, ← cpowN_add, ← cpowN_add]
    congr 1
    have nz : (Sea.degree - voice : ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast Sea.high)).ne'
    rw [Nat.cast_sub Sea.high.le, Ex.crossing]
    field_simp; ring
  rw [ratio, unit, mul_pow, ← mul_assoc, ← mul_assoc, e, div_eq_inv_mul, mul_pow,
    mul_assoc _ ((rad x) ^ _), ← pow_add, Nat.sub_add_cancel Sea.high.le]

namespace Zone
variable {x : Pt}

lemma zoom (hx : Zone x) : Rc⁻¹ * rad x ≺ₐ 1 := by
  have : ‖wall‖ < ‖Rc‖ := by
    rw [wall, crossing, Rc, norm_cpowN, norm_cpowN]
    exact Real.exp_lt_exp.mpr Sea.sub
  ctrop (mode := fine) [this, hx.radius]

lemma face (hx : Zone x) : lens x ∈ Cap.face := by
  have hn : 0 ≤ (lens x).1 := mul_nonneg (sq_nonneg _) hx.valid
  refine ⟨⟨.of_le hn, .of_le ?_⟩, hn⟩
  dsimp [lens, dil]
  ctrop [hx.zoom, hx.inside.1]

lemma mem (hx : Zone x) : x ∈ room := ⟨hx.face.1, trivial⟩

lemma size (hx : Zone x) : Cap.size (lens x) ≼ₐ Rc⁻¹ * rad x := by
  dsimp [Cap.size, lens, dil]
  ctrop [hx.inside.1, hx.inside.2, hx.valid]

lemma small (hx : Zone x) : Cap.size (lens x) ≤ 1 := by ctrop [hx.size, hx.zoom]

lemma lower (hx : Zone x) (h : 1 ≺ₐ rad x) : Rc⁻¹ * rad x ≼ₐ Cap.size (lens x) := by
  dsimp [Cap.size, lens, dil]
  ctrop [rad_sq hx.valid, h, hx.valid]

omit [Score] [Params] [Sea] in
private lemma arch_tail (m n : ℕ) (p q : 𝓡) (hp : p ≼ₐ q) (hq : q ≼ₐ 1) (qn : q ≠ 0) :
    p ^ (m - n) ≼ₐ q ^ m / q ^ n := by
  refine Arch.trans (Arch.pow hp _) ?_
  rcases le_total n m with h | h
  · rw [pow_sub₀ _ qn h, div_eq_mul_inv]
    exact Arch.refl _
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    ctrop [pow_ne_zero m qn, pow_ne_zero j qn, Arch.pow_unit hq j]

private lemma core (hx : Zone x) {n : ℕ} {f : Profile}
    (r : RegularOn f Cap.page) (h : Cap.CoreOrder n f) :
    Gust (Rc⁻¹ * rad x) (lens x) f (Cap.base * (Rc⁻¹ * rad x) ^ n) := by
  have nz := mul_ne_zero (inv_ne_zero rc_pos.ne') hx.positive.ne'
  have jh : Cap.page ∈ 𝓝 (lens x) := by
    apply IsOpen.mem_nhds Cap.op_page
    exact hx.mem
  refine gust_axes nz (r.regAt jh) (fun i j => ?_)
  rw [mul_div_assoc]
  exact Arch.trans (h _ hx.face hx.small i j)
    (Arch.mul (Arch.refl _) (arch_tail _ _ _ _ hx.size (by ctrop [hx.zoom]) nz))

/-- Velocity profile cost, with shell derivatives. -/
lemma lid_ok (hx : Zone x) : Gust (rad x) x lid (ratio x * unit x) := by
  rw [← balance (x := x)]
  exact (hx.core Sea.cap.reg_F Sea.cap.core).scale Rc _ hx.inside

lemma lid_pos (hx : Zone x) : 0 ≤ lid x :=
  mul_nonneg rc_pos.le (Sea.cap.positive.nonneg _ hx.face)

lemma lid_lower (hx : Zone x) (h : 1 ≺ₐ rad x) : ratio x * unit x ≼ₐ lid x := by
  have j := Sea.cap.positive.lower _ hx.face
  rw [min_eq_left hx.small] at j
  rw [lid, ← balance (x := x)]
  exact Arch.mul (Arch.refl _) (Arch.trans (Arch.mul (Arch.refl _) (Arch.pow (hx.lower h) _)) j)

lemma lid_dir (hx : Zone x) (v) :
    D lid x v = Rc * D Sea.cap.F (lens x) (lens v) := by
  have j := Sea.cap.reg_F.regAt (Cap.op_page.mem_nhds hx.mem)
  have p : HasRegularDerivAlongAt x v lens (lens v) := dil_cd ..
  unfold lid
  rw [D, ((HasRegularDerivAlongAt.const Rc).mul (p.after Sea.cap.F j)).eqn, zero_mul, zero_add]

/-- Strict gain from cancellation by homogeneity at leading order. -/
lemma euler (hx : Zone x) :
    D lid x (2 * x.1, x.2) - Sea.degree * lid x ≺ₐ ratio x * unit x := by
  rw [hx.lid_dir]
  let e := Cap.euler Sea.degree Sea.cap.F (lens x)
  have dir : lens (2 * x.1, x.2) = (2 * (lens x).1, (lens x).2) := by
    simp [lens, dil]
    ring
  rw [dir, dd]
  convert show Rc * e ≺ₐ ratio x * unit x from ?_ using 1
  · simp only [e, Cap.euler, lid]
    ring
  · have v : e ≼ₐ Cap.base * (Rc⁻¹ * rad x) ^ (Sea.degree + 1) :=
      Arch.trans (Sea.cap.core_euler _ hx.face hx.small 0 0)
        (Arch.mul (Arch.refl _) (Arch.pow hx.size _))
    rw [pow_succ] at v
    have pu : 0 < unit x := pow_pos hx.positive _
    ctrop [v, balance (x := x), hx.zoom, hx.ratio_pos, pu]

lemma spin_ok [Session] (hx : Zone x) : Gust (rad x) x spin (fee ^ 4) := by
  have j := (hx.core Sea.cap.reg_spin Sea.cap.core_spin).scale 1 Rc⁻¹ hx.inside
  simp only [one_mul] at j
  refine j.raise ?_
  have two := (show 2 ≤ 200 by decide).trans (Session.big.trans Sea.high.le)
  rw [pow_sub₀ _ (mul_ne_zero (inv_ne_zero rc_pos.ne') hx.positive.ne') two]
  ctrop [rc_pos, balance (x := x), costs, bills hx.valid, hx.within, rc_upper]

end Zone
end

/-!
## The two program parts (either orientation)

Carry both programs in models written in play clock (`t = play s`).
The disk program runs reversed: its sign is flipped so the
highest coefficient is always positive.
-/

inductive Part | disk | neck
deriving DecidableEq

namespace Part

def sign : Part → 𝓡
  | disk => -1
  | neck => 1

variable (p : Part)

lemma sign_mul : p.sign * p.sign = 1 := by cases p <;> simp [sign]
lemma sign_one : p.sign ≼ₐ 1 := by ctrop [p.sign_mul]

variable [Score] [Session]

def song : Part → Avg.Program voice
  | disk => Session.dp
  | neck => Session.np

def target : Part → (𝓡 → PolyB voice 𝓡)
  | disk => Session.dm
  | neck => Session.nm

def sigma : Part → 𝓡
  | disk => 0
  | neck => 1

lemma side :
    MovingLoop.Side p.sign Session.cone Session.high
      Session.beta Session.error p.song p.target p.sigma := by
  cases p
  · exact Session.dw
  · exact Session.nw

lemma guarded : Guarded Session.cone⁻¹ Session.high p.song p.sign :=
  p.side.guarded Session.cone_ok Session.high_ok (limited_real.mpr p.sign_one)

lemma works : Avg.Works p.song ticks p.sigma p.target := p.side.works

/-- Axial dilation factor. -/
def d (t) := p.song.d (p.sign * t)
/-- Rapid strain rate (contribution to axial velocity gradient). -/
def fast (t) := dirDerivWithin univ 1 p.d t / p.d t

lemma d_regular : Regular p.d :=
  p.works.regular_d.comp ((RegularOn.const _).mul RegularOn.id) (fun _ _ => trivial)

lemma d_range (t) : 1 / 2 ≤ p.d t ∧ p.d t ≤ 2 := p.works.range_d _
lemma d_pos (t) : 0 < p.d t := (by norm_num : (0 : 𝓡) < 1 / 2).trans_le (p.d_range t).1
lemma d_zero : p.d 0 = 1 := by simp [d, p.works.zero_d]

abbrev Idx := Fin (voice + 1)
abbrev tip := Fin.last voice

def one : Idx := ⟨1, by have := Session.big; omega⟩

lemma one_mem : one ∈ Finset.univ.erase tip := by
  simp [tip]
  intro h
  have hv : 1 = voice := congrArg Fin.val h
  have := Session.big; omega

/-- Mode coefficients, with sign already incorporated. -/
def coeff (i : Idx) (t) := p.sign * p.song.cmd (p.sign * t) i
/-- Replace degree-one coefficient to remove `fast`. -/
def soft (i : Idx) (t) := if i = one then p.sign * p.sigma else p.coeff i t

lemma coeff_tip (t) : p.coeff tip t = Session.beta := by
  rw [coeff, tip, p.side.top, ← mul_assoc, p.sign_mul, one_mul]

lemma coeff_regular (i) : Regular (p.coeff i) :=
  (RegularOn.const _).mul ((p.works.regular_cmd.comp ((RegularOn.const _).mul RegularOn.id)
    (fun _ _ => trivial)).apply i)

lemma coeff_one (t) : p.coeff one t = p.sign * p.sigma + p.fast t := by
  have s : HasRegularDerivAlongAt t 1 (fun t => p.sign * t) p.sign := by jets; ring
  have f := (s.after _ (p.works.regular_d.regAt univ_mem)).eqn

  unfold coeff fast d
  rw [p.works.linear_cmd _ _ rfl, f, dirDerivWithin_univ, fderiv_eq_smul_deriv, smul_eq_mul]
  ring

lemma soft_bound (i t) : p.soft i t ≼ₐ 1 := by
  by_cases h : i = one
  · have j : p.sigma ≼ₐ 1 := by cases p <;> unfold sigma <;> simp <;> ctrop
    rw [soft, ite_eq_left h]
    ctrop [p.sign_one, j]
  have j : p.song.cmd (p.sign * t) i ≼ₐ 1 :=
    (p.works.lower_cmd _ i (fun e => h (Fin.ext e))).scalar
  rw [soft, ite_eq_right h, coeff]
  ctrop [p.sign_one, j]

lemma coeff_jet (i t) : StandardScale.VJet .arch (Avg.steps ticks) (p.coeff i) t ticks := by
  have m : PositiveOrderJetBound (Avg.steps ticks) (fun t => p.sign * t) t (Avg.steps ticks) := by
    refine (.const_smul (PositiveOrderJetBound.id ?_ (Subset.refl (Avg.steps ticks))) p.sign ?_)
    · change 0 * ticks ≼ₐ 1; ctrop
    · intro a ha
      change (p.sign * a) * ticks ≼ₐ 1
      ctrop [p.sign_one, show a * ticks ≼ₐ 1 from ha]
  have j := ((p.works.bound_cmd _).comp m).apply i
  have q : Limited p.sign := limited_real.mpr p.sign_one
  have h := (VJet.const (v := .arch) (A := 1) q).mul j
  rw [one_mul] at h
  exact h

/-- Lower-degree sum for given coefficients. -/
def slope (c : Idx → 𝓡) : Profile :=
  fun y => ∑ i ∈ Finset.univ.erase tip, c i * top i.val y

omit [Session] in
lemma slope_cost {y : Pt} (hy : 0 ≤ y.1) {c : Idx → 𝓡} {m : 𝓡} (h : ∀ i, c i ≼ₐ m) :
    Gust (rad y) y (slope c) (m * unit y / rad y) := by
  refine .sum ?_
  intro i hi
  have r := rad_pos hy
  refine ((gust_const ..).mul (gust_top (rad_shell hy) r.ne' _)).mono ?_
  have ni : i.val ≠ voice := fun e => (Finset.mem_erase.mp hi).1 (Fin.ext e)
  have j : rad y ^ i.val * rad y ≤ unit y := by
    rw [← pow_succ, unit]
    exact pow_le_pow_right₀ (rad_one hy) (by have := i.isLt; omega)
  change _ ≼ₐ _
  ctrop [h i, r, j, pow_pos r i.val]

/-- Full lower-degree sum. Time derivatives `lo1`, `lo2`. -/
def lo (t) := slope (fun i => p.coeff i t)
abbrev fstCmd (i : Idx) := dirDerivWithin univ 1 (p.coeff i)
abbrev sndCmd (i : Idx) := dirDerivWithin univ 1 (p.fstCmd i)
def lo1 (t) := slope (fun i => p.fstCmd i t)
def lo2 (t) := slope (fun i => p.sndCmd i t)
/-- Lower-degree sum without rapid strain. -/
def quiet (t) := slope (fun i => p.soft i t)

lemma quiet_eq (t y) : p.lo t y = p.quiet t y + p.fast t * y.2 := by
  rw [← sub_eq_iff_eq_add']
  unfold lo quiet slope
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem one one_mem]
  · dsimp only
    rw [soft, ite_eq_left rfl, coeff_one]
    have : top one.val y = y.2 := by
      change top 1 y = _
      simp [top, Bin.eval, zon, zonCoeff]
    rw [this]
    ring
  · intro i hi j
    dsimp only
    rw [soft, ite_eq_right j, sub_self]

/-- At join only the top remains (of the commanded modes). -/
lemma seam (y) : p.lo 0 y = 0 := by
  unfold lo slope
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  rw [coeff, mul_zero, p.side.seam i (Finset.mem_erase.mp hi).1]
  ring

section Time

open Function

omit [Session] in
lemma slope_regular {c : Idx → 𝓡 → 𝓡} (hc : ∀ i, Regular (c i)) :
    Regular (uncurry (fun t => slope (fun i => c i t))) := by
  unfold slope uncurry
  exact RegularOn.sum (s := Finset.univ.erase tip) (S := univ) (fun i _ =>
    ((hc i).comp (RegularOn.id.fst) (fun _ _ => trivial)).mul
      ((top_regular i.val).comp RegularOn.id.snd (fun _ _ => trivial)))

omit [Session] in
lemma slope_dt {t} {c : Idx → 𝓡 → 𝓡} {d} (hc : ∀ i, HasRegularDerivAlongAt t 1 (c i) (d i)) (y) :
    HasRegularDerivAlongAt t 1 (fun t => slope (fun i => c i t) y) (slope d y) := by
  unfold slope
  exact .sum _ (fun i => ((hc i).mul (.const _)).of_eq (by simp))

lemma lo_regular : Regular (uncurry p.lo) := slope_regular p.coeff_regular

lemma lo1_regular : Regular (uncurry p.lo1) :=
  slope_regular (fun i => (p.coeff_regular i).cd uniqueDiffOn_univ 1)

lemma lo_dt (t y) : HasRegularDerivAlongAt t 1 (fun t => p.lo t y) (p.lo1 t y) :=
  slope_dt (fun i => ((p.coeff_regular i).regAt univ_mem).cdat 1) y

lemma lo1_dt (t y) : HasRegularDerivAlongAt t 1 (fun t => p.lo1 t y) (p.lo2 t y) :=
  slope_dt (fun i => (((p.coeff_regular i).regAt univ_mem).cd 1).cdat 1) y

end Time

variable [Params] [Sea]

lemma coeff_bound (i t) :
    p.coeff i t ≼ₐ ζ⁻¹ ∧ p.fstCmd i t ≼ₐ ζ⁻¹ ∧ p.sndCmd i t ≼ₐ ζ⁻¹ := by
  have hn : ‖ticks‖ ≤ 1 := by
    -- polylog to valuation
    exact (VScale.le.norm (v := .poly) ticks_poly).trans (norm_one.le)
  have h₁ : ticks ≼ₐ ζ⁻¹ := by ctrop (mode := fine) [hn, ζ_small, ζ_pos]
  have h₂ : ticks * ticks ≼ₐ ζ⁻¹ := by ctrop (mode := fine) [hn, ζ_small, ζ_pos]
  have h₃ : ticks * (ticks * ticks) ≼ₐ ζ⁻¹ := by ctrop (mode := fine) [hn, ζ_small, ζ_pos]
  have j := p.coeff_jet i t
  have s : VSpan .arch (Avg.steps ticks) ticks 1 := by
    have e : ticks • ticks⁻¹ = 1 := mul_inv_cancel₀ ticks_pos.ne'
    rw [← e]
    refine .smul (Arch.refl _) ?_
    exact show ticks⁻¹ * ticks ≼ₐ 1 by ctrop
  have k := j.offset.dirDerivWithin_span s
  exact ⟨Arch.trans j.scalar h₁, Arch.trans k.scalar h₂,
    Arch.trans (k.offset.dirDerivWithin_span s).scalar h₃⟩

lemma lo_cost (t) {y} (hy : 0 ≤ y.1) : Gust (rad y) y (p.lo t) (ζ⁻¹ * unit y / rad y) :=
  slope_cost hy (fun i => (p.coeff_bound i t).1)

lemma lo1_cost (t) {y} (hy : 0 ≤ y.1) : Gust (rad y) y (p.lo1 t) (ζ⁻¹ * unit y / rad y) :=
  slope_cost hy (fun i => (p.coeff_bound i t).2.1)

lemma lo2_cost (t) {y} (hy : 0 ≤ y.1) : Gust (rad y) y (p.lo2 t) (ζ⁻¹ * unit y / rad y) :=
  slope_cost hy (fun i => (p.coeff_bound i t).2.2)

end Part

/-! ## Meridian flux -/

/-- Stream with profile `f`. -/
def flux (f : Profile) : Profile := fun x => x.1 * f x
/-- Resulting Hamiltonian velocity. -/
def wind (f : Profile) : Pt → Pt := fun x => (-dz (flux f) x, da (flux f) x)
/-- Radial rate of transverse position. -/
def drift (f : Profile) : Profile := fun x => - dz f x / 2

variable {f g : Profile} {y : Pt}

lemma wind_eq (h : RegularAt f y) :
    wind f y = (-y.1 * dz f y, Cap.axial f y) := by
  unfold wind dz da flux
  rw [← D, ← D, d_mulA h, d_mulA h]
  simp [D, Cap.axial, da]

lemma wind_add (hf : RegularAt f y) (hg : RegularAt g y) :
    wind (fun x => f x + g x) y = wind f y + wind g y := by
  rw [wind_eq (hf.add hg), wind_eq hf, wind_eq hg]
  unfold dz Cap.axial da
  rw [((hf.cdat _).add (hg.cdat _)).eqn, ((hf.cdat _).add (hg.cdat _)).eqn]
  ext <;> simp <;> ring

lemma wind_mul (hf : RegularAt f y) (a : 𝓡) :
    wind (fun x => a * f x) y = a • wind f y := by
  rw [wind_eq ((RegularAt.const _).mul hf), wind_eq hf]
  unfold dz Cap.axial da
  rw [((HasRegularDerivAlongAt.const a).mul (hf.cdat _)).eqn,
    ((HasRegularDerivAlongAt.const a).mul (hf.cdat _)).eqn]
  ext <;> simp <;> ring

lemma wind_top (b : ℕ) : wind (top b) = lead b := by
  funext x
  unfold wind dz da flux top lead ham; rw [dirDerivWithin_univ, dirDerivWithin_univ]

lemma Gust.flux_cost {k : 𝓡} (hy : 0 ≤ y.1) (h : Gust (rad y) y f k) :
    Gust (rad y) y (flux f) (rad y ^ 2 * k) := (gust_fst (rad_shell hy)).mul h

lemma Gust.wind_cost {k : 𝓡} (hy : 0 ≤ y.1) (h : Gust (rad y) y f k) :
    (wind f y).1 ≼ₐ rad y * k ∧ (wind f y).2 ≼ₐ k := by
  dsimp [wind]
  have n := (rad_pos hy).ne'
  have g := h.flux_cost hy
  exact ⟨by ctrop [(g.second n).val], by ctrop [n, (g.first n).val]⟩

open Function

variable [Score]

def high (b : 𝓡) : Profile := fun y => b * top voice y

lemma wind_high (b y) : wind (high b) y = b • lead voice y := by
  unfold high
  rw [wind_mul ((top_regular _).regAt univ_mem), wind_top]

lemma high_cost {b} (hb : b ≼ₐ 1) (hy : 0 ≤ y.1) :
    Gust (rad y) y (high b) (unit y) :=
  ((gust_const ..).mul (gust_top (rad_shell hy) (rad_pos hy).ne' _)).mono
    (Arch.mul_unit hb (Arch.refl _))

variable [Session]

/-- Top mode. -/
def solo : Profile := high Session.beta

lemma beta_ok : 0 < Session.beta ∧ Session.beta ≼ₐ 1 ∧ 1 ≼ₐ Session.beta := Session.beta_ok

lemma solo_regular : Regular solo := (RegularOn.const _).mul (top_regular _)

lemma wind_solo (y) : wind solo y = Session.beta • lead voice y := wind_high ..

lemma solo_cost (hy : 0 ≤ y.1) : Gust (rad y) y solo (unit y) :=
  high_cost beta_ok.2.1 hy

variable (p : Part)

/-- Command without rapid strain. -/
def Part.air (t : 𝓡) : Profile := fun y => solo y + p.quiet t y

variable [Params] [Sea]

/-- Cap modulation. -/
def clock (t : 𝓡) : 𝓡 := 1 - mild * t
/-- Modulated cap profile. -/
def stroke (t : 𝓡) : Profile := fun y => clock t * lid y

namespace Part

/-- Profile of the model stream per unit play time. -/
def F (t : 𝓡) : Profile := fun y => solo y + p.lo t y + stroke t y
/-- Explicit time derivative. -/
def F1 (t : 𝓡) : Profile := fun y => p.lo1 t y - mild * lid y

/-- Total profile `F` without rapid strain. -/
def base (t : 𝓡) : Profile := fun y => p.air t y + stroke t y

end Part

/-- Spacetime domain of the coefficients. -/
abbrev deck := (univ : Set 𝓡) ×ˢ room

section

omit [Session]

lemma clock_regular : Regular clock := by unfold clock; fun_prop

lemma stroke_reg : RegularOn (uncurry stroke) deck :=
  (clock_regular.comp RegularOn.id.fst (fun _ _ => trivial)).mul
    (lid_reg.comp RegularOn.id.snd (fun _ h => h.2))

lemma clock_ok {t : 𝓡} (h : ‖t‖ ≤ 1) :
    0 < clock t ∧ clock t ≼ₐ 1 ∧ 1 ≼ₐ clock t := by
  have j : mild * t ≺ₐ 1 := by ctrop (mode := fine) [h, ζ_small, mild_eq]
  unfold clock
  exact ⟨sub_pos.mpr (by ctrop [j]), by ctrop [j], by ctrop [j]⟩

lemma stroke_cost (hy : Zone y) {t} (h : ‖t‖ ≤ 1) :
    Gust (rad y) y (stroke t) (ratio y * unit y) :=
  ((gust_const ..).mul hy.lid_ok).mono (Arch.mul_unit (clock_ok h).2.1 (Arch.refl _))

end

namespace Part

lemma F_reg : RegularOn (uncurry p.F) deck :=
  ((solo_regular.comp RegularOn.id.snd (fun _ _ => trivial)).add
    (p.lo_regular.mono (subset_univ _))).add stroke_reg

lemma F1_reg : RegularOn (uncurry p.F1) deck :=
  (p.lo1_regular.mono (subset_univ _)).sub
    ((RegularOn.const _).mul (lid_reg.comp RegularOn.id.snd (fun _ h => h.2)))

lemma F_dt (t y) : HasRegularDerivAlongAt t 1 (fun t => p.F t y) (p.F1 t y) := by
  unfold F stroke clock F1
  have := p.lo_dt t y
  jets
  ring

lemma F1_dt (t y) : HasRegularDerivAlongAt t 1 (fun t => p.F1 t y) (p.lo2 t y) :=
  ((p.lo1_dt t y).sub (HasRegularDerivAlongAt.const _)).of_eq (by ring)

lemma F_join (q : Part) : p.F 0 = q.F 0 := by
  unfold F
  simp_rw [seam]

lemma F_base (t y) : p.F t y = p.base t y + p.fast t * y.2 := by
  rw [F, base, air, quiet_eq]
  ring

end Part

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
