module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapGal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Wt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Galerkin compactness

An oscillator ball has a simple compact model in Hermite coordinates.
Under a Lipschitz assumption this extends to curves. We prove this
first in an abstract setting for the ultraproduct of normed spaces.
One has to give a model that is both sound and complete with the
*exact* bounds. For this we show that Lipschitz curves in K admit
raw lifts with the same bounds:

* shrink a little to have strictness;
* sample to get strict inequalities for Lipschitz;
* transfer and overspill the strict inequalities until
  mesh and shrinking go to zero in K;
* interpolate linearly.

This allows the use of extremal principles on function spaces.
The oscillator balls are for a degree cutoff of arbitrarily high cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Court

set_option autoImplicit false

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
open Ultra
open scoped FastAdd

-- All lemmas internal, group related hypotheses.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

/-! ### Polygonal interpolation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mix (u : ℤ → E) (n : ℤ) (t : ℝ) := (1-t) • u n + t • u (n + 1)
def polygon (u : ℤ → E) (x : ℝ) := mix u ⌊x⌋ (Int.fract x)

lemma polygon_lip {u : ℤ → E} {L : ℝ} (h : ∀ i, dist (u i) (u (i + 1)) ≤ L)
    (x y : ℝ) :
    dist (polygon u x) (polygon u y) ≤ L * |x - y| := by
  have line (i) {a b} (hab : a ≤ b) :
      dist (mix u i a) (mix u i b) ≤ L * (b-a) := by
    rw [dist_eq_norm, show mix u i a - mix u i b = (b-a) • (u i - u (i + 1)) by unfold mix; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), ← dist_eq_norm,
      mul_comm]
    gcongr; exact h i
  have grid (i j) (hij : i ≤ j) : dist (u i) (u j) ≤ L * (↑j - ↑i) := by
    induction j, hij using Int.leInduction with
    | base => simp
    | succ j _ ih =>
      refine (dist_triangle _ (u j) _).trans ((add_le_add ih (h j)).trans_eq ?_)
      push_cast; ring
  wlog w : x ≤ y generalizing x y
  · rw [dist_comm, abs_sub_comm]
    exact this y x (le_of_not_ge w)
  rw [abs_of_nonpos (sub_nonpos.mpr w), neg_sub]
  unfold polygon
  rcases (Int.floor_mono w).eq_or_lt with e|e
  · unfold Int.fract
    rw [e]
    exact (line _ (sub_le_sub_right w _)).trans_eq (by ring)
  · refine (dist_triangle4 _ (mix u ⌊x⌋ 1) (mix u ⌊y⌋ 0) _).trans
      ((add_le_add (add_le_add (line _ (Int.fract_lt_one x).le)
        (show _ ≤ L * ((⌊y⌋:ℝ)- ((⌊x⌋:ℝ) + 1)) from ?_)) (line _ (Int.fract_nonneg y))).trans_eq ?_)
    · simpa [mix] using grid (⌊x⌋+1) ⌊y⌋ (by omega)
    unfold Int.fract; ring

def T : ℝ := 2 * Real.pi
lemma tp : 0 < T := mul_pos zero_lt_two Real.pi_pos
def step (n : ℕ) := T / n

def spline (n : ℕ) (g : ℝ → E) (x : ℝ) :=
  polygon (fun i => g (i * step n)) (x / step n)

structure RawPath (V : Submodule ℝ E) (R L : ℝ) (g : ℝ → E) : Prop where
  per : Function.Periodic g T
  mem (x) : g x ∈ V
  norm (x) : ‖g x‖ ≤ R
  lip (x y) : dist (g x) (g y) ≤ L * |x - y|

lemma spline_ok {n : ℕ} {V : Submodule ℝ E} {R L : ℝ} {g : ℝ → E}
    (hn : 0 < n) (hp : Function.Periodic g T) (h : ∀ x, g x ∈ V ∧ ‖g x‖ ≤ R ∧
      dist (g x) (g (x + step n)) ≤ L * step n) :
    RawPath V R L (spline n g) := by
  have s : 0 < step n := div_pos tp (by positivity)
  constructor
  · intro x
    have b : (n:ℝ) * step n = T := by rw [step]; field_simp
    rw [spline, spline, polygon, polygon, add_div, (div_eq_iff s.ne').mpr b.symm,
      Int.floor_add_natCast, Int.fract_add_natCast]
    unfold mix; push_cast
    rw [add_mul, b, hp, add_right_comm _ (n:ℝ) 1, add_mul (_ + 1), b, hp]
  · exact fun x => V.add_mem (V.smul_mem _ (h _).1) (V.smul_mem _ (h _).1)
  · intro x
    rw [spline, polygon, mix, ← mem_closedBall_zero_iff]
    exact convex_closedBall _ _
      (mem_closedBall_zero_iff.mpr (h _).2.1) (mem_closedBall_zero_iff.mpr (h _).2.1)
      (sub_nonneg.mpr (Int.fract_lt_one _).le) (Int.fract_nonneg _) (sub_add_cancel _ _)
  · intro x y
    refine (polygon_lip (L := L * step n) (fun i => ?_) _ _).trans_eq ?_
    · push_cast; rw [add_mul, one_mul]; exact (h _).2.2
    rw [← sub_div, abs_div, abs_of_pos s]; field_simp

def anchor (n : ℕ) (x : ℝ) : ℝ := ⌊x / step n⌋ * step n

lemma spline_anchor {n : ℕ} (hn : 0 < n) (g : ℝ → E) (x : ℝ) :
    spline n g (anchor n x) = g (anchor n x) ∧
    |x - anchor n x| ≤ step n := by
  have s : 0 < step n := div_pos tp (by positivity)
  rw [anchor, spline, polygon, mul_div_cancel_right₀ _ s.ne',
    Int.floor_intCast, Int.fract_intCast]
  refine ⟨by simp [mix], ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ s).mp (Int.floor_le _))),
    sub_le_iff_le_add']
  exact ((div_lt_iff₀ s).mp (Int.lt_floor_add_one _)).le.trans_eq (by ring)

/-! ### Abstract path compactness -/

variable [Zoom]
variable {A : Type} [Reps A E]

/-- To say that A is precisely the readable part of an ultraproduct of
real normed spaces (allowed to vary as a subspace of E), with equality
in A corresponding to raw distance flat. We specify this using the
availability of norm and distance gauges, neither requiring algebraic
operations on A nor assuming an algebraic model of the operations. -/
structure Room (N : A → K) (D : A → A → K) where
  v : Hy (Submodule ℝ E)
  ok {x : Hy E} {a : A} : Reads a x → Ev (x ∈ v)
  sound {x : Hy E} : Ev (x ∈ v) → Moderate ‖x‖ → ∃ a : A, Reads a x
  norm {x : Hy E} {a} : Reads a x → Reads (N a) ‖x‖
  dist {x y : Hy E} {a b} : Reads a x → Reads b y → Reads (D a b) (dist x y)
  sep {a b} : D a b ≤ 0 → a = b

def pathSet (N : A → K) (D : A → A → K) (R L : K) : Set (MapZ K A) :=
  {f | PeriodicAngle f ∧ (∀ t, N (f t) ≤ R) ∧ ∀ t s, D (f t) (f s) ≤ L * |t-s|}

variable {N : A → K} {D : A → A → K} {R L : K} {r l : Hy ℝ}

lemma turn : Reads (2 * K.pi) T := Reads.mul (.ofNat 2) (.real _)

lemma soundPath (C : Room N D) (hr : Reads R r) (hl : Reads L l)
    {g : Hy (ℝ → E)} (h : Ev (RawPath C.v r l g)) :
    ∃ f ∈ pathSet N D R L, Reads f g := by
  have s (x : Hy ℝ) : ∃ a : A, Reads a (g x) :=
    C.sound (h.mono fun a => a.mem x)
      (hr.moderate.of_bound (.of_le (.of_forall (norm_nonneg _)) (h.mono fun a => a.norm x)))
  have lip {x y : Hy ℝ} {t u : K} {a b : A} (tx : Reads t x) (uy : Reads u y)
      (ax : Reads a (g x)) (by' : Reads b (g y)) : D a b ≤ L * |t-u| :=
    (C.dist ax by').le (hl.mul (tx.sub uy).abs) (h.mono fun a => a.lip _ _)
  choose f hf using (fun t : K => s (rep t))
  have m : Models f g := by
    intro t _ x tx
    obtain ⟨a, ha⟩ := s x
    have : f t = a := C.sep ((lip (.rep t) tx (hf t) ha).trans_eq (by simp))
    exact this.symm ▸ ha
  refine ⟨⟨f, _, m⟩, ⟨?_, fun t => (C.norm (hf t)).le hr (h.mono fun a => a.norm _),
    fun t s => lip (.rep t) (.rep s) (hf t) (hf s)⟩, m⟩
  rintro t k ⟨z, hz⟩
  exact (m (Set.mem_univ _) ((Reads.rep t).add (turn.mul hz))).eq (hf t)
    (h.mono fun a => by rw [mul_comm]; exact a.per.int_mul z _)

def frac (x : ℝ) := x - T * ⌊x/T⌋

lemma frac_bound (x : ℝ) : 0 ≤ frac x ∧ frac x ≤ T :=
  ⟨sub_nonneg.mpr ((le_div_iff₀' tp).mp (Int.floor_le _)),
    sub_le_iff_le_add'.mpr
      (((div_lt_iff₀' tp).mp (Int.lt_floor_add_one (x/T))).le.trans_eq (by ring))⟩

lemma fracM (x : Hy ℝ) : Moderate (frac x) :=
  (Moderate.const T).of_bound (.of_le (.of_forall (frac_bound _).1) (.of_forall (frac_bound _).2))

lemma period_model (f : MapZ K A) (hf : PeriodicAngle f) :
    ∃ g : Hy (ℝ → E), Models f g ∧ Ev (Function.Periodic g T) := by
  obtain ⟨g, m⟩ := f.lifts
  refine ⟨fun x => g (frac x), ?_, .of_forall (fun x => congrArg g ?_)⟩
  · intro t _ x tx
    obtain ⟨z, hz⟩ := (fracM x).exists_value
    have hk : IntK ((t-z)/(2 * K.pi)) :=
      ⟨⌊x/T⌋, ((tx.sub hz).div turn (mul_ne_zero two_ne_zero K.pi_pos.ne')).congr
        (.of_forall (by
          intro i
          change (x - frac x) / T = _; rw [frac, sub_sub_cancel, mul_div_cancel_left₀ _ tp.ne']))⟩
    have e := hf z hk
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne'), add_sub_cancel] at e
    rw [e]
    exact m (Set.mem_univ _) hz
  · rw [frac, frac, add_div, div_self tp.ne', Int.floor_add_one]
    push_cast; ring

lemma spill_step (P : Hy (ℕ → Prop))
    (h : ∀ n : Hy ℕ, Ev (0 < n) → Moderate ↑n → Ev (P n)) :
    ∃ n : Hy ℕ, Ev (0 < n ∧ P n) ∧ Reads (0:K) (n:ℝ)⁻¹ := by
  obtain ⟨n, hn⟩ := sat (fun k n => (0 < n ∧ P n) ∧ stepR (-k) ≤ (n:ℝ)) (by
    intro k
    let n : Hy ℕ := ⌈stepR (-k)⌉₊
    have np : Ev (0 < n) := .of_forall (Nat.ceil_pos.mpr (stepR_pos _))
    have nm : Moderate ↑n :=
      ((moderate_stepR _).add (.const 1)).of_bound
        (.of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall (Nat.ceil_lt_add_one (stepR_pos _).le).le))
    filter_upwards [np, h n np nm, Zoom.huge.one_lt] with i p g b
    refine ⟨n, fun j hj => ⟨⟨p, g⟩, ?_⟩⟩
    exact (Real.rpow_le_rpow_of_exponent_le b.le (neg_le_neg (neg_le_neg (Nat.cast_le.mpr hj)))).trans
      (Nat.le_ceil (stepR (-k))))
  refine ⟨n, (hn 0).mono And.left, reads_zero_iff.mpr (flat_iff.mpr fun p => ?_)⟩
  obtain ⟨k, hk⟩ := exists_nat_gt p
  filter_upwards [hn k, stepR_lt hk] with i e s
  rw [abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((inv_le_inv₀ (by exact_mod_cast e.1.1) (stepR_pos _)).mpr e.2)
    (by rwa [stepR_neg, inv_inv])

def shrink (n : ℕ) (g : ℝ → E) (x : ℝ) := (1 - (n:ℝ)⁻¹) • g x

/- If f satisfies the bounds in K, produce raw periodic polygonal
approximants with exact raw bounds. We can transfer *strict* inequalities,
so shrink the function by a factor slightly less than one, and sample
at well-separated points. -/

lemma shrink_step (C : Room N D) (hr : Reads R r) (hl : Reads L l)
    (rp : 0 < R) (lp : 0 < L) {f : MapZ K A} (hf : f ∈ pathSet N D R L)
    {g : Hy (ℝ → E)} (m : Models f g) (p : Ev (Function.Periodic g T))
    (n : Hy ℕ) (np : Ev (0 < n)) (nm : Moderate ↑n) :
    Ev (RawPath C.v r l (spline n (shrink n g))) := by
  obtain ⟨k, hk⟩ := nm.exists_value
  have k1 : 1 ≤ k := Reads.one.le hk (np.mono fun h => Nat.one_le_cast.mpr h)
  have kp : 0 < k := lt_of_lt_of_le zero_lt_one k1
  let a := 2 * K.pi / k
  have ap : 0 < a := div_pos (mul_pos zero_lt_two K.pi_pos) kp
  have ha : Reads a (step n) := turn.div hk kp.ne'
  have sm : |1 - k⁻¹| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ k1))]
    exact sub_lt_self _ (inv_pos.mpr kp)
  have hs := (Reads.one.sub (hk.inv kp.ne')).abs
  suffices h : Ev (∀ x, g x ∈ C.v ∧
      |1 - (n:ℝ)⁻¹| * ‖g x‖ < r ∧
      |1 - (n:ℝ)⁻¹| * dist (g x) (g (x + step n)) < l * step n) by
    filter_upwards [np, p, h] with i np p h
    refine spline_ok np (fun x => by rw [shrink, shrink, p]) fun x => ?_
    rw [shrink, shrink, norm_smul, dist_smul₀, Real.norm_eq_abs]
    exact ⟨Submodule.smul_mem _ _ (h x).1, (h x).2.1.le, (h x).2.2.le⟩
  refine ev_forall.mpr fun x => ?_
  obtain ⟨t, tx⟩ := (fracM x).exists_value
  have per : Ev (∀ w, g (frac x + w) = g (x + w)) :=
    p.mono fun p w => by
      rw [frac, mul_comm, sub_add_eq_add_sub, (p.int_mul _).sub_eq]
  have h₁ : Reads (f t) (g x) :=
    (m (Set.mem_univ _) tx).congr (per.mono fun e => by simpa only [add_zero] using e 0)
  have h₂ := (m (Set.mem_univ _) (tx.add ha)).congr (per.mono fun e => e (step n))
  refine (C.ok h₁).and (((hs.mul (C.norm h₁)).ev_lt hr ?_).and
    ((hs.mul (C.dist h₁ h₂)).ev_lt (hl.mul ha) ?_))
  · exact (mul_le_mul_of_nonneg_left (hf.2.1 _) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right sm rp).trans_eq (one_mul R))
  · have d := hf.2.2 t (t + a)
    rw [show t - (t + a) = -a by ring, abs_neg, abs_of_pos ap] at d
    exact (mul_le_mul_of_nonneg_left d (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right sm (mul_pos lp ap)).trans_eq (one_mul _))

/- Overspill the raw bounds obtained above onto flat mesh and shrinkage;
this yields raw paths obeying the bounds and actually representing f. -/

lemma compact_pos (C : Room N D) (rp : 0 < R) (lp : 0 < L) :
    CompactZ (pathSet N D R L) := by
  obtain ⟨r, hr⟩ := exists_reads R
  obtain ⟨l, hl⟩ := exists_reads L
  refine ⟨{g | RawPath C.v r l g}, fun h => soundPath C hr hl h, ?_⟩
  intro f hf
  obtain ⟨g, m, p⟩ := period_model f hf.1
  obtain ⟨n, hn, h0⟩ := spill_step (fun n => RawPath C.v r l (spline n (shrink n g)))
    (shrink_step C hr hl rp lp hf m p)
  obtain ⟨F, _, m'⟩ := soundPath C hr hl (hn.mono And.right)
  suffices e : f = F from ⟨_, hn.mono And.right, e.symm ▸ m'⟩
  apply MapZ.ext; intro t
  obtain ⟨x, tx⟩ := exists_reads t
  have hp := hn.mono fun e => spline_anchor e.1 (shrink n g) x
  have hs : Flat (step n) := reads_zero_iff.mp (by simpa [step, div_eq_mul_inv] using turn.mul h0)
  have ta : Reads t (anchor n x) := tx.of_flat (by
    apply flat_iff.mpr; intro p
    filter_upwards [hp, hs.lt p] with i h s
    rw [abs_sub_comm]
    exact h.2.trans_lt ((le_abs_self _).trans_lt s))
  have h₁ := m (Set.mem_univ _) ta
  have h₂ := (m' (Set.mem_univ _) ta).congr (hp.mono And.left)
  apply C.sep
  have hd := h0.abs.mul (C.norm h₁)
  rw [abs_zero, zero_mul] at hd
  refine le_of_eq ((C.dist h₁ h₂).eq hd (.of_forall ?_))
  intro i
  rw [dist_eq_norm, shrink, sub_smul, one_smul, sub_sub_cancel, norm_smul, Real.norm_eq_abs]

variable [GenericTheory]

lemma compact (C : Room N D) (R L : K) : CompactZ (pathSet N D R L) := by
  rcases le_or_gt R 0 with hR|hR
  · refine CompactZ.of_finite (Set.Subsingleton.finite fun f hf g hg =>
      MapZ.ext (fun t => C.sep ?_))
    obtain ⟨x, hx⟩ := exists_reads (f t)
    obtain ⟨y, hy⟩ := exists_reads (g t)
    exact ((C.dist hx hy).le ((C.norm hx).add (C.norm hy)) (.of_forall (dist_le_norm_add_norm ..))).trans
      (add_nonpos ((hf.2.1 t).trans hR) ((hg.2.1 t).trans hR))
  rcases lt_trichotomy 0 L with h|h|h
  · exact compact_pos C hR h
  · subst L
    let s := pathSet N D R 1
    let F (f : MapZ K A) : MapZ K A := ⟨_, .const (f 0)⟩
    suffices e : pathSet N D R 0 = F '' s by
      rw [e]
      exact (compact_pos C hR zero_lt_one).image
        (MapZ.liftsOn_iff.mpr (MapZ.apply (g := fun _ => (0 : K)) LiftsOn.id.fst (.const (0:K))))
    ext f
    constructor
    · intro hf
      exact ⟨f, ⟨hf.1, hf.2.1, fun t s => (hf.2.2 t s).trans (by rw [zero_mul]; positivity)⟩,
        MapZ.ext (fun t => C.sep ((hf.2.2 0 t).trans_eq (zero_mul _)))⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨.const _, fun _ => hg.2.1 0, fun _ _ =>
        (hg.2.2 0 0).trans_eq (by simp)⟩
  · suffices e : pathSet N D R L = ∅ from e.symm ▸ CompactZ.empty
    refine Set.eq_empty_of_forall_notMem (fun f hf => ?_)
    have v := hf.2.2 1 0
    rw [sub_zero, abs_one, mul_one] at v
    obtain ⟨x, hx⟩ := exists_reads (f 1)
    obtain ⟨y, hy⟩ := exists_reads (f 0)
    exact not_lt_of_ge (Reads.zero.le (C.dist hx hy) (.of_forall dist_nonneg)) (v.trans_lt h)

def scalar : Room (fun x : K => |x|) (fun x y => |x - y|) where
  v := ⊤
  ok _ := .of_forall trivial
  sound _ h := (h.of_bound (wide_iff.mpr ⟨0, .of_forall (by intro i; simp)⟩)).exists_value
  norm hx := hx.abs
  dist hx hy := (hx.sub hy).abs
  sep e := sub_eq_zero.mp (abs_nonpos_iff.mp e)

end

section
open scoped ZoomCalc.ZMove
open Ultra
open scoped FastAdd

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

/-! ### Raw weighted Hermite coordinates -/

abbrev I := Fin 2 → ℤ
abbrev H := ↥(lp (fun _ : I => ℂ) 2)

def room (s : Finset I) : Submodule ℝ H where
  carrier := {x | ∀ i ∉ s, x i = 0}
  add_mem' hx hy i hi := by rw [lp.coeFn_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a _ hx i hi := by rw [lp.coeFn_smul, Pi.smul_apply, hx i hi, smul_zero]

def mask (s : Finset I) (f : I → ℂ) : H :=
  ⟨(fun i => if i ∈ s then f i else 0),
    Memℓp.of_exponent_ge (memℓp_zero_iff.mpr
      (s.finite_toSet.subset (fun i hi => by by_contra h; exact hi (ite_eq_right h)))) zero_le⟩

lemma mask_room (s : Finset I) (f : I → ℂ) : mask s f ∈ room s :=
  fun _ h => ite_eq_right h

lemma sum_room {x : H} {s t : Finset I} (h : x ∈ room s) (st : s ⊆ t) :
    ‖x‖ ^ 2 = ∑ i ∈ t, ‖x i‖ ^ 2 := by
  have e := lp.norm_rpow_eq_tsum (by norm_num) x
  norm_num at e
  exact e.trans (tsum_eq_sum (fun i hi => by rw [h i (mt (@st i) hi)]; norm_num))

def box (z : ℤ) : Finset I := Finset.Icc 0 (fun _ => z)
def triangle (z : ℤ) : Finset I := (box z).filter (fun m => ∑ i, m i ≤ z)

variable [Zoom] {m : Y} {r : K}

def edge (r : K) : Hy ℤ := (IntK.floor r).choose

lemma edge_read (r : K) : Reads r.floor ↑(edge r) := (IntK.floor r).choose_spec

def rnd (x : Fin 2 → ℝ) : I := fun i => round (x i)

lemma rnd_read {x : Hy (Fin 2 → ℝ)} (hm : CartInt m) (hx : Reads m x) :
    Reads m (fun i => ↑(rnd x i)) :=
  fun i => reads_round (cartInt_k.mp (cartInt_pi.mp hm i)) (hx i)

lemma tri_iff (n : I) (z : ℤ) :
    n ∈ triangle z ↔ (∀ i, 0 ≤ n i) ∧ ∑ i, n i ≤ z := by
  rw [triangle, box, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i =>
    (Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ i)).trans h.2⟩, h.2⟩⟩

lemma tri_read {x : Hy (Fin 2 → ℝ)} (hm : CartInt m) (hx : Reads m x) :
    ModeIndex m ∧ kDeg m ≤ r ↔ Ev (rnd x ∈ triangle (edge r)) := by
  have h : Reads (kDeg m) ↑(∑ i, rnd x i) := by
    simpa only [Int.cast_sum] using reads_kDeg (rnd_read hm hx)
  rw [modeIndex_iff hm hx, ← (int_kDeg hm).le_floor_iff, h.le_int_iff (edge_read r)]
  simp only [tri_iff]
  exact Filter.eventually_and.symm

variable [ModeTheory] [RotateTheory] [SobTheory] [IntegrationTheory]

def weight (j : ℕ) (m : Y) : KC := ↑(K.sqrt (1 + |kDeg m|) ^ j)
lemma weight_ne (j : ℕ) (m : Y) : weight j m ≠ 0 := by
  rw [weight, ← KC.ofK_zero, Ne, Function.Injective.eq_iff KC.ofK_injective]
  exact pow_ne_zero _ ((K.sqrt_pos.mpr (by positivity)).ne')

lemma weight_lifts (j : ℕ) : Lifts (weight j) := by unfold weight; zmove [lifts_kDeg]

/- A Galerkin state tagged for this representation depending on j
(the weight power). -/

structure Tag (r : K) (_j : ℕ) where
  val : Y → KC
  gal : Gal r val

variable {j : ℕ}

lemma tag_ext {u v : Tag r j} (e : u.val = v.val) : u = v := by cases u; cases v; cases e; rfl

def c (u : Tag r j) (m : Y) := weight j m * kCoeff 1 u.val m

lemma c_support (u : Tag r j) (m : Y) (h : c u m ≠ 0) :
    ModeIndex m ∧ kDeg m ≤ r :=
  let g := (mul_ne_zero_iff.mp h).2
  ⟨valid_kCoeff _ _ _ g, (gal_iff unitary_one r u.gal.soft).mp u.gal m g⟩

lemma getP (r : K) : ∃ p, 0 ≤ p ∧ Price (-2 * p) r := by
  obtain ⟨p, h⟩ := exists_price r
  exact ⟨|p|, abs_nonneg _, h.mono (by linarith only [neg_abs_le p, abs_nonneg p])⟩

/- Represent a Galerkin state by its weighted coefficients. This model
turns the allowable set of raw samples into an exact norm-ball. -/

structure Code (u : Tag r j) (x : Hy H) : Prop where
  room : Ev (x ∈ room (triangle (edge r)))
  models : ModelsOn (c u) (fun y => x (rnd y)) gridZ.set

lemma build_code (u : Tag r j) {g : Hy ((Fin 2 → ℝ) → ℂ)}
    (hg : ModelsOn (c u) g gridZ.set) :
    Code u (mask (triangle (edge r)) (fun i => g (fun a => i a))) := by
  refine ⟨.of_forall (mask_room _ _), ?_⟩
  intro m hm y hy
  change Reads _ (if rnd y ∈ triangle (edge r) then g (fun a => ↑(rnd y a)) else 0)
  have e := tri_read (r := r) hm hy
  by_cases h : ModeIndex m ∧ kDeg m ≤ r
  · exact (hg hm (rnd_read hm hy)).congr ((e.mp h).mono fun b => (ite_eq_left b).symm)
  · rw [not_ne_iff.mp (mt (c_support u m) h)]
    exact Reads.zero.congr ((ev_not.mpr (mt e.mpr h)).mono fun b => (ite_eq_right b).symm)

instance : Reps (Tag r j) H where
  Reads := Code
  exists_reads u := by
    obtain ⟨_, s⟩ := exists_modeBand_kCoeff unitary_one u.gal.soft
    obtain ⟨_, g⟩ : LiftsOn (c u) gridZ.set := ((weight_lifts j).restrict _).mul s.lifts
    exact ⟨_, build_code u g⟩
  unique {x u v} hu hv :=
    tag_ext (kCoeff_ext unitary_one u.gal.soft v.gal.soft (fun m hm =>
      mul_left_cancel₀ (weight_ne j m) (hu.models.uniq hv.models hm.cartInt)))
  congr hx e := ⟨(hx.room.and e).mono (fun h => h.2 ▸ h.1),
    hx.models.congr_raw (e.mono fun h => congrArg (fun x : H => fun y => x (rnd y)) h)⟩

/-- The intrinsic and physical representations interconvert. -/
lemma lifts_tag {A E : Type} [Reps A E] (f : A → Tag r j) :
    Lifts f ↔ Lifts (fun z : A × Y => (f z.1).val z.2) := by
  obtain ⟨p, hp, pr⟩ := getP r
  let g (t : A) := kCoeff 1 (f t).val
  have b (t : A) := (f t).gal.band hp pr
  constructor
  · rintro ⟨F, m⟩
    have cw : LiftsOn (fun z : A × Y => c (f z.1) z.2) (Set.univ ×ˢ gridZ.set) :=
      ⟨fun z => F z.1 (rnd z.2), fun _ hz _ h =>
        (m hz.1 h.1).models hz.2 h.2⟩
    have cg : LiftsOn (Function.uncurry g) (Set.univ ×ˢ gridZ.set) :=
      (cw.div (LiftsOn.id.snd.post (weight_lifts j)) (fun _ _ => weight_ne _ _)).congr
        (fun _ _ => mul_div_cancel_left₀ _ (weight_ne _ _))
    have cs := liftsOn_kSynth unitary_one cg (fun t _ => modeBand_kCoeff unitary_one hp (b t))
    rw [Set.univ_prod_univ] at cs
    exact cs.congr fun z _ => congrFun (kSynth_kCoeff unitary_one (f z.1).gal.soft) z.2
  · intro h
    have cg : LiftsOn (Function.uncurry g) (Set.univ ×ˢ gridZ.set) :=
      liftsOn_kCoeff unitary_one (h.restrict _) (fun t _ => b t)
    obtain ⟨G, m⟩ : LiftsOn (fun z : A × Y => c (f z.1) z.2) (Set.univ ×ˢ gridZ.set) :=
      (LiftsOn.id.snd.post (weight_lifts j)).mul cg
    exact ⟨fun x => mask (triangle (edge r)) (fun i => G (x, fun a => ↑(i a))), fun t ht x hx =>
      build_code (f t) (g := fun y => G (x, y)) (fun z hz _ hy => @m (t, z) ⟨ht, hz⟩ _ (hx.pair hy))⟩

lemma code_norm {u : Tag r j} {x : Hy H} (h : Code u x) :
    Reads (sob j u.val) ‖x‖ := by
  let f (m) := (c u m).abs ^ 2
  let b : Y := fun _ => r.floor
  have model : ModelsOn f (fun y => ‖x (rnd y)‖ ^ 2) gridZ.set :=
    fun _ hm _ hy => (h.models hm hy).norm.pow 2
  have sq1 : sob j u.val ^ 2 = ∫ᶻ m, f m ∂gridZ := by
    rw [sob_sq unitary_one u.gal.soft]
    refine integralZ_congr fun m _ => ?_
    unfold f; rw [c, KC.abs_mul, mul_pow]
    by_cases e : kCoeff 1 u.val m = 0
    · rw [e, KC.abs_zero]; simp
    have g := (valid_kCoeff _ _ _ e).deg_nonneg
    rw [weight, abs_of_nonneg g, KC.abs_ofK, sq_abs, pow_right_comm,
      K.sq_sqrt (by positivity)]
  have sq2 : sob j u.val ^ 2 = ∫ᶻ m, f m ∂(gridBoxZ 0 b) := by
    rw [sq1]
    refine gridZ_eq_gridBoxZ ⟨_, model⟩ (fun m hm nz => ?_)
    obtain ⟨mi, mr⟩ := c_support u m (fun e => nz (by unfold f; rw [e, KC.abs_zero, sq, zero_mul]))
    rw [mem_gridBoxZ_set, Cart.le_pi, Cart.le_pi]
    exact ⟨hm, fun i _ => mi.nonneg i, fun i _ => (mi.int i).le_floor_iff.mpr ((mi.le_deg i).trans mr)⟩
  have sq3 : Reads (sob j u.val ^ 2) (‖x‖ ^ 2) := by
    rw [sq2]
    have v := reads_gridBoxZ_pi (a := 0) (b := b) (a' := fun _ => 0) (b' := fun _ => edge r)
      (model.mono (fun _ hm => (mem_gridBoxZ_set.mp hm).1))
      (fun i => by rw [Int.cast_zero]; exact Reads.zero)
      (fun i => edge_read r)
    refine v.congr (h.room.mono fun hx => ?_)
    rw [sum_room hx (t := box (edge r)) (Finset.filter_subset ..)]
    have e (i : I) : rnd (fun j => i j) = i := by ext; simp [rnd]
    simp only [e]
    rfl
  simpa only [K.sqrt_sq (sob_nonneg ..), Real.sqrt_sq (norm_nonneg _)] using sq3.sqrt

lemma coord {x : Hy H} (mx : Moderate ‖x‖) (i : Hy I) : ∃ c : KC, Reads c (x i) := by
  have m : Moderate ‖x i‖ := mx.of_bound
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (lp.norm_apply_le_norm (by norm_num) ..)))
  have re : Moderate (x i).re := m.of_bound (wide_iff.mpr ⟨0, .of_forall (by
    intro a; simpa only [stepR_zero, one_mul, abs_norm] using Complex.abs_re_le_norm (x i))⟩)
  have im : Moderate (x i).im := m.of_bound (wide_iff.mpr ⟨0, .of_forall (by
    intro a; simpa only [stepR_zero, one_mul, abs_norm] using Complex.abs_im_le_norm (x i))⟩)
  obtain ⟨_, h⟩ := re.exists_value
  obtain ⟨_, g⟩ := im.exists_value
  exact ⟨_, h.mk g⟩

lemma code_sound {x : Hy H} (hx : Ev (x ∈ room (triangle (edge r)))) (mx : Moderate ‖x‖) :
    ∃ u : Tag r j, Code u x := by
  have col (m : Y) : ∃ a : KC, (CartInt m → ∀ y : Hy (Fin 2 → ℝ), Reads m y →
      Reads a (x (rnd y))) ∧ (a ≠ 0 → ModeIndex m ∧ kDeg m ≤ r) := by
    by_cases hm : ModeIndex m ∧ kDeg m ≤ r
    · obtain ⟨z, hz⟩ := exists_reads m
      obtain ⟨a, ha⟩ := coord mx (rnd z)
      refine ⟨a, fun hi y hy => ha.congr ?_, fun _ => hm⟩
      have e : Ev (∀ i, rnd z i = rnd y i) :=
        Filter.eventually_all.mpr fun i =>
          ((rnd_read hi hz i).eq_int_iff (rnd_read hi hy i)).mp rfl
      exact e.mono fun e => congrArg _ (funext e)
    · refine ⟨0, fun hi y hy => Reads.zero.congr ?_, fun h => (h rfl).elim⟩
      filter_upwards [hx, ev_not.mpr (mt (tri_read hi hy).mpr hm)] with i h e using
        (h _ e).symm
  choose a ra sa using col
  have ma : ModelsOn a (fun y => x (rnd y)) gridZ.set := fun m hm y => ra m hm y
  let b m := a m / weight j m
  have sb m (h : b m ≠ 0) := sa m (fun e => h (by unfold b; rw [e, zero_div]))
  obtain ⟨p, hp, pr⟩ := getP r
  have mb : ModeBand p b :=
    ⟨LiftsOn.div ⟨_, ma⟩ ((weight_lifts j).restrict _) (fun _ _ => weight_ne _ _),
      fun m h => (sb m h).1, fun m h =>
        (sb m h).1.price_deg_iff.mp (pr.of_le (sb m h).1.deg_nonneg (sb m h).2)⟩
  have g : Gal r (kSynth 1 b) := by
    rw [gal_iff unitary_one r (softZ_kSynth unitary_one mb), kCoeff_kSynth unitary_one mb]
    exact fun m h => (sb m h).2
  refine ⟨⟨_, g⟩, hx, ?_⟩
  intro m hm y hy
  change Reads (weight j m * kCoeff 1 (kSynth 1 b) m) _
  rw [kCoeff_kSynth unitary_one mb, show b m = a m / weight j m from rfl,
    mul_div_cancel₀ _ (weight_ne j m)]
  exact ma hm hy

def galRoom (r : K) (j : ℕ) :
    Room (fun u : Tag r j => sob j u.val) (fun u v => sob j (u.val - v.val)) where
  v := room (triangle (edge r))
  ok h := Code.room h
  sound := code_sound
  norm := code_norm
  dist {x y u v} hx hy := by
    simp only [dist_eq_norm]
    apply code_norm (u := ⟨_, u.gal.sub v.gal⟩)
    refine ⟨((Code.room hx).and (Code.room hy)).mono (fun h => Submodule.sub_mem _ h.1 h.2),
      ?_⟩
    intro m hm z hz
    change Reads (weight j m * kCoeff 1 (u.val - v.val) m) _
    rw [kCoeff_sub, Pi.sub_apply, mul_sub]
    exact ((Code.models hx) hm hz).sub ((Code.models hy) hm hz)
  sep {u v} h :=
    tag_ext (sub_eq_zero.mp ((sob_eq_zero (u.gal.sub v.gal).soft _).mp
      (h.antisymm (sob_nonneg ..))))

/-! ### Galerkin compactness in physical space -/

variable [GenericTheory]

def paths (r A L : K) (j : ℕ) :=
  {f : MapZ (K × Y) KC |
    let u := Function.curry f
    PeriodicAngle u ∧ (∀ t, Gal r (u t)) ∧
    (∀ t, sob j (u t) ≤ A) ∧
    (∀ t s, sob j (u t - u s) ≤ L * |t - s|)}

lemma compact_physical (r A L : K) (j : ℕ) : CompactZ (paths r A L j) := by
  let F (f : MapZ K (Tag r j)) : MapZ (K × Y) KC :=
    ⟨_, (lifts_tag f).mp f.lifts⟩
  let s := pathSet (fun u : Tag r j => sob j u.val)
    (fun u v => sob j (u.val - v.val)) A L
  have h : paths r A L j = F '' s := by
    ext f
    constructor
    · rintro ⟨p, g, n, l⟩
      let u (t) : Tag r j := ⟨_, g t⟩
      exact ⟨⟨u, (lifts_tag u).mpr f.lifts⟩, ⟨fun t _ h => tag_ext (p t h), n, l⟩, rfl⟩
    · rintro ⟨g, ⟨p, n, l⟩, rfl⟩
      exact ⟨p.post Tag.val, fun t => (g t).gal, n, l⟩
  rw [h]
  refine (compact (galRoom r j) A L).image (MapZ.liftsOn_iff.mpr ?_)
  exact ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd).post
    ((lifts_tag _).mp MapZ.eval)

def ball (r A : K) (j : ℕ) := {u : MapZ Y KC | Gal r u ∧ sob j u ≤ A}

lemma compact_ball (r A : K) (j : ℕ) : CompactZ (ball r A j) := by
  let F (f : MapZ (K × Y) KC) : MapZ Y KC :=
    ⟨_, ((LiftsOn.const (0 : K)).pair .id).post f.lifts⟩
  have h : ball r A j = F '' paths r A 0 j := by
    ext u
    constructor
    · rintro ⟨g, n⟩
      refine ⟨⟨_, LiftsOn.id.snd.post u.lifts⟩,
        ⟨.const u.val, fun _ => g, fun _ => n, fun _ _ => ?_⟩, rfl⟩
      change sob _ (u.val - u.val) ≤ _
      rw [sub_self, (sob_eq_zero (u := 0) SoftZ.zero _).mpr rfl, zero_mul]
    · rintro ⟨f, ⟨-, g, n, -⟩, rfl⟩
      exact ⟨g 0, n 0⟩
  rw [h]
  exact (compact_physical ..).image (MapZ.liftsOn_iff.mpr
    ((LiftsOn.id.fst.pair ((LiftsOn.const (0 : K)).pair LiftsOn.id.snd)).post MapZ.eval))

/-- The extra constraint needn't have any raw model; we can use a liftable
projection. When normalizing after it, work on a compact domain with positive
distance from the kernel. -/
lemma compact_sphere (r A : K) (j : ℕ) {P : (Y → KC) → Prop}
    (F : (Y → KC) → Y → KC)
    (hl : LiftsOn (fun z : MapZ Y KC × Y => F z.1 z.2) {z | Gal r z.1})
    (hp : ∀ u, Gal r u → Gal r (F u) ∧ P (F u))
    (he : ∀ u, Gal r u → P u → F u = u)
    (hs : ∀ u, Gal r u → P u → ∀ c : K, P (c • u)) :
    CompactZ {u : MapZ Y KC | Gal r u ∧ sob j u = A ∧ P u} := by
  rcases le_or_gt A 0 with h|h
  · have e u (g : Gal r u) (n : sob j u = A) : u = 0 :=
      (sob_eq_zero g.soft _).mp ((n.le.trans h).antisymm (sob_nonneg ..))
    exact CompactZ.of_finite (Set.Subsingleton.finite (fun u hu v hv =>
      MapZ.ext (congrFun ((e _ hu.1 hu.2.1).trans (e _ hv.1 hv.2.1).symm))))
  obtain ⟨p, hp', pr⟩ := getP r
  let g (u : MapZ Y KC) := sob j (F u)
  have lg : LiftsOn g (ball r A j) :=
    liftsOn_sob (hl.mono (fun _ hz => hz.1.1)) (fun u hu => (hp _ hu.1).1.band hp' pr) j
  obtain ⟨s, cs, l, k⟩ := (compact_ball r A j).sandwich lg.neg (-(A/2))
  have pos u (hu : u ∈ s) : 0 < g u :=
    (half_pos h).trans_le (neg_le_neg_iff.mp (k hu).2)
  let R (u) := (A / g u) • F u
  have lr : LiftsOn (Function.uncurry R) (s ×ˢ Set.univ) :=
    ((LiftsOn.const A).div (lg.comp LiftsOn.id.fst (fun _ hz => (k hz.1).1))
      (fun _ hz => (pos _ hz.1).ne')).smul
      (hl.mono fun _ hz => (k hz.1).1.1)
  suffices eq : {u : MapZ Y KC | Gal r u ∧ sob j u = A ∧ P u} =
      (fun u => MapZ.bundle (R u)) '' s from
    eq.symm ▸ cs.image (MapZ.bundle_liftsOn lr)
  ext u
  constructor
  · rintro ⟨gu, n, pu⟩
    have e : g u = A := by unfold g; rw [he _ gu pu, n]
    refine ⟨u, l ⟨⟨gu, n.le⟩, neg_lt_neg ((half_lt_self h).trans_eq e.symm)⟩, ?_⟩
    dsimp only [R]
    rw [e, he _ gu pu, div_self h.ne', one_smul]
    exact MapZ.ext (congrFun (MapZ.bundle_val u.lifts))
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, pv⟩ := hp _ (k hv).1.1
    have q := b.smulK (A / g v)
    rw [Set.mem_ofPred_eq, MapZ.bundle_val q.soft.lifts]
    refine ⟨q, ?_, hs _ b pv _⟩
    rw [sob_smulK, abs_of_pos (div_pos h (pos _ hv))]
    exact div_mul_cancel₀ _ (pos _ hv).ne'

end

public theorem provides [ModeTheory] [RotateTheory] [SobTheory] [IntegrationTheory]
    [GenericTheory] [KIPTheory] : GalTheory where
  compact_gal := compact_ball
  compact_gal_sphere_proj := compact_sphere
  compact_gal_sphere r A j := by
    simpa only [and_true] using compact_sphere r A j (P := fun _ => True) (fun u => u)
      (MapZ.eval.restrict _) (fun _ h => ⟨h, trivial⟩) (fun _ _ _ => rfl) (by intros; trivial)
  compact_curve := compact_physical
  compact_scalar_curve := compact scalar
  kProj_qRot hu r θ := Wt.rot_proj hu (kUnitary_phaseRot (-θ)) r
  kProj_orth := Wt.proj_orth
  kProj_conj := Wt.proj_conj

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Court.provides

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Court
