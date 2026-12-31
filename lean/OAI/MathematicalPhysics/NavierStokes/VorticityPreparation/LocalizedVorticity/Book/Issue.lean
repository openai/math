module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Device.Booth
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Dark
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Shelf

/-!
# Shelf compiler

Assemble instruction solvers from dark matrix routes, booth steps
and the floorplan. See `Cranes.workshop` for the main theorem.

## Binary gates

Enclose an engine between two copying programs. These are not
perfect wires, so each through-path accumulates gains. In
particular an intended factor at a multiplication pays not
only for the engine but also:

* a gain on the way **in as the transmitter light**;
* a gain for getting the receiver datum to the engine;
* a gain on the product coming out to the destination.

Thus it is the resulting factor of the whole step, not the
engine factor, that belongs on the factor gear.

After giving general formulas and stability for these rules
we prove the solver contract (`Mount.sound`).
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book
open Set Function SDK
open scoped Finance

variable {A C : Type} {m : Mode}

theorem Tests.extend {p : A → C} {v r}
    (hv : Tests m v) (hr : Tests m r) :
    Tests m (fun z => Function.extend p (v z) (r z)) := by
  intro i
  dsimp only [Function.extend]
  split
  · exact hv _
  · exact hr _

def UnitGain (δ : ℝ) (p : C → ℂ) := ∀ i, ‖p i - 1‖ ≤ δ

theorem UnitGain.extend {δ : ℝ} {p : A → C} {v}
    (hv : UnitGain δ v) (hd : 0 ≤ δ) :
    UnitGain δ (Function.extend p v 1) := by
  intro i
  unfold Function.extend
  split
  · exact hv _
  · simpa

namespace Device

section
variable {c : Caps} {E : ℝ} {ι κ : Type}
variable {x : X[ι, κ] → R3} {y : Y[ι, κ] → R3}

/-! ## Mixture -/

def join (a b : ℝ) : Y[ι, κ] → X[ι, κ] → ℝ :=
  Sum.elim (fun i => a • basis (eye i) + b • basis (wall i))
    (fun j => basis (.inr j))

def blend (W : Weave X[ι, κ] Y[ι, κ]) : Engine ι κ where
  toTip := W.toTip
  emit _ _ _ := 0
  hub e f _ := {
    arm d i := W.gain e f (.inl i) (side d i)
    factor := id
    save j := W.gain e f (.inr j) (.inr j) }

theorem blend_drives [Fintype ι] [Fintype κ] [c.Funds] [KernelTheory]
    {W : Weave X[ι, κ] Y[ι, κ]} {a b}
    (h : Weaves c E x y (join a b) W)
    (ha : c.Allows E) (hl : c.Length (W.score.b - W.score.a)) :
    Drives c E x y (.mix a b) (blend W) where
  toPolished := h.toPolished
  radiant _ _ := .zero hl (by pay [ha])
  pace _ _ _ hb _ _ := pace_zero (by pay [hb])
  accuracy hw _ := by
    refine ⟨fun _ _ => h.gain hw _ _, ?_, fun _ => h.gain hw _ _⟩
    intro l _ i
    change ‖l i - l i‖ ≤ _
    rw [sub_self, norm_zero]; pay [ha]
  test_hub ht _ _ tl _ := ⟨fun _ _ => h.tests ht _ _, tl, fun _ => h.tests ht _ _⟩
  test_emit _ _ _ := TestTape.zero
  dark_hub _ _ _ _ := rfl
  dark_emit _ _ _ _ := rfl
  shadow {e f l q v} hw _ _ hv _ := by
    have eq : run (.mix a b) ((blend W).hub e f q) l v =
        fun j => row (join a b j) (W.gain e f j) v := by
      funext j
      cases j <;> simp only [join, Sum.elim_inl, Sum.elim_inr, row_add, row_smul, row_basis] <;> rfl
    rw [eq]; exact h.shadow hw hv

end

/-! ## Gears for binary gates -/

def Settings : Op → Prop
| .mix a b => Setting a ∧ Setting b
| .mul => True

def step [Addr A] (o : Op) (x y d : A → C) : Step C :=
  match o with
  | .mix a b => .mix a b x y d
  | .mul => .mul x y d

def prepare (x y : A → C) : X[A, C] → C := Sum.elim (pair y x) id

def finish (d : A → C) : C → Y[A, C] :=
  extend d Sum.inl Sum.inr

def enter (x : A → C) (p : X[A, C] → ℂ) (l : C → ℂ) (i : A) :=
  p (eye i) * l (x i)

/-- Compose gains of pre-copy, engine and post-copy. -/
def gears (x d : A → C) (p : X[A, C] → ℂ) (h : Hub A C) (r : C → ℂ) : Gears C where
  idle j := r j * h.save j * p (.inr j)
  arm t := extend d (fun i => r (d i) * h.arm t i * p (side t i)) 1
  factor l := extend x (fun i => r (d i) * h.factor (enter x p l) i * p (wall i)) l

variable {x y d : A → C} {o : Op}

/-- Algebra: composed gears match the actual data flow. -/
theorem gears_eval [Addr A] (hx : Injective x) (hd : Injective d)
    (p : X[A, C] → ℂ) (h : Hub A C) (r l v) :
    (step o x y d).eval (gears x d p h r) l v =
      pull (finish d) r (run o h (enter x p l) (pull (prepare x y) p v)) := by
  funext j
  by_cases hj : j ∈ range d
  · obtain ⟨i, rfl⟩ := hj
    rw [pull, finish, hd.extend_apply]
    cases o
    · rw [step, Step.eval, Gears.write_at hd]
      simp only [gears, hd.extend_apply, run, Sum.elim_inl, pull]
      rw [mul_add]
      simp only [mul_assoc]
      rw [mul_left_comm, mul_left_comm _ (r _)]; rfl
    · rw [step, Step.eval, Gears.write_at hd]
      simp only [gears, hx.extend_apply, run, Sum.elim_inl, pull]
      simp only [mul_assoc]; rfl
  · have hj' : j ∉ (step o x y d).dst := by cases o <;> exact hj
    rw [Step.eval_idle hj', pull, finish, extend_apply' _ _ _ hj]
    simp only [gears, run, Sum.elim_inr, pull, mul_assoc]
    rfl

theorem enter_tests {p l} (hp : Tests m p) (hl : Tests m l) :
    Tests m (fun z => enter x (p z) (l z)) :=
  fun _ => (hp _).mul (hl _)

theorem gears_tests {p h r l}
    (hp : Tests m p)
    (hh : Hub.Tested m h (fun z => enter x (p z) (l z)))
    (hr : Tests m r) (hl : Tests m l) :
    Tested m (fun z => gears x d (p z) (h z) (r z)) l where
  idle _ := ((hr _).mul (hh.save _)).mul (hp _)
  arm t := Tests.extend (p := d) (fun i =>
    ((hr (d i)).mul (hh.arm t i)).mul (hp (side t i))) (fun _ => Test.one)
  factor := Tests.extend (p := x) (fun i =>
    ((hr (d i)).mul (hh.factor i)).mul (hp (wall i))) hl

theorem enter_volume {p l} (hp : Volume 2 p) (hl : Volume 2 l) :
    Volume 5 (enter x p l) := by
  intro i
  rw [enter, norm_mul]
  exact (mul_le_mul (hp _) (hl _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

variable {c : Caps} {E : ℝ}

section
variable [c.Funds] (ha : c.Allows E)
include ha

/-- Three factors along a path; the middle may already have
a light-dependent error. -/
private theorem trio {w x y z : ℂ} (hw : ‖w‖ ≤ 2)
    (hx : ‖x - 1‖ ≤ Mid.err E) (hy : ‖y - w‖ ≤ 5 * Mid.err E)
    (hz : ‖z - 1‖ ≤ Mid.err E) :
    ‖x * y * z - w‖ ≤ ε E := by
  rw [show x * y * z - w = x * (y - w) * z + (x - 1) * w * z + w * (z - 1) by ring]
  refine (norm_add_le_of_le (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul, ε]
  pay [ha, hx, hz, hy, mid_bound ha hx, mid_bound ha hz, hw]

theorem gears_good (hx : Injective x) {p h r}
    (hp : UnitGain (Mid.err E) p) (hh : Hub.Accurate E h) (hr : UnitGain (Mid.err E) r) :
    (gears x d p h r).Good (ε E) := by
  have hp' : Volume 2 p := fun _ => mid_bound ha (hp _)
  have one : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
  have k : Mid.err E ≤ 5 * Mid.err E := by pay [ha]
  have nonneg : 0 ≤ ε E := by unfold ε; pay [ha]
  constructor
  · exact fun _ => trio ha one (hr _) ((hh.save _).trans k) (hp _)
  · exact fun _ => UnitGain.extend (fun _ =>
      trio ha one (hr _) ((hh.arm ..).trans k) (hp _)) nonneg
  · intro l hl j
    by_cases hj : j ∈ range x
    · obtain ⟨i, rfl⟩ := hj
      simp only [gears, hx.extend_apply]
      refine trio ha (hl _) (hr _) ?_ (hp _)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (enter x p l i) _).trans ?_
      have hk : ‖enter x p l i - l (x i)‖ ≤ Mid.err E * 2 := by
        rw [enter, ← sub_one_mul, norm_mul]
        exact mul_le_mul (hp _) (hl _) (norm_nonneg _) (by pay [ha])
      exact (add_le_add (hh.factor (enter_volume hp' hl) _) hk).trans (by pay [ha])
    · simpa only [gears, extend_apply' _ _ _ hj, sub_self, norm_zero]

/-- Volume passed through the middle step; used only
to justify the next dark step. -/
theorem run_cap {h : Hub A C} {l v}
    (ho : Settings o) (hh : h.Accurate E)
    (hl : Volume 5 l) (hv : Volume (2 * cap c) v) :
    Volume (Mid.cap c) (run o h l v) := by
  rintro (i|j)
  · cases o with
    | mix a b =>
      rw [run, Sum.elim_inl]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      finance [ho.1.2, ho.2.2, mid_bound ha (hh.arm false i), mid_bound ha (hh.arm true i),
        hv (eye i), hv (wall i)]
    | mul =>
      rw [run, Sum.elim_inl, norm_mul]
      have hmid : ‖h.factor l i‖ ≤ E ^ (0.01 : ℝ) :=
        (norm_le_norm_sub_add _ (l i)).trans
          ((add_le_add (hh.factor hl i) (hl i)).trans (by pay [ha]))
      finance [ha, hmid, hv (wall i)]
  · rw [run.eq_def, Sum.elim_inr, norm_mul]
    finance [mid_bound ha (hh.save j), hv (.inr j)]

end

/-! ## Composition -/

/-- Data for compiling a binary gate: copies, engine and alignment. -/
structure Mount (c : Caps) (E : ℝ) (s : C → R3) (u : X[A, C] → R3) (v : Y[A, C] → R3)
    (o : Op) (x y d : A → C)
    (P : Keeper C X[A, C]) (U : Engine A C) (R : Keeper Y[A, C] C) : Prop where
  allows : c.Allows E
  settings : Settings o
  inj_x : Injective x
  inj_d : Injective d
  pre : Copies c E s u (prepare x y) P
  drive : Drives c E u v o U
  post : Copies c E v s (finish d) R
  warm : c.Length (P.score.b - P.score.a)
  cool : c.Length (R.score.b - R.score.a)
  after_step : Consecutive U.score R.score
  before_step : Consecutive P.score (U.score.seq R.score)

def mounted (x d : A → C)
    (P : Keeper C X[A, C]) (U : Engine A C) (R : Keeper Y[A, C] C) : Solver C where
  toTip := (R.toTip.pre U.score).pre P.score
  gears e f q := gears x d (P.gain e f)
    (U.hub e (P.profile e) q) (R.gain e (U.profile e))
  emission e f l := splice P.score.b 0 (splice U.score.b
    (U.emit e (P.profile e) (enter x (P.gain e f) l)) 0)

namespace Mount

variable {s u v P U R}
variable (h : Mount c E s u v o x y d P U R)
include h

theorem sub : U.score.I ⊆ (mounted x d P U R).score.I :=
  h.after_step.left_subset.trans h.before_step.right_subset

section
variable {e : Env} {f : C → VF}
variable (init : Initialized c E (P.score.seq (U.score.seq R.score)) e f)
include init

theorem early : Initialized c E P.score e f :=
  init.left h.before_step

theorem middle : Initialized c E U.score e (P.profile e) :=
  (init.right h.before_step h.pre.toPolished).left h.after_step

theorem late : Initialized c E R.score e (U.profile e) :=
  (init.right h.before_step h.pre.toPolished).right h.after_step h.drive.toPolished

variable [c.Funds]

theorem lamp {l : C → ℂ} (hl : Volume 2 l) :
    Volume 5 (enter x (P.gain e f) l) :=
  enter_volume (h.pre.bound h.allows (h.early init)) hl

theorem shadow [Addr A] {l} (hl : Volume 2 l) {q} {a : C → ℂ}
    (hq : Exposure c (mounted x d P U R).score q ((mounted x d P U R).emission e f l))
    (eq : EqOn a l (step o x y d).lit)
    (ha : Volume (cap c) a) :
    let D := mounted x d P U R
    Models c E D.score s s e f (D.profile e)
      a ((step o x y d).eval (D.gears e f q) l a)
      (D.emission e f l) (price c) (cost c) := by
  have exp : Exposure c U.score q (U.emit e (P.profile e) (enter x (P.gain e f) l)) :=
    h.after_step.expose_left (h.before_step.expose_right hq)
  have first := h.early init
  have last := h.late init
  have hb := h.pre.volume h.allows first ha
  have lit (hm : o = .mul) i : pull (prepare x y) (P.gain e f) a (eye i) =
      enter x (P.gain e f) l i := by
    rw [pull, enter, ← eq (show x i ∈ _ by rw [hm]; exact ⟨i, rfl⟩)]
    rfl
  have pre := h.pre.shadow first.mild first.profiles (ha.mono (by finance))
  have mid := h.drive.shadow (h.middle init) (h.lamp init hl) exp
    (hb.mono (by finance)) lit
  have post := h.post.shadow last.mild last.profiles (run_cap h.allows h.settings
    (h.drive.accuracy (h.middle init) exp.proxy) (h.lamp init hl) hb)
  dsimp only [mounted, Tip.pre]
  rw [gears_eval h.inj_x h.inj_d]
  exact (pre.seq (mid.seq post h.after_step.eq) h.before_step.eq).mono (by finance) (by finance)

end

theorem tests [c.Funds] {e f l} (ht : Testing c E (P.score.seq (U.score.seq R.score)) m e f)
    (tl : Tests m l) (hl : ∀ z ∈ disk, Volume 2 (l z)) :
    let D := mounted x d P U R
    TestTape m univ (fun z => D.emission (e z) (f z) (l z)) ∧
    ∀ {q}, TestTape m D.score.I q → (∀ z ∈ disk, c.Proxy D.score.I (q z)) →
      Tested m (fun z => D.gears (e z) (f z) (q z)) l := by
  have left := h.pre.tests (ht.left h.before_step)
  have r := ht.right h.before_step h.pre.toPolished
  have mid := r.left h.after_step
  have right := h.post.tests (r.right h.after_step h.drive.toPolished)
  have test := enter_tests (x := x) left tl
  have bound z hz := h.lamp (ht.point z hz) (hl z hz)
  constructor
  · exact tape_glue TestTape.zero (tape_glue (h.drive.test_emit mid test bound) TestTape.zero _) _
  · intro q tq hq
    exact gears_tests left
      (h.drive.test_hub mid (tq.mono h.sub) (fun z hz => (hq z hz).mono h.sub) test bound)
      right tl

variable [Addr A]

omit h in
theorem dark_op (he : (step o x y d).lit = ∅) : o ≠ .mul := by
  rintro rfl
  let i : A := bits.symm (fun _ => false)
  have hi : x i ∈ (step .mul x y d).lit := ⟨i, rfl⟩
  rw [he] at hi; exact hi

theorem sound [c.Funds] [KernelTheory] :
    Sound c E s (step o x y d) (mounted x d P U R) where
  toPolished := (h.post.toPolished.pre h.after_step).pre h.before_step
  gears he hf hq :=
    have first := h.early ⟨he, hf⟩
    have last := h.late ⟨he, hf⟩
    gears_good h.allows h.inj_x
      (h.pre.gain first.mild first.profiles)
      (h.drive.accuracy (h.middle ⟨he, hf⟩) (hq.mono h.sub))
      (h.post.gain last.mild last.profiles)
  emission he hf hl :=
    have hm := h.drive.radiant (h.middle ⟨he, hf⟩) (h.lamp ⟨he, hf⟩ hl)
    have h0 : 0 ≤ E := by pay [h.allows]
    (Radiant.Plain.zero h.warm h0).seq (hm.seq (.zero h.cool h0) h.after_step.eq) h.before_step.eq
  pace {_ _ _ k B} he hf hl hk hb hp := by
    have h0 : 0 ≤ c.tax k ^ 10 * B := by pay [hb.1]
    have pre := h.pre.heater (h.early ⟨he, hf⟩).mild hk hb (hp.mono h.before_step.left_subset)
    have mid := h.drive.pace (h.middle ⟨he, hf⟩) (h.lamp ⟨he, hf⟩ hl) hk hb.1
      (hp.mono h.sub) (fun i => (pre i).jetOn)
    exact pace_splice h.before_step.eq (pace_zero h0)
      (pace_splice h.after_step.eq mid (pace_zero h0))
  test_gears te tf tq tl he hf hq hl :=
    (h.tests ⟨te, tf, fun z hz => ⟨he z hz, hf z hz⟩⟩ tl hl).2 tq hq
  test_emission te tf tl he hf hl :=
    (h.tests ⟨te, tf, fun z hz => ⟨he z hz, hf z hz⟩⟩ tl hl).1
  shadow he hf hq hl eq ha exp := h.shadow ⟨he, hf⟩ hl ⟨hq, exp⟩ eq ha
  dark hd e f l := by
    funext t
    simp [mounted, splice, h.drive.dark_emit (dark_op hd)]
  dark_gears hd e f q := by
    dsimp only [mounted]
    rw [h.drive.dark_hub (dark_op hd)]

end Mount
end Device

/-! ## Broadcast and average

Here the entire step is a dark weave with gains per pair (output
register, input register). Off-destination the idle gear takes the
diagonal entry. On the relevant fiber relation **every** coefficient
can have its own gain. But this fits in the one arm, recording
with the appropriate index on that relation:
the finer (more informative) of the two pages.
-/

namespace Weave

variable {I : Type}
variable [Fintype C] {W : Weave C C}

def gears (index dst src : I → C) (g : C → C → ℂ) : Gears C where
  idle i := g i i
  arm _ := extend index (fun a => g (dst a) (src a)) 1
  factor := id

def solver (W : Weave C C) (index dst src : I → C) : Solver C where
  toTip := W.toTip
  gears e f _ := gears index dst src (W.gain e f)
  emission _ _ _ := 0

def Fits (index dst src : I → C) (s : Step C) (M : C → C → ℝ) :=
  ∀ g l v, s.eval (gears index dst src g) l v =
    fun i => row (M i) (g i) v

variable {c : Caps} {E : ℝ}
variable {index dst src : I → C} {M : C → C → ℝ}

theorem Fits.sound [c.Funds] [KernelTheory] {s : Step C} {x : C → R3}
    (h : Fits index dst src s M)
    (k : Weaves c E x x M W)
    (ha : c.Allows E) (hl : c.Length (W.score.b - W.score.a)) :
    Sound c E x s (solver W index dst src) where
  toPolished := k.toPolished
  emission _ _ _ := .zero hl (by pay [ha])
  pace _ _ _ _ hb _ := pace_zero (by pay [hb.1])
  test_emission _ _ _ _ _ _ := TestTape.zero
  dark _ _ _ _ := rfl
  dark_gears _ _ _ _ := rfl
  gears he hf _ := by
    have hg j i := (k.gain ⟨he, hf⟩ j i).trans (mid_err ha)
    have h0 : 0 ≤ ε E := by unfold ε; pay [ha]
    constructor
    · exact fun _ => hg _ _
    · exact fun _ => UnitGain.extend (fun _ => hg _ _) h0
    · intro _ _ _
      simpa only [solver, gears, id_eq, sub_self, norm_zero]
  test_gears te tf _ tl he hf _ _ := by
    have tg := k.tests ⟨te, tf, fun z hz => ⟨he z hz, hf z hz⟩⟩
    exact ⟨fun _ => tg _ _, fun _ =>
      Tests.extend (p := index) (fun a => tg (dst a) (src a)) (fun _ => Test.one), tl⟩
  shadow he hf _ _ _ hv _ := by
    dsimp only [solver]
    rw [h]
    exact (k.shadow ⟨he, hf⟩ (Volume.mono hv (by finance))).mono (by finance) (by finance)

variable {B : Type}
variable {x : A → C} {d : B → C}

theorem row_avg [Fintype A] (f : A → B) (M : A → C → ℝ) (g v) (j) :
    row (Floor.avg f M j) g v = average f (fun i => row (M i) g v) j := by
  have eq : Floor.avg f M j = ((fiber f j).card : ℝ)⁻¹ • (∑ i ∈ fiber f j, M i) := by
    funext i
    rw [Floor.avg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]
  rw [eq, row_smul, row_sum, Complex.ofReal_inv, Complex.ofReal_natCast, average, div_eq_inv_mul]

variable [Addr A] [Addr B]

theorem fits_broad (hd : Injective d) {f : B → A} :
    Fits d d (x ∘ f) (.broad f x d) (basis ∘ extend d (x ∘ f) id) := by
  intro g l v
  funext j
  rw [Step.eval, Function.comp_apply, row_basis]
  by_cases hj : j ∈ range d
  · obtain ⟨i, rfl⟩ := hj
    rw [Gears.write_at hd]
    simp only [gears, hd.extend_apply, Function.comp_apply]
  · rw [Gears.write, extend_apply' _ _ _ hj, extend_apply' _ _ _ hj]; rfl

theorem fits_mean [Fintype A] (hx : Injective x) (hd : Injective d) {f : A → B} :
    Fits x (d ∘ f) x (.mean f x d) (extend d (Floor.avg f (basis ∘ x)) basis) := by
  intro g l v
  funext j
  rw [Step.eval]
  by_cases hj : j ∈ range d
  · obtain ⟨i, rfl⟩ := hj
    rw [Gears.write_at hd, hd.extend_apply, row_avg, average, average]
    simp only [gears, hx.extend_apply, Function.comp_apply, row_basis]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [mem_fiber.mp ha]
  · rw [Gears.write, extend_apply' _ _ _ hj, extend_apply' _ _ _ hj, row_basis]; rfl

end Weave
end VorticityPreparation.LocalizedVorticity.Book

/-! ## Placement and issue

Given now one geometric venue (`Shelf` file) and layout, we fit
all instructions there and can issue them on any prescribed
interval of the given lengths.
-/

namespace VorticityPreparation.LocalizedVorticity.Book
open Set Function Floor Device
open scoped Finance

variable {A C I J : Type}
variable {c : Caps} {E : ℝ} {l : Reel} {D P : Bay}
variable {f : Floor} {nums : f.Lane → ℕ} {k : Site}
variable {a b : ℝ}

/-! ## Budgeting -/

abbrev span (c : Caps) := Steps (c.N ^ (-200 : ℝ)) 1

section
variable [c.Funds]

theorem Length.whole (h : Length c (b - a)) : span c a b :=
  ⟨le_trans (by push_cast; pay) h.1, h.2⟩

theorem Length.triple (h : Length c (b - a)) :
    ∃ t u, span c a t ∧ span c t u ∧ span c u b := by
  have ht : Steps (c.N ^ (-200 : ℝ)) (1 + (1 + 1)) a b :=
    ⟨le_trans (by push_cast; pay) h.1, h.2⟩
  obtain ⟨t, h₁, h₂⟩ := ht.split (by pay)
  obtain ⟨u, h₃, h₄⟩ := h₂.split (by pay)
  exact ⟨t, u, h₁, h₃, h₄⟩

theorem span.steps (h : span c a b) {n : ℕ} (hn : (n : ℝ) ≤ steps c) :
    Steps (Low.tick c) n a b :=
  ⟨le_trans (by pay [hn]) h.one.1, h.2⟩

theorem span.single (h : span c a b) : Steps (Low.tick c) 1 a b :=
  h.steps (by push_cast; pay)

theorem Paid.length {B S} (h : Paid c B a b S) (ht : span c a b) :
    c.Length (S.b - S.a) := by
  rw [h.1, h.2.1]
  exact ⟨le_trans (by pay) ht.one.1, ht.2⟩

end

/-! ## Layouts -/

namespace Device

theorem wires_matrix (s t : ℝ) :
    (wires (ι := A) (κ := C) s t).matrix = join s t := by
  classical
  funext j i
  simp only [Links.matrix, wires, Links.joining, id_eq]
  rcases i with (⟨i, u⟩|i) <;> rcases j with (j|j)
  · fin_cases u <;> simp [bus, handle, pair, join, basis, eye, tx, wall, fetch, rx, eq_comm]
  · simp [bus, join, basis]
  · simp [bus, join, basis, eye, wall, fetch]
  · simp [bus, join, basis, handle, eq_comm]

end Device

variable {S : Shelf f C} {d : A → C}

/-- Venue subscribed to a shelf. -/
structure Department (c : Caps) (l : Reel) (E : ℝ) (D P : Bay)
    (nums : f.Lane → ℕ) (k : Site) (S : Shelf f C) : Prop
    extends Venue c l E D P S.narrow f nums k

namespace Department

variable (v : Department c l E D P nums k S)
include v

theorem form [Addr A] (hd : S.OK d) : Form f (S.here d k) :=
  (Shelf.window hd).form.add k (fun _ => v.shift (S.fits _).2)

/-- Absolute coordinates of pad centers. -/
abbrev spot (_v : Department c l E D P nums k S) (t : I → f.Socket) :=
  D.abs (station (c.cell E) nums (pad ∘ t))

abbrev deck (v : Department c l E D P nums k S) :=
  v.spot S.rack

abbrev before (v : Department c l E D P nums k S) (d : A → C) :=
  v.spot (S.panel.two (S.here d k))

abbrev after (v : Department c l E D P nums k S) (d : A → C) :=
  v.spot (S.panel.one (S.here d k))

theorem spot_eq (t : I → f.Socket) (i) :
    v.spot t i = D.z + point (c.cell E) ⟨nums (key (t i).1), (t i).2⟩ := by
  rw [Sheet.point_stripe]; rfl

theorem floorplan : v.deck = locate (c.cell E) D.z S.slot := by
  funext i
  simp only [deck, v.spot_eq, Shelf.rack, v.lane]; rfl

theorem gap (i) : ∀ x ∈ P.Area l, 4 ≤ dist (v.deck i) x := by
  rw [deck, v.spot_eq]
  exact v.clear (S.fits i).2 _ (v.booth.bound _)

/-- Centers of the trays, switching between booths. -/
theorem adjacent (d : A → C) (i : A) (u : Fin 2) :
    v.before d (.inl (i, u)) =
      P.z + (base (c.cell E) (S.loc d i) +
        (c.cell E).h • Gate.stripe (c.cell E) (nums (S.panel.rail u))) := by
  change D.z + (base _ (S.loc d i + k) + _) = _
  rw [v.offset, base_add, add_comm _ (base _ k), add_assoc, add_assoc]; rfl

variable [License c]

theorem cash : Gate.Cash (c.cell E) := Book.cash v.dark.allows

theorem here [Fintype I] {t : I → f.Socket} (h : Ready t) :
    D.Here c E (v.spot t) :=
  have : Gate.Cash (D.base c l E).p := v.cash
  ⟨_, v.room.hall.bank h.fitted, rfl⟩

variable [Fintype C]

section
variable [Addr A] [Fintype A]
variable (hd : S.OK d)
include hd

theorem scene :
    ∃ x y, Sum.elim x v.deck = v.before d ∧ Sum.elim y v.deck = v.after d ∧
      Spark.Scene c l E D P x y v.deck := by
  have := v.cash
  have hloc : Injective (S.loc d) := (Shelf.window hd).form.ok.1
  have hc i : Cube S.narrow (S.loc d i) := (S.fits _).2
  let r := home (c.cell E) nums (S.loc d ∘ Prod.fst) (S.panel.rail ∘ Prod.snd)
  let s := home (c.cell E) nums (S.loc d) (fun _ => S.panel.rail 0)
  have stage : Staging _ _ r s := v.booth.staging (key_inj.comp S.panel.lane.injective) hloc hc

  have x : Sum.elim (P.abs r) v.deck = v.before d := by
    funext i
    rcases i with (⟨i, u⟩|j)
    · exact (v.adjacent d i u).symm
    · rfl
  have y : Sum.elim (P.abs s) v.deck = v.after d := by
    funext i
    rcases i with (i|j)
    · exact (v.adjacent d i 0).symm
    · rfl
  exact ⟨_, _, x, y, {
    lit := v.lit
    area := v.area
    play := ⟨_, _, rfl, rfl, stage⟩
    input := x.symm ▸ v.here (S.panel.ready_two (v.form hd).ok)
    output := y.symm ▸ v.here (S.panel.ready_one (v.form hd).ok)
    store := v.here S.ready
    clear := v.gap }⟩

end

/-! ## Issue programs -/

variable [KernelTheory] [Chamber.ViscousTheory]
variable (s : Cranes c l)
include s

theorem run_engine [Addr A] [Fintype A]
    (hd : S.OK d) {o} (ho : Settings o)
    (ht : span c a b) :
    ∃ U, Drives c E (v.before d) (v.after d) o U ∧ Paid c (D.Area l) a b U.score := by
  cases o with
  | mul =>
    obtain ⟨x, y, e, g, h⟩ := v.scene hd
    rw [← e, ← g]
    exact spark_issue s v.dark h ht.single
  | mix _ _ =>
    have : Gate.Cash (D.base c l E).p := v.cash
    have load := S.panel.load v.room (v.form hd).ok ho.1 ho.2
    obtain ⟨U, h, hp⟩ := load.issue s v.dark ht.single
    have hw := h.weaves v.dark.allows
    rw [wires_matrix] at hw
    exact ⟨_, blend_drives hw v.dark.allows (hp.length ht), hp⟩

omit [Fintype C] in
theorem march [Fintype I] [Fintype J]
    {u : I → f.Socket} {r : J → f.Socket} {M}
    (ht : span c a b)
    (h : Ready u)
    (m : Play f.planCost u r basis M) :
    ∃ W, Weaves c E (v.spot u) (v.spot r) M W ∧ Paid c (D.Area l) a b W.score :=
  have : Gate.Cash (D.base c l E).p := v.cash
  (m.travel v.room h.fitted).issue s v.dark v.short (ht.steps v.short)

section
variable [Addr A] [Fintype A]

theorem pre {x y : A → C} (hx : S.OK x) (hy : S.OK y) (hd : S.OK d)
    (ht : span c a b) :
    ∃ R, Copies c E v.deck (v.before d) (prepare x y) R ∧ Paid c (D.Area l) a b R.score := by
  let z := basis ∘ pair y x
  have eq : Sum.elim z basis = basis ∘ prepare x y := by funext i; cases i <;> rfl
  obtain ⟨W, h, hp⟩ := v.march s ht S.ready
    (Shelf.prep hy hx (v.form hd) basis)
  rw [eq] at h
  exact ⟨_, h.copies, hp⟩

theorem post (hd : S.OK d) (ht : span c a b) :
    ∃ R, Copies c E (v.after d) v.deck (finish d) R ∧ Paid c (D.Area l) a b R.score := by
  let z : A → Row Y[A, C] := basis ∘ Sum.inl
  let r : C → Row Y[A, C] := basis ∘ Sum.inr
  have e₁ : Sum.elim z r = basis := by funext i; cases i <;> rfl
  have e₂ : extend d z r = basis ∘ finish d := by
    funext i
    dsimp only [Function.comp_apply, finish, extend]
    split <;> rfl
  have h := Shelf.finish hd (v.form hd) r z
  rw [e₁] at h
  obtain ⟨W, g, hp⟩ := v.march s ht (S.panel.ready_one (v.form hd).ok) h
  rw [e₂] at g
  exact ⟨_, g.copies, hp⟩

end

/-! ## Chaining to shelf instructions -/

theorem binary [Addr A] {x y : A → C} (hl : Length c (b - a)) (o : Op) (ho : Settings o)
    (hx : S.OK x) (hy : S.OK y) (hd : S.OK d) :
    ∃ F, Sound c E v.deck (step o x y d) F ∧ Paid c (D.Area l) a b F.score := by
  let := Fintype.ofInjective d (Shelf.ok_inj hd)
  obtain ⟨_, _, h₁, h₂, h₃⟩ := hl.triple
  obtain ⟨B, b₁, p₁⟩ := v.pre s hx hy hd h₁
  obtain ⟨U, b₂, p₂⟩ := v.run_engine s hd ho h₂
  obtain ⟨R, b₃, p₃⟩ := v.post s hd h₃
  have h : Mount c E v.deck (v.before d) (v.after d) o x y d B U R :=
    ⟨v.dark.allows, ho, Shelf.ok_inj hx, Shelf.ok_inj hd,
      b₁, b₂, b₃, p₁.length h₁, p₃.length h₃, p₂.consecutive p₃, p₁.consecutive (p₂.seq p₃)⟩
  exact ⟨_, h.sound, p₁.seq (p₂.seq p₃)⟩

theorem share {u : Step C} {i y x : I → C} {M}
    (hl : Length c (b - a)) (m : Play f.shareCost S.rack S.rack basis M)
    (h : Weave.Fits i y x u M) :
    ∃ F, Sound c E v.deck u F ∧ Paid c (D.Area l) a b F.score := by
  obtain ⟨W, g, hp⟩ := v.march s hl.whole S.ready (m.le (Nat.le_add_right _ _))
  exact ⟨_, h.sound g v.dark.allows (hp.length hl.whole), hp⟩

theorem stock :
    Stock c E (D.Area l) v.deck f.n S.slot where
  copy hl hi hu hr := by
    have route := (S.repeatBook hr basis).seq (S.keep _ hi hu _)
    obtain ⟨W, h, hp⟩ := v.march s hl.whole S.ready route
    exact ⟨_, h.copies, hp⟩
  solve {a b u} hl h := by
    cases u with
    | mix r t x y d =>
      obtain ⟨hr, ht, hx, hy, hd⟩ := h
      exact v.binary s hl (.mix r t) ⟨hr, ht⟩ hx hy hd
    | mul x y d =>
      obtain ⟨hx, hy, hd⟩ := h
      exact v.binary s hl .mul trivial hx hy hd
    | broad =>
      exact v.share s hl (S.repeatBook (.fan h) _)
        (Weave.fits_broad (Shelf.ok_inj h.2.2))
    | mean _ _ d =>
      obtain ⟨hg, hx, hd⟩ := h
      let := Fintype.ofInjective d (Shelf.ok_inj hd)
      exact v.share s hl (Shelf.share hg hx hd _).1
        (Weave.fits_mean (Shelf.ok_inj hx) (Shelf.ok_inj hd))

end Department

variable [KernelTheory] [Chamber.ViscousTheory]

theorem Cranes.workshop {c : Caps} [License c] {l : Reel} (s : Cranes c l) :
    Workshop c l where
  reset ha hf hx hl hu hv hr hg := by
    have ht : _ ∈ Reset.slots c := ⟨le_trans (by pay) hl.1, hl.2⟩
    exact Reset.issue s (D := ⟨_, _⟩) (hf.clears ha) hx hu hv hr hg ht
  books {E z R w n} h := by
    let D : Bay := ⟨z, R⟩
    obtain ⟨P, f, nums, k, rfl, v⟩ := Space.venue (D := D) s h
    intro C _ slot hi hf
    let S : Shelf f C := ⟨slot, hi, w, v.spare, hf⟩
    have g : Department c l E D P nums k S := ⟨v⟩
    have b := g.stock s
    rw [g.floorplan] at b
    exact b

theorem api [Wash.API] [SlotMove.API] [Quad.API]
    [LargeSlide.API] [BackendTheory] : API where
  workshop := (license.and cranes).mono fun _ _ ⟨_, s⟩ => s.workshop

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
