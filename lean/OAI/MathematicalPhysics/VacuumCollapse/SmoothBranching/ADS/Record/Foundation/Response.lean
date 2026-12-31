module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintBaseLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Controls.MarkerArgument
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Repair and response

For wall records (ADp).

* Construction of scripts, with vanishing errors for force and data
  response at linear level (`Sheet.packet`).
* Application of directed constraint solver and stability estimates,
  using periodic variables and high-order convergence. We show the
  setup works uniformly not just in controls but also in background
  (`Bench.setup`).
* Pulse response after nonlinear repair on a high regularity background
  (`Bench.Works.response`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PayGrade

open _root_.Set _root_.Filter Topology
open CEFE Sweep Constraint
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "M" => Mat 3 3

/-!
## Scripts for issuing pulses

Here we choose amplitude sequences for short pulses in the data (ADp).
They are compactly supported in a given aperture modulo periodicity, and
polarized at a chosen point. Our choice kills the linearized constraint
to high orders. After encoding as PEC initial conditions, it gives the
desired launch rank (two polarizations). For the actual secant response
after nonlinear constraint repair see below.

Bookkeeping: we work against a high-regularity reference for the linearizations;
thus we can prove error convergence through many orders on the whole torus. By
support, this conclusion is then available against any reference agreeing
through the aperture.
-/

section Scripts

open PDE

/-- Regular, periodic and supported in a given set. -/
structure Tone {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞ω) (J : Set (V 3)) (f : V 3 → E) : Prop where
  cd : ContDiff ℝ k f
  per : IsPeriodic f
  supp : ∀ x ∉ J, f x = 0

variable {J : Set (V 3)}

namespace Tone

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {f : V 3 → E}

lemma zero : Tone k J (0 : V 3 → E) :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

lemma add (hf : Tone k J f) {g} (hg : Tone k J g) :
    Tone k J (f + g) :=
  ⟨hf.cd.add hg.cd, hf.per.add hg.per,
    fun x hx => by rw [Pi.add_apply, hf.supp x hx, hg.supp x hx, add_zero]⟩

lemma prod (hf : Tone k J f) {g : V 3 → F} (hg : Tone k J g) :
    Tone k J (fun x => (f x, g x)) :=
  ⟨hf.cd.prodMk hg.cd, hf.per.prodMk hg.per,
    fun x hx => Prod.ext (hf.supp x hx) (hg.supp x hx)⟩

lemma fst {f : V 3 → E × F} (hf : Tone k J f) :
    Tone k J (fun x => (f x).1) :=
  ⟨hf.cd.fst, hf.per.comp Prod.fst,
    fun _ hx => congrArg Prod.fst (hf.supp _ hx)⟩

lemma snd {f : V 3 → E × F} (hf : Tone k J f) :
    Tone k J (fun x => (f x).2) :=
  ⟨hf.cd.snd, hf.per.comp Prod.snd,
    fun _ hx => congrArg Prod.snd (hf.supp _ hx)⟩

lemma grad (hf : Tone (k+1) J f) (hJ : IsClosed J) :
    Tone k J (SmoothBranching.grad f) where
  cd := contDiff_iff_contDiffAt.mpr fun _ => cd_grad hf.cd.contDiffAt
  per := per_grad hf.per
  supp := by
    intro x hx
    have h : f =ᶠ[𝓝 x] 0 := (eventually_mem_set.mpr (hJ.isOpen_compl.mem_nhds hx)).mono fun y hy => hf.supp _ hy
    rw [grad_congr h]
    exact funext fun _ => pd_zero

lemma of_supp (hJ : IsClosed J) (hp : IsPeriodic f)
    (hs : ∀ x ∉ J, f x = 0) (hc : ∀ x ∈ J, ContDiffAt ℝ k f x) : Tone k J f := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hp, hs⟩
  by_cases hx : x ∈ J
  · exact hc x hx
  exact contDiffAt_const.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (hJ.isOpen_compl.mem_nhds hx)).mono hs)

lemma of_le (hf : Tone k J f) {l : ℕ∞ω} (le : l ≤ k) : Tone l J f :=
  ⟨hf.cd.of_le le, hf.per, hf.supp⟩

end Tone

variable {v : Pair} {φ : V 3 → ℝ}
variable {N n : ℕ}

structure Sheet (N : ℕ) (J : Set (V 3)) (v : Pair) (φ : V 3 → ℝ) : Prop where
  closed : IsClosed J
  valid : Constraint.Valid v
  cv : ContDiff ℝ N v
  pv : IsPeriodic v
  cφ : ContDiff ℝ N φ
  pφ : IsPeriodic φ
  nonzero : ∀ x ∈ J, grad φ x ≠ 0

lemma Sheet.cg (h : Sheet N J v φ) (le : n+1 ≤ N) :
    ContDiff ℝ n (grad φ) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_grad (h.cφ.contDiffAt.of_le (by paygrade [le]))

def crest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : V 3 → ℝ) (f : V 3 → E) (x : V 3) (i : Fin 3) : E :=
  grad φ x i • f x

lemma crest_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    crest φ (0 : V 3 → E) = 0 :=
  funext fun _ => funext fun _ => smul_zero _

lemma Sheet.tcrest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Sheet N J v φ) {f : V 3 → E} (le : n+1 ≤ N) (hf : Tone n J f) :
    Tone n J (crest φ f) where
  cd := contDiff_pi.mpr fun i => (contDiff_pi.mp (h.cg le) i).smul hf.cd
  per x n := by unfold crest; rw [per_grad h.pφ, hf.per]
  supp x hx := by funext i; rw [crest, hf.supp x hx, smul_zero]; rfl

/-! ### Recursion for amplitudes

We carry the data amplitudes `a = (H, K)` at order j together with H
at order j+1 (`deck`). Then we can compute the stage amplitude b at
order j; to compute c (full slots) we also need b at order j+1.

`step q u` adds H at order j+2 and K at order j+1 (given in `u`).
-/

abbrev Panel := V 3 → Color × M

abbrev a (q : Panel) : Pair := fun x => (q x).1
abbrev deck (q : Panel) : V 3 → M := fun x => (q x).2

def step (q : Panel) (u : Pair) : Panel :=
  fun x => ((deck q x, (u x).2), (u x).1)

lemma step_zero : step 0 0 = 0 := rfl

def b (φ : V 3 → ℝ) (q : Panel) (x : V 3) : Stage :=
  (a q x, grad (fst (a q)) x + crest φ (deck q) x)

def c (φ : V 3 → ℝ) (q q' : Panel) (x : V 3) : Slots :=
  (b φ q x, grad (b φ q) x + crest φ (b φ q') x)

private lemma grad_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    grad (0 : V 3 → E) = 0 :=
  funext fun _ => funext fun _ => pd_zero

lemma b_zero : b φ 0 = 0 := by
  funext x; refine Prod.ext rfl ?_
  change grad 0 x + crest φ 0 x = 0
  rw [grad_zero, crest_zero, Pi.zero_apply, add_zero]

lemma c_zero : c φ 0 0 = 0 := by
  funext x; rw [c, b_zero, grad_zero, crest_zero, Pi.zero_apply, Pi.zero_apply, add_zero]; rfl

lemma b_step (q : Panel) (u : Pair) (x : V 3) :
    b φ (step q u) x = b φ (step q 0) x + stripe (grad φ x) (u x) := by
  refine Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) ?_
  change _ = grad (deck q) x + crest φ 0 x + _
  rw [crest_zero, Pi.zero_apply, add_zero]; rfl

lemma c_step (q : Panel) (u : Pair) (x : V 3) :
    c φ q (step q u) x = c φ q (step q 0) x + edge (grad φ x) (u x) := by
  refine Prod.ext (add_zero _).symm ?_
  funext i
  change grad _ x i + grad φ x i • b φ (step q u) x = _
  rw [b_step, smul_add, ← add_assoc]; rfl

structure Nice (n : ℕ) (J : Set (V 3)) (q : Panel) : Prop where
  tone : Tone n J q
  symm : IsSymm (a q)
  ahead : ∀ x, (deck q x).IsSymm

lemma Nice.zero : Nice n J 0 :=
  ⟨Tone.zero, .zero, fun _ => Matrix.isSymm_zero⟩

variable {q q' : Panel}

lemma Nice.next (hq : Nice n J q) {u : Pair} (hu : Tone n J u) (hs : IsSymm u) :
    Nice n J (step q u) where
  tone := (hq.tone.snd.prod hu.snd).prod hu.fst
  symm x := ⟨hq.ahead x, (hs x).2⟩
  ahead x := (hs x).1

lemma Nice.of_le (hq : Nice n J q) {m : ℕ} (k : m ≤ n) : Nice m J q :=
  ⟨hq.tone.of_le (by exact_mod_cast k), hq.symm, hq.ahead⟩

lemma Sheet.tb (h : Sheet N J v φ) (hq : Nice (n+1) J q) (le : n+1 ≤ N) :
    Tone n J (b φ q) :=
  let k := hq.of_le (Nat.le_succ n)
  k.tone.fst.prod ((hq.tone.fst.fst.grad h.closed).add (h.tcrest le k.tone.snd))

lemma Sheet.tc (h : Sheet N J v φ) (hq : Nice (n+2) J q)
    (hq' : Nice (n+2) J q') (le : n+2 ≤ N) : Tone n J (c φ q q') :=
  let k := h.tb hq le
  (k.of_le (by paygrade)).prod
    ((k.grad h.closed).add (h.tcrest (Nat.le_of_succ_le le)
      ((h.tb hq' le).of_le (by paygrade))))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Slots → E}

def act (F : Slots → E) (v : Pair) (x : V 3) (s : Slots) : E :=
  fderiv ℝ F (slots v x) s

def answer (F : Slots → E) (v : Pair) (φ : V 3 → ℝ) (q q' : Panel) (x : V 3) : E :=
  act F v x (c φ q q' x)

lemma Sheet.fl (h : Sheet N J v φ) (hF : ∀ x, ContDiffAt ℝ ∞ F (slots v x))
    (le : n+2 ≤ N) (x : V 3) : FiberLinearAt n (act F v) x := by
  refine ⟨fun s => ?_, .of_forall fun _ => (fderiv ℝ F _).isLinear⟩
  have hd := ((hF x).fderiv_right (m := n) (by paygrade)).comp x
    (cd_slots (h.cv.contDiffAt.of_le (by paygrade [le])))
  exact (hd.comp (x, s) contDiffAt_fst).clm_apply contDiffAt_snd

lemma Sheet.ta (h : Sheet N J v φ) (hF : ∀ x, ContDiffAt ℝ ∞ F (slots v x))
    (hq : Nice (n+2) J q) (hq' : Nice (n+2) J q') (le : n+2 ≤ N) :
    Tone n J (answer F v φ q q') where
  cd := contDiff_iff_contDiffAt.mpr fun x =>
    have hc := ((h.fl hF le x).cd (c φ q q' x)).comp x (g := Function.uncurry (act F v))
      (contDiffAt_id.prodMk (h.tc hq hq' le).cd.contDiffAt)
    hc
  per x n := by unfold answer act; rw [per_slots h.pv, (h.tc hq hq' le).per]
  supp x hx := by unfold answer act; rw [(h.tc hq hq' le).supp x hx, map_zero]
end

section
variable [Change.API]

/-- Solve for each next amplitude. -/
lemma Sheet.solve (h : Sheet N J v φ) (hq : Nice (n+2) J q) (le : n+2 ≤ N) :
    ∃ q', Nice n J q' ∧ fst (a q') = deck q ∧ answer source v φ q q' = 0 := by
  let r := answer source v φ q (step q 0)
  have hr : Tone n J r :=
    h.ta (fun x => cd_source (h.valid.2 x)) hq (hq.next .zero .zero) le
  let u : Pair := fun x => spread (grad φ x) (-r x)
  have hu : Tone n J u := by
    apply Tone.of_supp h.closed
    · intro x n; unfold u; rw [per_grad h.pφ, hr.per]
    · intro x hx; unfold u; rw [hr.supp x hx, neg_zero, spread_zero]
    · intro x hx; exact cd_spread (h.cg (Nat.le_of_succ_le le)).contDiffAt (h.nonzero x hx) hr.cd.contDiffAt.neg
  refine ⟨step q u, (hq.of_le (by omega)).next hu (fun _ => spread_symm ..), rfl, ?_⟩
  funext x
  have e : action (grad φ x) (u x) = -r x := by
    by_cases hx : x ∈ J
    · exact spread_proj (h.nonzero x hx) _
    · rw [hu.supp x hx, hr.supp x hx]; simp [action]
  rw [answer, act, c_step, map_add, d_source_edge (h.valid.2 x), e]
  exact add_neg_cancel (r x)

variable {χ : V 3 → ℝ} {x : V 3} {K : M}

lemma Sheet.first (h : Sheet N J v φ)
    (le : n+1 ≤ N) (hχ : Tone ∞ J χ) (hx : χ x = 1)
    (hs : K.IsSymm) (ht : K *ᵥ grad φ x = 0) :
    ∃ q', Nice n J q' ∧ fst (a q') = deck 0 ∧ answer source v φ 0 q' = 0 ∧
      c φ 0 q' x = edge (grad φ x) (0, K) := by
  let k := fun y => χ y • (K - raise (grad φ y) (K *ᵥ grad φ y))
  have hk : Tone n J k := by
    apply Tone.of_supp h.closed
    · intro y n; unfold k; rw [hχ.per, per_grad h.pφ]
    · intro y hy; unfold k; rw [hχ.supp y hy, zero_smul]
    · intro y hy
      exact (hχ.cd.of_le (by paygrade)).contDiffAt.smul (contDiffAt_const.sub
        (cd_raise (h.cg le).contDiffAt (h.nonzero y hy)
          (contDiffAt_const.matrix_mulVec (h.cg le).contDiffAt)))
  let u : Pair := fun y => (0, k y)
  have hk0 : u x = (0, K) := by simp [u, k, ht, hx, raise_zero]
  have hu : IsSymm u := fun _ => ⟨Matrix.isSymm_zero, (hs.sub (raise_symm ..)).smul _⟩
  refine ⟨step 0 u, Nice.zero.next (.prod .zero hk) hu, rfl, ?_, ?_⟩
  · funext y
    have hz : k y *ᵥ grad φ y = 0 := by
      by_cases hy : y ∈ J
      · unfold k
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, raise_proj (h.nonzero y hy),
          sub_self, smul_zero]
      · rw [hk.supp y hy, Matrix.zero_mulVec]
    rw [answer, act, c_step, step_zero, c_zero, Pi.zero_apply, zero_add,
      d_source_edge (h.valid.2 y)]
    simp [action, u, hz]
  · rw [c_step, step_zero, c_zero, Pi.zero_apply, zero_add, hk0]

/-- Sheet regularity sufficient for a script through order n. -/
def quota (n : ℕ) : ℕ := 3*n + 10

attribute [fees] quota

structure Plan (n : ℕ) (J : Set (V 3)) (v : Pair) (φ : V 3 → ℝ) (Q : ℕ → Panel) : Prop where
  start : Q 0 = 0
  nice : ∀ j, Nice (n+4) J (Q j)
  phase : ∀ j, fst (a (Q (j+1))) = deck (Q j)
  source : ∀ j, j ≤ n → answer source v φ (Q j) (Q (j+1)) = 0

lemma Sheet.plan (h : Sheet N J v φ)
    (cap : quota n ≤ N) (hχ : Tone ∞ J χ) (hx : χ x = 1)
    (hs : K.IsSymm) (ht : K *ᵥ grad φ x = 0) :
    ∃ Q, Plan n J v φ Q ∧ c φ (Q 0) (Q 1) x = edge (grad φ x) (0, K) := by
  let fee (i : ℕ) := n+4 + 2*(n-i)
  obtain ⟨p, hp, hd, hz, he⟩ := h.first (n := fee 0) (by unfold fee; paygrade [cap]) hχ hx hs ht
  let D (i) := {q : Panel // Nice (fee i) J q}
  have hnext (i) (q : D i) : ∃ q' : D (i+1),
      fst (a q'.val) = deck q.val ∧ (i < n → answer source v φ q.val q'.val = 0) := by
    by_cases k : i < n
    · obtain ⟨q', ok, d, h⟩ := h.solve (n := fee (i+1))
        (q.property.of_le (by unfold fee; omega)) (by unfold fee; paygrade [cap])
      exact ⟨⟨q', ok⟩, d, fun _ => h⟩
    · exact ⟨⟨_, (q.property.of_le (by unfold fee; omega)).next .zero .zero⟩,
        rfl, fun t => (k t).elim⟩
  choose f hf using hnext
  let R := Nat.rec (motive := D) ⟨p, hp⟩ f
  refine ⟨fun j => Nat.casesOn j 0 (fun i => (R i).val), ⟨rfl, ?_, ?_, ?_⟩, he⟩
  · rintro (_|j)
    · exact Nice.zero
    · exact (R j).property.of_le (Nat.le_add_right ..)
  · rintro (_|j)
    · exact hd
    · exact (hf j (R j)).1
  · rintro (_|j)
    · intro; exact hz
    · exact (hf j (R j)).2
end

/-! ### Producing actual pulses -/

open Paint

def stageRule : Rule 3 Color Stage :=
  fun _ z => (z.1, fun i => (z.2 i).1)

lemma fl_stage (x : V 3) : FiberLinearAt n stageRule x where
  cd _ := contDiffAt_snd.fst.prodMk
    (contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp contDiffAt_snd.snd i).fst)
  linear := .of_forall fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma op_stage {k : ℕ∞ω} {u : Pair} (hu : ContDiff ℝ k u) (nz : k ≠ 0) :
    op stageRule u = stage u :=
  funext fun y => Prod.ext rfl <|
    funext fun _ => (pd_fst (hu.differentiable nz y)).symm

def slotsRule : Rule 3 Stage Slots :=
  fun _ z => z

lemma fl_slots (x : V 3) : FiberLinearAt n slotsRule x where
  cd _ := contDiffAt_snd
  linear := .of_forall fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {Q : ℕ → Panel}

lemma Plan.to_b (h : Plan n J v φ Q) (j : ℕ) :
    op stageRule (a (Q j)) + topPart stageRule φ (a (Q (j+1))) = b φ (Q j) := by
  rw [op_stage (h.nice j).tone.fst.cd (by paygrade)]
  funext x
  refine Prod.ext (add_zero _) ?_
  rw [b, ← h.phase j]; rfl

lemma to_c (φ : V 3 → ℝ) (q q' : Panel) :
    op slotsRule (b φ q) + topPart slotsRule φ (b φ q') = c φ q q' :=
  funext fun _ => Prod.ext (add_zero _) rfl

lemma stage_top_zero (φ : V 3 → ℝ) : topPart stageRule φ 0 = 0 := by
  funext x; simp [topPart, stageRule, Prod.ext_iff, funext_iff]

lemma slots_top_zero (φ : V 3 → ℝ) : topPart slotsRule φ 0 = 0 := by
  funext x; simp [topPart, slotsRule, Prod.ext_iff, funext_iff]

lemma render_symm (r : ℕ) (φ : V 3 → ℝ) {u : ℕ → Pair}
    (hu : ∀ j, IsSymm (u j)) (i : Step) :
    IsSymm (render r φ u i) := by
  let f (j : ℕ) : Pair := fun x => pulse r j i (φ x) • u j x
  have e : render r φ u i = ∑ j ∈ Finset.range (i.1+1), f j := by
    funext x; rw [Finset.sum_apply]; rfl
  rw [e]
  exact .sum _ (fun j _ x => ⟨(hu j x).1.smul _, (hu j x).2.smul _⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma render_supp (r : ℕ) (φ : V 3 → ℝ) {u : ℕ → V 3 → E}
    (hu : ∀ j, Tone n J (u j)) (i : Step) {x} (hx : x ∉ J) :
    render r φ u i x = 0 := by
  unfold render through
  exact Finset.sum_eq_zero fun j _ => by rw [(hu j).supp x hx, smul_zero]

section
variable [PaintAPI]

lemma Sheet.render_tone (h : Sheet N J v φ) (r : ℕ) {u : ℕ → V 3 → E}
    (le : n ≤ N) (hu : ∀ j, Tone n J (u j)) (i : Step) :
    Tone n J (render r φ u i) where
  cd := (PaintAPI.renders _ (h.cφ.of_le (by exact_mod_cast le)) (fun j => (hu j).cd)).1 i
  per x n := by
    unfold render through
    rw [h.pφ]
    exact Finset.sum_congr rfl fun j _ => by rw [(hu j).per]
  supp _ hx := render_supp _ _ hu _ hx

lemma Sheet.paint (h : Sheet N J v φ) (hq : Plan n J v φ Q)
    {F : Slots → E} (hF : ∀ x, ContDiffAt ℝ ∞ F (slots v x))
    (le : n+2 ≤ N) {r : ℕ} (x : V 3) {w : Step → Pair}
    (cd : ∀ i, ContDiff ℝ ∞ (w i))
    (hp : PaintAt (n+2) r φ (a ∘ Q) w x) :
    PaintAt n r φ (fun j => answer F v φ (Q j) (Q (j+1)))
      (fun i => linearization F v (w i)) x := by
  unfold Function.comp at hp
  have hb := hp.operate (fl_stage x) (by
    rw [hq.start]
    change topPart stageRule φ 0 =ᶠ[𝓝 x] 0
    rw [stage_top_zero])
  simp only [hq.to_b, op_stage (cd _) (by decide)] at hb
  have hs := hb.operate (fl_slots x) (by rw [hq.start, b_zero, slots_top_zero])
  simp only [to_c] at hs
  exact hs.post (h.fl hF le x)

end

/-- Constraints are killed up to vanishing errors; state output matches
a given target up to vanishing errors. -/
structure FiresLinear (n : ℕ) (v : Pair) (u : Step → Pair) (target : Step → V 3 → State) : Prop where
  cd : ∀ i, ContDiff ℝ n (target i)
  killed : TendsCOn n pulseFilter (fun i => linearization source v (u i)) 0 univ
  hit : TendsCOn n pulseFilter (fun i => linearization state v (u i) - target i) 0 univ

lemma FiresLinear.transfer {u target} (h : FiresLinear n v u target)
    (hJ : IsClosed J) (hu : ∀ i, Tone ∞ J (u i))
    {w} (he : ∀ x ∈ J, w =ᶠ[𝓝 x] v) :
    FiresLinear n w u target where
  cd := h.cd
  killed := by simp only [eq]; exact h.killed
  hit := by simp only [eq]; exact h.hit
where
  eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Slots → E) (i) :
      linearization F w (u i) = linearization F v (u i) := by
    funext x; unfold linearization
    by_cases hx : x ∈ J
    · rw [slots_congr (he x hx)]
    · have hz : u i =ᶠ[𝓝 x] 0 := by
        filter_upwards [hJ.isOpen_compl.mem_nhds hx] with y hy using (hu i).supp y hy
      rw [slots_congr hz, slots_zero, Pi.zero_apply, map_zero, map_zero]

private def flip : Color →L[ℝ] Color :=
  LinearMap.toContinuousLinearMap {
    toFun c := (c.1ᵀ, c.2ᵀ)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

lemma trunc_symm {f : Pair} (hc : Continuous f) (hf : IsSymm f) (i : ℕ) :
    IsSymm (truncate i f) := by
  intro x
  have he : (fun y => flip (f y)) = f :=
    funext fun y => Prod.ext (hf y).1 (hf y).2
  have ht := (truncate_clm hc flip i x).symm
  rw [he] at ht
  exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩

/-- Smooth the pulses independently. Allows using smooth controls
even in the finite-order construction. -/
lemma smooth_tones {w : Step → Pair} (t : ∀ i, Tone (n+2:ℕ) J (w i))
    (sym : ∀ i, IsSymm (w i))
    {χ : V 3 → ℝ} {K} (cut : Tone ∞ K χ) (one : ∀ x ∈ J, χ x = 1) :
    ∃ u : Step → Pair, (∀ i, Tone ∞ K (u i)) ∧ (∀ i, IsSymm (u i)) ∧
      ∀ x, Faint n pulseFilter (u - w) x := by
  have each (i : Step) :
      ∃ u, Tone ∞ K u ∧ IsSymm u ∧ ∀ x ∈ Metric.closedBall 0 (i.1:ℝ),
        dist (jnorm n (u - w i) x) 0 < 1 / (i.1+1:ℝ) := by
    let approx (j) (x) := χ x • truncate j (w i) x
    have lim (x) : TendsCAt n atTop approx (w i) x := by
      refine (((cut.cd.of_le (by paygrade)).contDiffAt.tendsCAt).smul
        ((t i).per.tendsCOn_truncate (t i).cd x trivial)).congr
          (.of_forall fun _ => rfl) (.of_forall fun y => ?_)
      dsimp only
      by_cases h : y ∈ J
      · rw [one y h, one_smul]
      · rw [(t i).supp y h, smul_zero]
    have ev : ∀ᶠ j in atTop, ∀ x ∈ Metric.closedBall 0 (i.1:ℝ),
        dist (jnorm n (approx j - w i) x) 0 < 1 / (i.1+1:ℝ) :=
      (isCompact_closedBall ..).eventually_all fun x _ =>
        Metric.tendsto_nhds.mp ((lim x).tendsto_jnorm_sub le_rfl) _ (by positivity)
    obtain ⟨j, hj⟩ := ev.exists
    refine ⟨approx j, ⟨cut.cd.smul (contDiff_truncate ..),
      fun _ _ => by unfold approx; rw [cut.per, isPeriodic_truncate], ?_⟩, fun x =>
        ((trunc_symm (t i).cd.continuous (sym i) j).smul (χ x)) x, hj⟩
    intro x hx
    unfold approx
    rw [cut.supp x hx, zero_smul]
  choose u hu hs he using each
  refine ⟨u, hu, hs, fun _ => .of_forall fun x => TendsCAt.of_tendsto_jnorm
    (.of_forall fun z => (((hu z.1).cd.of_le (by paygrade)).sub
      ((t z.1).cd.of_le (by paygrade))).contDiffAt)
    (Metric.tendsto_nhds.mpr fun ε pos => ?_)⟩
  have out : Tendsto (fun z => z.1.1) (pulseFilter ×ˢ 𝓝 x) atTop :=
    outer_tendsto.comp tendsto_fst
  filter_upwards [(tendsto_natCast_atTop_atTop.comp out).eventually (eventually_ge_atTop
      (dist x 0 + 1)),
    tendsto_snd.eventually ((continuousAt_id.dist continuousAt_const).eventually
      (ge_mem_nhds (show dist x 0 < dist x 0 + 1 from lt_add_one _))),
    out.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds pos))] with ⟨i, y⟩ h k l
  exact (he i y (le_trans k h)).trans_le l

variable [PaintAPI] [Change.API] [InitialAPI] [StateAPI]

lemma Sheet.packet (h : Sheet N J v φ) (cap : quota n ≤ N) {x : V 3}
    {χ large : V 3 → ℝ} (hχ : Tone ∞ J χ) (hx : χ x = 1)
    {S} (cut : Tone ∞ S large) (one : ∀ y ∈ J, large y = 1)
    {A : TAlg} (ht : TimeFrame ((data v x).cof A)) {ξ}
    (hn : Symbol.g ((data v x).cof A) ξ ξ = 0)
    (hg : grad φ x = sp ξ) :
    ∃ a, Launch n x ((data v x).cof A) ξ a ∧
      (∀ i j, Tone n J (a i j)) ∧
      ∀ i r, ∃ u : Step → Pair, (∀ k, Tone ∞ S (u k)) ∧ (∀ k, IsSymm (u k)) ∧
        FiresLinear n v u (render r φ (a i)) := by
  have hxJ : x ∈ J := by
    by_contra hz; rw [hχ.supp x hz] at hx; exact zero_ne_one hx
  have hne : sp ξ ≠ 0 := hg ▸ h.nonzero x hxJ
  obtain ⟨K, hk⟩ := pairTT_exists (h := (hk (slots v x).1).1)
    (Change.fromH_posDef (h.valid.2 x)) hne
  choose Q hQ he using fun i => h.plan cap hχ hx (hk.tt i).symm
    (by rw [hg]; exact (hk.tt i).transverse)
  let a i j := answer state v φ (Q i j) (Q i (j+1))
  have hc : ∀ x, ContDiffAt ℝ ∞ state (slots v x) :=
    fun x => cd_state (h.valid.2 x)
  have le4 : n+4 ≤ N := by paygrade [cap]
  have le : n+2 ≤ N := by omega
  have cφ := h.cφ.of_le (m := (n+4:ℕ)) (by exact_mod_cast le4)
  have ha (i j) : Tone n J (a i j) :=
    (h.ta (n := n+2) hc ((hQ i).nice _) ((hQ i).nice _) le4).of_le (by paygrade)
  refine ⟨a, launch (s := slots v x) (h.valid.2 x) ht hn hne hk
    (fun i j => (ha i j).cd) ?_, ha, ?_⟩
  · intro i; unfold a answer act; rw [zero_add, he, hg]
  intro i r
  obtain ⟨hr, hp⟩ := PaintAPI.renders r (cφ.of_le (by paygrade)) (fun j => (ha i j).cd)
  let seq := Foundation.a ∘ Q i
  have t (j) : Tone (n+4:ℕ) J (seq j) := ((hQ i).nice j).tone.fst
  obtain ⟨u, hu, sym, err⟩ := smooth_tones (n := n+2) (h.render_tone r le4 t)
    (render_symm _ _ (fun j => ((hQ i).nice j).symm)) cut one
  have cd (j) := (hu j).cd
  have p (y) : PaintAt (n+2) r φ seq u y :=
    (((PaintAPI.renders r cφ (fun j => (t j).cd)).2 y).of_le (by omega)).congr
      .rfl (fun _ => .rfl) (err y)
  refine ⟨u, hu, sym, hr, ?_, ?_⟩
  · intro y _
    have hp' := h.paint (hQ i) (F := source)
      (fun x => cd_source (h.valid.2 x)) le y cd (p y)
    exact (hp'.faint (fun j hj => by rw [(hQ i).source j hj])).atPoint
  · intro y _
    have hp' := (h.paint (hQ i) hc le y cd (p y)).sub (hp y)
    exact (hp'.faint (fun _ _ => by unfold a; rw [sub_self]; exact .rfl)).atPoint

end Scripts

/-!
## Controlled repair and the regularity bridge

We use a directed constraint solver. Here we set up experiments with
smooth controls on background data of high, possibly finite, regularity.
We give estimates directly in terms of high-order convergence.

The controls are *additive* changes to the cofactor-momentum variables
in a fixed mask; after applying the control we repair to target the
*original residual*. This target allows triangularity for a whole
family of masks not only in control but also in background, and
simplifies the sharp secant estimate. We use it even on parts of the
slice where we are not solving vacuum.

The key estimate is `Bench.sharp`. It uses convergence of the repair
inputs to control the constants. Then, with a derivative loss, errors
in predicting both the change in constraint and the change in data
estimate the error in predicting the change of repaired data.
-/

section Solver

open Function PDE

abbrev OK := Constraint.Valid

variable {ι : Type} {l : Filter ι}

lemma tends_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} {k : ℕ∞ω} (h : ContDiff ℝ k f) :
    TendsCOn k l (fun _ => f) f univ :=
  fun _ _ => h.contDiffAt.tendsCAt

lemma tends_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} :
    TendsCOn k l (fun _ => (0 : V 3 → E)) 0 univ :=
  tends_fixed contDiff_const

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
  {f g : ι → V 3 → E} {f₀ g₀ : V 3 → E}

lemma tends_add (hf : TendsCOn k l f f₀ univ) (hg : TendsCOn k l g g₀ univ) :
    TendsCOn k l (fun i => f i + g i) (f₀ + g₀) univ :=
  hf.add hg

lemma tends_congr (hf : TendsCOn k l f f₀ univ) (h : f =ᶠ[l] g) :
    TendsCOn k l g f₀ univ :=
  hf.congr (fun _ _ => (tendsto_fst.eventually h).mono fun _ hi => congrFun hi _) (fun _ _ => .rfl)

lemma tends_sub (hf : TendsCOn k l f f₀ univ) (hg : TendsCOn k l g g₀ univ) :
    TendsCOn k l (fun i => f i - g i) (f₀ - g₀) univ :=
  hf.sub hg

end

lemma cd_of_tends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 3 → E} {g} {k : ℕ∞ω} (h : TendsCOn k l f g univ) :
    ContDiff ℝ k g :=
  contDiff_iff_contDiffAt.mpr fun x => (h x trivial).contDiffAt

structure Admissible (f : Pair) : Prop where
  per : IsPeriodic f
  symm : IsSymm f

lemma eventually_ok {f : ι → Pair} {g} {k : ℕ∞ω} (h : TendsCOn k l f g univ)
    (hg : OK g) (hf : ∀ᶠ i in l, Admissible (f i)) :
    ∀ᶠ i in l, OK (f i) := by
  have he : ∀ᶠ z in l ×ˢ 𝓝ˢ cube, (f z.1 z.2).1.IsSymm → (f z.1 z.2).1.PosDef :=
    isCompact_cube.mem_prod_nhdsSet_of_forall fun x _ =>
      (h x trivial).tendsto.fst_nhds.eventually
        (isOpen_posDef.mem_nhds (fun _ => hg.2 x))
  filter_upwards [hf, he.curry] with i hi he
  refine ⟨hi.symm, fun x => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_cube_add x
  rw [← hi.per x n]
  exact he.self_of_nhdsSet _ hn (hi.symm _).1

lemma Admissible.add {f g} (hf : Admissible f) (hg : Admissible g) : Admissible (f+g) :=
  ⟨hf.per.add hg.per, hf.symm.add hg.symm⟩

lemma Admissible.smul {f} (hf : Admissible f) (c : ℝ) : Admissible (c • f) :=
  ⟨hf.per.comp (c • ·), hf.symm.smul _⟩

private lemma closed_symm : IsClosed {x : M | x.IsSymm} :=
  isClosed_eq continuous_id.matrix_transpose continuous_id

/-! ### Controls -/

structure Allowed (D : Set (V 3)) (f : Pair) : Prop extends Admissible f where
  cd : ContDiff ℝ ∞ f
  supp : ∀ x ∉ D, f x = 0

def controls (D : Set (V 3)) : Future.Controls Color where
  Allowed := Allowed D
  Small := Allowed D
  small_zero := ⟨⟨fun _ _ => rfl, .zero⟩, contDiff_const, fun _ _ => rfl⟩
  allowed := id
  smooth h := h.cd
  add_allowed h g :=
    ⟨h.toAdmissible.add g.toAdmissible, h.cd.add g.cd,
      fun x hx => by rw [Pi.add_apply, h.supp x hx, g.supp x hx, add_zero]⟩
  smul_allowed c h :=
    ⟨h.toAdmissible.smul c, contDiff_const.smul h.cd,
      fun x hx => by rw [Pi.smul_apply, h.supp x hx, smul_zero]⟩
  closed hf ht := by
    have hz (x) := (ht x trivial).tendsto_apply tendsto_const_nhds
    refine ⟨⟨ht.isPeriodic (hf.mono fun _ hi => hi.per), fun x => ⟨?_, ?_⟩⟩,
      cd_of_tends ht, fun x hx => ?_⟩
    · exact closed_symm.mem_of_tendsto (hz x).fst_nhds (hf.mono fun _ hi => (hi.symm x).1)
    · exact closed_symm.mem_of_tendsto (hz x).snd_nhds (hf.mono fun _ hi => (hi.symm x).2)
    · exact tendsto_nhds_unique_of_eventuallyEq (hz x) tendsto_const_nhds
        (hf.mono fun _ hi => hi.supp x hx)
  eventually_small h _ := h

abbrev Key (D : Set (V 3)) := (controls D).Space

variable {D : Set (V 3)}

lemma Key.good (u : Key D) : Allowed D u.val := u.allowed

def keys (D J : Set (V 3)) : Submodule ℝ (Key D) where
  carrier := {u | ∀ x ∉ J, u.val x = 0}
  zero_mem' := by intro x hx; simp
  add_mem' hu hv := by
    intro x hx
    rw [Future.Controls.Space.val_add, Pi.add_apply, hu x hx, hv x hx, add_zero]
  smul_mem' c _ hu := by
    intro x hx
    rw [Future.Controls.Space.val_smul, Pi.smul_apply, hu x hx, smul_zero]

lemma tends_val {u : ι → Key D} {v} (h : Tendsto u l (𝓝 v)) :
    TendsCOn ∞ l (fun i => (u i).val) v.val univ :=
  Future.Controls.Space.tendsto_iff.mp h

/-! ### Solver setup -/

def prop (w : Pair) (u : Key D) := w + u.val
def need (w : Pair) (u : Key D) := Phi w - Phi (prop w u)
def params (w : Pair) (u : Key D) (x : V 3) := (prop w u x, need w u x)

lemma prop_zero (w : Pair) : prop w (0 : Key D) = w := by simp [prop]
lemma need_zero (w : Pair) : need w (0 : Key D) = 0 := by simp [need, prop_zero]

lemma prop_adm {w} (hw : Admissible w) (u : Key D) :
    Admissible (prop w u) :=
  hw.add u.good.toAdmissible

lemma per_Phi {w} (hw : IsPeriodic w) : IsPeriodic (Phi w) :=
  (per_slots hw).comp source

lemma per_params {w} (hw : Admissible w) (u : Key D) : IsPeriodic (params w u) :=
  (prop_adm hw u).per.prodMk ((per_Phi hw.per).sub (per_Phi (prop_adm hw u).per))

lemma supp_need (hD : IsClosed D) (w : Pair) (u : Key D) :
    support (need w u) ⊆ D := by
  intro x hx
  by_contra hn
  have h : prop w u =ᶠ[𝓝 x] w := by
    filter_upwards [hD.isOpen_compl.mem_nhds hn] with y hy
    rw [prop, Pi.add_apply, u.good.supp y hy, add_zero]
  apply hx
  rw [need, Pi.sub_apply, Phi, Phi, comp_apply, comp_apply, slots_congr h, sub_self]

lemma nat_le_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma pair {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → V 3 → E} {g : ι → V 3 → F} {x y} {k : ℕ∞ω}
    (hf : TendsCOn k l f x univ) (hg : TendsCOn k l g y univ) :
    TendsCOn k l (fun i z => (f i z, g i z)) (fun z => (x z, y z)) univ :=
  fun z hz => (hf z hz).prodMk (hg z hz)

lemma tends_Phi [Change.API] {w : ι → Pair} {w₀} (n : ℕ)
    (hw : TendsCOn ↑(n + 2 : ℕ) l w w₀ univ)
    (hok : OK w₀) :
    TendsCOn n l (fun i => Phi (w i)) (Phi w₀) univ := by
  push_cast at hw
  exact fun x hx => (tends_slots (hw x hx)).andThen
    (((cd_source (s := slots w₀ x) (hok.2 x)).of_le (nat_le_inf _)).tendsCAt)

lemma tends_prop {w : ι → Pair} {w₀} {n : ℕ}
    (hw : TendsCOn n l w w₀ univ)
    {u : ι → Key D} {u₀} (hu : Tendsto u l (𝓝 u₀)) :
    TendsCOn n l (fun i => prop (w i) (u i)) (prop w₀ u₀) univ :=
  hw.add ((tends_val hu).of_le (nat_le_inf _))

lemma tends_params [Change.API] {w : ι → Pair} {w₀} (n : ℕ)
    (hw : TendsCOn ↑(n + 2 : ℕ) l w w₀ univ) (hok : OK w₀)
    {u : ι → Key D} {u₀} (hu : Tendsto u l (𝓝 u₀)) (hprop : OK (prop w₀ u₀)) :
    TendsCOn n l (fun i => params (w i) (u i)) (params w₀ u₀) univ :=
  have hp := tends_prop hw hu
  pair (hp.of_le (Nat.cast_le.mpr (Nat.le_add_right n 2)))
    ((tends_Phi n hw hok).sub (tends_Phi n hp hprop))

structure Bench (D : Set (V 3)) (𝒟 : Set (Set (V 3))) (base : Pair) where
  cones : ConeFamily 𝒟
  mem : D ∈ 𝒟
  width : ℝ
  pos : 0 < width
  δ : ℝ
  hδ : 0 < δ
  corr : ℝ → Pair → Source → Pair
  sol : Contract.Solution N (-3) base 𝒟 (fun J => front J width) δ corr

structure Primed (w : Pair) : Prop where
  ok : OK w
  per : IsPeriodic w
  cd : ContDiff ℝ 12 w

lemma Primed.adm {w} (hw : Primed w) : Admissible w := ⟨hw.per, hw.ok.1⟩

variable {𝒟 : Set (Set (V 3))} {base : Pair}

lemma bench_exists [Encoded.API] (hc : ConeFamily 𝒟) (hd : D ∈ 𝒟)
    (hb : Primed base) :
    Nonempty (Bench D 𝒟 base) := by
  obtain ⟨p, hp⟩ := hb.per.exists_hBall (m := 8) (hb.cd.of_le (by decide))
  obtain ⟨a, ha, δ, hδ, corr, h⟩ := Encoded.API.directed (-3) _ _ hb.ok
    ⟨p, .of_both hp⟩ hc
  exact ⟨hc, hd, a, ha, δ, hδ, corr, h⟩

namespace Bench

variable (B : Bench D 𝒟 base)

def z (w : Pair) (u : Key D) : Pair :=
  prop w u + B.corr (-3) (prop w u) (need w u)

structure In (w : Pair) (u : Key D) : Prop where
  primed : Primed w
  ok : OK (prop w u)
  input : Contract.Input base D B.δ (prop w u) (need w u)

lemma small : |(-3) - (-3)| ≤ B.δ := by rw [sub_self, abs_zero]; exact B.hδ.le

include B in
lemma closed : IsClosed D := B.cones.closed B.mem

variable {B} {w w' : Pair} {u v : Key D}

lemma In.z_symm (h : B.In w u) : IsSymm (B.z w u) :=
  h.ok.1.add (B.sol.symm B.mem B.small h.input)

lemma In.phi (h : B.In w u) : Contract.phi (N (-3)) (prop w u) + need w u = Phi w := by
  have hp : ContDiff ℝ 2 (prop w u) :=
    (h.primed.cd.of_le (by decide)).add (u.good.cd.of_le (by decide))
  rw [← Phi_eq hp, need, add_sub_cancel]

private lemma support_sub_subset_iff {E : Type} [AddCommGroup E] {f g : V 3 → E}
    {J : Set (V 3)} : support (f-g) ⊆ J ↔ EqOn f g Jᶜ :=
  forall_congr' fun _ => by
    rw [mem_compl_iff, mem_support, Pi.sub_apply, sub_ne_zero, not_imp_comm]

lemma In.tri (h : B.In w u) (h' : B.In w' v) {J} (hJ : J ∈ 𝒟)
    (hw : EqOn w w' Jᶜ) (hu : EqOn u.val v.val Jᶜ) :
    EqOn (B.z w u) (B.z w' v) Jᶜ := by
  have hp : EqOn (prop w u) (prop w' v) Jᶜ :=
    fun _ hx => congrArg₂ (· + ·) (hw hx) (hu hx)
  have hi := (B.cones.closed hJ).isOpen_compl
  have hn : EqOn (need w u) (need w' v) Jᶜ := by
    intro x hx
    unfold need Phi
    rw [Pi.sub_apply, Pi.sub_apply, comp_apply, comp_apply,
      slots_congr (hw.eventuallyEq_of_mem (hi.mem_nhds hx)),
      slots_congr (hp.eventuallyEq_of_mem (hi.mem_nhds hx))]
    rfl
  have hz := B.sol.triangular B.mem hJ B.small h.input h'.input
    (support_sub_subset_iff.mpr hp) (support_sub_subset_iff.mpr hn)
  exact fun _ hx => congrArg₂ (· + ·) (hp hx) (support_sub_subset_iff.mp hz hx)

variable {k : ℕ}

lemma proposal_ball {p : ℝ} (hp : HBall (k+8) (params w u) p) :
    PairBall (k+7) (prop w u) p :=
  .of_both hp.fst

lemma need_ball {p : ℝ} (hp : HBall (k+8) (params w u) p) :
    HBall (k+6) (need w u) p :=
  hp.snd.lower (by omega)

section
variable [Change.API]

lemma In.params_ball (h : B.In w u) (hw : ContDiff ℝ ↑(k+10 : ℕ) w) :
    ∃ p, HBall (k+8) (params w u) p :=
  (per_params h.primed.adm u).exists_hBall <| cd_of_tends <|
    tends_params (l := pure ()) (k+8) (tends_fixed hw) h.primed.ok tendsto_const_nhds h.ok

lemma In.z_ball (h : B.In w u) (hw : ContDiff ℝ ↑(k+10 : ℕ) w) :
    ∃ p, HBall (k+7) (B.z w u) p := by
  obtain ⟨p, hp⟩ := h.params_ball hw
  obtain ⟨C, hC⟩ := B.sol.estimate (k+6) (by omega)
  exact ⟨_, ((proposal_ball hp).add (hC.bound B.mem B.small h.input (proposal_ball hp)
    (need_ball hp) (need_ball hp))).both⟩

lemma In.z_cd (h : B.In w u) (hw : ContDiff ℝ ↑(k+10 : ℕ) w) :
    ContDiff ℝ k (B.z w u) :=
  (h.z_ball hw).choose_spec.contDiff (by omega)

lemma In.z_two (h : B.In w u) : ContDiff ℝ 2 (B.z w u) :=
  h.z_cd (k := 2) h.primed.cd

lemma In.z_adm (h : B.In w u) : Admissible (B.z w u) :=
  ⟨(h.z_ball (k := 2) h.primed.cd).choose_spec.periodic, h.z_symm⟩

lemma In.front (h : B.In w u) :
    EqOn (Phi (B.z w u)) (Phi w) (front D B.width) := by
  rw [Phi_eq h.z_two, ← h.phi]
  exact B.sol.eqn B.mem B.small h.input

lemma In.z_zero (h : B.In w 0) : B.z w 0 = w := by
  obtain ⟨p, hp⟩ := h.params_ball (k := 2) h.primed.cd
  obtain ⟨C, hC⟩ := B.sol.estimate (2+6) (by decide)
  have he := hC.bound B.mem B.small h.input (proposal_ball hp) (need_ball hp)
    (a := 0) (by rw [need_zero]; exact HBall.zero)
  rw [mul_zero] at he
  rw [z, he.eq_zero, add_zero, prop_zero]

end

/-! ### Sharp estimate -/

/-- Error in a predicted repaired datum `y`. -/
def err (B : Bench D 𝒟 base) (w : Pair) (u v : Key D) (y : Pair) (x : V 3) :=
  ((y - B.z w u - (v.val - u.val)) x, (Phi (B.z w u) - Phi y) x)

structure Test (y : Pair) : Prop where
  adm : Admissible y
  cd : ContDiff ℝ 2 y

variable [Change.API] {y : Pair}

lemma In.test (h : B.In w u) : Test (B.z w u) := ⟨h.z_adm, h.z_two⟩

lemma per_err (hu : B.In w u) (v : Key D) (hy : Test y) :
    IsPeriodic (B.err w u v y) :=
  ((hy.adm.per.sub hu.z_adm.per).sub (v.good.per.sub u.good.per)).prodMk
    ((per_Phi hu.z_adm.per).sub (per_Phi hy.adm.per))

lemma sharp_bound {C} (hC : Contract.Estimates N (-3) base 𝒟 B.δ B.corr (k+6) C)
    (hu : B.In w u) (hv : B.In w v) {p r s : ℝ}
    (hpu : HBall (k+8) (params w u) p)
    (hpv : HBall (k+8) (params w v) p)
    (hy : Test y) (hs : s ≠ 0)
    (herr : HBall (k+8) (s • B.err w u v y) r) :
    HBall (k+7) (s • (B.z w v - y)) (C p * r) := by
  have e := herr.smul' (s⁻¹)
  rw [inv_smul_smul₀ hs] at e
  have h : PairBall (k+7) (y - B.z w v) (C p * (|s⁻¹| * r)) := by
    apply hC.sharp B.mem B.small B.small hu.input hv.input
      (proposal_ball hpu) (need_ball hpu)
      (proposal_ball hpv) (need_ball hpv) hy.adm.symm
    · have he : y - prop w v - B.corr (-3) (prop w u) (need w u) =
          y - B.z w u - (v.val - u.val) := by
        unfold z prop; abel
      rw [he]
      exact .of_both e.fst
    · change HBall _ (_ - Contract.defect _ _ _ (B.z w u)) _
      rw [Contract.defect, Contract.defect, hu.phi, hv.phi, ← Phi_eq hu.z_two,
        ← Phi_eq hy.cd, sub_sub_sub_cancel_left]
      exact e.snd.lower (by omega)
  have hh := h.sub_swap.both.smul' s
  rwa [mul_left_comm, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.mpr hs)] at hh

lemma sharp {w : ι → Pair} {w₀} {u v : ι → Key D} {u₀}
    (hw : TendsCOn ↑(k+10 : ℕ) l w w₀ univ)
    (hw₀ : OK w₀) (hp : OK (prop w₀ u₀))
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 u₀))
    (hu' : ∀ᶠ i in l, B.In (w i) (u i)) (hv' : ∀ᶠ i in l, B.In (w i) (v i))
    {s : ι → ℝ} (hs : ∀ᶠ i in l, s i ≠ 0) {y : ι → Pair}
    (hy : ∀ᶠ i in l, Test (y i))
    (hdata : TendsCOn ↑(k+8 : ℕ) l
      (fun i => s i • (y i - B.z (w i) (u i) - ((v i).val - (u i).val))) 0 univ)
    (hphi : TendsCOn ↑(k+8 : ℕ) l
      (fun i => s i • (Phi (y i) - Phi (B.z (w i) (u i)))) 0 univ) :
    TendsCOn k l (fun i => s i • (B.z (w i) (v i) - y i)) 0 univ := by
  have ht := pair (tends_params (k+8) hw hw₀ hu hp) (tends_params (k+8) hw hw₀ hv hp)
  obtain ⟨p, hp0, hb⟩ := (ht.good_hBall le_rfl (hu'.mono fun _ hi =>
    (per_params hi.primed.adm _).prodMk (per_params hi.primed.adm _))).bound
  have hphi' := tends_sub tends_zero hphi
  simp only [sub_self, zero_sub, ← smul_neg, neg_sub] at hphi'
  have he : TendsCOn ↑(k+8 : ℕ) l (fun i => s i • B.err (w i) (u i) (v i) (y i)) 0 univ :=
    pair hdata hphi'
  have hsmall := he.shrinks_hBall le_rfl
    ((hu'.and hy).mono fun i hi => (per_err hi.1 (v i) hi.2).comp (s i • ·))
  obtain ⟨C, hC⟩ := B.sol.estimate (k+6) (by omega)
  refine Shrinks.hBall_tendsCOn (m := k+7) ?_ (by omega)
  apply hsmall.imp_mul (C := C p + 1) (add_pos_of_nonneg_of_pos (C.nonneg hp0.le) one_pos)
  filter_upwards [hu', hv', hs, hy, hb] with i hi hi' hs hy hpi
  intro r hr
  exact (sharp_bound hC hi hi' hpi.fst hpi.snd hy hs hr).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.nonneg)

lemma stable {w : ι → Pair} {w₀} {u v : ι → Key D} {u₀}
    (hw : TendsCOn ↑(k+10 : ℕ) l w w₀ univ)
    (hw₀ : OK w₀) (hp : OK (prop w₀ u₀))
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 u₀))
    (hu' : ∀ᶠ i in l, B.In (w i) (u i)) (hv' : ∀ᶠ i in l, B.In (w i) (v i))
    {s : ι → ℝ} (hs : ∀ᶠ i in l, s i ≠ 0)
    (hd : Tendsto (fun i => s i • (v i - u i)) l (𝓝 0)) :
    TendsCOn k l (fun i => s i • (B.z (w i) (v i) - B.z (w i) (u i))) 0 univ := by
  apply sharp hw hw₀ hp hu hv hu' hv' hs (hu'.mono fun _ hi => hi.test)
  · have hh : Tendsto (fun i => s i • (u i - v i)) l (𝓝 0) := by
      simpa [← smul_neg] using hd.neg
    simpa using (tends_val hh).of_le (nat_le_inf (k+8))
  · simp only [sub_self, smul_zero]; exact tends_zero

lemma follow {w : ι → Pair} {w₀} {u v : ι → Key D} {u₀}
    (hw : TendsCOn ↑(k+10 : ℕ) l w w₀ univ)
    (hw₀ : OK w₀) (hp : OK (prop w₀ u₀))
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 u₀))
    (hu' : ∀ᶠ i in l, B.In (w i) (u i)) (hv' : ∀ᶠ i in l, B.In (w i) (v i)) :
    TendsCOn k l (fun i => B.z (w i) (v i) - B.z (w i) (u i)) 0 univ := by
  simpa using stable hw hw₀ hp hu hv hu' hv'
    (s := fun _ => 1) (.of_forall fun _ => one_ne_zero)
    (by simpa using hv.sub hu)

/-! ### Uniform setup -/

lemma eventually_in (B : Bench D 𝒟 base)
    (hb : Primed base) {w : ι → Pair}
    (hw : TendsCOn 12 l w base univ) (hp : ∀ᶠ i in l, Primed (w i))
    {u : ι → Key D} (hu : Tendsto u l (𝓝 0)) :
    ∀ᶠ i in l, B.In (w i) (u i) := by
  have ht := tends_prop (n := 12) hw hu
  rw [prop_zero] at ht
  have hok := eventually_ok ht hb.ok (hp.mono fun _ hi => prop_adm hi.adm _)
  have hd := (tends_params 10 hw hb.ok hu (by rw [prop_zero]; exact hb.ok)).sub_limit
  have hsmall := hd.shrinks_hBall le_rfl
    (hp.mono fun _ hi => (per_params hi.adm _).sub (per_params hb.adm _))
  filter_upwards [hp, hok, hsmall B.δ B.hδ] with i hi hok he
  refine ⟨hi, hok, hok.1, ?_, ?_, supp_need B.closed _ _⟩
  · rw (occs := .pos [1]) [← prop_zero (D := D) base]
    exact .of_both (he.fst.lower (by decide))
  · have hn : HBall 6 (need (w i) (u i) - need base (0 : Key D)) B.δ :=
      he.snd.lower (by decide)
    rwa [need_zero, sub_zero] at hn

structure Good (B : Bench D 𝒟 base) (w : Pair) (u : Key D) : Prop extends B.In w u where
  valid : OK (B.z w u)

lemma eventually_good (B : Bench D 𝒟 base)
    (hb : Primed base) {w : ι → Pair}
    (hw : TendsCOn 12 l w base univ) (hp : ∀ᶠ i in l, Primed (w i))
    {u : ι → Key D} (hu : Tendsto u l (𝓝 0)) :
    ∀ᶠ i in l, B.Good (w i) (u i) := by
  have hi := B.eventually_in hb hw hp hu
  have hz := B.eventually_in hb hw hp tendsto_const_nhds
  have ht : TendsCOn ↑(2 : ℕ) l (fun i => B.z (w i) (u i)) base univ :=
    (follow (k := 2) hw hb.ok (by rw [prop_zero]; exact hb.ok)
      tendsto_const_nhds hu hz hi).of_sub <|
        tends_congr (hw.of_le (by decide)) (hz.mono fun _ h => h.z_zero.symm)
  exact (hi.and (eventually_ok ht hb.ok (hi.mono fun _ h => h.z_adm))).mono
    fun _ h => ⟨h.1, h.2⟩

def near (w : Pair) : Filter Pair :=
  Future.cSmooth 12 univ w ⊓ 𝓟 {v | Primed v}

omit [Change.API] in
lemma pure_le_near {w} (hw : Primed w) : pure w ≤ near w :=
  le_inf Future.pure_le_cSmooth (le_principal_iff.mpr hw)

/-- Suitable background for all controls in U. -/
structure Works (B : Bench D 𝒟 base) (U : Set (Key D)) (w : Pair) : Prop where
  openU : IsOpen U
  zero : 0 ∈ U
  good : ∀ u ∈ U, B.Good w u

lemma setup (B : Bench D 𝒟 base) (hb : Primed base) :
    ∃ U, ∀ᶠ w in near base, B.Works U w := by
  have he : ∀ᶠ z in near base ×ˢ 𝓝 0, B.Good z.1 z.2 := B.eventually_good hb
    ((Future.tendsto_cSmooth isOpen_univ hb.cd.contDiffOn).mp
      (tendsto_fst.mono_right inf_le_left))
    ((tendsto_fst.mono_right inf_le_right).eventually (mem_principal_self _))
    tendsto_snd
  obtain ⟨S, hS, U, hU, hs⟩ := mem_prod_iff.mp he
  refine ⟨interior U, ?_⟩
  filter_upwards [hS] with w hw
  exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr hU,
    fun u hu => hs (show (w, u) ∈ S ×ˢ U from ⟨hw, interior_subset hu⟩)⟩

variable {U : Set (Key D)}

omit [Change.API] in
lemma Works.eventually_in (h : B.Works U w) (hu : u ∈ U)
    {v : ι → Key D} (hv : Tendsto v l (𝓝 u)) :
    ∀ᶠ i in l, B.In w (v i) :=
  (hv.eventually (eventually_mem_set.mpr (h.openU.mem_nhds hu))).mono
    fun _ hi => (h.good _ hi).toIn

lemma Works.tends (h : B.Works U w) (hw : ContDiff ℝ ↑(k+10 : ℕ) w)
    (hu : u ∈ U) {v : ι → Key D} (hv : Tendsto v l (𝓝 u)) :
    TendsCOn k l (fun i => B.z w (v i)) (B.z w u) univ :=
  have hi := (h.good u hu).toIn
  (follow (tends_fixed hw) hi.primed.ok hi.ok tendsto_const_nhds hv
    (.of_forall fun _ => hi) (h.eventually_in hu hv)).of_sub (tends_fixed (hi.z_cd hw))

end Bench

end Solver

/-!
## Response after repair

We prove the sharp response for high-regularity background (the local version
will be deduced by replacing the background). All secants can start at
a drifting control.

In a direction designed by short pulse linearization, we predict the
change in repaired data simply by the same pulse. The proof that it works:

* for a fixed direction the predicted change in constraint has a
  high-order first-order limit; this tends to zero as pulses shorten;
* passing through the sharp solver estimate at this double limit, we
  see that the prediction is itself off by first-order vanishing;
* thus so is the prediction after lifting to PEC.
-/

section Response

namespace Bench

variable {D : Set (V 3)} {𝒟 : Set (Set (V 3))} {base : Pair}
  {B : Bench D 𝒟 base} {U : Set (Key D)} {w : Pair} {u : Key D}

abbrev lift (B : Bench D 𝒟 base) (w : Pair) (u : Key D) := data (B.z w u)

variable {n : ℕ} {ι : Type} {l : Filter ι} [Change.API]

section Lift
variable [InitialAPI] [StateAPI]

lemma tends_data {z : ι → Pair} {z₀} {k : ℕ∞ω}
    (hk : k ≤ ∞) (hz : TendsCOn (k+2) l z z₀ univ) (hv : OK z₀) :
    TendsCOn k l (fun i => data (z i)) (data z₀) univ :=
  fun x hx => (tends_slots (hz x hx)).andThen
    (((cd_state (s := slots z₀ x) (hv.2 x)).of_le hk).tendsCAt)

lemma Works.tends_lift (h : B.Works U w)
    {k : ℕ} (hw : ContDiff ℝ ↑(k+12 : ℕ) w)
    (hu : u ∈ U) :
    TendsCOn k (𝓝 u) (B.lift w) (B.lift w u) univ :=
  tends_data (nat_le_inf k) (by
    norm_cast; exact h.tends hw hu tendsto_id) (h.good _ hu).valid

lemma tiny_data {f g : ι → Pair} {z₀} {s : ι → ℝ}
    (hf : TendsCOn (n+2:ℕ) l f z₀ univ) (hg : TendsCOn (n+2:ℕ) l g z₀ univ)
    (hv : OK z₀)
    (hd : TendsCOn (n+2:ℕ) l (fun i => s i • (g i - f i)) 0 univ) :
    TendsCOn n l (fun i => s i • (data (g i) - data (f i))) 0 univ := by
  rw [← linearization_zero state z₀]
  exact slope hf hg hd (fun x => cd_state (hv.2 x))

lemma Works.stable_lift (h : B.Works U w)
    (hw : ContDiff ℝ (n+12:ℕ) w) (hu : u ∈ U)
    {f g : ι → Key D} (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 u))
    {s : ι → ℝ} (hs : ∀ᶠ i in l, s i ≠ 0)
    (hd : Tendsto (fun i => s i • (g i - f i)) l (𝓝 0)) :
    TendsCOn n l (fun i => s i • (B.lift w (g i) - B.lift w (f i))) 0 univ :=
  have hi := h.good _ hu
  tiny_data (h.tends hw hu hf) (h.tends hw hu hg) hi.valid
    (stable (tends_fixed hw) hi.primed.ok hi.ok hf hg
      (h.eventually_in hu hf) (h.eventually_in hu hg) hs hd)

end Lift

section Slide
open Future.Extensions
omit [Change.API]

abbrev Probe (D : Set (V 3)) := Step × Key D × ℝ
abbrev origin (p : Probe D) := p.2.1
abbrev length (p : Probe D) := p.2.2
def perturb (dir : Step → Key D) (p : Probe D) :=
  origin p + length p • dir p.1

lemma tends_origin : Tendsto origin (slide u) (𝓝 u) :=
  tendsto_fst.comp (tendsto_snd.mono_left curry_le_prod)

lemma tends_length : Tendsto length (slide u) (𝓝[≠] 0) :=
  tendsto_snd.comp (tendsto_snd.mono_left curry_le_prod)

lemma inner_perturb (dir : Step → Key D) (i) :
    Tendsto (fun z => perturb dir (i, z)) (𝓝 u ×ˢ 𝓝[≠] 0) (𝓝 u) := by
  have ht : Tendsto Prod.snd (𝓝 u ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hh := tendsto_fst.add (ht.smul_const (dir i))
  rw [zero_smul, add_zero] at hh
  exact hh

lemma tends_perturb (dir : Step → Key D) :
    Tendsto (perturb dir) (slide u) (𝓝 u) :=
  tendsto_const_nhds.curry_nhds (.of_forall (inner_perturb dir))

def guess (B : Bench D 𝒟 base) (w : Pair) (dir : Step → Key D) (p : Probe D) :=
  B.z w (origin p) + ((perturb dir p).val - (origin p).val)

lemma guess_eq (dir : Step → Key D) (p : Probe D) :
    B.guess w dir p = B.z w (origin p) + length p • (dir p.1).val := by
  simp [guess, perturb]

end Slide

lemma Works.tends_guess (h : B.Works U w)
    (hw : ContDiff ℝ (n+10:ℕ) w) (hu : u ∈ U)
    (dir : Step → Key D)
    {f : ι → Probe D} (hf : Tendsto (origin ∘ f) l (𝓝 u))
    (hg : Tendsto (perturb dir ∘ f) l (𝓝 u)) :
    TendsCOn n l (B.guess w dir ∘ f) (B.z w u) univ := by
  have ht := tends_add (h.tends hw hu hf)
    ((tends_sub (tends_val hg) (tends_val hf)).of_le (nat_le_inf n))
  rw [sub_self, add_zero] at ht
  exact ht

lemma In.guess_test {p : Probe D} (h : B.In w (origin p)) (dir : Step → Key D) :
    Test (B.guess w dir p) := by
  rw [guess_eq]
  exact ⟨h.z_adm.add ((dir p.1).good.toAdmissible.smul _),
    h.z_two.add (contDiff_const.smul ((dir p.1).good.cd.of_le (by decide)))⟩

lemma Works.inner (h : B.Works U w)
    (hw : ContDiff ℝ (n+12:ℕ) w) (hu : u ∈ U)
    (dir : Step → Key D) (i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Slots → E} (hF : ∀ x, ContDiffAt ℝ ∞ F (slots (B.z w u) x)) :
    TendsCOn n (𝓝 u ×ˢ 𝓝[≠] 0)
      (fun z => z.2⁻¹ •
        (F ∘ slots (B.guess w dir (i, z)) - F ∘ slots (B.z w z.1)))
      (linearization F (B.z w u) (dir i).val) univ := by
  apply slope (h.tends hw hu tendsto_fst)
    (h.tends_guess hw hu dir (f := Prod.mk i) tendsto_fst (inner_perturb ..)) _ hF
  refine tends_congr (tends_fixed ((dir i).good.cd.of_le (nat_le_inf _))) ?_
  have ht : ∀ᶠ z in 𝓝 u ×ˢ 𝓝[≠] (0 : ℝ), z.2 ≠ 0 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [ht] with z hz
  change _ = z.2⁻¹ • (B.guess w dir (i, z) - B.z w z.1)
  rw [guess_eq]
  dsimp only [origin, length]
  rw [add_sub_cancel_left, inv_smul_smul₀ hz]

lemma Works.response [InitialAPI] [StateAPI] (h : B.Works U w)
    (hw : ContDiff ℝ (n+22:ℕ) w) (hu : u ∈ U)
    (dir : Step → Key D) {target}
    (hfire : FiresLinear (n+10) (B.z w u) (fun i => (dir i).val) target) :
    TendsCOn n (slide u)
      (fun p => (length p)⁻¹ •
        (B.lift w (perturb dir p) - B.lift w (origin p)) - target p.1)
      0 univ := by
  have hi := h.good _ hu
  have hp : TendsCOn (n+10:ℕ) (slide u) (fun p => (length p)⁻¹ •
      (Phi (B.guess w dir p) - Phi (B.z w (origin p)))) 0 univ :=
    hfire.killed.curry isOpen_univ (.of_forall fun i =>
      h.inner hw hu dir i (F := source) (fun x => cd_source (hi.valid.2 x)))
  have ht : TendsCOn (n+10:ℕ) (slide u) (fun p => (length p)⁻¹ •
      (data (B.guess w dir p) - B.lift w (origin p)) - target p.1) 0 univ :=
    hfire.hit.curry isOpen_univ (.of_forall fun i =>
      tends_sub
        (h.inner hw hu dir i (F := state) (fun x => cd_state (hi.valid.2 x)))
        (tends_fixed (hfire.cd i)))
  have hn : ∀ᶠ p in slide u, length p ≠ 0 :=
    (tends_length (u := u)).eventually (p := fun x => x ≠ 0) self_mem_nhdsWithin
  have reg := hw.of_le (m := ↑(n+12:ℕ)) (by paygrade)
  have hz : TendsCOn (n+2:ℕ) (slide u) (fun p => (length p)⁻¹ •
      (B.z w (perturb dir p) - B.guess w dir p)) 0 univ := by
    have ho := h.eventually_in hu tends_origin
    refine sharp (tends_fixed reg) hi.primed.ok hi.ok
      tends_origin (tends_perturb dir) ho (h.eventually_in hu (tends_perturb dir))
      (hn.mono fun _ => inv_ne_zero) (ho.mono fun _ he => he.guess_test dir)
      ?_ hp
    simp only [guess, add_sub_cancel_left, sub_self, smul_zero]
    exact tends_zero
  have he := tiny_data
    (h.tends_guess reg hu dir (f := id) tends_origin (tends_perturb dir))
    (h.tends reg hu (tends_perturb dir)) hi.valid hz
  have hh := tends_add he (ht.of_le (by paygrade))
  simp only [zero_add, Function.comp_id, ← add_sub_assoc, ← smul_add,
    sub_add_cancel] at hh
  exact hh

end Bench

end Response

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
