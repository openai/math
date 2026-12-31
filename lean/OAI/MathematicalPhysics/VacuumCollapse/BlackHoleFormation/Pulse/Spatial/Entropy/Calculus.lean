module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Frame
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.DeriveFintype

/-!
# Conormal probes and their calculus

We use words in a conormal frame commuting with the angular differentiation of the equation,
and one divided difference (also of cost one). These operators are used uniformly,
even up to the singular end. Here we give linear calculus for the probes,
including the rule for a commuting derivative. See also:

* `Moser`: product, composition, and commutator estimates;
* `Sobolev`: comparison with conormal jets as used in the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Words and probes -/

abbrev Word := List Letter

/-- Apply the first letter first. -/
def walk : Word → (Pt → E) → (Pt → E)
  | [], f => f
  | a :: w, f => walk w (a.dir.D f)

inductive Tag where
  | endpt (b : Bool)
  | diff
  deriving Fintype

/-- Whose coefficients to use for principal terms. -/
def Tag.owner : Tag → Bool
  | .endpt b => b
  | .diff => false

def Tag.cost : Tag → ℕ
  | .endpt _ => 0
  | .diff => 1

def Tag.get (t : Tag) (d : ℝ) (f : Bool → E) : E :=
  match t with
  | .endpt b => f b
  | .diff => d⁻¹ • (f false - f true)

/-- One probe: a word on one side, or its divided difference. -/
structure Probe where
  word : Word
  tag : Tag

/-- Fields in a pair of solutions. -/
abbrev Pair (E : Type) := Bool → Pt → E

namespace Probe

abbrev owner (i : Probe) := i.tag.owner

def cost (i : Probe) := i.word.length + i.tag.cost

/-- Number of N letters. -/
def depth (i : Probe) := i.word.count .n

def eval (i : Probe) (d : ℝ) (f : Pair E) (p : Pt) : E :=
  i.tag.get d (fun b => walk i.word (f b) p)

/-- Add an operator at the start (innermost). -/
def inner (i : Probe) (a : Letter) : Probe := ⟨a :: i.word, i.tag⟩

/-- Add an operator at the end. -/
def outer (i : Probe) (a : Letter) : Probe := ⟨i.word ++ [a], i.tag⟩

@[simp] theorem cost_inner (i : Probe) (a : Letter) : (i.inner a).cost = i.cost + 1 := by
  simp [inner, cost, Nat.add_right_comm]

@[simp] theorem cost_outer (i : Probe) (a : Letter) : (i.outer a).cost = i.cost + 1 := by
  simp [outer, cost, Nat.add_right_comm]

end Probe

theorem finite_probes (n : ℕ) : Set.Finite {i : Probe | i.cost ≤ n} := by
  refine ((List.finite_length_le Letter n).image2 Probe.mk finite_univ).subset ?_
  intro i hi
  exact ⟨i.word, (Nat.le_add_right ..).trans hi, i.tag, trivial, rfl⟩

def probes (n : ℕ) : Finset Probe := (finite_probes n).toFinset

@[simp] theorem mem_probes {i : Probe} {n : ℕ} : i ∈ probes n ↔ i.cost ≤ n :=
  Set.Finite.mem_toFinset (finite_probes n)

def Probe.pt (b : Bool) : Probe := ⟨[], .endpt b⟩

@[simp] theorem Probe.cost_pt (b : Bool) : (Probe.pt b).cost = 0 := rfl

/-! ## Word evaluations -/

variable {f : Pt → E} {p : Pt}

theorem walk_smooth (w : Word) (h : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (walk w f) p := by
  induction w generalizing f with
  | nil => exact h
  | cons a w ih => exact ih (a.dir.smooth_D h)

theorem walk_congr (w : Word) {g : Pt → E} (he : f =ᶠ[𝓝 p] g) :
    walk w f p = walk w g p := by
  induction w generalizing f g with
  | nil => exact he.self_of_nhds
  | cons a w ih =>
    apply ih
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    rw [Dir.D, Dir.D, hy]

theorem diff_near {f : E → F} {x : E} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le hn).eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

theorem walk_congrWithin (w : Word) {g : Pt → E} {s : Set Pt}
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : ContDiffAt ℝ w.length f p) (hg : ContDiffAt ℝ w.length g p)
    (he : f =ᶠ[𝓝[s] p] g) :
    walk w f p = walk w g p := by
  induction w generalizing f g with
  | nil => exact he.self_of_nhdsWithin hp
  | cons a w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hf hg
    refine ih (a.dir.cd_D hf) (a.dir.cd_D hg) ?_
    filter_upwards [he.fderivWithin (𝕜 := ℝ), self_mem_nhdsWithin,
      (diff_near hf le_add_self).filter_mono nhdsWithin_le_nhds,
      (diff_near hg le_add_self).filter_mono nhdsWithin_le_nhds] with y he hy hf hg
    rw [hf.fderivWithin (hs y hy), hg.fderivWithin (hs y hy)] at he
    rw [Dir.D, Dir.D, he]

theorem walk_map (w : Word) (L : E →L[ℝ] F)
    (hf : ContDiffAt ℝ w.length f p) :
    walk w (fun x => L (f x)) p = L (walk w f p) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hf
    exact (walk_congr w ((diff_near hf le_add_self).mono fun _ h => a.dir.D_map L h)).trans
      (ih (a.dir.cd_D hf))

theorem walk_append (v w : Word) (f : Pt → E) :
    walk (v ++ w) f = walk w (walk v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih => exact ih (a.dir.D f)

theorem walk_diff (w : Word) (d : ℝ) {g : Pt → E}
    (hf : ContDiffAt ℝ w.length f p) (hg : ContDiffAt ℝ w.length g p) :
    walk w (fun p => d • (f p - g p)) p = d • (walk w f p - walk w g p) := by
  refine (walk_map w (d • (ContinuousLinearMap.fst ℝ E E - .snd ℝ _ _))
    (hf.prodMk hg)).trans ?_
  rw [smul_apply, sub_apply, ← walk_map w _ (hf.prodMk hg),
    ← walk_map w _ (hf.prodMk hg)]
  rfl

/-! ## Probe evaluations -/

namespace Probe

@[elab_as_elim]
theorem inner_induction {motive : Probe → Prop}
    (nil : ∀ t, motive ⟨[], t⟩)
    (inner : ∀ i a, motive i → motive (i.inner a)) (i : Probe) :
    motive i := by
  obtain ⟨w, t⟩ := i
  induction w with
  | nil => exact nil t
  | cons a w ih => exact inner _ a ih

variable (i : Probe) {d : ℝ} {f : Pair E}

theorem eval_inner (a : Letter) :
    (i.inner a).eval d f = i.eval d (fun b => a.dir.D (f b)) := rfl

theorem eval_smooth (hf : ∀ b, ContDiffAt ℝ ∞ (f b) p) :
    ContDiffAt ℝ ∞ (i.eval d f) p := by
  obtain ⟨w, b|_⟩ := i
  · exact walk_smooth w (hf b)
  · exact contDiffAt_const.smul
      ((walk_smooth w (hf false)).sub (walk_smooth w (hf true)))

theorem eval_congr {g : Pair E} (he : ∀ b, f b =ᶠ[𝓝 p] g b) :
    i.eval d f p = i.eval d g p :=
  congrArg (i.tag.get d) <| funext fun b => walk_congr i.word (he b)

theorem eval_congrWithin {g : Pair E} {s : Set Pt}
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (hf : ∀ b, ContDiffAt ℝ i.word.length (f b) p)
    (hg : ∀ b, ContDiffAt ℝ i.word.length (g b) p)
    (he : ∀ b, f b =ᶠ[𝓝[s] p] g b) :
    i.eval d f p = i.eval d g p :=
  congrArg (i.tag.get d) <| funext fun b =>
    walk_congrWithin i.word hs hp (hf b) (hg b) (he b)

theorem eval_map (L : E →L[ℝ] F)
    (hf : ∀ b, ContDiffAt ℝ i.word.length (f b) p) :
    i.eval d (fun b x => L (f b x)) p = L (i.eval d f p) := by
  rw [eval, eval, funext fun b => walk_map i.word L (hf b)]
  cases i.tag with
  | endpt _ => rfl
  | diff => simp only [Tag.get, map_smul, map_sub]

theorem eval_prodMk {g : Pair F}
    (hf : ∀ b, ContDiffAt ℝ i.word.length (f b) p)
    (hg : ∀ b, ContDiffAt ℝ i.word.length (g b) p) :
    i.eval d (fun b x => (f b x, g b x)) p = (i.eval d f p, i.eval d g p) :=
  Prod.ext (i.eval_map (.fst ℝ _ _) (fun b => (hf b).prodMk (hg b))).symm
    (i.eval_map (.snd ℝ _ _) (fun b => (hf b).prodMk (hg b))).symm

theorem eval_add {g : Pair E}
    (hf : ∀ b, ContDiffAt ℝ i.word.length (f b) p)
    (hg : ∀ b, ContDiffAt ℝ i.word.length (g b) p) :
    i.eval d (fun b x => f b x + g b x) p = i.eval d f p + i.eval d g p := by
  refine (i.eval_map (ContinuousLinearMap.fst ℝ _ _ + .snd ℝ _ _)
    (fun b => (hf b).prodMk (hg b))).trans ?_
  rw [i.eval_prodMk hf hg]
  rfl

/-- Add derivative letters at the end. -/
def more (w : Word) : Probe := ⟨i.word ++ w, i.tag⟩

theorem cost_more (w : Word) : (i.more w).cost = i.cost + w.length := by
  simp [more, cost, Nat.add_right_comm]

theorem eval_more (w : Word) (hf : ∀ b, ContDiffAt ℝ ∞ (f b) p) :
    (i.more w).eval d f p = walk w (i.eval d f) p := by
  unfold eval
  simp only [more, walk_append]
  cases i.tag with
  | endpt => rfl
  | diff =>
    have h (b) := (walk_smooth i.word (hf b)).of_le
      (show (w.length : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    exact (walk_diff w d⁻¹ (h false) (h true)).symm

theorem eval_outer (a : Letter) (hf : ∀ b, ContDiffAt ℝ ∞ (f b) p) :
    (i.outer a).eval d f p = a.dir.D (i.eval d f) p :=
  i.eval_more [a] hf

theorem eval_D {l : Dir} (hl : l.Commuting)
    (hf : ∀ b, ContDiffAt ℝ ∞ (f b) p) :
    i.eval d (fun b => l.D (f b)) p = l.D (i.eval d f) p := by
  induction i using Probe.inner_induction generalizing f with
  | nil t =>
    cases t with
    | endpt => rfl
    | diff =>
      have h b := (hf b).differentiableAt (by simp)
      change _ = l.D (fun p => d⁻¹ • (f false p - f true p)) p
      rw [Dir.D, fderiv_fun_const_smul ((h false).fun_sub (h true)),
        fderiv_fun_sub (h false) (h true)]
      rfl
  | inner i a ih =>
    rw [eval_inner, eval_inner, ← ih (fun b => a.dir.smooth_D (hf b))]
    refine i.eval_congr fun b => ?_
    have h : ContDiffAt ℝ 2 (f b) p := (hf b).of_le (WithTop.coe_le_coe.mpr le_top)
    filter_upwards [h.eventually (by simp)] with y hy
    exact (l.D_comm a.dir (hl a y) hy).symm

theorem depth_outer (a : Letter) (ha : a ≠ .n) : (i.outer a).depth = i.depth := by
  simp [outer, depth, List.count_cons_of_ne ha]

/-- Strip one normal derivative as outermost. -/
theorem peel (hi : 0 < i.depth) :
    ∃ j : Probe, j.cost < i.cost ∧ j.depth < i.depth ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {d p} {f : Pair E}, (∀ b, ContDiffAt ℝ ∞ (f b) p) →
        i.eval d f p = Dir.N.D (j.eval d f) p := by
  induction i using Probe.inner_induction with
  | nil => exact (Nat.lt_irrefl 0 hi).elim
  | inner i a ih =>
    by_cases ha : a = .n
    · subst a
      exact ⟨i, by simp, by simp [depth, inner],
        fun hf => i.eval_D Dir.N_commuting hf⟩
    · have dep (j : Probe) : (j.inner a).depth = j.depth := List.count_cons_of_ne ha
      rw [dep] at hi
      obtain ⟨j, hc, hd, h⟩ := ih hi
      exact ⟨j.inner a, by simpa only [cost_inner] using Nat.succ_lt_succ hc,
        by rw [dep, dep]; exact hd,
        fun hf => h (fun b => a.dir.smooth_D (hf b))⟩

end Probe

/-! ## Pairs, and smoothness for nonstandard estimates -/

namespace Pair

def D (f : Pair E) (a : Dir) : Pair E := fun b => a.D (f b)

def map (f : Pair E) (L : E →L[ℝ] F) : Pair F := fun b p => L (f b p)

def prod {E F : Type} (f : Pair E) (g : Pair F) : Pair (E × F) :=
  fun b p => (f b p, g b p)

def act (f : Pair (E →L[ℝ] F)) (g : Pair E) : Pair F :=
  fun b p => f b p (g b p)

def post {E F : Type} (f : Pair E) (s : E → F) : Pair F := fun b p => s (f b p)

end Pair

/-!
Our fields are internally smooth. We use a weaker condition for nonlinear
expressions: this way we can compose with standard functions that are
`ContDiffAt ℝ ∞` at flat, hence `ContDiffAt` to each standard order at a
point near flat.
-/

/-- Smooth to every standard order. -/
def Clean (f : Hy (Pair E)) (p : Hy Pt) : Prop :=
  ∀ n : ℕ, Ev (∀ b, ContDiffAt ℝ n (f b) p)

/-- Internally smooth. -/
def Smooth (f : Hy (Pair E)) (p : Hy Pt) : Prop :=
  Ev (∀ b, ContDiffAt ℝ ∞ (f b) p)

variable {f g : Hy (Pair E)} {p : Hy Pt} {d : Hy ℝ}

namespace Smooth

theorem clean (hf : Smooth f p) : Clean f p :=
  fun _ => Ev.mono hf fun h b => (h b).of_le (WithTop.coe_le_coe.mpr le_top)

theorem eval_D (hf : Smooth f p) (i : Probe) {l : Dir} (hl : l.Commuting) :
    Ev (i.eval d (f.D l) p = l.D (i.eval d f) p) :=
  Ev.mono hf (fun h => i.eval_D hl h)

theorem eval_outer (hf : Smooth f p) (i : Probe) (a : Letter) :
    Ev ((i.outer a).eval d f p = a.dir.D (i.eval d f) p) :=
  Ev.mono hf (fun h => i.eval_outer a h)

theorem map (hf : Smooth f p) (L : E →L[ℝ] F) :
    Smooth (f.map L) p :=
  Ev.mono hf fun h b => L.contDiff.contDiffAt.comp _ (h b)

end Smooth

namespace Clean

theorem diff (hf : Clean f p) :
    Ev (∀ b, ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (f b) x) := by
  filter_upwards [hf 1] with _ h
  exact fun b => diff_near (h b) (by rw [Nat.cast_one])

theorem D (hf : Clean f p) (a : Dir) : Clean (f.D a) p := by
  intro n
  filter_upwards [hf (n+1)] with _ h
  rw [Nat.cast_add, Nat.cast_one] at h
  exact fun b => a.cd_D (h b)

theorem add (hf : Clean f p) (hg : Clean g p) :
    Clean (f + g) p := by
  intro n
  filter_upwards [hf n, hg n] with _ hf hg
  exact fun b => (hf b).add (hg b)

theorem prod {g : Hy (Pair F)} (hf : Clean f p) (hg : Clean g p) :
    Clean (f.prod g) p := by
  intro n
  filter_upwards [hf n, hg n] with _ hf hg
  exact fun b => (hf b).prodMk (hg b)

theorem map (hf : Clean f p) (L : E →L[ℝ] F) :
    Clean (f.map L) p :=
  fun n => (hf n).mono fun h b => L.contDiff.contDiffAt.comp _ (h b)

theorem act {f : Hy (Pair (E →L[ℝ] F))} (hf : Clean f p) (hg : Clean g p) :
    Clean (f.act g) p := by
  intro n
  filter_upwards [hf n, hg n] with _ hf hg
  exact fun b => (hf b).clm_apply (hg b)

theorem eval_add (hf : Clean f p) (hg : Clean g p) (i : Probe) :
    Ev (i.eval d (f + g) p = i.eval d f p + i.eval d g p) := by
  filter_upwards [hf i.word.length, hg i.word.length] with _ hf hg
  exact i.eval_add hf hg

theorem eval_prod {g : Hy (Pair F)} (hf : Clean f p) (hg : Clean g p) (i : Probe) :
    Ev (i.eval d (f.prod g) p = (i.eval d f p, i.eval d g p)) := by
  filter_upwards [hf i.word.length, hg i.word.length] with _ hf hg
  exact i.eval_prodMk hf hg

theorem eval_map (hf : Clean f p) (i : Probe) (L : E →L[ℝ] F) :
    Ev (i.eval d (f.map L) p = L (i.eval d f p)) :=
  (hf i.word.length).mono fun h => i.eval_map L h

theorem balance (hf : Clean f p) (hg : Clean g p) (i : Probe)
    {s : Hy (Set Pt)} (hs : Ev (UniqueDiffOn ℝ s ∧ p ∈ s))
    (he : Ev (∀ b, EqOn (f b) (g b) s)) :
    Ev (i.eval d f p = i.eval d g p) := by
  filter_upwards [hf i.word.length, hg i.word.length, hs, he] with _ hf hg hs he
  exact i.eval_congrWithin hs.1 hs.2 hf hg fun b =>
    eventually_mem_nhdsWithin.mono fun _ h => he b h

end Clean

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
