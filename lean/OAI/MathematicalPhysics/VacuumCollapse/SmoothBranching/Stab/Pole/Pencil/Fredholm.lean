module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreenFinitary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fredholm alternative and stability for a square bordered pencil

We work algebraically, keeping the state gauge domain inside an ambient
space. At a gap below the twist, the output modulo the finite-dimensional
past space can always be matched by a stable input (tilt).
In the second part we prove stability under perturbation assuming
strong continuity and uniform clean estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil

set_option autoImplicit false

noncomputable section

section

open Green
open scoped Cx FastInstances

/-- Algebraic observation: to test injectivity and surjectivity we may
restrict the output to W, provided we can solve modulo W with exactly W
worth of freedom in the input. -/
private theorem reduce {X : Type} [AddCommGroup X] [Module ℂ X]
    (D W : Submodule ℂ X) [FiniteDimensional ℂ W] (hW : W ≤ D)
    (f g : X →ₗ[ℂ] X) (hg : ∀ x, g x ∈ W)
    (sur : ∀ y ∈ D, ∀ v ∈ W, ∃ x ∈ D, f x - y ∈ W ∧ g x = v)
    (inj : ∀ x ∈ D, f x ∈ W → g x = 0 → x = 0) :
    (∀ x ∈ D, f x = 0 → x = 0) ↔ (∀ y ∈ D, ∃ x ∈ D, f x = y) := by
  let T := D ⊓ W.comap f
  let a := g.restrict (p := T) (q := W) (fun {x} _ => hg x)
  have ai : Function.Injective a := (injective_iff_map_eq_zero a).mpr fun x e =>
    Subtype.ext (inj x x.property.1 x.property.2 (congrArg Subtype.val e))
  have asur : Function.Surjective a := by
    intro v
    obtain ⟨x, hx, hx', he⟩ := sur 0 D.zero_mem v v.property
    rw [sub_zero] at hx'
    exact ⟨⟨x, hx, hx'⟩, Subtype.ext he⟩
  have := FiniteDimensional.of_injective a ai
  let b := f.restrict (p := T) (q := W) (fun _ h => h.2)
  have alt := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := b)
    (LinearEquiv.ofBijective a ⟨ai, asur⟩).finrank_eq
  rw [injective_iff_map_eq_zero] at alt
  constructor
  · intro hi y hy
    have bs := alt.mp fun x e => Subtype.ext (hi x x.property.1 (congrArg Subtype.val e))
    obtain ⟨v, hv, hv', _⟩ := sur y hy 0 W.zero_mem
    obtain ⟨x, ex⟩ := bs ⟨_, hv'⟩
    have hx : f x = f v - y := congrArg Subtype.val ex
    exact ⟨_, D.sub_mem hv x.property.1, by rw [map_sub, hx, sub_sub_cancel]⟩
  · intro hs x hx e
    have bs : Function.Surjective b := by
      rintro ⟨v, hv⟩
      obtain ⟨u, hu, rfl⟩ := hs v (hW hv)
      exact ⟨⟨u, hu, hv⟩, rfl⟩
    have hx' : f x ∈ W := e ▸ W.zero_mem
    exact congrArg Subtype.val (alt.mpr bs ⟨x, hx, hx'⟩ (Subtype.ext e))

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} {A : Module.End ℝ E} {z : ℂ} {s M : ℝ}

local notation "U" => Cx.subspace (Past p A s)
local notation "P" => Cx.map (proj p A s)

@[expose]
public def res (A : Module.End ℝ E) (z : ℂ) : Module.End ℂ (Cx E) :=
  z • LinearMap.id - Cx.map A

public theorem res_apply (x : Cx E) :
    res A z x = z • x - Cx.map A x := rfl

private theorem mem_of_past (hp : p.Valid) {x : Cx E} (hx : x ∈ U) : p.cx.mem x :=
  hp.cx_mem.mpr ⟨past_mem hp (hx _), past_mem hp (hx _)⟩

section
variable (h : Split p p A s M)
include h

private theorem fixes {x : Cx E} (hx : x ∈ U) : P x = x :=
  Cx.ext fun w => h.projects.fixes (hx w)

private theorem proj_past (x : Cx E) : P x ∈ U :=
  fun _ => h.projects.mem _

private theorem comm (z : ℂ) {x : Cx E} (hx : p.cx.mem x) :
    P (res A z x) = res A z (P x) := by
  rw [res_apply, res_apply, map_sub, map_smul]
  obtain ⟨_, hx⟩ := hx
  apply congrArg (z • P x - ·)
  exact Cx.ext fun w => h.comm ⟨_, Gauge.cx_apply hx w⟩

public theorem past_of_res (hp : p.Valid) (hz : Real.exp s ≤ ‖z‖)
    {x : Cx E} (hx : p.cx.mem x) (he : res A z x ∈ U) : x ∈ U := by
  have hx' := proj_past h x
  have he' : res A z (x - P x) = 0 := by
    rw [map_sub, ← comm h z hx, fixes h he, sub_self]
  have hx'' := h.eigen hz (hp.cx.sub_mem hx (mem_of_past hp hx')) (sub_eq_zero.mp he')
  exact sub_add_cancel x (P x) ▸ (U).add_mem hx'' hx'

public theorem tilt (hz : Real.exp s ≤ ‖z‖) {y : Cx E} (hy : p.cx.mem y) :
    ∃ x, p.cx.mem x ∧ res A z x = y - P y ∧ P x = 0 := by
  obtain ⟨_, hy⟩ := hy
  obtain ⟨x, hx, he, hb⟩ := h.tilt hz hy
  exact ⟨x, ⟨_, hb⟩, he, Cx.ext fun w => h.projects.kill (hx w)⟩

variable {F : Type} [AddCommGroup F] [Module ℂ F]

/-- Domain submodule with unrestricted finite component. -/
@[expose]
public def dom (hp : p.Valid) : Submodule ℂ (Cx E × F) where
  carrier := {x | p.cx.mem x.1}
  zero_mem' := hp.cx.zero_mem
  add_mem' := hp.cx.add_mem
  smul_mem' c _ hx := by
    obtain ⟨_, hx⟩ := hx
    exact ⟨_, hp.cx_smul c hx⟩

/-- For a border of the given shape (upper-left block specified;
the other three arbitrary), injectivity on the gauge domain is
equivalent to surjectivity there. -/
public theorem alternative [FiniteDimensional ℂ F]
    (hp : p.Valid) (hz : Real.exp s ≤ ‖z‖)
    (f : Module.End ℂ (Cx E × F))
    (shape : ∀ x, (f (x, 0)).1 = res A z x)
    (maps : ∀ x, p.cx.mem x.1 → p.cx.mem (f x).1) :
    (∀ x, p.cx.mem x.1 → f x = 0 → x = 0) ↔
      (∀ y, p.cx.mem y.1 → ∃ x, p.cx.mem x.1 ∧ f x = y) := by
  let W : Submodule ℂ (Cx E × F) := (U).comap (LinearMap.fst ..)
  have := h.fd
  have : FiniteDimensional ℂ W := by
    let i : W →ₗ[ℂ] U × F := {
      toFun := fun x => (⟨x.val.1, x.property⟩, x.val.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective i fun _ _ e =>
      Subtype.ext (congrArg (fun t => (t.1.val, t.2)) e)
  have hW : W ≤ dom hp := fun _ hv => mem_of_past hp hv
  refine reduce (dom hp) W hW f ((P).prodMap .id) (fun x => proj_past h x.1) ?_ ?_
  · intro y hy v hv
    obtain ⟨x, hx, he, hz'⟩ := tilt h hz (hp.cx.sub_mem (show p.cx.mem y.1 from hy)
      (maps v (hW hv)))
    refine ⟨(x, 0) + v, hp.cx.add_mem hx (hW hv), ?_, Prod.ext ?_ (zero_add _)⟩
    · change (f ((x, 0) + v)).1 - y.1 ∈ U
      rw [map_add, Prod.fst_add, shape, he, sub_add_eq_add_sub, sub_add_cancel,
        sub_right_comm, sub_self, zero_sub]
      exact (U).neg_mem (proj_past h _)
    · change P (x + v.1) = v.1
      rw [map_add, hz', zero_add]
      exact fixes h hv
  · rintro ⟨x, c⟩ hx hf hg
    have : c = 0 := congrArg Prod.snd hg
    subst c
    change (f (x, 0)).1 ∈ U at hf
    rw [shape] at hf
    exact Prod.ext ((fixes h (past_of_res h hp hz hx hf)).symm.trans
      (congrArg Prod.fst hg)) rfl

end

/-- Split available below or at the twist. -/
public structure Window (p : Gauge E) (A : Module.End ℝ E) (z : ℂ) : Prop where
  valid : p.Valid
  sep : p.Separated
  bound : (p.op p).mem A
  below : ∃ s M, Real.exp s ≤ ‖z‖ ∧ Split p p A s M

namespace Window

public theorem below_clean [Dichotomy] {r : ℝ} (h : Clean p p A r)
    (hz : Real.exp r < ‖z‖) : ∃ s M, r < s ∧ Real.exp s < ‖z‖ ∧ Split p p A s M := by
  have hp := lt_trans (Real.exp_pos _) hz
  obtain ⟨s, t, hrs, hst, ht, hs, _⟩ :=
    h.gaps le_rfl ((Real.lt_log_iff_exp_lt hp).mpr hz)
  obtain ⟨M, hm⟩ := h.split hrs hs
  exact ⟨s, M, hrs, (Real.lt_log_iff_exp_lt hp).mp (hst.trans ht), hm⟩

public theorem of_clean [Dichotomy] {r : ℝ} (h : Clean p p A r)
    (hz : Real.exp r < ‖z‖) : Window p A z := by
  obtain ⟨s, M, _, hs, hm⟩ := below_clean h hz
  exact ⟨h.vp, h.sep, h.bound, s, M, hs.le, hm⟩

variable (h : Window p A z)
include h

public theorem ne : z ≠ 0 :=
  let ⟨_, _, hz, _⟩ := h.below
  norm_pos_iff.mp ((Real.exp_pos _).trans_le hz)

public theorem res_mem {x : Cx E} (hx : p.cx.mem x) :
    p.cx.mem (res A z x) := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hb⟩ := h.bound
  exact ⟨_, h.valid.cx.sub (h.valid.cx_smul z hx)
    (((h.valid.cx_op h.valid A).mpr hb).2 hx)⟩

public theorem avoid (hs : ∀ y, p.cx.mem y → ∃ x, p.cx.mem x ∧ res A z x = y) :
    Avoid p A z := by
  obtain ⟨_, _, hz, hspl⟩ := h.below
  have alt := alternative (F := ℂ) hspl h.valid hz ((res A z).prodMap .id)
    (fun _ => rfl) (fun _ => h.res_mem)
  intro x hx he
  have hz' := alt.mpr (fun (y, c) hy =>
    let ⟨v, hv, e⟩ := hs y hy
    ⟨(v, c), hv, Prod.ext e rfl⟩) (x, 0) hx (Prod.ext (sub_eq_zero.mpr he) rfl)
  exact congrArg Prod.fst hz'

/-- Finitely many linear tests suffice for a right side to be admissible. -/
public theorem tests :
    ∃ (n : ℕ) (L : E →ₗ[ℝ] (Fin n → ℝ)), (p.op Gauge.ofNorm).mem L ∧
      ∀ y, p.cx.mem y → Cx.map L y = 0 → ∃ x, p.cx.mem x ∧ res A z x = y := by
  obtain ⟨s, M, hz, hs⟩ := h.below
  obtain ⟨n, f, hf⟩ := hs.frame
  obtain ⟨K, hK⟩ := h.valid.finite_lower h.sep f.emb hf.injective
  refine ⟨n, f.get, ⟨K * M, mul_nonneg hK.pos.le hs.nonneg, ?_⟩, ?_⟩
  · intro x c hx
    rw [mul_assoc]
    exact hK.bound (by rw [hs.impulse_frame hf ⟨_, hx⟩]; exact hs.proj_bound.2 hx)
  · intro y hy h0
    obtain ⟨x, hx, e, _⟩ := tilt hs hz hy
    have hp : Cx.map (proj p A s) y = 0 := Cx.ext fun w => by
      obtain ⟨_, hy⟩ := hy
      have : f.get (y w) = 0 := DFunLike.congr_fun h0 w
      rw [Cx.map_apply, Cx.zero_apply, ← hs.impulse_frame hf ⟨_, Gauge.cx_apply hy w⟩,
        this, map_zero]
    rw [hp, sub_zero] at e
    exact ⟨x, hx, e⟩

end Window

private theorem small (hp : p.Valid) (hg : Gap p A s)
    (hz : ‖z‖ ≤ Real.exp s) {x : Cx E} (hx : x ∈ U) (he : z • x = Cx.map A x) : x = 0 :=
  Cx.ext fun w => by
    have pow (n : ℕ) : (A ^ n) (x w) = x (w * z ^ n) := by
      induction n with
      | zero => rw [pow_zero, pow_zero, mul_one]; rfl
      | succ n ih =>
        rw [pow_succ', pow_succ, Module.End.mul_apply, ih, ← mul_assoc]
        exact DFunLike.congr_fun he.symm _
    apply Submodule.disjoint_def.mp hg _ (hx w)
    obtain ⟨C, hc⟩ := mem_of_past hp hx
    refine (mem_stable hp).mpr ⟨C * ‖w‖, fun n => ?_⟩
    rw [pow]
    apply hp.mono (Gauge.cx_apply hc _)
    rw [norm_mul, norm_pow, ← mul_assoc, weight, Int.cast_natCast, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
      (mul_nonneg (hp.cx.nonneg hc) (norm_nonneg _))

/-- If no other eigenvalue remains and generalized eigenvectors
are excluded, the entire past action is scalar. Indeed on the range
of `res A z` restricted to the past no eigenvalue is left. -/
public theorem scalar (hp : p.Valid) (h : Ancient p p A s) (hz : Real.exp s < ‖z‖)
    (avoid : ∀ w : ℂ, Real.exp s ≤ ‖w‖ → w ≠ z → Avoid p A w)
    (simple : ∀ x, p.cx.mem x → res A z (res A z x) = 0 → res A z x = 0) :
    Gap p A s ∧ ∀ x ∈ U, res A z x = 0 := by
  have hg := h.gap_iff.mpr fun w hw => avoid w hw.le (by rintro rfl; exact hz.ne hw)
  refine ⟨hg, fun x hx => ?_⟩
  by_contra hne
  let W := (U).map (res A z)
  have hW : W ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (U).sub_mem ((U).smul_mem z hy) (fun v => h.bij.mapsTo (hy v))
  have := h.fd
  have : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  have : Nontrivial W := ⟨⟨⟨_, x, hx, rfl⟩, 0, fun e => hne (congrArg Subtype.val e)⟩⟩
  let B : Module.End ℂ W := (Cx.map A).restrict fun y hy => by
    have hr : res A z y ∈ W := ⟨y, hW hy, rfl⟩
    have := W.sub_mem (W.smul_mem z hy) hr
    rwa [res_apply, sub_sub_cancel] at this
  obtain ⟨w, hw⟩ := B.exists_eigenvalue
  obtain ⟨⟨y, hy⟩, he⟩ := hw.exists_hasEigenvector
  have e : w • y = Cx.map A y := congrArg Subtype.val he.apply_eq_smul.symm
  apply he.2 ∘ Subtype.ext
  rcases le_total ‖w‖ (Real.exp s) with hw'|hw'
  · exact small hp hg hw' (hW hy) e
  · by_cases hwz : w = z
    · subst w
      obtain ⟨v, hv, rfl⟩ := hy
      exact simple v (mem_of_past hp hv) (sub_eq_zero.mpr e)
    · exact avoid w hw' hwz y (mem_of_past hp (hW hy)) e

end

/-!
## Uniform invertibility for the bordered problem

After notation `Conv` for gauge convergence along the ultrafilter,
we show precompactness of bounded solutions to
`res A' z' x' = y'` for convergent right-hand sides, assuming a clean
limit (past compactness) below the twist. This leads to stability
for injectivity of the bordered map.
-/

public section

open Ultra
open scoped Cx FastInstances Topology

variable {E F : Type} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]

/-- Convergence in a valid gauge to data in its domain. -/
structure Conv (p : Gauge E) (x : E) (x' : Hy E) : Prop where
  valid : p.Valid
  mem : p.mem x
  diff : x' - x ≺₀g[p] 1

namespace Conv

variable {p : Gauge E} {q : Gauge F}
variable {x y : E} {x' y' : Hy E}

theorem bound (hx : Conv p x x') : x' ≲g[p] 1 :=
  (hx.valid.evValid.add hx.diff.bound (hx.valid.bound_const hx.mem)).congr
    (.of_forall (sub_add_cancel _ _))

theorem congr (hx : Conv p x x') (e : Ev (x' = y')) : Conv p x y' :=
  ⟨hx.valid, hx.mem, hx.diff.congr (e.mono (congrArg (· - x)))⟩

theorem tendsto (hx : Conv p x x') : p.Tendsto @x' uf x :=
  hx.valid.tendsto_uf_iff.mpr hx.diff

theorem unique (hx : Conv p x x') (hy : Conv p y x') (hs : p.Separated) : x = y :=
  sub_eq_zero.mp (hs (hx.valid.tendsto_unique hx.tendsto hy.tendsto))

theorem const (hp : p.Valid) (hx : p.mem x) : Conv p x x :=
  ⟨hp, hx, by simp only [sub_self]; exact hp.evValid.zero⟩

theorem zero (hp : p.Valid) : Conv p 0 0 := const hp hp.zero_mem

theorem zero_iff (hp : p.Valid) : Conv p 0 x' ↔ x' ≺₀g[p] 1 :=
  ⟨fun hx => by simpa only [sub_zero] using hx.diff,
    fun hx => ⟨hp, hp.zero_mem, by simpa only [sub_zero]⟩⟩

theorem add (hx : Conv p x x') (hy : Conv p y y') : Conv p (x + y) (x' + y') :=
  ⟨hx.valid, hx.valid.add_mem hx.mem hy.mem,
    (hx.valid.evValid.add hx.diff hy.diff).congr (.of_forall (sub_add_sub_comm ..))⟩

theorem sub (hx : Conv p x x') (hy : Conv p y y') : Conv p (x - y) (x' - y') :=
  ⟨hx.valid, hx.valid.sub_mem hx.mem hy.mem,
    (hx.valid.evValid.sub hx.diff hy.diff).congr (.of_forall (sub_sub_sub_comm ..))⟩

theorem adjust (hx : Conv p x x') (hy : y' - x' ≺₀g[p] 1) : Conv p x y' :=
  ⟨hx.valid, hx.mem, (hx.valid.evValid.add hy hx.diff).congr (.of_forall (sub_add_sub_cancel ..))⟩

theorem apply (hx : Conv p x x') {f' : Hy (E →ₗ[ℝ] F)} {v : F}
    (hb : (fun u => f' u) ≲g[p.op q] 1) (hv : Conv q v (f' x)) : Conv q v (f' x') := by
  apply hv.adjust
  simpa only [map_sub, one_mul] using hb.apply_right hx.diff

theorem map (hx : Conv p x x') (hq : q.Valid)
    {f : E →ₗ[ℝ] F} (hf : (p.op q).mem f) : Conv q (f x) (f x') := by
  refine hx.apply (f' := f) ((hx.valid.op hq).bound_const hf) (const hq ?_)
  obtain ⟨_, hx'⟩ := hx.mem
  obtain ⟨_, hf⟩ := hf
  exact ⟨_, hf.2 hx'⟩

theorem norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X} {a' : Hy X} : Conv Gauge.ofNorm a a' ↔ Near (𝓝 a) a' := by
  rw [near_nhds_iff]
  simp only [dist_eq_norm]
  rw [← little_one_iff, ← Budget.little_base, ← gbound_ofNorm_iff (R := Budget.base.Little)]
  exact ⟨diff, fun h => ⟨Gauge.ofNorm_valid, ⟨_, le_rfl⟩, h⟩⟩

theorem prod_mem (hp : p.Valid) (hq : q.Valid) {a : E × F} :
    (p.prod q).mem a ↔ p.mem a.1 ∧ q.mem a.2 :=
  ⟨fun ⟨_, ha⟩ => ⟨⟨_, ha.1⟩, ⟨_, ha.2⟩⟩, fun ⟨⟨_, hx⟩, _, hy⟩ =>
    ⟨_, hp.mono hx (le_max_left ..), hq.mono hy (le_max_right ..)⟩⟩

theorem prod (hp : p.Valid) (hq : q.Valid) {a : E × F} {a' : Hy (E × F)} :
    Conv (p.prod q) a a' ↔ Conv p a.1 a'.1 ∧ Conv q a.2 a'.2 := by
  constructor
  · intro h
    obtain ⟨m, n⟩ := (prod_mem hp hq).mp h.mem
    obtain ⟨u, v⟩ := (hp.evValid.prod_iff hq.evValid).mp h.diff
    exact ⟨⟨hp, m, u⟩, ⟨hq, n, v⟩⟩
  · exact fun ⟨h, k⟩ => ⟨hp.prod hq, (prod_mem hp hq).mpr ⟨h.mem, k.mem⟩,
      (hp.evValid.prod_iff hq.evValid).mpr ⟨h.diff, k.diff⟩⟩

theorem cx (hp : p.Valid) {a : Cx E} {a' : Hy (Cx E)} :
    Conv p.cx a a' ↔ Conv p a.re a'.re ∧ Conv p a.im a'.im := by
  constructor
  · intro h
    obtain ⟨m, n⟩ := hp.cx_mem.mp h.mem
    obtain ⟨u, v⟩ := hp.cx_tendsto.mp h.tendsto
    exact ⟨⟨hp, m, hp.tendsto_uf_iff.mp u⟩, ⟨hp, n, hp.tendsto_uf_iff.mp v⟩⟩
  · exact fun ⟨h, k⟩ => ⟨hp.cx, hp.cx_mem.mpr ⟨h.mem, k.mem⟩,
      hp.cx.tendsto_uf_iff.mp (hp.cx_tendsto.mpr ⟨h.tendsto, k.tendsto⟩)⟩

/-- Scalar multiplication on complexified data. -/
theorem smul (hp : p.Valid) {a : Cx E} {a' : Hy (Cx E)} (ha : Conv p.cx a a')
    {z : ℂ} {z' : Hy ℂ} (hz : Near (𝓝 z) z') : Conv p.cx (z • a) (z' • a') := by
  let f (w : ℂ) : Cx E →ₗ[ℝ] Cx E := (w • LinearMap.id (R := ℂ)).restrictScalars ℝ
  have hb (w : ℂ) : p.cx.op p.cx (f w) ‖w‖ :=
    ⟨norm_nonneg _, fun _ _ hx => hp.cx_smul w hx⟩
  apply ha.apply (f' := f z') ⟨_, .of_forall (hb _), gbound_ofNorm_iff.mp (norm.mpr hz).bound⟩
  let g : ℂ →ₗ[ℝ] Cx E := (LinearMap.id (R := ℂ)).smulRight a |>.restrictScalars ℝ
  apply (norm.mpr hz).map hp.cx (f := g)
  obtain ⟨_, hh⟩ := ha.mem
  refine ⟨_, hp.cx.nonneg hh, fun w _ hw => hp.cx.mono (hp.cx_smul w hh) ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hw (hp.cx.nonneg hh)

end Conv

end

open Ultra Green
open scoped Cx FastInstances Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} {A : Module.End ℝ E} {A' : Hy (Module.End ℝ E)}
variable {r s M : ℝ} {z : ℂ} {z' : Hy ℂ}

/-- Compactness of bounded vectors in the moving past space. -/
private theorem tight_real (h : CleanLimit p p A r A') (hrs : r < s)
    (hs : Ev (Split p p A' s M))
    {v : Hy E} (hv : v ≲g[p] 1) (hp : Ev (v ∈ Past p A' s)) :
    ∃ v₀, Conv p v₀ v := by
  have vp := h.clean.vp
  obtain ⟨C, _, hv⟩ := vp.evValid.bound_one.mp hv
  have hex : Ev (∃ x, past p r x (M * C) ∧ defect A' x = 0 ∧ x 0 = v) := by
    filter_upwards [hv, hp, hs] with i hi hp' hs'
    obtain ⟨x, hx, he, e⟩ := (mem_past vp).mp hp'
    exact ⟨x, past_mono vp hrs.le (hs'.backward_bound hx he (e.symm ▸ hi)), he, e⟩
  obtain ⟨x, hx⟩ := ev_exists.mp hex
  obtain ⟨v₀, hv₀, hd⟩ := h.cp x
    ⟨_, hx.mono (·.1), Budget.base.of_bound (.const _)⟩
    ((past_valid vp r).evValid.zero.congr (hx.mono fun e => e.2.1.symm))
  exact ⟨v₀, Conv.congr ⟨vp, hv₀, hd⟩ (hx.mono (·.2.2))⟩

private theorem tight_past (h : CleanLimit p p A r A') (hrs : r < s)
    (hs : Ev (Split p p A' s M))
    {v : Hy (Cx E)} (hv : v ≲g[p.cx] 1) (hp : Ev (v ∈ Cx.subspace (Past p A' s))) :
    ∃ v₀, Conv p.cx v₀ v := by
  have vp := h.clean.vp
  obtain ⟨_, hv, hb⟩ := hv
  obtain ⟨a, ha⟩ := tight_real h hrs hs ⟨_, hv.mono vp.cx_re, hb⟩
    (hp.mono fun hx => hx _)
  obtain ⟨b, hb⟩ := tight_real h hrs hs ⟨_, hv.mono vp.cx_im, hb⟩
    (hp.mono fun hx => hx _)
  exact ⟨Cx.pair a b, (Conv.cx vp).mpr (by rw [Cx.pair_re, Cx.pair_im]; exact ⟨ha, hb⟩)⟩

public theorem res_conv (h : CleanLimit p p A r A') (hz : Near (𝓝 z) z')
    {x : Cx E} {x' : Hy (Cx E)} (hx : Conv p.cx x x') :
    Conv p.cx (res A z x) (res A' z' x') := by
  have vp := h.clean.vp
  have aux {v} {v' : Hy E} (hv : Conv p v v') : Conv p (A v) (A' v') := by
    obtain ⟨_, hb⟩ := h.clean.bound
    obtain ⟨_, hm⟩ := hv.mem
    exact hv.apply (f' := A') h.bound ⟨vp, ⟨_, hb.2 hm⟩, h.near hv.mem⟩
  obtain ⟨hr, hi⟩ := (Conv.cx vp).mp hx
  rw [res_apply]
  exact (hx.smul vp hz).sub ((Conv.cx vp).mpr ⟨aux hr, aux hi⟩)

private theorem tiny_tilt
    (hs : Ev (Split p p A' s M)) (hz : Ev (Real.exp s ≤ ‖z'‖))
    {y : Hy (Cx E)} (hy : y ≺₀g[p.cx] 1) :
    ∃ x : Hy (Cx E), x ≺₀g[p.cx] 1 ∧
      Ev (res A' z' x = y - Cx.map (proj p A' s) y) := by
  obtain ⟨C, hy, hc⟩ := hy
  have hex : Ev (∃ x, p.cx x (M * C) ∧ res A' z' x = y - Cx.map (proj p A' s) y) := by
    filter_upwards [hs, hz, hy] with i hi zi yi
    obtain ⟨x, _, e, h⟩ := hi.tilt zi yi
    exact ⟨x, h, e⟩
  obtain ⟨x, hx⟩ := ev_exists.mp hex
  refine ⟨x, ⟨_, hx.mono (·.1), ?_⟩, hx.mono (·.2)⟩
  simpa only [one_mul] using GRel.mul_right (Budget.base.of_bound (.const M)) hc

/-- Compactness of approximate solutions. -/
private theorem tight [Dichotomy] (h : CleanLimit p p A r A')
    (hz : Real.exp r < ‖z‖) (hz' : Near (𝓝 z) z')
    {x : Hy (Cx E)} (hx : x ≲g[p.cx] 1) {y : Cx E}
    (hy : Conv p.cx y (res A' z' x)) :
    ∃ x₀, Conv p.cx x₀ x := by
  have vp := h.clean.vp
  obtain ⟨s, _, hrs, hsz, hs⟩ := Window.below_clean h.clean hz
  have hz'' : Ev (Real.exp s ≤ ‖z'‖) :=
    hz'.ev (continuous_norm.continuousAt.eventually (le_mem_nhds hsz))
  have lim : SplitLimit p p A s A' s :=
    h.splitLimit hrs hs.gap (by simp only [sub_self]; exact .zero)
  obtain ⟨_, hs'⟩ := lim.bound
  -- Remove standard solution, leaving residual near moving past space.
  obtain ⟨v, hv, e, _⟩ := tilt hs hsz.le hy.mem
  have aux (t : E) (ht : p.mem t) : Conv p (proj p A s t) (proj p A' s t) :=
    ⟨vp, hs.higher (hs.projects.mem _), lim.proj_near ht⟩
  have hp : Conv p.cx (Cx.map (proj p A s) y) (Cx.map (proj p A' s) y) :=
    let ⟨a, b⟩ := vp.cx_mem.mp hy.mem
    (Conv.cx vp).mpr ⟨aux _ a, aux _ b⟩
  have cv := Conv.const vp.cx hv
  have herr := (hy.sub (res_conv h hz' cv)).sub hp
  rw [e, sub_sub_cancel, sub_self, Conv.zero_iff vp.cx] at herr
  -- Remove tiny solution, leaving residual fully in moving past.
  obtain ⟨u, hu, eu⟩ := tiny_tilt hs' hz'' herr
  have hq := vp.cx.evValid.sub (vp.cx.evValid.sub hx cv.bound) hu.bound
  have hspace : Ev (x - v - u ∈ Cx.subspace (Past p A' s)) := by
    filter_upwards [hs', hz'', hq.mem, eu] with i hi zi qi ei
    apply past_of_res hi vp zi qi
    rw [map_sub, map_sub, ei, ← sub_add, sub_sub_cancel]
    exact (Cx.subspace _).add_mem (fun _ => hi.projects.mem _) (fun _ => hi.projects.mem _)
  obtain ⟨_, cq⟩ := tight_past h hrs hs' hq hspace
  have hx' := (cq.add ((Conv.zero_iff vp.cx).mpr hu)).add cv
  simp only [sub_add_cancel] at hx'
  exact ⟨_, hx'⟩

/-- Stability conclusions used for inverse columns. -/
public structure Robust (p : Gauge E) (f : E → E) (f' : Hy (E → E)) : Prop where
  inject : Ev (∀ x, p.mem x → f' x = 0 → x = 0)
  pull {x : E} {x' : Hy E} (hx : p.mem x) (hx' : Ev (p.mem x'))
    (h : Conv p (f x) (f' x')) : Conv p x x'

private theorem robust_of_test (vp : p.Valid) (sp : p.Separated)
    {f : E → E} {f' : Hy (E →ₗ[ℝ] E)}
    (near : ∀ x, p.mem x → Conv p (f x) (f' x))
    (test : ∀ x : Hy E, x ≲g[p] 1 → f' x ≺₀g[p] 1 → x ≺₀g[p] 1) :
    Robust p f f' := by
  obtain ⟨s, hs, he⟩ := exists_set_of_near (l := 𝓝 (0 : ℝ))
    (fun δ => ∀ x, p x 1 → p (f' x) δ → p x (1 / 2)) (by
      intro δ hd
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hy => ?_
      exact vp.evValid.little_one.mp (test x ⟨_, hx, Budget.base.of_bound .rfl⟩
        ⟨_, hy, Budget.little_base.mpr (little_one_iff.mpr (near_zero_iff.mp hd))⟩)
        _ (by norm_num))
  obtain ⟨δ, hd, hd'⟩ := Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds hs)
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))))
  change 0 < δ at hd'
  have lower : Ev (∀ x, p.mem x → ∀ ε ≥ 0, p (f' x) (ε * δ) → p x ε) := by
    filter_upwards [he] with i hi
    intro x hx ε he' hy
    apply vp.mono (vp.self hx)
    by_contra! hgt
    have hp := he'.trans_lt hgt
    let a := (p.norm x)⁻¹
    have eq : |a| * p.norm x = 1 := by
      rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hnorm := vp.norm_smul a hx
    rw [eq] at hnorm
    have hy' : p (f' (a • x)) δ := by
      rw [map_smul]
      apply vp.mono (vp.smul _ hy)
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hd'.le
        ((mul_le_mul_of_nonneg_left hgt.le (abs_nonneg _)).trans eq.le)
    have hsmall := vp.norm_le (hi δ hd _ (eq ▸ vp.smul a (vp.self hx)) hy')
    rw [hnorm] at hsmall
    norm_num at hsmall
  refine ⟨?_, ?_⟩
  · exact lower.mono fun h x hx e => sp (h x hx 0 le_rfl (by rw [e, zero_mul]; exact vp.zero))
  · intro x x' hx hx' h
    have t := h.sub (near x hx)
    simp only [sub_self, ← map_sub, Conv.zero_iff vp] at t
    refine ⟨vp, hx, vp.evValid.little_one.mpr (fun ε hp => ?_)⟩
    filter_upwards [hx', lower, vp.evValid.little_one.mp t _ (mul_pos hp hd')] with i hm hl ht
    exact hl _ (vp.sub_mem hm hx) _ hp.le ht

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

local notation "X" => Cx E × F
local notation "q" => (p.cx.prod (Gauge.ofNorm (E := F)))

/-- Uniform invertibility for injective borders, assuming strong
continuity of all rows and a clean limit below the twist. -/
public theorem robust [Dichotomy] (h : CleanLimit p p A r A')
    (hz : Real.exp r < ‖z‖) (hz' : Near (𝓝 z) z')
    {f : X → X} (f' : Hy (Module.End ℝ X))
    (hi : ∀ x, (q).mem x → f x = 0 → x = 0)
    (near : ∀ {x : X} {x' : Hy X}, Conv q x x' → Conv q (f x) (f' x'))
    (shape : Ev (∀ v, (f' (v, 0)).1 = res A' z' v)) : Robust q f f' := by
  have vp := h.clean.vp
  have vf : (Gauge.ofNorm (E := F)).Valid := Gauge.ofNorm_valid
  have vq := vp.cx.prod vf
  have sq : (q).Separated := fun _ hx =>
    Prod.ext (vp.cx_separated h.clean.sep hx.1) (Gauge.ofNorm_separated hx.2)
  apply robust_of_test vq sq (fun _ hx => near (Conv.const vq hx))
  intro x hx hy
  obtain ⟨h₁, h₂⟩ := (vp.cx.evValid.prod_iff vf.evValid).mp hx
  obtain ⟨C, _, hb⟩ := vf.evValid.bound_one.mp h₂
  obtain ⟨c, _, hc⟩ := near_of_isCompact (x := x.2) (isCompact_closedBall 0 C)
    (hb.mono (fun hh => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hh)))
  have cv : Conv q (0, c) (0, x.2) :=
    (Conv.prod vp.cx vf).mpr ⟨.zero vp.cx, Conv.norm.mpr hc⟩
  have cy := (Conv.zero_iff vq).mpr hy
  have cr : Conv p.cx (0 - f (0, c)).1 (res A' z' x.1) := by
    refine ((Conv.prod vp.cx vf).mp (cy.sub (near cv))).1.congr ?_
    filter_upwards [shape] with i hs
    rw [← map_sub, show x - (0, x.2) = (x.1, 0) from
      Prod.ext (sub_zero _) (sub_self _), hs]
  obtain ⟨v, hv⟩ := tight h hz hz' h₁ cr
  have cx : Conv q (v, c) x := (Conv.prod vp.cx vf).mpr ⟨hv, Conv.norm.mpr hc⟩
  rwa [hi _ cx.mem ((near cx).unique cy sq), Conv.zero_iff vq] at cx

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pencil
