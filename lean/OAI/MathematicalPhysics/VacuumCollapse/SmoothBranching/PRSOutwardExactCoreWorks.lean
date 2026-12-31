module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreCompose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreRooms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity.GravityUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Operators between rooms

For the PRS exactness argument. We give a small API for linear operators with
the required echo, support preservation, and estimates; also transfers to unit
twist. Includes the first examples, the radius-normalized jet operators.

In the second part we apply this API to gravity (`Health`, Einstein density,
divergence, linearization and Bianchi).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

section
namespace PRS.Outward.Exact

open Render Ultra Set Filter Cyl Micro
open scoped Topology FastInstances Render.ModuleShortcut

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem GLin.plus {p : Gauge E} {L M : E → F} (hl : GLin p L) (hm : GLin p M) :
    GLin p (fun x => L x + M x) where
  add hx hy := by rw [hl.add hx hy, hm.add hx hy, add_add_add_comm]
  smul a _ hx := by rw [hl.smul a hx, hm.smul a hx, smul_add]

theorem GLin.twist [Dilate E] [Dilate F] {p : Gauge E} {n : ℕ} {z : Circle}
    {L : E → F} (hl : GLin p L) (hp : p.Valid) (h : ∀ x, L (scroll n x) = scroll n (L x))
    {x : Fin 2 → E} (hx : LoopTwist n z x) (hm : ∀ i, p.mem (x i)) :
    LoopTwist n z (fun i => L (x i)) := by
  intro i
  rw [← h, hx.eq, cscale_apply, cscale_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    hl.add (hp.smul_mem _ (hm _)) (hp.smul_mem _ (hm _)), hl.smul _ (hm _), hl.smul _ (hm _)]

theorem Runs.add {b : Budget} {p : Hy (Gauge E)} {q : Hy (Gauge F)}
    {L M : Hy (E → F)} (hl : Runs b p q L) (hm : Runs b p q M) (hq : EvValid q) :
    Runs b p q (fun x => L x + M x) where
  linear := filter_all _ => GLin.plus ¡(hl.linear) ¡(hm.linear)
  bound hx := hq.add (hl.bound hx) (hm.bound hx)

end

local notation "X" => V 4

/-! ## Supports -/

/-- Relatively closed off the puncture. -/
def Boundary (A : Set X) : Prop :=
  ∀ x : X, x ≠ 0 → x ∉ A → ∀ᶠ y in 𝓝 x, y ∉ A

namespace Boundary

theorem univ : Boundary Set.univ :=
  fun _ _ h => (h trivial).elim

theorem inter {A D : Set X} (ha : Boundary A) (hd : Boundary D) :
    Boundary (A ∩ D) := by
  intro x hx h
  rcases not_and_or.mp h with ha' | hd'
  · exact (ha x hx ha').mono fun _ h g => h g.1
  · exact (hd x hx hd').mono fun _ h g => h g.2

theorem of_closed {A : Set X} (h : IsClosed A) : Boundary A :=
  fun _ _ => h.isOpen_compl.mem_nhds

open Function
variable {E F : Type*} [Zero E] [Zero F] {A : Set X}

theorem zero_germ {u : X → E} (ha : Boundary A) (hu : support u ⊆ A)
    {x : X} (hx : x ≠ 0) (h : x ∉ A) :
    u =ᶠ[𝓝 x] 0 :=
  (ha x hx h).mono fun _ => support_in.mp hu _

/-- Support preservation from locality. -/
theorem keeps (ha : Boundary A) {L : (X → E) → X → F} (h0 : L 0 = 0)
    (hz : ∀ u, u 0 = 0 → L u 0 = 0)
    (hl : ∀ x u v, u =ᶠ[𝓝 x] v → L u x = L v x) (u) (hu : support u ⊆ A) :
    support (L u) ⊆ A := by
  refine support_in.mpr fun x h => ?_
  by_cases hx : x = 0
  · subst x
    exact hz _ (support_in.mp hu _ h)
  · rw [hl _ _ _ (ha.zero_germ hu hx h), h0]
    rfl

end Boundary

/-! ## Room operators -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Operator on fields, bounded (see `Runs`) with echo and locality properties. -/
structure Works (b : Budget) (p : Hy ℕ) (A : Hy (Set X)) (s t : ℕ)
    (L : Hy ((X → E) → X → F)) : Prop where
  runs : Runs b (h4 s) (h4 t) L
  commute : Ev (∀ u, L (scroll p u) = scroll p (L u))
  support : Ev (∀ u, Function.support u ⊆ A → Function.support (L u) ⊆ A)

namespace Works

variable {b : Budget} {p : Hy ℕ} {z : Hy Circle} {A : Hy (Set X)}
variable {s t j : ℕ} {L M : Hy ((X → E) → X → F)}

theorem comp {N : Hy ((X → F) → X → G)}
    (hn : Works b p A t j N) (hl : Works b p A s t L) :
    Works b p A s j (fun u => N (L u)) where
  runs := hn.runs.comp hl.runs
  commute := filter_all _ => fun u =>
    (congrArg N ((¡(hl.commute)) u)).trans ((¡(hn.commute)) _)
  support := filter_all _ => fun u hu => (¡(hn.support)) _ ((¡(hl.support)) u hu)

theorem add (hl : Works b p A s t L) (hm : Works b p A s t M) :
    Works b p A s t (fun u => L u + M u) where
  runs := hl.runs.add hm.runs h4_ev
  commute := by
    filter_upwards [hl.commute, hm.commute] with _ hl hm u
    rw [hl, hm, map_add]
  support := filter_all _ => fun u hu => (Function.support_add ..).trans
    (union_subset ((¡(hl.support)) u hu) ((¡(hm.support)) u hu))

theorem univ (h : Works b p A s t L) : Works b p Set.univ s t L :=
  ⟨h.runs, h.commute, .of_forall fun _ _ => subset_univ _⟩

theorem inter {D : Hy (Set X)} (h : Works b p A s t L) (g : Works b p D s t L) :
    Works b p (A ∩ D) s t L := by
  refine ⟨h.runs, h.commute, ?_⟩
  filter_upwards [h.support, g.support] with _ h g u hu
  exact subset_inter (h _ (hu.trans inter_subset_left)) (g _ (hu.trans inter_subset_right))

theorem lower (h : Works b p A s t L) (hj : j ≤ t) :
    Works b p A s j L :=
  ⟨⟨h.runs.linear, fun hu => (h.runs.bound hu).h4_lower hj⟩, h.commute, h.support⟩

theorem echo (h : Works b p A s t L) : Ev (∀ u, Echo p u → Echo p (L u)) := by
  filter_upwards [h.commute] with _ h u hu
  rw [← loops_field, Loops] at hu ⊢
  rw [← h, hu]

theorem room (h : Works b p A s t L) : Runs b (room p A s) (room p A t) L where
  linear := filter_all _ => (¡(h.runs.linear)).of_mem fun _ hu => (room_mem.mp hu).2.2
  bound hu := by
    obtain ⟨he, hs, hu⟩ := room_gbound.mp hu
    exact room_gbound.mpr ⟨filter_all _ => (¡(h.echo)) _ ¡he,
      filter_all _ => (¡(h.support)) _ ¡hs, h.runs.bound hu⟩

theorem rooms (h : Works b p A s t L) :
    Runs b (rooms p z A s) (rooms p z A t) (fun u i => L (u i)) where
  linear := by
    filter_upwards [h.runs.linear] with _ hl
    exact {
      add := fun hx hy => funext fun i =>
        hl.add ((rooms_mem.mp hx).2.2 i) ((rooms_mem.mp hy).2.2 i)
      smul := fun c _ hx => funext fun i => hl.smul c ((rooms_mem.mp hx).2.2 i)
    }
  bound hu := by
    have hm := hu.mem
    obtain ⟨_, hs, hu⟩ := rooms_gbound.mp hu
    refine rooms_gbound.mpr ⟨?_, ?_, fun i => h.runs.bound (hu i)⟩
    · filter_upwards [hm, h.runs.linear, h.commute] with _ hm hl hc
      obtain ⟨he, _, hm⟩ := rooms_mem.mp hm
      exact hl.twist (loc_valid _) hc he hm
    · exact filter_all _ => fun i => (¡(h.support)) _ ((¡hs) i)

end Works

section

variable [FiniteDimensional ℝ E]

theorem h4_isCd {s k : ℕ} (hs : k + 3 ≤ s) {f : X → E} (hf : (h4 s).mem f) :
    IsCd k f :=
  let ⟨_, hf⟩ := hf
  LocBall.isCd_of_lt hf (frac4_gap hs)

theorem of_linear {s : ℕ} (k : ℕ) (hs : k + 3 ≤ s) {L : (X → E) → X → F}
    (hl : Gravity.Linear k L) : GLin (h4 s) L where
  add hx hy := hl.add (h4_isCd hs hx) (h4_isCd hs hy)
  smul a x _ := hl.smul a x

/-- Pointwise coefficient fields as zeroth order operators. -/
theorem works_coeff [FiniteDimensional ℝ F] [DilationAPI] [TorBoxAPI]
    {b : Budget} {p : Hy ℕ} {s : ℕ} {L : Hy (X → E →L[ℝ] F)}
    (h : L ≲g[b, h4 s] 1) (he : Ev (Echo p L)) (hs : 4 ≤ s) {A : Hy (Set X)} :
    Works b p A s s (fun u x => L x (u x)) where
  runs := {
    linear := .of_forall {
      add := fun _ _ => funext fun x => map_add (L x) _ _
      smul := fun a _ _ => funext fun x => map_smul (L x) a _
    }
    bound := fun hu => hu.h4_apply h hs
  }
  commute := by
    filter_upwards [he] with _ he u
    funext x
    simp only [scroll_apply, he x]
  support := .of_forall fun _ hu => support_in.mpr fun x hx => by
    rw [support_in.mp hu x hx, map_zero]

end

/-! ## Radius jets -/

theorem rj1_at0 {f : X → E} (hf : f 0 = 0) : rj1 f 0 = 0 :=
  Prod.ext hf (funext fun i => rpd_at_zero i f)

theorem rj2_at0 {f : X → E} (hf : f 0 = 0) : rj2 f 0 = 0 := by
  refine Prod.ext (rj1_at0 hf) ?_
  change rad (0 : X) ^ 2 • (WJ.j2 f 0).2 = 0
  rw [rad_zero, sq, zero_mul, zero_smul]

theorem echo_dir (p : ℕ) : Echo p (dir (n := 4)) :=
  fun _ => dir_smul (by positivity) _

variable {b : Budget}

theorem h4_dir (s : ℕ) : dir ≲g[b, h4 s] 1 := by
  apply GBound.cd_loc
  exact ((cdGauge_valid s).bound_const ((echo_dir 1).cd_mem (by decide)
    ⟨dir_zero, fun hx => contDiffAt_dir hx⟩)).mono b.base_le

variable {s : ℕ} {p : Hy ℕ} {A : Hy (Set X)}
variable [FiniteDimensional ℝ E] [DilationAPI]

theorem works_rj1 (ha : Ev (Boundary A)) (hs : 4 ≤ s) :
    Works b p A (s + 1) s (rj1 (E := E)) where
  runs := {
    linear := .of_forall (of_linear 1 (by omega) rj1_linear)
    bound := fun hu => (hu.h4_lower (Nat.le_succ _)).loc_prod
      (.loc_pi (hu.h4_rpd (by omega)))
  }
  commute := .of_forall (rj1_dilate (by positivity))
  support := filter_all _ => (¡ha).keeps rj1_linear.zero (fun _ => rj1_at0)
    (fun _ _ _ => rj1_congr)

theorem runs_rj1 (hs : 4 ≤ s) : Runs b (h4 (s+1)) (h4 s) (rj1 (E := E)) :=
  (works_rj1 (p := 0) (.of_forall .univ) hs).runs

variable [TorBoxAPI]

theorem works_rj2 (ha : Ev (Boundary A)) (hs : 4 ≤ s) :
    Works b p A (s + 2) s (rj2 (E := E)) where
  commute := .of_forall (rj2_dilate (by positivity))
  support := filter_all _ => (¡ha).keeps rj2_linear.zero (fun _ => rj2_at0)
    (fun _ _ _ => rj2_congr)
  runs := by
    refine ⟨.of_forall (of_linear 2 (by omega) rj2_linear), ?_⟩
    intro u a hu
    have h1 := (runs_rj1 hs).bound (hu.h4_lower (by omega))
    have h2 : Ev (IsCd 2 u) := hu.h4_isCd (k := 2) (by omega)
    have hv : (fun x i j => rpd i (rpd j u) x - dir x i • rpd j u x) ≲g[b, h4 s] a := by
      refine .loc_pi (fun i => .loc_pi fun j => ?_)
      have hj := hu.h4_rpd (by omega) j
      have hd : (fun x => dir x i) ≲g[b, h4 s] 1 :=
        (h4_dir s).loc_clm (.proj i)
      refine (hj.h4_rpd (by omega) i).h4_sub (g := fun x => dir x i • rpd j u x) ?_
      have hm := hd.h4_bilin (hj.h4_lower (by omega)) hs (.lsmul ℝ ℝ)
      simp only [one_mul] at hm
      exact hm
    exact (h1.loc_prod hv).congr (filter_all _ => (funext (rj2_eq ¡h2)).symm)

theorem runs_rj2 (hs : 4 ≤ s) : Runs b (h4 (s+2)) (h4 s) (rj2 (E := E)) :=
  (works_rj2 (p := 0) (.of_forall .univ) hs).runs

end PRS.Outward.Exact
end

section
namespace Ultra.GBound

open PRS.Outward.Exact Render Cyl Micro
open scoped FastInstances Render.ModuleShortcut

variable {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R b] {s : ℕ} {a : Hy ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [DilationAPI] {f : Hy (V 4 → E)}

include hr

theorem h4_rj1 (h : GBound R (h4 (s + 1)) f a) (hs : 4 ≤ s) :
    GBound R (h4 s) (rj1 f) a :=
  (runs_rj1 hs).pass h

theorem h4_rj2 [TorBoxAPI] (h : GBound R (h4 (s + 2)) f a) (hs : 4 ≤ s) :
    GBound R (h4 s) (rj2 f) a :=
  (runs_rj2 hs).pass h

end Ultra.GBound
end

/-!
# Gravity estimates in rooms

Part of the PRS exactness argument. Our `Health` assumption suffices
for levels with finite regularity (important during vacuum correction).
On it we can estimate coefficients of the gravitational operators, using
`Steep` (nonlinear composition at and near a field), and derive room
estimates, in particular for:

* the linearized Einstein density `gravLin`;
* divergence `divert`, also written explicitly to highlight that a variation
  of the metric there costs no derivative of the input;
* their combination through linearized Bianchi.

The loss budget will typically allow any polynomial loss; it contains
losses bounded at level one.
-/
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Cyl Micro EAlg WJ Matrix Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Optional finite-dimensionality shortcuts

For instance, when `FiniteDimensional` is frequently requested by a lemma
which also takes the normed space instances, these can reduce defeq costs.
Optional scope; use alongside FastInstances (use only with canonical
instances; as usual check signatures).
-/
namespace PRS.Outward.Exact.FDShortcut

open scoped FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

scoped instance (priority := 1002) : FiniteDimensional ℝ ℝ := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (E × F) := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (ι → E) := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (Matrix ι κ E) := by infer_instance
scoped instance (priority := 1002) : FiniteDimensional ℝ (E →L[ℝ] F) := by infer_instance

end PRS.Outward.Exact.FDShortcut
open scoped PRS.Outward.Exact.FDShortcut
open scoped Render.ModuleShortcut

attribute [local irreducible] GBound

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "lvl" => Budget.level 1

variable {b : Budget} {s : ℕ} {g g' : Hy Fabric}

namespace PRS.Outward.Exact

/-- Soundness of a value through its halo (including size, signature and
quantitative determinant at level-one budget). -/
def Sound (b : Budget) (x : Hy G) : Prop :=
  ∀ y : Hy G, Haze b y x →
    ‖y‖ ≲[lvl] 1 ∧ Ev (Sliced (mat y)) ∧ Gravity.Nondeg lvl y

namespace Sound

variable {x : Hy G}

theorem shift (h : Sound b x) {y : Hy G} (hy : Haze b y x) : Sound b y :=
  fun z hz => h z (hz.trans hy)

theorem bound (h : Sound b x) : ‖x‖ ≲[lvl] 1 :=
  (h _ (.refl _)).1

theorem sliced (h : Sound b x) : Ev (Sliced (mat x)) :=
  (h _ (.refl _)).2.1

theorem nondeg (h : Sound b x) : Gravity.Nondeg lvl x :=
  (h _ (.refl _)).2.2

theorem up (h : Sound b x) (hl : lvl ≤ b) : Gravity.Nondeg b x :=
  Budget.Bound.mono h.nondeg hl

end Sound

structure Health (b : Budget) (s : ℕ) (g : Hy Fabric) : Prop where
  level : lvl ≤ b
  cost : g ≲g[b, h4 s] 1
  sound {x : Hy X} : Ev (x ≠ 0) → Sound b (g x)

namespace Health

theorem good (h : Health b s g) : Ev (Good g) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.sound hx).sliced

theorem lower (h : Health b s g) {t : ℕ} (ht : t ≤ s) : Health b t g :=
  ⟨h.level, h.cost.h4_lower ht, h.sound⟩

theorem shift (h : Health b s g) (hs : 4 ≤ s) (hg : g' - g ≺₀g[b, h4 s] 1) :
    Health b s g' :=
  ⟨h.level, by simpa only [sub_add_cancel] using hg.bound.h4_add h.cost,
    fun hx => (h.sound hx).shift (hg.h4_eval hs _)⟩

end Health

/-! ## Formulas -/

def gamma (g : Fabric) : X → Mat 4 10 :=
  brew chr (rj1 g)

def dGamma (g h : Fabric) : X → Mat 4 10 :=
  fun x => brew (fderiv ℝ chr) (rj1 g) x (rj1 h x)

section

variable (g h t : Fabric)

theorem gravLin_eq :
    gravLin g h = fun x => brew (fderiv ℝ (ein 0)) (rj2 g) x (rj2 h x) := by
  funext x
  by_cases hx : x = 0
  · simp only [hx, gravLin, brew, puncture_at_zero, _root_.zero_apply]
  · simp only [gravLin, brew, puncture_eq _ hx]

theorem divertLin_eq :
    divertLin g h t = fun x => dGamma g h x *ᵥ t x := by
  funext x
  by_cases hx : x = 0
  · simp only [hx, divertLin, dGamma, brew, puncture_at_zero, _root_.zero_apply, zero_mulVec]
  · simp only [divertLin, dGamma, brew, puncture_eq _ hx]

theorem divert_eq :
    divert g t = fun x => gamma g x *ᵥ t x +
      (∑ i, q i *ᵥ rpd i t x) - (2 : ℝ) • ∑ i, dir x i • (q i *ᵥ t x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, gamma, brew]
  · simp only [divert, gamma, brew, puncture_eq _ hx]
    rfl

theorem divert_sub :
    divert g t - divert h t = fun x => (gamma g x - gamma h x) *ᵥ t x := by
  funext x
  rw [Pi.sub_apply, divert_eq, divert_eq, sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub, sub_mulVec]

end

/-! ## Matrix and jet helpers -/

end PRS.Outward.Exact

open PRS.Outward.Exact

variable {R : Hy ℝ → Hy ℝ → Prop} {a : Hy ℝ}

namespace Ultra.GBound

theorem h4_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [GRel R b] {f : Hy (X → ι → E)}
    (h : ∀ i, GBound R (h4 s) (fun x => f x i) a) :
    GBound R (h4 s) (fun x => ∑ i, f x i) a :=
  (h4_ev.sum (t := Finset.univ) (fun i _ => h i)).congr
    (.of_forall (funext fun _ => Finset.sum_apply ..))

variable [DilationAPI] [TorBoxAPI] [GRel R b] {c : Hy ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {M : Hy (X → Matrix ι κ ℝ)} {v : Hy (X → κ → ℝ)}

theorem h4_mv (h : GBound R (h4 s) M a) (hv : v ≲g[b, h4 s] c) (hs : 4 ≤ s) :
    GBound R (h4 s) (fun x => M x *ᵥ v x) (a * c) :=
  h.h4_bilin hv hs mulVecB

theorem h4_mv_right (h : M ≲g[b, h4 s] 1) (hv : GBound R (h4 s) v a) (hs : 4 ≤ s) :
    GBound R (h4 s) (fun x => M x *ᵥ v x) a := by
  simpa only [ContinuousLinearMap.flip_apply, mulVecB_apply, mul_one] using
    hv.h4_bilin h hs mulVecB.flip

end Ultra.GBound

namespace PRS.Outward.Exact

theorem Runs.diff {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [GRel R b] {p : Hy (Gauge E)} {q : Hy (Gauge F)} {L : Hy (E → F)} {x y : Hy E}
    (h : Runs b p q L) (hp : EvValid p) (hd : GBound R p (x - y) a) (hy : Ev (p.mem y)) :
    GBound R q (L x - L y) a := by
  refine (h.pass hd).congr ?_
  filter_upwards [h.linear, hp.ev, hd.mem, hy] with _ hl hp hd hy
  exact hl.sub hp (by simpa only [sub_add_cancel] using hp.add_mem hd hy) hy

/-! ## Steep compositions -/

namespace Health

variable [DilationAPI] [Gravity.UltraAPI]

theorem christ (h : Health b (s+1) g) (hs : 4 ≤ s) :
    Steep b s chr (rj1 g) := by
  have hc := h.cost.h4_rj1 hs
  refine ⟨hs, hc, fun x hx y hy => ?_⟩
  exact Gravity.UltraAPI.chr_all (hy.bound (hc.h4_eval hs x))
    (((h.sound hx).shift hy.fst).up h.level)

variable [TorBoxAPI]

theorem einstein (h : Health b (s+2) g) (hs : 4 ≤ s) :
    Steep b s (ein 0) (rj2 g) := by
  have hc := h.cost.h4_rj2 hs
  refine ⟨hs, hc, fun x hx y hy => ?_⟩
  exact Gravity.UltraAPI.ein_all (hy.bound (hc.h4_eval hs x))
    (((h.sound hx).shift hy.fst.fst).up h.level)

theorem gamma_bound (h : Health b (s+1) g) (hs : 4 ≤ s) :
    gamma g ≲g[b, h4 s] 1 :=
  (h.christ hs).bound

theorem gamma_shift (h : Health b (s+1) g) (hs : 4 ≤ s)
    (hd : g' - g ≺₀g[b, h4 (s+1)] 1) :
    gamma g' - gamma g ≺₀g[b, h4 s] 1 :=
  (h.christ hs).near ((runs_rj1 hs).diff h4_ev hd h.cost.mem)

theorem grav_bound (h : Health b (s+2) g) (hs : 4 ≤ s) :
    grav g ≲g[b, h4 s] 1 := by
  unfold grav
  exact (h.einstein hs).bound

theorem grav_shift (h : Health b (s+2) g) (hs : 4 ≤ s)
    (hd : g' - g ≺₀g[b, h4 (s+2)] 1) :
    grav g' - grav g ≺₀g[b, h4 s] 1 := by
  unfold grav
  exact (h.einstein hs).near ((runs_rj2 hs).diff h4_ev hd h.cost.mem)

/-! ## Linearized Einstein -/

theorem runs_gravLin (h : Health b (s+2) g) (hs : 4 ≤ s) :
    Runs b (h4 (s+2)) (h4 s) (gravLin g) where
  linear := .of_forall (of_linear 2 (by omega) (gravLin_linear _))
  bound hu := by
    simp only [gravLin_eq]
    exact (hu.h4_rj2 hs).h4_apply (h.einstein hs).grad.bound hs

theorem gravLin_shift (h : Health b (s+2) g) (hs : 4 ≤ s)
    (hd : g' - g ≺₀g[b, h4 (s+2)] 1) {u : Hy Fabric} (hu : u ≲g[b, h4 (s+2)] a) :
    gravLin g' u - gravLin g u ≺₀g[b, h4 s] a := by
  have hh := (h.einstein hs).grad.near ((runs_rj2 hs).diff h4_ev hd h.cost.mem)
  simp only [gravLin_eq]
  exact hh.h4_apply_left (hu.h4_rj2 hs) hs

variable {p : Hy ℕ} {A : Hy (Set X)}

theorem works_gravLin (h : Health b (s+2) g) (hs : 4 ≤ s)
    (he : Ev (Echo p g)) (ha : Ev (Boundary A)) :
    Works b p A (s+2) s (gravLin g) where
  runs := h.runs_gravLin hs
  commute := by
    filter_upwards [he] with _ he u
    rw [scroll, ← gravLin_dilate (by positivity)]
    exact congrArg (fun w => gravLin w _) (funext he).symm
  support := filter_all _ => (¡ha).keeps (gravLin_linear _).zero
    (fun _ _ => gravLin_at_zero ..)
    (fun _ _ _ => gravLin_congr .rfl)

/-! ## Divergence -/

theorem runs_divert (h : Health b (s+1) g) (hs : 4 ≤ s) :
    Runs b (h4 (s+1)) (h4 s) (divert g) where
  linear := .of_forall (of_linear 1 (by omega) (divert_linear _))
  bound {t a} ht := by
    have ht' := ht.h4_lower (Nat.le_succ _)
    have h1 : (fun x => ∑ i, q i *ᵥ rpd i t x) ≲g[b, h4 s] a :=
      .h4_sum fun i => (ht.h4_rpd (by omega) i).loc_clm (mulVecB (q i))
    have h2 : (fun x => ∑ i, dir x i • (q i *ᵥ t x)) ≲g[b, h4 s] a := by
      apply GBound.h4_sum
      intro i
      have hd : (fun x => dir x i) ≲g[b, h4 s] 1 := (h4_dir s).loc_clm (.proj i)
      have hi := hd.h4_bilin (ht'.loc_clm (mulVecB (q i))) hs (.lsmul ℝ ℝ)
      simp only [one_mul] at hi
      exact hi
    simp only [divert_eq]
    exact (((h.gamma_bound hs).h4_mv_right ht' hs).h4_add h1).h4_sub (h2.h4_smul (.const 2))

theorem divert_shift (h : Health b (s+1) g) (hs : 4 ≤ s)
    (hd : g' - g ≺₀g[b, h4 (s+1)] 1) {u : Hy Fabric} (hu : u ≲g[b, h4 s] a) :
    divert g' u - divert g u ≺₀g[b, h4 s] a := by
  simp only [divert_sub]
  simpa only [Pi.sub_apply, one_mul] using (h.gamma_shift hs hd).h4_mv hu hs

theorem works_divert (h : Health b (s+1) g) (hs : 4 ≤ s)
    (he : Ev (Echo p g)) (ha : Ev (Boundary A)) :
    Works b p A (s+1) s (divert g) where
  runs := h.runs_divert hs
  commute := by
    filter_upwards [he] with _ he u
    unfold scroll
    rw [← divert_dilate (by positivity)]
    exact congrArg (fun w => divert w _) (funext he).symm
  support := filter_all _ => (¡ha).keeps (divert_linear _).zero
    (fun _ _ => divert_at_zero ..)
    (fun _ _ _ => divert_congr .rfl)

theorem dGamma_bound [GRel R b] (h : Health b (s+1) g) (hs : 4 ≤ s)
    {u : Hy Fabric} (hu : GBound R (h4 (s+1)) u a) :
    GBound R (h4 s) (dGamma g u) a :=
  (hu.h4_rj1 hs).h4_apply (h.christ hs).grad.bound hs

/-- Linearized Bianchi controls divergence even for rough metrics, only
costing one derivative of the variation when the original residual is
regular. -/
theorem bianchi_bound [Gravity.API] [GRel R b]
    (h : Health b (s+1) g) (hs : 5 ≤ s)
    {u : Hy Fabric} (hr : GBound R (h4 s) (grav g) 1)
    (hu : u ≲g[b, h4 (s+1)] a) :
    GBound R (h4 s) (divert g (gravLin g u)) a := by
  have hs' : 4 ≤ s := by omega
  have hd : GBound R (h4 s) (divertLin g u (grav g)) a := by
    simp only [divertLin_eq]
    have hd := hr.h4_bilin (h.dGamma_bound hs' hu) hs' mulVecB.flip
    simp only [one_mul] at hd
    exact hd
  refine hd.h4_neg.congr ?_
  have hc : Ev (IsCd 3 g) := h.cost.h4_isCd (k := 3) (by omega)
  have hc' : Ev (IsCd 3 u) := hu.h4_isCd (k := 3) (by omega)
  exact filter_all _ => (eq_neg_of_add_eq_zero_left
    (Gravity.API.bianchi_lin ¡(h.good) ¡hc ¡hc')).symm

end Health

end PRS.Outward.Exact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
