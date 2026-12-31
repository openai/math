module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Mixing histories

`Grid` is a finite interpolation grid on a space of parameters;
`Grid.Reps` captures histories obtained by interpolation.
Suppose we had a serviceable family on an old grid, a polynomial
in the parameters at each (small) shadow frequency-variable b.
We perform the next step at nodes of a finer grid. We must show
that the new histories interpolate that step accurately for all
the parameters; in particular we shouldn't lose accuracy by
nonlinear mixing.

`Grid.Next.smooth_mix` and `Grid.Next.smooth_reps` give that accuracy:
e.g., if each new value y at nodes solves f(y)=0 to order n+1 in b,
then the mixed value solves to order n+1 too. The mechanism:

* The inputs are close to a fixed base (to order one), so
  nonlinear operations on old values truncate by Taylor. This gives
  polynomials of low enough degree to interpolate.
* The increment from old to new is of order n, so only hits the
  linear term at required accuracy, hence mixes accurately too.

Separately `logmix` mixes histories with weights polynomial in
the log of b.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK

set_option autoImplicit false

open Filter
open scoped Topology ContDiff

noncomputable section

/-- Canonical simplex grid with positive interpolation degree. -/
structure Grid (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] where
  deg : ℕ
  pos : 0 < deg

namespace Grid

open Taylor (IsPoly)

section

variable (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

instance : Inhabited (Grid P) := ⟨⟨1, Nat.one_pos⟩⟩

abbrev CI := Fin (Module.finrank ℝ P)

def coords : P ≃L[ℝ] (CI P → ℝ) :=
  (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv

end

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable (g : Grid P)

def Idx : Type := ↥(Taylor.through (CI P) g.deg)
  deriving Fintype, DecidableEq

def node (i : g.Idx) : P := (coords P).symm (Taylor.node i.1)
def wt (i : g.Idx) (p : P) : ℝ := Taylor.lagrange g.deg i.1 (coords P p)
instance : Zero g.Idx := ⟨⟨0, by simp⟩⟩

@[simp] lemma node_zero : g.node 0 = 0 := by
  change (coords P).symm (Taylor.node 0) = 0
  simp

set_option backward.isDefEq.respectTransparency.types false in
lemma wt_node (i j : g.Idx) : g.wt i (g.node j) = if i = j then 1 else 0 := by
  unfold wt node
  rw [ContinuousLinearEquiv.apply_symm_apply, Taylor.lagrange_node (Taylor.mem_through.mp j.2)]
  simp only [Subtype.val_inj]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma wt_poly (i : g.Idx) : IsPoly g.deg (fun x => g.wt i ((coords P).symm x)) := by
  simpa only [wt, ContinuousLinearEquiv.apply_symm_apply] using
    Taylor.isPoly_lagrange (Taylor.mem_through.mp i.2)

lemma wt_smooth (i : g.Idx) : ContDiff ℝ ∞ (g.wt i) :=
  (Taylor.isPoly_lagrange (Taylor.mem_through.mp i.2)).contDiff.comp (coords P).contDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma poly_interp {f : P → E} (hf : IsPoly g.deg (fun x => f ((coords P).symm x))) (p : P) :
    ∑ i, g.wt i p • f (g.node i) = f p := by
  have h := congrFun hf.interp_eq (coords P p)
  rw [ContinuousLinearEquiv.symm_apply_apply, Taylor.interp, ← Finset.sum_attach] at h
  exact h

lemma sum_wt (p : P) : ∑ i, g.wt i p = 1 := by
  simpa using g.poly_interp (f := fun _ => (1 : ℝ)) (IsPoly.const _) p

lemma sum_wt_node (p : P) : ∑ i, g.wt i p • g.node i = p := by
  refine g.poly_interp (f := id) ?_ p
  exact ((IsPoly.pi IsPoly.proj).clm (coords P).symm.toContinuousLinearMap).mono g.pos

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

def mix (x : g.Idx → M) (p : P) : M := ∑ i, g.wt i p • x i

lemma mix_poly (x : g.Idx → E) : IsPoly g.deg (fun t => g.mix x ((coords P).symm t)) :=
  IsPoly.sum fun i _ => (g.wt_poly i).smul_const _

@[simp] lemma mix_const (x : M) (p : P) : g.mix (fun _ => x) p = x := by
  rw [mix, ← Finset.sum_smul, g.sum_wt, one_smul]

@[simp] lemma mix_node (x : g.Idx → M) (i : g.Idx) : g.mix x (g.node i) = x i := by
  simp [mix, wt_node, ite_smul]

@[simp] lemma mix_zero (x : g.Idx → M) : g.mix x 0 = x 0 :=
  g.node_zero ▸ g.mix_node x 0

lemma mix_add (x y : g.Idx → M) (p : P) :
    g.mix (fun i => x i + y i) p = g.mix x p + g.mix y p := by
  simp only [mix, smul_add, Finset.sum_add_distrib]

lemma mix_sub (x y : g.Idx → M) (p : P) :
    g.mix (fun i => x i - y i) p = g.mix x p - g.mix y p := by
  simp only [mix, smul_sub, Finset.sum_sub_distrib]

lemma mix_apply {ι : Type*} (x : g.Idx → ι → M) (p : P) (j : ι) :
    g.mix x p j = g.mix (fun i => x i j) p := by
  simp only [mix, Finset.sum_apply, Pi.smul_apply]

lemma map_mix {H : Type*} [FunLike H M N] [LinearMapClass H ℝ M N]
    (L : H) (x : g.Idx → M) (p : P) :
    L (g.mix x p) = g.mix (fun i => L (x i)) p := by
  simp only [mix, map_sum, map_smul]

lemma mix_mix {g G : Grid P} (hle : g.deg ≤ G.deg) (x : g.Idx → M) (p : P) :
    G.mix (fun j => g.mix x (G.node j)) p = g.mix x p := by
  simp only [mix, Finset.smul_sum, ← smul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, G.poly_interp ((g.wt_poly i).mono hle)]

/-- `g.Next n G` means `G` is sufficiently fine to catch products of
final degree through `n+1` in `g`'s weight functions. -/
def Next (n : ℕ) (G : Grid P) : Prop := (n+1)*g.deg ≤ G.deg

lemma exists_next (n : ℕ) : ∃ G, g.Next n G :=
  ⟨⟨_, Nat.mul_pos (Nat.succ_pos _) g.pos⟩, le_rfl⟩

variable {n : ℕ}

lemma weak_mix (x : g.Idx → ℝ → E) (hx : ∀ i, Weak n (x i)) (p : P) :
    Weak n (fun b => g.mix (fun i => x i b) p) :=
  Weak.sum fun i _ => (hx i).const_smul _

variable {g} {G : Grid P}

lemma Next.deg_le (hs : g.Next n G) : g.deg ≤ G.deg :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hs

variable [FiniteDimensional ℝ E]

/-- Mixing a smooth function of an old history. -/
lemma Next.mix_old {f : E → F} {z : E} {x : g.Idx → ℝ → E}
    (hs : g.Next n G) (hf : ContDiffAt ℝ ∞ f z)
    (hx : ∀ i, Weak 1 (fun b => x i b - z)) (p : P) :
    Weak (n+1) (fun b =>
      f (g.mix (fun i => x i b) p) -
      G.mix (fun j => f (g.mix (fun i => x i b) (G.node j))) p) := by
  let F₀ t := f ((coords E).symm t + z)
  let T := Taylor.cut (n+1) F₀
  have hF : ContDiffAt ℝ ((n+1:ℕ):ℕ∞ω) F₀ 0 := by
    apply ContDiffAt.of_le (n := ∞) _ (WithTop.coe_le_coe.mpr le_top)
    exact ContDiffAt.comp (g := f) (f := fun t => (coords E).symm t + z) _
      (by simpa) ((coords E).symm.contDiff.contDiffAt.add contDiffAt_const)
  let t b p := coords E (g.mix (fun i => x i b) p - z)
  have wt (q : P) : Weak 1 (fun b => t b q) := by
    apply Weak.clm (L := (coords E).toContinuousLinearMap)
    simpa only [mix_sub, mix_const] using g.weak_mix _ hx q
  have approx (q : P) : Weak (n+1) (fun b =>
      f (g.mix (fun i => x i b) q) - T (t b q)) := by
    have h := (Taylor.isLittleO_sub_cut hF).isBigO.comp_tendsto (wt q).tendsto
    have w : Weak ((n+1)*1) (fun b => (F₀ - T) (t b q)) :=
      ((wt q).norm.pow _).of_isBigO h
    simpa [F₀, t] using w
  refine ((approx p).sub (G.weak_mix _ (fun j => approx (G.node j)) p)).congr' fun b => ?_
  have poly : IsPoly G.deg (fun u => T (t b ((coords P).symm u))) :=
    (Taylor.isPoly_cut.comp (((g.mix_poly _).sub (IsPoly.const _)).clm
      (coords E).toContinuousLinearMap)).mono hs
  have eq : G.mix (fun j => T (t b (G.node j))) p = T (t b p) :=
    G.poly_interp (f := fun p => T (t b p)) poly p
  rw [mix_sub, eq, sub_sub_sub_cancel_right]

/-- Mixing a smooth function to one order better than the input precision. -/
lemma Next.smooth_mix {f : E → F} {z : E} {x : g.Idx → ℝ → E} {y : G.Idx → ℝ → E}
    (hs : g.Next n G) (hn : 1 ≤ n) (hf : ContDiffAt ℝ ∞ f z)
    (hx : ∀ i, Weak 1 (fun b => x i b - z))
    (hy : ∀ j, Weak n (fun b => y j b - g.mix (fun i => x i b) (G.node j)))
    (p : P) :
    Weak (n+1) (fun b =>
      f (G.mix (fun j => y j b) p) - G.mix (fun j => f (y j b)) p) := by
  let X q b := g.mix (fun i => x i b) q
  let Y q b := G.mix (fun j => y j b) q
  have y_node j b : Y (G.node j) b = y j b := G.mix_node ..
  have x_mix b : G.mix (fun j => X (G.node j) b) p = X p b := mix_mix hs.deg_le ..
  have shift (q : P) : Weak (n+1) (fun b =>
      f (Y q b) - f (X q b) - fderiv ℝ f z (Y q b - X q b)) := by
    have wdiff : Weak n (fun b => Y q b - X q b) := by
      simpa only [mix_sub, mix_mix hs.deg_le] using G.weak_mix _ hy q
    have wx : Weak 1 (fun b => X q b - z) := by
      simpa only [mix_sub, mix_const] using g.weak_mix _ hx q
    exact wdiff.comp_sub_remainder hf
      (by simpa only [sub_add_sub_cancel] using (wdiff.mono hn).add wx) wx
  have old : Weak (n+1) (fun b =>
      f (X p b) - G.mix (fun j => f (X (G.node j) b)) p) := hs.mix_old hf hx p
  refine (((shift p).sub (G.weak_mix _ (fun j => shift (G.node j)) p)).add old).congr' fun b => ?_
  simp only [y_node]
  rw [mix_sub, mix_sub, ← map_mix, mix_sub, x_mix]
  unfold Y
  abel

end Grid

namespace Grid

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
variable {g G : Grid P}

/-- Represented on the grid (reproduced by interpolating node values). -/
def Reps (g : Grid P) (x : P → M) : Prop :=
  ∀ p, g.mix (fun i => x (g.node i)) p = x p

lemma reps_mix (x : g.Idx → M) : g.Reps (g.mix x) :=
  fun p => mix_mix le_rfl x p

namespace Reps

variable {x y : P → M}

lemma congr (hx : g.Reps x) (h : ∀ p, x p = y p) : g.Reps y := funext h ▸ hx

lemma mono (hx : g.Reps x) (hle : g.deg ≤ G.deg) : G.Reps x := by
  intro p
  simpa only [hx _] using mix_mix hle (fun i => x (g.node i)) p

lemma const (m : M) : g.Reps (fun _ => m) := g.mix_const m

lemma id : g.Reps (fun p => p) := g.sum_wt_node

lemma map {H : Type*} [FunLike H M N] [LinearMapClass H ℝ M N] (hx : g.Reps x) (L : H) :
    g.Reps (fun p => L (x p)) :=
  fun p => by rw [← map_mix, hx]

lemma add (hx : g.Reps x) (hy : g.Reps y) : g.Reps (fun p => x p + y p) :=
  fun p => by rw [mix_add, hx, hy]

lemma sub (hx : g.Reps x) (hy : g.Reps y) : g.Reps (fun p => x p - y p) :=
  fun p => by rw [mix_sub, hx, hy]

lemma apply {ι : Type*} {x : P → ι → M} (hx : g.Reps x) (i : ι) :
    g.Reps (fun p => x p i) := hx.map (LinearMap.proj i)

lemma pi {ι : Type*} {x : P → ι → M} (hx : ∀ i, g.Reps (fun p => x p i)) : g.Reps x :=
  fun p => funext fun i => by rw [mix_apply, hx]

lemma prodMk (hx : g.Reps x) {y : P → N} (hy : g.Reps y) : g.Reps (fun p => (x p, y p)) :=
  ((hx.map (LinearMap.inl ℝ M N)).add (hy.map (LinearMap.inr ℝ M N))).congr
    fun _ => Prod.ext (add_zero _) (zero_add _)

end Reps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Next.smooth_reps {n : ℕ} [FiniteDimensional ℝ E]
    {f : E → F} {z : E} {x y : P → ℝ → E}
    (hs : g.Next n G) (hn : 1 ≤ n) (hf : ContDiffAt ℝ ∞ f z)
    (hx : g.Reps x) (hy : G.Reps y)
    (hx' : ∀ i, Weak 1 (fun b => x (g.node i) b - z))
    (hy' : ∀ j, Weak n (fun b => y (G.node j) b - x (G.node j) b))
    (p : P) :
    Weak (n+1) (fun b => f (y p b) - G.mix (fun j => f (y (G.node j) b)) p) := by
  have h (j : G.Idx) : Weak n (fun b =>
      y (G.node j) b - g.mix (fun i => x (g.node i) b) (G.node j)) := by
    simp only [hx.apply _ _]
    exact hy' j
  simpa only [hy.apply _ _] using hs.smooth_mix hn hf hx' h p

end Grid

/-! ## Mixing in log -/

variable {d : ℕ}
variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

def pmix (x : Fin (d+1) → M) (r : ℝ) : M :=
  ∑ i, P1.pw d i.val r • x i

def logmix (x : Fin (d+1) → ℝ → M) (b : ℝ) : M :=
  pmix (fun i => x i b) (Real.log b)

lemma pmix_poly (x : Fin (d+1) → M) : P1 d (pmix x) :=
  P1.sum fun i _ => (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)).smul_const _

lemma pmix_eq {x : ℝ → M} (hx : P1 d x) (r : ℝ) :
    pmix (fun i : Fin (d+1) => x i.val) r = x r :=
  (Fin.sum_univ_eq_sum_range (fun i => P1.pw d i r • x i) _).trans (hx.interp r).symm

lemma pmix_const (x : M) (r : ℝ) : pmix (d := d) (fun _ => x) r = x :=
  pmix_eq (P1.const x) r

lemma pmix_node (x : Fin (d+1) → M) (i : Fin (d+1)) : pmix x i.val = x i := by
  simp [pmix, P1.pw_nat _ (Nat.lt_succ_iff.mp i.isLt), Fin.val_inj, ite_smul]

lemma pmix_add (x y : Fin (d+1) → M) (r : ℝ) :
    pmix (fun i => x i + y i) r = pmix x r + pmix y r := by
  simp only [pmix, smul_add, Finset.sum_add_distrib]

lemma pmix_sub (x y : Fin (d+1) → M) (r : ℝ) :
    pmix (fun i => x i - y i) r = pmix x r - pmix y r := by
  simp only [pmix, smul_sub, Finset.sum_sub_distrib]

lemma map_pmix {H : Type*} [FunLike H M N] [LinearMapClass H ℝ M N]
    (L : H) (x : Fin (d+1) → M) (r : ℝ) :
    L (pmix x r) = pmix (fun i => L (x i)) r := by
  simp only [pmix, map_sum, map_smul]

lemma pmix_apply {ι : Type*} (x : Fin (d+1) → ι → M) (r : ℝ) (j : ι) :
    pmix x r j = pmix (fun i => x i j) r :=
  map_pmix (LinearMap.proj j) x r

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma trace_logmix {x c : Fin (d+1) → ℝ → E} (hx : ∀ i, Trace n (x i) (c i)) :
    Trace n (logmix x) (fun r => pmix (fun i => c i r) r) := by
  rw [← Nat.zero_add n]
  unfold logmix pmix
  refine Trace.sum fun i _ => Trace.smul ?_ (hx i)
  simpa using Trace.monomial 0 (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt))

lemma weak_logmix {x : Fin (d+1) → ℝ → E} (hx : ∀ i, Weak n (x i)) :
    Weak n (logmix x) := by
  rw [← Nat.zero_add n]
  unfold logmix pmix
  exact Weak.sum fun i _ => (P1.pw_poly (Nat.lt_succ_iff.mp i.isLt)).weak_log.smul (hx i)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK
