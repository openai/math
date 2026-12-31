module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Parameter estimates with small symplectic viscosity

This file proves a Hilbert-space evolution lemma for a positive potential.
A constant skew-adjoint operator, possibly badly degenerate, multiplies the
time derivative. We add a little viscosity, but show estimates independent of it,
losing one time derivative on the source. We allow differentiation to all
fixed orders in a rescaled time and in parameters provided the coefficients
vary slowly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section

open Ultra Filter Topology
open scoped ContDiff InnerProductSpace
open scoped FastInstances

open ContinuousLinearMap

/-! ## Jets with varying target spaces -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def dir (v : X) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x : X) : Y := fderiv ℝ f x v

section Jets
variable {E F G : Hy Type}
 [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
 [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
 [∀ [UIdx], NormedAddCommGroup G] [∀ [UIdx], NormedSpace ℝ G]

structure DJ (b : Budget) (k : ℕ) (a : Hy ℝ) (f : Family (X → E)) (x : Hy X) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ f x)
  cost : jnorm k f x ≲[b] a

namespace DJ

variable {b : Budget} {k : ℕ} {a c : Hy ℝ} {f g : Family (X → E)} {x : Hy X}

theorem mono (h : DJ b k a f x) (hac : a ≲[b] c) : DJ b k c f x :=
  ⟨h.cd, h.cost.trans hac⟩

theorem reg (h : DJ b k a f x) : Ev (ContDiffAt ℝ k f x) :=
  h.cd.mono fun hx => hx.of_le (WithTop.coe_le_coe.mpr le_top)

theorem via (hs : Ev (ContDiffAt ℝ ∞ f x)) {p : Hy ℝ}
    (he : Ev (jnorm k f x ≤ p)) (hp : p ≲[b] a) : DJ b k a f x := by
  have hn : Ev (0 ≤ jnorm k f x) := .of_forall (jnorm_nonneg ..)
  exact ⟨hs, by aprice [hp, he, hn]⟩

theorem lower (h : DJ b (k+1) a f x) : DJ b k a f x :=
  via h.cd (.of_forall (jnorm_mono k.le_succ)) h.cost

theorem value (h : DJ b k a f x) : ‖f x‖ ≲[b] a := by
  have e : Ev (‖f x‖ ≤ jnorm k f x) := .of_forall (norm_le_jnorm ..)
  aprice [h.cost, e]

theorem order_zero (hs : Ev (ContDiffAt ℝ ∞ f x)) (hc : ‖f x‖ ≲[b] a) :
    DJ b 0 a f x :=
  via hs (.of_forall jnorm_zero.le) hc

theorem congr (h : DJ b k a f x) (he : Ev (g =ᶠ[𝓝 x] f)) : DJ b k a g x :=
  via ((h.cd.and he).mono fun hh => hh.1.congr_of_eventuallyEq hh.2)
    (he.mono fun hh => (jnorm_congr hh).le) h.cost

theorem const {v : Family E} (h : ‖v‖ ≲[b] a) : DJ b k a (fun _ => v) x :=
  via (.of_forall contDiffAt_const) (.of_forall (jnorm_const ..).le) h

theorem add (hf : DJ b k a f x) (hg : DJ b k a g x) :
    DJ b k a (fun p => f p + g p) x :=
  via ((hf.cd.and hg.cd).mono fun h => h.1.add h.2)
    ((hf.reg.and hg.reg).mono fun h => jnorm_add h.1 h.2) (by aprice [hf.cost, hg.cost])

theorem neg (hf : DJ b k a f x) : DJ b k a (fun p => -f p) x :=
  via (hf.cd.mono fun h => h.neg) (.of_forall jnorm_neg.le) hf.cost

theorem sub (hf : DJ b k a f x) (hg : DJ b k a g x) :
    DJ b k a (fun p => f p - g p) x :=
  via ((hf.cd.and hg.cd).mono fun h => h.1.sub h.2)
    ((hf.reg.and hg.reg).mono fun h => jnorm_sub h.1 h.2) (by aprice [hf.cost, hg.cost])

theorem scale (hf : DJ b k a f x) (r : Hy ℝ) (h : r*a ≲[b] c) :
    DJ b k c (fun p => r • f p) x :=
  via (hf.cd.mono fun h => contDiffAt_const.smul h)
    (hf.reg.mono fun h => (jnorm_const_smul r h).le) (by aprice [hf.cost, h])

theorem pair {g : Family (X → F)} (hf : DJ b k a f x) (hg : DJ b k a g x) :
    DJ b k a (fun p => (f p, g p)) x :=
  via ((hf.cd.and hg.cd).mono fun h => h.1.prodMk h.2)
    ((hf.reg.and hg.reg).mono fun h => (jnorm_prodMk h.1 h.2).le) (by aprice [hf.cost, hg.cost])

theorem map (hf : DJ b k a f x) (L : Family (E →L[ℝ] F)) (h : ‖L‖ ≲[b] 1) :
    DJ b k a (fun p => L (f p)) x :=
  via (hf.cd.mono fun h => contDiffAt_const.clm_apply h)
    (hf.reg.mono fun h => jnorm_clm_comp L h) (by aprice [hf.cost, h])

omit [∀ [UIdx], NormedSpace ℝ E] in
theorem norm_rate {w : Family E} (h : Ev (‖w‖ ≤ 1)) : ‖w‖ ≲[b] 1 := by aprice [h]

theorem fst {f : Family (X → E × F)} (hf : DJ b k a f x) :
    DJ b k a (fun p => (f p).1) x :=
  hf.map (.fst ..) <| norm_rate (.of_forall (opNorm_le_bound _ (by norm_num)
    fun v => (norm_fst_le v).trans (one_mul _).ge))

theorem snd {f : Family (X → E × F)} (hf : DJ b k a f x) :
    DJ b k a (fun p => (f p).2) x :=
  hf.map (.snd ..) <| norm_rate (.of_forall (opNorm_le_bound _ (by norm_num)
    fun v => (norm_snd_le v).trans (one_mul _).ge))

theorem act {L : Family (X → E →L[ℝ] F)} {d : Hy ℝ}
    (hL : DJ b k c L x) (hf : DJ b k a f x) (hc : c*a ≲[b] d) :
    DJ b k d (fun p => L p (f p)) x :=
  via ((hL.cd.and hf.cd).mono fun h => h.1.clm_apply h.2)
    ((hL.reg.and hf.reg).mono fun h => jnorm_clm_apply h.1 h.2)
    (by aprice [hf.cost, hL.cost, hc])

theorem app {L : Family (X → E →L[ℝ] F)}
    (hL : DJ b k 1 L x) (hf : DJ b k a f x) :
    DJ b k a (fun p => L p (f p)) x :=
  hL.act hf (by aprice [])

theorem comp {L : Family (X → F →L[ℝ] G)} {M : Family (X → E →L[ℝ] F)}
    {d : Hy ℝ} (hL : DJ b k c L x) (hM : DJ b k a M x) (hc : c*a ≲[b] d) :
    DJ b k d (fun p => L p ∘L M p) x :=
  (hL.map (compL ℝ E F G) (by
    have hn : Ev (‖compL ℝ E F G‖ ≤ 1) := .of_forall (norm_compL_le ..)
    aprice [hn])).act hM hc

theorem der (hf : DJ b (k+1) a f x) : DJ b k a (fderiv ℝ f) x :=
  via (hf.cd.mono fun h => h.fderiv_right (by simp)) (.of_forall jnorm_fderiv_le) hf.cost

theorem column {L : Family (X → E →L[ℝ] F)} {v : Family E} (hL : DJ b k a L x)
    (hv : Ev (‖v‖ ≤ 1)) : DJ b k a (fun p => L p v) x :=
  hL.act (.const (norm_rate hv)) (by aprice [])

theorem direction (hf : DJ b (k+1) a f x) {v : Hy X} (hv : Ev (‖v‖ ≤ 1)) :
    DJ b k a (dir v f) x :=
  hf.der.column hv

theorem succ (hs : Ev (ContDiffAt ℝ ∞ f x)) (hc : ‖f x‖ ≲[b] a)
    (hd : DJ b k a (fderiv ℝ f) x) : DJ b (k+1) a f x :=
  via hs (.of_forall jnorm_succ'.le) (by aprice [hc, hd.cost])

theorem of_dirs (hs : Ev (ContDiffAt ℝ ∞ f x)) (hc : ‖f x‖ ≲[b] a)
    (hd : ∀ v : Hy X, Ev (‖v‖ ≤ 1) → DJ b k a (dir v f) x) : DJ b (k+1) a f x := by
  apply succ hs hc
  have hs' : Ev (ContDiffAt ℝ ∞ (fderiv ℝ f) x) :=
    hs.mono fun h => h.fderiv_right (by simp)
  obtain ⟨C, hc, _, hC⟩ := b.uniform (fun v => ‖v‖ ≤ 1)
    (fun v => jnorm k (dir v f) x) (fun _ => a) (fun v hv => (hd v hv).cost)
  refine ⟨hs', b.of_at hc ?_⟩
  filter_upwards [hC, hs'] with i h hs
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  apply jnorm_clm_le_of_unit (hs.of_le (WithTop.coe_le_coe.mpr le_top))
  exact fun v hv => (le_abs_self _).trans (h v hv)

end DJ

section
variable {Y Z W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : X → Y} {x : X} (v : X)

theorem dir_congr (h : f =ᶠ[𝓝 x] g) : dir v f x = dir v g x := by
  rw [dir, dir, h.fderiv_eq]

theorem dir_const (x : X) (y : Y) : dir v (fun _ => y) x = 0 := by simp [dir]

theorem dir_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir v (fun p => f p + g p) x = dir v f x + dir v g x := by
  rw [dir, fderiv_fun_add hf hg]
  rfl

theorem dir_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir v (fun p => f p - g p) x = dir v f x - dir v g x := by
  rw [dir, fderiv_fun_sub hf hg]
  rfl

theorem dir_scale (hf : DifferentiableAt ℝ f x) (r : ℝ) :
    dir v (fun p => r • f p) x = r • dir v f x := by
  rw [dir, fderiv_fun_const_smul hf]
  rfl

theorem dir_map (hf : DifferentiableAt ℝ f x) (L : Y →L[ℝ] Z) :
    dir v (fun p => L (f p)) x = L (dir v f x) := by
  change dir v (L ∘ f) x = _
  rw [dir, fderiv_comp x L.differentiableAt hf, L.fderiv]
  rfl

theorem dir_app {L : X → Y →L[ℝ] Z}
    (hL : DifferentiableAt ℝ L x) (hf : DifferentiableAt ℝ f x) :
    dir v (fun p => L p (f p)) x = L x (dir v f x) + dir v L x (f x) := by
  rw [dir, fderiv_clm_apply hL hf]
  rfl

theorem dir_comp {L : X → Z →L[ℝ] W} {M : X → Y →L[ℝ] Z}
    (hL : DifferentiableAt ℝ L x) (hM : DifferentiableAt ℝ M x) :
    dir v (fun p => L p ∘L M p) x = L x ∘L dir v M x + dir v L x ∘L M x := by
  rw [dir, fderiv_clm_comp hL hM]
  rfl

theorem dir_inverse {L : X → Y →L[ℝ] Y} [CompleteSpace Y]
    (hL : DifferentiableAt ℝ L x) (hi : (L x).IsInvertible) :
    dir v (fun p => (L p).inverse) x =
    -((L x).inverse ∘L (dir v L x ∘L (L x).inverse)) := by
  have hd : DifferentiableAt ℝ (fun p => (L p).inverse) x :=
    (hi.contDiffAt_map_inverse.differentiableAt one_ne_zero).comp x hL
  have hi' : ∀ᶠ p in 𝓝 x, (L p).IsInvertible :=
    hL.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have e := dir_congr v (hi'.mono fun p hp => hp.self_comp_inverse)
  rw [dir_const, dir_comp _ hL hd] at e
  have e' := congrArg ((L x).inverse ∘L ·) (eq_neg_of_add_eq_zero_left e)
  rw [← comp_assoc, hi.inverse_comp_self, id_comp, comp_neg] at e'
  exact e'

theorem diffSm (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by simp)

theorem dir_cd (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (dir v f) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem dir_comm (w : X) (hf : ContDiffAt ℝ ∞ f x) :
    dir v (dir w f) x = dir w (dir v f) x := by
  have e (v w : X) : dir v (dir w f) x = dir v (fderiv ℝ f) x w :=
    dir_map v (diffSm (hf.fderiv_right (by simp))) (apply ℝ _ w)
  rw [e, e]
  exact hf.isSymmSndFDerivAt (by simp) v w

end

/-- Unit cost; all nonconstant orders cost the scale δ. -/
structure Slow (b : Budget) (δ : Hy ℝ) (f : Family (X → E)) (x : Hy X) : Prop where
  jet (k : ℕ) : DJ b k 1 f x
  d (k : ℕ) {v : Hy X} (hv : Ev (‖v‖ ≤ 1)) : DJ b k δ (dir v f) x

namespace Slow

variable {b : Budget} {δ : Hy ℝ} {f g : Family (X → E)} {x : Hy X}

theorem near (h : Slow b δ f x) : Ev (∀ᶠ p in 𝓝 x, DifferentiableAt ℝ f p) :=
  (h.jet 1).reg.mono fun h => (h.eventually (by simp)).mono fun _ hp =>
    hp.differentiableAt (by simp)

theorem make (hs : Ev (ContDiffAt ℝ ∞ f x)) (hc : ‖f x‖ ≲[b] 1) (hδ : δ ≲[b] 1)
    (hd : ∀ k, jnorm k (fderiv ℝ f) x ≲[b] δ) : Slow b δ f x := by
  have h k : DJ b k δ (fderiv ℝ f) x := ⟨hs.mono fun hx => hx.fderiv_right (by simp), hd k⟩
  exact ⟨fun K => (DJ.succ hs hc ((h K).mono hδ)).lower,
    fun k _ hv => (h k).column hv⟩

theorem const {v : Family E} (hc : ‖v‖ ≲[b] 1) : Slow b δ (fun _ => v) x := by
  refine ⟨fun _ => .const hc, fun k w _ => ?_⟩
  have z : ‖(0 : E)‖ ≲[b] δ := by simp only [norm_zero]; aprice []
  exact (DJ.const z).congr (.of_forall (.of_forall fun p => dir_const _ p v))

theorem add (hf : Slow b δ f x) (hg : Slow b δ g x) :
    Slow b δ (fun p => f p + g p) x where
  jet k := (hf.jet k).add (hg.jet k)
  d k _ hv := ((hf.d k hv).add (hg.d k hv)).congr
    ((hf.near.and hg.near).mono fun h => (h.1.and h.2).mono fun _ hp => dir_add _ hp.1 hp.2)

theorem sub (hf : Slow b δ f x) (hg : Slow b δ g x) :
    Slow b δ (fun p => f p - g p) x where
  jet k := (hf.jet k).sub (hg.jet k)
  d k _ hv := ((hf.d k hv).sub (hg.d k hv)).congr
    ((hf.near.and hg.near).mono fun h => (h.1.and h.2).mono fun _ hp => dir_sub _ hp.1 hp.2)

theorem scale (hf : Slow b δ f x) {a : Hy ℝ} (ha : a ≲[b] 1) :
    Slow b δ (fun p => a • f p) x where
  jet k := (hf.jet k).scale a (by aprice [ha])
  d k _ hv := ((hf.d k hv).scale a (by aprice [ha])).congr
    (hf.near.mono fun h => h.mono fun _ hp => dir_scale _ hp a)

theorem map (hf : Slow b δ f x) (L : Family (E →L[ℝ] F)) (hL : ‖L‖ ≲[b] 1) :
    Slow b δ (fun p => L (f p)) x where
  jet k := (hf.jet k).map L hL
  d k _ hv := ((hf.d k hv).map L hL).congr
    (hf.near.mono fun h => h.mono fun _ hp => dir_map _ hp L)

theorem fst {f : Family (X → E × F)} (hf : Slow b δ f x) :
    Slow b δ (fun p => (f p).1) x :=
  hf.map (.fst ..) <| DJ.norm_rate (.of_forall (opNorm_le_bound _ (by norm_num)
    fun v => (norm_fst_le v).trans (one_mul _).ge))

theorem snd {f : Family (X → E × F)} (hf : Slow b δ f x) :
    Slow b δ (fun p => (f p).2) x :=
  hf.map (.snd ..) <| DJ.norm_rate (.of_forall (opNorm_le_bound _ (by norm_num)
    fun v => (norm_snd_le v).trans (one_mul _).ge))

theorem comp {L : Family (X → F →L[ℝ] G)} {M : Family (X → E →L[ℝ] F)}
    (hL : Slow b δ L x) (hM : Slow b δ M x) :
    Slow b δ (fun p => L p ∘L M p) x where
  jet k := (hL.jet k).comp (hM.jet k) (by aprice [])
  d k _ hv := (((hL.jet k).comp (hM.d k hv) (by aprice [])).add
    ((hL.d k hv).comp (hM.jet k) (by aprice []))).congr
      ((hL.near.and hM.near).mono fun h => (h.1.and h.2).mono fun _ hp => dir_comp _ hp.1 hp.2)

theorem inverse [∀ [UIdx], CompleteSpace E] {L : Family (X → E →L[ℝ] E)}
    (hL : Slow b δ L x) (hδ : δ ≲[b] 1) (hi : Ev ((L x).IsInvertible))
    (hc : ‖(L x).inverse‖ ≲[b] 1) : Slow b δ (fun p => (L p).inverse) x := by
  let M : Family (X → E →L[ℝ] E) := fun p => (L p).inverse
  have hs : Ev (ContDiffAt ℝ ∞ M x) :=
    (hi.and (hL.jet 0).cd).mono fun h => h.1.contDiffAt_map_inverse.comp x h.2
  have step k (m : DJ b k 1 M x) (v : Hy X) (hv : Ev (‖v‖ ≤ 1)) :
      DJ b k δ (dir v M) x := by
    refine (m.comp ((hL.d k hv).comp m (show δ*1 ≲[b] δ by aprice []))
      (by aprice [])).neg.congr ?_
    filter_upwards [hL.near, hi] with i hd hi
    have hv : ∀ᶠ p in 𝓝 x, (L p).IsInvertible :=
      hd.self_of_nhds.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
    exact (hd.and hv).mono fun _ h => dir_inverse _ h.1 h.2
  have main k : DJ b k 1 M x := by
    induction k with
    | zero => exact .order_zero hs hc
    | succ k ih => exact .of_dirs hs hc fun v hv => (step k ih v hv).mono hδ
  exact ⟨main, fun k v hv => step k (main k) v hv⟩

end Slow
end Jets

/-! ## The commutation argument

Take parameters (s, θ); dot is derivative in s. A slab of size O(1/r) in s.
Consider

  H ẇ + B w = g

with H coercive, symmetric; |Ḣ| ≤ CrH; B ≥ -CrH; both operators with
all nonconstant derivatives costing r (up to the budget). Solutions zero
at early times. Bound w by g/r in all jets.

Induct. Differentiating in time produces another such equation, with
B ← B + Ḣ. This gives one extra time derivative, and now we can also
differentiate in a parameter.
-/

open Set

def zone (r : ℝ) : Set (ℝ × X) :=
  {p | |r * p.1| < 99.8 ∧ ‖p.2‖ < 10}

def start (r : ℝ) : ℝ := -93 / r

def early (r : ℝ) (p : ℝ × X) : Prop := r * p.1 < -92

omit [NormedSpace ℝ X] in
theorem open_zone (r : ℝ) : IsOpen (zone (X := X) r) := by
  change IsOpen ({p : ℝ × X | |r * p.1| < 99.8} ∩ {p | ‖p.2‖ < 10})
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

omit [NormedSpace ℝ X] in
theorem near_early {r : ℝ} {p : ℝ × X} (h : early r p) : ∀ᶠ q in 𝓝 p, early r q :=
  (continuous_const.mul continuous_fst).continuousAt.eventually (gt_mem_nhds h)

theorem start_val {r : ℝ} (hr : 0 < r) : r * start r = -93 := by
  unfold start; field_simp

omit [NormedSpace ℝ X] in
theorem zone_along {r s t : ℝ} (hr : 0 < r) {x : X} (hp : (s,x) ∈ zone r)
    (ht : t ∈ uIcc (start r) s) : (t,x) ∈ zone r := by
  refine ⟨?_, hp.2⟩
  have hs : |r*s| < 99.8 := hp.1
  change |r*t| < 99.8
  rw [abs_lt] at hs ⊢
  rcases mem_uIcc.mp ht with h | h <;>
    constructor <;> linarith [mul_le_mul_of_nonneg_left h.1 hr.le,
      mul_le_mul_of_nonneg_left h.2 hr.le, start_val hr]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem early_along {r s t : ℝ} (hr : 0 < r) {x : X} (hs : early r (s,x))
    (ht : t ∈ uIcc (start r) s) : early r (t,x) := by
  change r*s < -92 at hs
  change r*t < -92
  rcases mem_uIcc.mp ht with h | h <;>
    linarith [mul_le_mul_of_nonneg_left h.2 hr.le, start_val hr]

section
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure Weight (r K : ℝ) (H : ℝ × X → Y →L[ℝ] Y) : Prop where
  pos : 0 < r
  cost : 0 < K
  cd (p) : p ∈ zone r → ContDiffAt ℝ ∞ H p
  sym (p) : p ∈ zone r → ∀ y z, ⟪H p y, z⟫_ℝ = ⟪H p z, y⟫_ℝ
  strong (p) : p ∈ zone r → ∀ y, ‖y‖^2 ≤ K * ⟪H p y, y⟫_ℝ
  slow (p) : p ∈ zone r → ∀ y,
    |⟪dir (1,0) H p y, y⟫_ℝ| ≤ r * K * ⟪H p y, y⟫_ℝ

structure Law (r C : ℝ) (H B : ℝ × X → Y →L[ℝ] Y) (w g : ℝ × X → Y) : Prop where
  cost : 0 ≤ C
  cdB (p) : p ∈ zone r → ContDiffAt ℝ ∞ B p
  energy (p) : p ∈ zone r → ∀ y, -⟪B p y, y⟫_ℝ ≤ r * C * ⟪H p y, y⟫_ℝ
  cd (p) : p ∈ zone r → ContDiffAt ℝ ∞ w p
  zero (p) : p ∈ zone r → early r p → w p = 0
  eqn (p) : p ∈ zone r → H p (dir (1,0) w p) + B p (w p) = g p

namespace Law

variable {r K C : ℝ} {H B : ℝ × X → Y →L[ℝ] Y} {w g : ℝ × X → Y}
  (wh : Weight r K H) (law : Law r C H B w g)
include wh law

theorem partialLaw (v : ℝ × X) : Law r C H B (dir v w)
    (fun p => dir v g p - dir v B p (w p) - dir v H p (dir (1,0) w p)) where
  cost := law.cost
  cdB := law.cdB
  energy := law.energy
  cd _ hp := dir_cd _ (law.cd _ hp)
  zero _ hp he := by
    have h := dir_congr v (((open_zone r).eventually_mem hp).and
      (near_early he) |>.mono fun _ h => law.zero _ h.1 h.2)
    exact h.trans (dir_const ..)
  eqn p hp := by
    have h := dir_congr v (((open_zone r).eventually_mem hp).mono fun _ h => law.eqn _ h)
    have dh := diffSm (wh.cd p hp)
    have db := diffSm (law.cdB p hp)
    have dw := diffSm (law.cd p hp)
    have dt := diffSm (dir_cd (1,0) (law.cd p hp))
    rw [dir_add _ (dh.clm_apply dt) (db.clm_apply dw), dir_app _ dh dt, dir_app _ db dw,
      dir_comm v _ (law.cd p hp)] at h
    rw [← h]
    abel

theorem timeLaw : Law r (C+K) H (fun p => B p + dir (1,0) H p)
    (dir (1,0) w) (fun p => dir (1,0) g p - dir (1,0) B p (w p)) where
  cost := add_nonneg law.cost wh.cost.le
  cdB p hp := (law.cdB p hp).add (dir_cd _ (wh.cd p hp))
  energy p hp y := by
    rw [add_apply, inner_add_left]
    linarith only [law.energy p hp y, (abs_le.mp (wh.slow p hp y)).1]
  cd := (partialLaw wh law (1,0)).cd
  zero := (partialLaw wh law (1,0)).zero
  eqn p hp := by
    rw [add_apply, ← add_assoc, (partialLaw wh law (1,0)).eqn p hp, sub_add_cancel]

omit wh law in
theorem compare {a b M : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ d ≤ M * f t) :
    f b ≤ Real.exp (M*(b-a)) * f a := by
  let w t := Real.exp (M*(b-t)) * f t
  have q (t : ℝ) (ht : t ∈ Icc a b) : DifferentiableAt ℝ w t ∧ deriv w t ≤ 0 := by
    obtain ⟨d, hd, hle⟩ := h t ht
    have hw := ((((hasDerivAt_id' t).const_sub b).const_mul M).exp.mul hd)
    exact ⟨hw.differentiableAt, hw.deriv.trans_le (by
      linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (M*(b-t))).le])⟩
  have e := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht => (q t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (q t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (q t (interior_subset ht)).2)
  simpa [w] using e (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

omit wh law in
theorem along_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ × X → E} {s : ℝ} {x : X} (h : DifferentiableAt ℝ z (s,x)) :
    HasDerivAt (fun t => z (t,x)) (dir (1,0) z (s,x)) s :=
  h.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ x))

theorem step {D s : ℝ} {x : X} (hp : (s,x) ∈ zone r) (hg : ‖g (s,x)‖ ≤ r * D) :
    ∃ d, HasDerivAt (fun t => ⟪H (t,x) (w (t,x)), w (t,x)⟫_ℝ + D^2) d s ∧
      d ≤ (2*K+2*C+1)*r * (⟪H (s,x) (w (s,x)), w (s,x)⟫_ℝ + D^2) := by
  have dw := along_time (diffSm (law.cd _ hp))
  have dh := along_time (diffSm (wh.cd _ hp))
  refine ⟨_, ((dh.clm_apply dw).inner ℝ dw).add_const _, ?_⟩
  rw [wh.sym _ hp, inner_add_left, eq_sub_of_add_eq (law.eqn _ hp), inner_sub_left]
  have strong := wh.strong _ hp (w (s,x))
  have pos := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans strong) wh.cost
  have pair := (real_inner_le_norm (g (s,x)) (w (s,x))).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have slack := mul_nonneg
    (mul_nonneg (add_nonneg wh.cost.le law.cost) wh.pos.le) (sq_nonneg D)
  linarith only [mul_nonneg wh.pos.le pos, pair, slack,
    mul_le_mul_of_nonneg_left strong wh.pos.le, law.energy _ hp (w (s,x)),
    mul_nonneg wh.pos.le (sq_nonneg (D - ‖w (s,x)‖)),
    (abs_le.mp (wh.slow _ hp (w (s,x)))).2]

theorem bound {D : ℝ} {p : ℝ × X} (hp : p ∈ zone r)
    (hg : ∀ q ∈ zone r, ‖g q‖ ≤ r*D) :
    ‖w p‖ ^ 2 ≤ K * (Real.exp ((2*K+2*C+1)*200) * D^2) := by
  have hk := wh.cost
  rcases p with ⟨s,x⟩
  rcases le_total s (start r) with h|h
  · have he : r * s < -92 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h wh.pos.le)
      (by rw [start_val wh.pos]; norm_num)
    rw [law.zero _ hp he, norm_zero, zero_pow two_ne_zero]
    positivity
  have mem t (ht : t ∈ Icc (start r) s) := zone_along wh.pos hp (mem_uIcc.mpr (.inl ht))
  have bd := compare h fun t ht => step wh law (mem t ht) (hg _ (mem t ht))
  have he : r * start r < -92 := by rw [start_val wh.pos]; norm_num
  rw [law.zero _ (mem _ ⟨le_rfl, h⟩) he, inner_zero_right, zero_add] at bd
  refine (wh.strong _ hp _).trans (mul_le_mul_of_nonneg_left
    (((le_add_of_nonneg_right (sq_nonneg D)).trans bd).trans ?_) hk.le)
  have hc := law.cost
  have hs : r * s < 99.8 := (abs_lt.mp hp.1).2
  rw [mul_assoc _ r (s - start r)]
  gcongr
  linarith only [hs, start_val wh.pos]

end Law
end

section

variable {Y : Hy Type} [∀ [UIdx], NormedAddCommGroup Y] [∀ [UIdx], InnerProductSpace ℝ Y]
  {K C : ℝ} {b : Budget} {a r : Hy ℝ}
  {H B : Family (ℝ × X → Y →L[ℝ] Y)} {w g : Family (ℝ × X → Y)}

theorem commute (wh : Ev (Weight r K H))
    (hs : ∀ p : Hy (ℝ × X), Ev (p ∈ zone r) → Slow b r H p)
    (law : Ev (Law r C H B w g))
    (hB : ∀ p : Hy (ℝ × X), Ev (p ∈ zone r) → ∀ k (v : Hy (ℝ × X)), Ev (‖v‖ ≤ 1) →
      DJ b k r (dir v B) p)
    {n : ℕ} (hg : ∀ p : Hy (ℝ × X), Ev (p ∈ zone r) → DJ b n (r*a) g p) :
    ∀ p : Hy (ℝ × X), Ev (p ∈ zone r) → DJ b n a w p := by
  induction n generalizing C B w g with
  | zero =>
    intro p hp
    apply DJ.order_zero ((law.and hp).mono fun h => h.1.cd _ h.2)
    obtain ⟨D, hd, _, hD⟩ := b.uniform (fun p => p ∈ zone r) (fun p => ‖g p‖)
      (fun _ => r*a) (fun q hq => (hg q hq).value)
    have bd : Ev (‖w p‖^2 ≤ K * (Real.exp ((2*K+2*C+1)*200) * (D*|a|)^2)) := by
      filter_upwards [wh, law, hD, hp] with i wh law he hp
      refine Law.bound wh law hp fun q hq => ((le_abs_self _).trans (he q hq)).trans ?_
      rw [abs_mul, abs_of_pos wh.pos]; exact le_of_eq (by ring)
    aprice [bd, b.bound_one.mpr hd]
  | succ n ih =>
    have lo := ih law hB (fun q hq => (hg q hq).lower)
    have unit : Ev (‖((1,0) : ℝ × X)‖ ≤ 1) := .of_forall (by simp [Prod.norm_def])
    have src (q : Hy (ℝ × X)) (hq : Ev (q ∈ zone r)) (v : Hy (ℝ × X)) (hv : Ev (‖v‖ ≤ 1)) :
        DJ b n (r*a) (fun p => dir v g p - dir v B p (w p)) q :=
      ((hg q hq).direction hv).sub ((hB q hq n v hv).act (lo q hq) (by aprice []))
    have time : ∀ q : Hy (ℝ × X), Ev (q ∈ zone r) → DJ b n a (dir (1,0) w) q := by
      refine ih ((wh.and law).mono fun h => Law.timeLaw h.1 h.2) ?_
        (fun q hq => src q hq _ unit)
      intro q hq k v hv
      refine ((hB q hq k v hv).add (((hs q hq).d _ unit).direction hv)).congr ?_
      filter_upwards [wh, law, hq] with i wh law hq
      exact ((open_zone r).eventually_mem hq).mono fun _ hp =>
        dir_add _ (diffSm (law.cdB _ hp)) (diffSm (dir_cd _ (wh.cd _ hp)))
    intro p hp
    refine DJ.of_dirs (lo p hp).cd (lo p hp).value fun v hv => ?_
    refine ih ((wh.and law).mono fun h => Law.partialLaw h.1 h.2 v) hB ?_ p hp
    exact fun q hq => (src q hq v hv).sub (((hs q hq).d n hv).act (time q hq) (by aprice []))

end

/-! ## Smooth linear ODE wrapper -/

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def evolution (r : ℝ) (M : ℝ × X → Y →L[ℝ] Y) (f : ℝ × X → Y) : Evolution (X × Y) :=
  ode {z | (z.1,z.2.1) ∈ zone r}
    (fun z => (0, M (z.1,z.2.1) z.2.2 + f (z.1,z.2.1)))

def integrate (r : ℝ) (M : ℝ × X → Y →L[ℝ] Y) (f : ℝ × X → Y) (p : ℝ × X) : Y :=
  ((evolution r M f).flow (start r) (p.2,0) p.1).2

theorem integrate_spec [CompleteSpace X] [CompleteSpace Y]
    {r : ℝ} {M : ℝ × X → Y →L[ℝ] Y} {f : ℝ × X → Y} (hr : 0 < r)
    (hM : ∀ p ∈ zone r, ContDiffAt ℝ ∞ M p)
    (hf : ∀ p ∈ zone r, ContDiffAt ℝ ∞ f p)
    (hz : ∀ p ∈ zone r, early r p → f p = 0)
    {p : ℝ × X} (hp : p ∈ zone r) :
    ContDiffAt ℝ ∞ (integrate r M f) p ∧
    (early r p → integrate r M f p = 0) ∧
    dir (1,0) (integrate r M f) p = M p (integrate r M f p) + f p := by
  rcases p with ⟨s,x⟩
  let j (z : ℝ × X × Y) := (z.1,z.2.1)
  let D := j ⁻¹' (zone r)
  let v (z : ℝ × X × Y) : X × Y := (0, M (j z) z.2.2 + f (j z))
  let P := ode D v
  have dj : ContDiff ℝ ∞ j := by unfold j; fun_prop
  have dv : ContDiffOn ℝ ∞ v D := fun z hz =>
    (contDiffAt_const.prodMk ((((hM (j z) hz).comp z dj.contDiffAt).clm_apply
      (by fun_prop)).add ((hf _ hz).comp z dj.contDiffAt))).contDiffWithinAt
  have good : P.Good :=
    ode_good_of_contDiffOn ((open_zone r).preimage dj.continuous) (dv.of_le (by simp))
  let I := uIcc (start r) s
  have mem t (ht : t ∈ I) := zone_along hr hp ht
  have path : Continuous (fun t : ℝ => (t,x)) := by fun_prop
  obtain ⟨γ, h0, hd⟩ := exists_linear_ode (show IsPreconnected I from isPreconnected_uIcc)
    (A := fun t => M (t,x)) (b := fun t => f (t,x))
    (fun t ht => ((hM _ (mem t ht)).continuousAt.comp (f := fun t => (t,x))
      path.continuousAt).continuousWithinAt)
    (fun t ht => ((hf _ (mem t ht)).continuousAt.comp (f := fun t => (t,x))
      path.continuousAt).continuousWithinAt)
    left_mem_uIcc 0
  have sol : P.Sol (fun t => (x,γ t)) I := fun t ht =>
    ⟨mem t ht, (hasDerivWithinAt_const _ _ _).prodMk (hd t ht)⟩
  have live : (start r, (x,0), s) ∈ P.flowSet := ⟨_, sol, Prod.ext rfl h0⟩
  have cp : ContDiffAt ℝ ∞ (integrate r M f) (s,x) :=
    (((good.contDiffOn_flowMap (by simp) (by simp) dv).contDiffAt
      (good.isOpen_flowSet.mem_nhds live)).comp (s,x)
        (f := fun p => (start r, (p.2,0),p.1)) (by fun_prop)).snd
  refine ⟨cp, fun he => ?_, ?_⟩
  · have zero : P.Sol (fun _ => (x,0)) I := fun t ht =>
      ⟨mem t ht, by
        have hv : v (t,(x,0)) = 0 := by
          simp [v, j, hz _ (mem t ht) (early_along hr he ht)]
        rw [hv]
        exact hasDerivWithinAt_const ..⟩
    exact congrArg Prod.snd
      (good.eq_of_sol isPreconnected_uIcc zero left_mem_uIcc right_mem_uIcc)
  · have e : (P.flow (start r) (x,0) s).1 = x := by
      rw [← h0]
      exact congrArg Prod.fst
        (good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc)
    have eq := (Law.along_time (diffSm cp)).unique
      ((snd ℝ X Y).hasFDerivAt.comp_hasDerivAt s (good.hasDerivAt live))
    change _ = M (s,(P.flow (start r) (x,0) s).1) _ + f (s,(P.flow (start r) (x,0) s).1) at eq
    rwa [e] at eq

end

/-! ## Evolution with positive potential -/

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem invert [CompleteSpace Y] {L : ℝ} {A : Y →L[ℝ] Y}
    (hl : 0 < L) (h : ∀ x, ‖x‖^2 ≤ L * ⟪A x, x⟫_ℝ) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ L := by
  let i : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have c : IsCoercive (i ∘L A) :=
    ⟨_, inv_pos.mpr hl, fun x => by rw [mul_assoc, ← sq]; exact (inv_mul_le_iff₀ hl).mpr (h x)⟩
  have ok : A.IsInvertible := ⟨c.continuousLinearEquivOfBilin,
    ext fun x => (c.unique_continuousLinearEquivOfBilin (fun _ => rfl)).symm⟩
  refine ⟨ok, opNorm_le_bound _ hl.le fun x => ?_⟩
  rcases (norm_nonneg (A.inverse x)).eq_or_lt with e | e
  · rw [← e]; positivity
  have hh := h (A.inverse x)
  rw [ok.self_apply_inverse, sq] at hh
  apply le_of_mul_le_mul_right _ e
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm ..) hl.le)

theorem inverse_strong {K : ℝ} {A : Y →L[ℝ] Y} (hK : 0 < K) (hn : ‖A‖ ≤ K)
    (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ) (hp : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hi : A.IsInvertible) (x) : ‖x‖^2 ≤ K * ⟪A.inverse x, x⟫_ℝ := by
  have h : ⟪A x, x⟫_ℝ ≤ K * ‖x‖ * ‖x‖ :=
    (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _))
  have e := hp (K • A.inverse x - x)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right] at e
  rw [hs x, hi.self_apply_inverse, real_inner_self_eq_norm_sq] at e
  rw [real_inner_comm]
  apply le_of_mul_le_mul_left _ hK
  linarith only [h, e]

variable (X Y) in
structure Process where
  m : ℝ
  δ : ℝ
  viscosity : ℝ
  S : Y →L[ℝ] Y
  R : Y →L[ℝ] Y
  Q : ℝ × X → Y →L[ℝ] Y
  f : ℝ × X → Y

namespace Process

variable (d : Process X Y)

def r := d.m * d.δ
def H (p) := (d.Q p).inverse
def omega := d.S + d.viscosity • (1 : Y →L[ℝ] Y)
def A := d.δ • d.omega.inverse
def B (p) := d.A + dir (1,0) d.H p - d.δ • (d.R ∘L d.H p)

/-- Solution by viscosity; 'dot' means derivative in the rescaled time. -/
def solution : ℝ × X → Y :=
  integrate d.r (fun p => d.δ • d.R - d.A ∘L d.Q p) (fun p => d.A (d.f p))

def w (p) := d.Q p (d.solution p) - d.f p
def hf (p) := d.H p (d.f p)
def g (p) := d.δ • d.R (d.hf p) - dir (1,0) d.hf p

structure Ready (K : ℝ) : Prop where
  mass : 0 < d.m
  scale : 0 < d.δ
  visc : 0 < d.viscosity
  cost : 0 < K
  skew (x) : ⟪d.S x, x⟫_ℝ = 0
  drift : ‖d.R‖ ≤ K * d.m^2
  smooth (p) : p ∈ zone d.r → ContDiffAt ℝ ∞ d.Q p
  symmetric (p) : p ∈ zone d.r → ∀ x y, ⟪d.Q p x, y⟫_ℝ = ⟪d.Q p y, x⟫_ℝ
  norm (p) : p ∈ zone d.r → ‖d.Q p‖ ≤ K
  coercive (p) : p ∈ zone d.r → ∀ x, d.m^2 * ‖x‖^2 ≤ K * ⟪d.Q p x, x⟫_ℝ
  slow (p) : p ∈ zone d.r → ∀ x,
    |⟪dir (1,0) d.Q p x, x⟫_ℝ| ≤ d.r * K * ⟪d.Q p x, x⟫_ℝ
  smoothF (p) : p ∈ zone d.r → ContDiffAt ℝ ∞ d.f p
  zero (p) : p ∈ zone d.r → early d.r p → d.f p = 0

namespace Ready

variable {d} {K : ℝ} (h : d.Ready K) {p : ℝ × X}
include h

theorem pos : 0 < d.r := mul_pos h.mass h.scale

theorem nonneg (hp : p ∈ zone d.r) (x) : 0 ≤ ⟪d.Q p x, x⟫_ℝ :=
  nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans
    (h.coercive p hp x)) h.cost

theorem test (x) : ⟪d.omega x, x⟫_ℝ = d.viscosity * ‖x‖^2 := by
  rw [omega, add_apply, smul_apply, one_apply_eq_self, inner_add_left, h.skew, real_inner_smul_left,
    real_inner_self_eq_norm_sq, zero_add]

variable [CompleteSpace Y]

theorem inv : d.omega.IsInvertible :=
  (invert (inv_pos.mpr h.visc) (fun x => by rw [h.test, inv_mul_cancel_left₀ h.visc.ne'])).1

theorem goodA (x) : 0 ≤ ⟪d.A x, x⟫_ℝ := by
  obtain ⟨x, rfl⟩ := h.inv.surjective x
  rw [A, smul_apply, h.inv.inverse_apply_self, real_inner_smul_left, real_inner_comm, h.test]
  exact mul_nonneg h.scale.le (mul_nonneg h.visc.le (sq_nonneg _))

theorem inverse (hp : p ∈ zone d.r) : (d.Q p).IsInvertible ∧ ‖d.H p‖ ≤ K / d.m^2 := by
  have e := sq_pos_of_pos h.mass
  apply invert (div_pos h.cost e)
  intro x
  rw [div_mul_eq_mul_div, le_div_iff₀ e, mul_comm]
  exact h.coercive p hp x

theorem left (hp : p ∈ zone d.r) x : d.H p (d.Q p x) = x :=
  (h.inverse hp).1.inverse_apply_self x

theorem right (hp : p ∈ zone d.r) x : d.Q p (d.H p x) = x :=
  (h.inverse hp).1.self_apply_inverse x

theorem sy (hp : p ∈ zone d.r) x y : ⟪d.H p x, y⟫_ℝ = ⟪d.H p y, x⟫_ℝ := by
  have e := h.symmetric p hp (d.H p y) (d.H p x)
  rw [h.right hp, h.right hp] at e
  rw [real_inner_comm, e, real_inner_comm]

theorem weight : Weight d.r K d.H where
  pos := h.pos
  cost := h.cost
  cd p hp := (h.inverse hp).1.contDiffAt_map_inverse.comp p (h.smooth p hp)
  sym _ := h.sy
  strong p hp := inverse_strong h.cost (h.norm p hp) (h.symmetric p hp) (h.nonneg hp)
    (h.inverse hp).1
  slow p hp x := by
    have hd : dir (1,0) d.H p = -(d.H p ∘L (dir (1,0) d.Q p ∘L d.H p)) :=
      dir_inverse _ (diffSm (h.smooth p hp)) (h.inverse hp).1
    rw [hd, neg_apply, comp_apply, comp_apply, inner_neg_left, abs_neg, h.sy hp, real_inner_comm]
    have e := h.slow p hp (d.H p x)
    rwa [h.right hp, real_inner_comm _ x] at e

theorem pull (hp : p ∈ zone d.r) (x) :
    d.m * ‖d.H p x‖ * ‖x‖ ≤ K * ⟪d.H p x, x⟫_ℝ := by
  have e := h.coercive p hp (d.H p x)
  rw [h.right hp, real_inner_comm] at e
  linarith only [e, h.weight.strong p hp x, sq_nonneg (d.m * ‖d.H p x‖ - ‖x‖)]

theorem energy (hp : p ∈ zone d.r) (x) :
    -⟪d.B p x, x⟫_ℝ ≤ d.r * (K+K*K) * ⟪d.H p x, x⟫_ℝ := by
  have e : d.δ * ⟪d.R (d.H p x), x⟫_ℝ ≤
      d.r * K * (K * ⟪d.H p x, x⟫_ℝ) := calc
    _ ≤ d.δ * (K * d.m^2 * ‖d.H p x‖ * ‖x‖) := by
      refine mul_le_mul_of_nonneg_left ((real_inner_le_norm ..).trans ?_) h.scale.le
      exact mul_le_mul_of_nonneg_right ((d.R.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h.drift (norm_nonneg _))) (norm_nonneg _)
    _ = d.r*K * (d.m * ‖d.H p x‖ * ‖x‖) := by unfold r; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.pull hp x) (mul_nonneg h.pos.le h.cost.le)
  simp only [B, sub_apply, add_apply, smul_apply, comp_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  linarith only [e, h.goodA x, (abs_le.mp (h.weight.slow p hp x)).1]

theorem express (hp : p ∈ zone d.r) :
    d.solution p = d.H p (d.w p) + d.hf p := by
  rw [w, map_sub, h.left hp, hf, sub_add_cancel]

variable [CompleteSpace X]

theorem spec (hp : p ∈ zone d.r) :
    ContDiffAt ℝ ∞ d.solution p ∧
    (early d.r p → d.solution p = 0) ∧
    dir (1,0) d.solution p = d.δ • d.R (d.solution p) - d.A (d.w p) := by
  obtain ⟨cd, hz, eq⟩ := integrate_spec (M := fun p => d.δ • d.R - d.A ∘L d.Q p)
    (f := fun p => d.A (d.f p)) h.pos
    (fun p hp => contDiffAt_const.sub (contDiffAt_const.clm_comp (h.smooth p hp)))
    (fun p hp => contDiffAt_const.clm_apply (h.smoothF p hp))
    (fun p hp he => by rw [h.zero p hp he, map_zero]) hp
  refine ⟨cd, hz, eq.trans ?_⟩
  rw [sub_apply, smul_apply, comp_apply, w, map_sub, sub_sub_eq_add_sub]
  unfold solution
  abel

theorem equation (hp : p ∈ zone d.r) :
    d.omega (d.δ⁻¹ • dir (1,0) d.solution p - d.R (d.solution p)) +
      d.Q p (d.solution p) = d.f p := by
  rw [(h.spec hp).2.2, smul_sub, A, smul_apply, inv_smul_smul₀ h.scale.ne',
    inv_smul_smul₀ h.scale.ne', sub_sub_cancel_left, map_neg, h.inv.self_apply_inverse, w]
  abel

theorem smoothW (hp : p ∈ zone d.r) : ContDiffAt ℝ ∞ d.w p :=
  ((h.smooth p hp).clm_apply (h.spec hp).1).sub (h.smoothF p hp)

theorem law : Law d.r (K+K*K) d.H d.B d.w d.g where
  cost := add_nonneg h.cost.le (mul_self_nonneg K)
  cdB p hp := (contDiffAt_const.add (dir_cd _ (h.weight.cd p hp))).sub
    (contDiffAt_const.fun_smul (contDiffAt_const.clm_comp (h.weight.cd p hp)))
  energy _ := h.energy
  cd _ := h.smoothW
  zero p hp he := by rw [w, (h.spec hp).2.1 he, map_zero, h.zero p hp he, sub_zero]
  eqn p hp := by
    have eq := dir_congr (1,0) (((open_zone _).eventually_mem hp).mono fun _ hp => h.express hp)
    have dh := diffSm (h.weight.cd p hp)
    have dw := diffSm (h.smoothW hp)
    have df : DifferentiableAt ℝ d.hf p := dh.clm_apply (diffSm (h.smoothF p hp))
    rw [(h.spec hp).2.2, h.express hp, map_add, smul_add, dir_add _ (dh.clm_apply dw) df,
      dir_app _ dh dw] at eq
    rw [B, sub_apply, add_apply, smul_apply, comp_apply, g]
    linear_combination (norm := abel) -eq

end Ready

/-- Lose an inverse scale and one jet on the source. -/
theorem jet [CompleteSpace X] {Z : Hy Type} [∀ [UIdx], NormedAddCommGroup Z]
    [∀ [UIdx], InnerProductSpace ℝ Z] [∀ [UIdx], CompleteSpace Z]
    {P : Family (Process X Z)} {K : ℝ} (hp : Ev (P.Ready K)) {b : Budget}
    (hm : P.m ≲[b] 1) (hi : P.m⁻¹ ≲[b] 1) (hd : P.δ ≲[b] 1)
    (hq : ∀ p : Hy (ℝ × X), Ev (p ∈ zone P.r) → Slow b P.r P.Q p)
    {a : Hy ℝ} {n : ℕ}
    (hf : ∀ p : Hy (ℝ × X), Ev (p ∈ zone P.r) → DJ b (n+1) (P.r*a) P.f p)
    {p : Hy (ℝ × X)} (hz : Ev (p ∈ zone P.r)) :
    DJ b n a P.solution p := by
  have unit : Ev (‖((1,0) : ℝ × X)‖ ≤ 1) := .of_forall (by simp [Prod.norm_def])
  have hr : P.r ≲[b] 1 := by unfold r; aprice [hm, hd]
  have hδ : P.δ ≲[b] P.r := by unfold r; aprice [hi, hp.mono fun h => h.mass]
  have hR : ‖P.R‖ ≲[b] 1 := by aprice [hm, hp.mono fun h => h.drift]
  have sh (q : Hy (ℝ × X)) (hz : Ev (q ∈ zone P.r)) : Slow b P.r P.H q := by
    have i := (hp.and hz).mono fun h => h.1.inverse h.2
    refine (hq q hz).inverse hr (i.mono fun h => h.1) ?_
    change ‖P.H q‖ ≲[b] 1
    aprice [hi, i.mono fun h => h.2]
  have load (q : Hy (ℝ × X)) (hz : Ev (q ∈ zone P.r)) : DJ b (n+1) (P.r*a) P.hf q :=
    ((sh q hz).jet _).app (hf q hz)
  have main : DJ b n a P.w p := by
    refine commute (hp.mono fun h => h.weight) sh (hp.mono fun h => h.law) ?_ ?_ p hz
    · intro q hz k v hv
      have m := sh q hz
      have step := (DJ.const hR).comp (m.jet (k+1)) (show 1*1 ≲[b] 1 by aprice [])
      refine (((m.d _ unit).sub (step.scale P.δ (by aprice [hδ]))).direction hv).congr ?_
      apply Ev.of_forall
      exact .of_forall fun y => by unfold B; simp only [dir, add_sub_assoc, fderiv_const_add]
    · intro q hz
      exact (((load q hz).lower.map P.R hR).scale P.δ (by aprice [hd])).sub
        ((load q hz).direction unit)
  refine ((((sh p hz).jet n).app main).add ((load p hz).lower.mono (by aprice [hr]))).congr ?_
  filter_upwards [hp, hz] with i h z
  exact ((open_zone _).eventually_mem z).mono fun _ hz => h.express hz

end Process
end
open scoped Extensions.Matrix

open Ultra Filter Topology Bill Energy ContinuousLinearMap
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Application to the slab energy -/

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def adjOp : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
  adjoint.toContinuousLinearEquiv.toContinuousLinearMap

theorem adjOp_le : ‖adjOp (E := E) (F := F)‖ ≤ 1 :=
  opNorm_le_bound _ (by norm_num) fun x => ((adjoint.norm_map x).trans (one_mul _).symm).le

theorem cd_adj {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → E →L[ℝ] F} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun p => adj (f p)) x :=
  adjOp.contDiff.contDiffAt.comp x hf

theorem near_id {A : E →L[ℝ] E} (h : ‖A - 1‖ ≤ 1/2) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ 2 := by
  apply invert (by norm_num)
  intro x
  have e := (neg_le_abs _).trans (abs_real_inner_le_norm ((A-1) x) x)
  have f := e.trans (mul_le_mul_of_nonneg_right (((A-1).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  rw [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq] at f
  linarith only [f]

end

section

variable {E F : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], InnerProductSpace ℝ E]
  [∀ [UIdx], CompleteSpace E] [∀ [UIdx], NormedAddCommGroup F]
  [∀ [UIdx], InnerProductSpace ℝ F] [∀ [UIdx], CompleteSpace F]

theorem Slow.star {P : Family (Params → E →L[ℝ] F)} {b : Budget} {r : Hy ℝ} {p : Hy Params}
    (h : Slow b r P p) : Slow b r (fun q => adj (P q)) p := by
  have hle : Ev (‖adjOp (E := E) (F := F)‖ ≤ 1) := .of_forall adjOp_le
  exact h.map adjOp (by aprice [hle])

end

theorem smooth_total {m : ℝ} {a : Forms m} (h : (block a).IsInvertible) (c : ℝ) :
    ContDiffAt ℝ ∞ (total c) a := by
  have ct : ContDiffAt ℝ ∞ (fun v : Forms m => v.2) a := contDiffAt_id.snd
  have cr : ContDiffAt ℝ ∞ Energy.restrict a := contDiffAt_const.clm_comp ct
  have cb : ContDiffAt ℝ ∞ block a := cr.clm_comp contDiffAt_const
  have ce : ContDiffAt ℝ ∞ restore a :=
    contDiffAt_const.clm_comp (h.contDiffAt_map_inverse.comp a cb)
  have cs : ContDiffAt ℝ ∞ select a :=
    (contDiffAt_const.sub (ce.clm_comp cr)).clm_comp contDiffAt_const
  have cp : ContDiffAt ℝ ∞ (penalized c) a :=
    contDiffAt_id.fst.add (contDiffAt_const.fun_smul
      (contDiffAt_const.add ((cd_adj ct).clm_comp ct)))
  have cg : ContDiffAt ℝ ∞ (fun v => 1 - select v) a := contDiffAt_const.sub cs
  exact (((cd_adj cs).clm_comp (cp.clm_comp cs)).add ((cd_adj cg).clm_comp cg)).add
    contDiffAt_const

variable (o : Ops) (d : Bill.Data)

def proc (c ν : ℝ) : Process X4 (Y d.m) :=
  ⟨d.m, d.δ, ν, skew d.m, drift d.m c, fun p => total c (o.form d p),
    fun p => force c (o.form d p) (o.load d p)⟩

def jump (c ν : ℝ) (p : Params) : He d.m :=
  impulse (o.form d p) (o.load d p) ((proc o d c ν).solution p)

def path (c ν : ℝ) (p : Params) : Load d.m :=
  (motion (o.form d p) (o.load d p) ((proc o d c ν).solution p),
   multiplier c (o.form d p) (o.load d p) ((proc o d c ν).solution p))

def span := d.m * d.δ

def tray : Set Params :=
  {p | |span d * p.1| ≤ 99.7 ∧ ‖p.2‖ ≤ 9}

def slabField (c ν ε : ℝ) : TensorField :=
  o.emit d (tray d) ε (path o d c ν)

variable {o d}

theorem tray_sub : tray d ⊆ zone (span d) :=
  fun _ hp => ⟨hp.1.trans_lt (by norm_num), hp.2.trans_lt (by norm_num)⟩

theorem tray_compact (h : 0 < span d) : IsCompact (tray d) := by
  have e : tray d = Metric.closedBall 0 (99.7 / span d) ×ˢ Metric.closedBall 0 9 := by
    ext p
    simp only [tray, Set.mem_ofPred_eq, abs_mul, abs_of_pos h, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, Real.norm_eq_abs, le_div_iff₀ h, mul_comm (span d)]
  rw [e]
  exact (isCompact_closedBall ..).prod (isCompact_closedBall ..)

structure Local (o : Ops) (d : Bill.Data) (c K ν : ℝ) (p : Params) : Prop where
  stable : Stable c K (o.form d p) (o.velocity d p) (o.gauge d p)
  cd : ContDiffAt ℝ ∞ (o.form d) p
  force : ContDiffAt ℝ ∞ (proc o d c ν).f p
  zero : early (span d) p → o.load d p = 0

structure Clean (o : Ops) (d : Bill.Data) (c K ν : ℝ) : Prop where
  mass : 0 < d.m
  scale : 0 < d.δ
  visc : 0 < ν
  cost : 0 < K
  loc (p) : p ∈ zone (span d) → Local o d c K ν p

namespace Clean
variable {c K ν : ℝ} (h : Clean o d c K ν)
include h

theorem pos : 0 < span d := mul_pos h.mass h.scale

theorem smooth {p} (hp : p ∈ zone (span d)) :
    ContDiffAt ℝ ∞ (total c) (o.form d p) :=
  smooth_total (near_id (h.loc p hp).stable.block_close).1 c

omit h in
theorem center : (0,0) ∈ zone (X := X4) (span d) :=
  ⟨by norm_num, by norm_num⟩

theorem ready : (proc o d c ν).Ready K where
  mass := h.mass
  scale := h.scale
  visc := h.visc
  cost := h.cost
  skew x := by
    have hp := (h.loc _ center).stable
    have e : ⟪x, adj (skew d.m) x⟫_ℝ = ⟪skew d.m x, x⟫_ℝ := adjoint_inner_right ..
    rw [hp.skew_adj, neg_apply, inner_neg_right, real_inner_comm] at e
    change ⟪skew d.m x, x⟫_ℝ = 0
    linarith only [e]
  drift := (h.loc _ center).stable.norm_drift
  smooth p hp := (h.smooth hp).comp p (h.loc p hp).cd
  symmetric p hp x y := by
    have e : ⟪x, adj (total c (o.form d p)) y⟫_ℝ = ⟪total c (o.form d p) x, y⟫_ℝ :=
      adjoint_inner_right ..
    rw [(h.loc p hp).stable.symmetric, real_inner_comm] at e
    exact e.symm
  norm p hp := (h.loc p hp).stable.norm_total
  coercive p hp := (h.loc p hp).stable.coercive
  slow p hp x := by
    have e : dir (1,0) (proc o d c ν).Q p =
        span d • fderiv ℝ (total c) (o.form d p) (o.velocity d p) := by
      change fderiv ℝ (total c ∘ o.form d) p (1,0) = _
      rw [fderiv_comp p (diffSm (h.smooth hp)) (diffSm (h.loc p hp).cd), comp_apply,
        Ops.velocity, map_smul]
      exact (smul_inv_smul₀ h.pos.ne' _).symm
    rw [e, smul_apply, real_inner_smul_left, abs_mul, abs_of_pos h.pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.loc p hp).stable.slow x) h.pos.le
  smoothF p hp := (h.loc p hp).force
  zero p hp he := by
    change force c _ (o.load d p) = 0
    rw [(h.loc p hp).zero he]
    simp [force]

theorem zero {p} (hp : p ∈ zone (span d)) (he : early (span d) p) :
    path o d c ν p = 0 := by
  simp [path, (h.loc p hp).zero he, (h.ready.spec hp).2.1 he, multiplier, motion, impulse]

theorem error {p} (hp : p ∈ zone (span d))
    (dy : DifferentiableAt ℝ (path o d c ν) p)
    (dj : DifferentiableAt ℝ (jump o d c ν) p) :
    ‖o.error d c (path o d c ν) p‖ ≤ ν * (d.δ⁻¹ * ‖dir (1,0) (proc o d c ν).solution p‖ +
      ‖drift d.m c ((proc o d c ν).solution p)‖) := by
  let P := proc o d c ν
  let x := P.solution
  let xd := d.δ⁻¹ • dir (1,0) x p
  let i := d.δ⁻¹ • dir (1,0) (jump o d c ν) p
  have dy' : d.δ⁻¹ • (dir (1,0) (path o d c ν) p).1 = project d.m xd + J d.m i := by
    have dx := diffSm (h.ready.spec hp).1
    have e := dir_map (1,0) dy (fst ℝ _ _)
    change dir (1,0) (fun p => project d.m (x p) + J d.m (jump o d c ν p)) p =
      (dir (1,0) (path o d c ν) p).1 at e
    rw [← e, dir_add _ ((differentiableAt_const _).clm_apply dx)
      ((differentiableAt_const _).clm_apply dj), dir_map _ dx, dir_map _ dj, smul_add,
      ← map_smul, ← map_smul]
  have ey : o.error d c (path o d c ν) p =
      adj (project d.m) (P.S (xd - P.R (x p)) + P.Q p (x p) - P.f p) := by
    rw [Ops.error, ← dir, dy']
    exact (h.loc p hp).stable.recovery (o.load d p) (x p) _ i
  have de : (P.S + ν • (1 : Operator d.m)) (xd - P.R (x p)) + P.Q p (x p) = P.f p :=
    h.ready.equation hp
  rw [add_apply, smul_apply, one_apply_eq_self] at de
  have err : P.S (xd - P.R (x p)) + P.Q p (x p) - P.f p = -(ν • (xd - P.R (x p))) := by
    rw [← de]
    abel
  rw [ey, err]
  have hn : ‖adj (project d.m)‖ ≤ 1 :=
    (adjoint.norm_map _).trans_le (h.loc p hp).stable.norm_project
  refine ((le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)).trans ?_
  rw [norm_neg, norm_smul, Real.norm_of_nonneg h.visc.le]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) h.visc.le
  unfold xd
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.scale.le)]
  exact le_rfl

end Clean

/-- Geometric criteria for the receipt. -/
structure Input (o : Ops) (d : Hy Bill.Data) (b : Budget) (c K : ℝ)
    (F A ν ε τ : Hy ℝ) : Prop where
  valid : Valid o
  cost : 0 < K
  pos : Ev (0 < d.m)
  scale : Ev (0 < d.δ)
  visc : Ev (0 < ν)
  accuracy : Ev (0 < ε)
  mass : d.m ≲[b] 1
  loss : F ≲[b] d.δ * A
  residual : ν * A / d.δ ≲[b] ε
  offer (p : Hy Params) : Ev (p ∈ zone (span d)) → Offer o d p b F
  stable (p : Hy Params) : Ev (p ∈ zone (span d)) →
    Ev (Stable c K (o.form d p) (o.velocity d p) (o.gauge d p))
  start (p : Hy Params) : Ev (p ∈ zone (span d)) → Ev (early (span d) p) →
    Ev (∀ x ∈ exterior d.m, d.f p x = 0)
  divergence (p : Hy Params) (x : Hy X3) :
    Ev (p ∈ tray d) → Ev (x ∈ exterior d.m) →
    ‖d.divergence p.2 (d.pt p x)‖ ≲[b] ε
  density (p : Hy Params) (x : Hy X3) :
    Ev (p ∈ tray d) → Ev (x ∈ exterior d.m) →
    (z d.m x)^2 * ‖d.density p.2 (d.pt p x)‖ ≲[b] τ
  density_deriv (p : Hy Params) (x : Hy X3) :
    Ev (p ∈ tray d) → Ev (x ∈ exterior d.m) →
    (z d.m x)^3 * ‖fderiv ℝ (d.density p.2) (d.pt p x)‖ ≲[b] τ

namespace Input

variable {D : Hy Bill.Data} {b : Budget} {c K : ℝ} {F A ν ε τ : Hy ℝ}
  (h : Input o D b c K F A ν ε τ)
include h

theorem inverse : D.m⁻¹ ≲[b] 1 := (h.offer (0,0) (.of_forall Clean.center)).mass
theorem width : D.δ ≲[b] 1 := (h.offer (0,0) (.of_forall Clean.center)).scale

theorem time : span D ≲[b] 1 := by unfold span; aprice [h.mass, h.width]

section

variable {p : Hy Params} (hp : Ev (p ∈ zone (span D)))
include hp

local notation "fast" => Slow b (span D)

theorem costHere : Cost o D p b F := h.valid.cost (h.offer p hp)

theorem form : fast (o.form D) p := by
  refine Slow.make ((h.costHere hp).cd_form.mono fun h => h.contDiffAt) ?_ h.time ?_
  · aprice [(h.stable p hp).mono fun h => h.norm_forms]
  · intro k
    unfold span
    aprice [(h.costHere hp).form k, h.inverse, h.pos]

theorem inclS : fast (fun _ => incl D.m) p :=
  .const (by aprice [(h.stable p hp).mono fun h => h.norm_incl])

theorem projS : fast (fun _ => project D.m) p :=
  .const (by aprice [(h.stable p hp).mono fun h => h.norm_project])

theorem jS : fast (fun _ => J D.m) p :=
  .const (by aprice [(h.stable p hp).mono fun h => h.norm_J])

theorem restrictS : fast (fun p => Energy.restrict (o.form D p)) p :=
  (h.inclS hp).star.comp (h.form hp).snd

theorem invS : fast (fun p => (block (o.form D p)).inverse) p := by
  have hs : fast (fun p => block (o.form D p)) p := (h.restrictS hp).comp (h.jS hp)
  have hi := (h.stable p hp).mono fun h => near_id h.block_close
  exact hs.inverse h.time (hi.mono fun h => h.1) (by aprice [hi.mono fun h => h.2])

theorem restoreS : fast (fun p => restore (o.form D p)) p :=
  (h.jS hp).comp (h.invS hp)

omit h hp in
theorem oneS : fast (fun _ => (1 : Operator D.m)) p := by
  have hn : Ev (‖(1 : Operator D.m)‖ ≤ 1) := .of_forall
    (opNorm_le_bound _ (by norm_num) (fun x => (one_mul _).ge))
  exact .const (by aprice [hn])

theorem selectS : fast (fun p => select (o.form D p)) p :=
  (oneS.sub ((h.restoreS hp).comp (h.restrictS hp))).comp (h.projS hp)

theorem penalizedS : fast (fun p => penalized c (o.form D p)) p := by
  have q : fast (fun _ => penalty D.m) p :=
    .const (by aprice [(h.stable p hp).mono fun h => h.norm_penalty])
  have v := h.form hp
  exact v.fst.add ((q.add (v.snd.star.comp v.snd)).scale (by aprice []))

local notation "P" => proc o D c ν

theorem Q : fast (P).Q p := by
  have q : fast (fun _ => meter D.m) p :=
    .const (by aprice [(h.stable p hp).mono fun h => h.norm_meter])
  have s := h.selectS hp
  have t := oneS.sub s
  exact ((s.star.comp ((h.penalizedS hp).comp s)).add (t.star.comp t)).add
    ((q.star.comp q).scale (by aprice [h.mass]))

theorem load (n) : DJ b n F (o.load D) p :=
  ⟨(h.costHere hp).cd_load.mono fun h => h.contDiffAt, (h.costHere hp).load n⟩

theorem force (n) : DJ b n ((P).r * A) (P).f p := by
  have v := h.load hp n
  have e := ((h.restoreS hp).jet n).app (((h.inclS hp).star.jet n).app v.snd)
  refine (((h.selectS hp).star.jet n).app (v.fst.sub (((h.penalizedS hp).jet n).app e))).mono ?_
  change F ≲[b] D.m * D.δ * A
  aprice [h.loss, h.inverse, h.pos]

omit hp in
theorem clean : Ev (Clean o D c K ν) := by
  have loc : Ev (∀ p ∈ zone (span D), Local o D c K ν p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have zero : Ev (early (span D) p → o.load D p = 0) :=
      ev_imp.mpr fun he => (h.start p hp he).mp (h.costHere hp).zero
    filter_upwards [h.stable p hp, ((h.form hp).jet 0).cd, (h.force hp 0).cd, zero]
      with i s f g z using ⟨s, f, g, z⟩
  filter_upwards [h.pos, h.scale, h.visc, loc] with i m d v l using ⟨m, d, v, h.cost, l⟩

theorem solution (n) : DJ b n A (P).solution p :=
  Process.jet (h.clean.mono fun h => h.ready) h.mass h.inverse h.width
    (fun _ hq => h.Q hq) (fun _ hq => h.force hq _) hp

theorem recover (n) :
    DJ b n A (jump o D c ν) p ∧ DJ b n A (path o D c ν) p := by
  have v := (h.load hp n).mono (show F ≲[b] A by aprice [h.loss, h.width])
  have x := h.solution hp n
  have s := (h.form hp).snd.jet n
  have t := ((h.projS hp).jet n).app x
  have hj : DJ b n A (jump o D c ν) p :=
    ((h.invS hp).jet n).app (((h.inclS hp).star.jet n).app (v.snd.sub (s.app t)))
  have u := t.add (((h.jS hp).jet n).app hj)
  have rhs := (v.fst.sub (((h.penalizedS hp).jet n).app u)).add
    (x.sub (((h.selectS hp).jet n).app x))
  exact ⟨hj, u.pair (((s.app u).scale c (by aprice [])).add
    (((h.inclS hp).jet n).app (((h.restoreS hp).star.jet n).app rhs)))⟩

theorem error : ‖o.error D c (path o D c ν) p‖ ≲[b] ε := by
  obtain ⟨j,y⟩ := h.recover hp 0
  have le := ((h.clean.and hp).and (j.cd.and y.cd)).mono fun e =>
    e.1.1.error e.1.2 (diffSm e.2.2) (diffSm e.2.1)
  have dx := ((h.solution hp 1).direction
    (show Ev (‖((1,0) : Params)‖ ≤ 1) from .of_forall (by simp [Prod.norm_def]))).value
  have hr : ‖drift D.m c‖ ≲[b] 1 := by
    aprice [(h.stable p hp).mono fun h => h.norm_drift, h.mass]
  have rx := ((h.solution hp 0).map (drift D.m c) hr).value
  aprice [le, dx, rx, h.residual, h.width, h.scale]

end

theorem terms : Terms o D (tray D) b F A ε τ c K (path o D c ν) where
  compact := h.clean.mono fun h => tray_compact h.pos
  accuracy := h.accuracy
  penalty := by aprice []
  limited := by aprice []
  offer p hp := h.offer p (hp.mono fun h => tray_sub h)
  stable := h.clean.mono fun h p hp => (h.loc p (tray_sub hp)).stable
  smooth := by
    have cd : Ev (∀ p ∈ zone (span D), ContDiffAt ℝ ∞ (path o D c ν) p) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hp => (h.recover hp 0).2.cd
    exact cd.mono fun h _ hp => ((open_zone _).eventually_mem (tray_sub hp)).mono h
  jets _ n hp := (h.recover (hp.mono fun h => tray_sub h) n).2.cost
  constraint := h.clean.mono fun h _ hp => (h.loc _ (tray_sub hp)).stable.solves _ _
  error _ hp := h.error (hp.mono fun h => tray_sub h)
  divergence := h.divergence
  density := h.density
  density_deriv := h.density_deriv

/-- Having supplied the geometric criteria, we can call in weak metric recovery
and produce a slab field. -/
theorem receipt : Receipt D (tray D) b A ε τ (path o D c ν) (slabField o D c ν ε) :=
  h.valid.receipt h.terms

theorem zero : Ev (∀ p ∈ tray D, early (span D) p → slabField o D c ν ε p = 0) :=
  (h.receipt.zero.and h.clean).mono fun h _ hp he => h.1 _ hp (h.2.zero (tray_sub hp) he)

end Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
