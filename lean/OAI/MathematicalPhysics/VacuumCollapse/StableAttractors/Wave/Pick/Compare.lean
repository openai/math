module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Principal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick.Energy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPairLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Comparing solutions with different frozen coefficients

Transfer the linear estimate to principal coefficients from an
admissible path. When one solution gains one level, changing
coefficients costs only a Lipschitz error at level m or m+1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick

set_option autoImplicit false

open Set
open scoped Accelerate FastAdditive

variable {ι : Type} [Fintype ι]

variable {m k : ℕ} {M r : ℝ}
variable (B : Box ι m M r) (p q y z f g : ℝ → Y ι)

/-- Frozen wave generator `A(p)y`. -/
def Box.rhs (p y : ℝ → Y ι) (t : ℝ) : Y ι := ((y t).2, act (B.principal p t) (y t))

/-- `y' = A(p)y + f`. We will use this both with `p` an external
input (frozen coefficients) and `p=y` for the quasilinear equation. -/
def Box.PDE (p y f : ℝ → Y ι) :=
  ∀ t ∈ B.I.set, ∀ x, HasDerivWithinAt (fun s => (y s).value x)
    ((B.rhs p y t + f t).value x) B.I.set t

private def err := fun t => lift (act (B.principal p t - B.principal q t) (z t))

variable {B p q y z f g}

private lemma frozen {A : LinearEq ι}
    (h : ∀ t ∈ B.I.set, ∀ x, slice A t x = (B.principal p t x, 0)) :
    B.PDE p y f ↔ A.pairEq f y B.I.set := by
  unfold Box.PDE LinearEq.pairEq
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have e : A.spatial t (y t) = B.rhs p y t := by
    unfold LinearEq.spatial Box.rhs
    refine Prod.ext rfl (funext fun x => ?_)
    change (slice A t x).spatial (y t) x = (B.principal p t x).spatial (y t) x
    rw [h t ht x, Coeff.spatial]
    funext i
    simp [Coeff.lower, Coeff.low]
  rw [e]

lemma Box.PDE.kin (hy : B.PDE p y f) (hf : ∀ t, (f t).1 = 0) : Kin B.I y := by
  intro t ht x
  have h : HasDerivWithinAt (fun s => (y s).1 x) ((y t).2 x + (f t).1 x) _ _ :=
    (hy t ht x).fst
  simpa [hf t] using h

lemma Box.PDE.congr (hy : B.PDE p y f) (h : EqOn q p B.I.set) (hg : EqOn g f B.I.set) :
    B.PDE q y g := by
  intro t ht x
  have d := hy t ht x
  unfold rhs principal at d ⊢
  rwa [h ht, hg ht]

lemma Box.PDE.sub (hk : 4 ≤ k)
    (hy : B.PDE p y f) (hz : B.PDE p z g) (py : YPath k B.I.set y) (pz : YPath k B.I.set z) :
    B.PDE p (y-z) (f-g) := by
  intro t ht x
  have e : B.rhs p (y-z) t = B.rhs p y t - B.rhs p z t :=
    Prod.ext rfl (funext fun _ =>
      WP.spatial_sub _ ((py.has t ht).lower hk) ((pz.has t ht).lower hk) _)
  rw [e, Pi.sub_apply, sub_add_sub_comm]
  exact (hy t ht x).sub (hz t ht x)

private lemma change_p (hz : B.PDE q z g) :
    B.PDE p z (g - err B p q z) := by
  intro t ht x
  have e : err B p q z t = B.rhs p z t - B.rhs q z t := by
    refine Prod.ext (sub_self _).symm (funext fun v => ?_)
    let a := B.principal p t v
    let b := B.principal q t v
    change WP.spatial (a-b) (z t) v = a.spatial _ _ - b.spatial _ _
    simp only [WP.spatial, WP.c, WP.d, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub, sub_smul,
      Finset.sum_sub_distrib]
    exact sub_add_sub_comm ..
  rw [Pi.sub_apply, e,
    show B.rhs p z t + (g t - (B.rhs p z t - B.rhs q z t)) = B.rhs q z t + g t by abel]
  exact hz t ht x

/-- Solve the frozen equation even at level m+1. -/
lemma linear (h : Regime m M r) (hp : B.Admissible p)
    {d : Y ι} (hd : YHas (m+1) d) (hf : YPath (m+1) B.I.set f) :
    ∃ y, YPath (m+1) B.I.set y ∧ B.PDE p y f ∧ y B.I.t₀ = d := by
  obtain ⟨_, _, fr⟩ := freeze ι h
  obtain ⟨A, a, eq⟩ := fr hp
  obtain ⟨y, py, sol, init⟩ := a.valid.pair B.I.lt B.I.mem (by have := h.level; omega) hd hf
  exact ⟨y, py, (frozen eq).mpr sol, init⟩

variable (ι) (h : Regime m M r) (lo : m ≤ k) (hi : k ≤ m+1)
include h lo hi

/-- Linear energy estimate at either level in a box. -/
lemma frozen_energy {L} (hL : 0 < L) :
    ∃ K > 0, ∃ C > 0, ∀ {B : Box ι m M r} {p y f}, B.Admissible p →
      YPath k B.I.set y → YPath k B.I.set f → B.PDE p y f →
      WeightEst k B.I L K C y f := by
  obtain ⟨N, n, fr⟩ := freeze ι h
  have hk : 4 ≤ k := by have := h.level; omega
  obtain ⟨K, hK, C, hC, en⟩ := energy ι hk N hL
  refine ⟨K, hK, C, hC, ?_⟩
  intro B p y f hp py pf eq
  obtain ⟨A, a, hs⟩ := fr hp
  exact en (B.len.trans n)
    (a.lower (Nat.cast_le.mpr hi) (fun _ => (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity)))
    py pf ((frozen hs).mp eq)

/-- Compare two solutions at level k. Pay for:

* mismatch in data (`D`) and prescribed forcing (`F`), with
  forcing gaining a factor of length;
* difference of semilinear terms (`l, l'`), assumed controlled directly;
* changing the coefficients from `q` to `p`, multiplying the smoother
  solution `z`.

We allow the size of `p-q` to be paid either with `y-z` or directly
with `e` in the chosen weight. Then the total cost due to `e` is
`e/2`, good for a contraction.
-/
private lemma compare_energy {H L} (hH : 0 ≤ H) (hL : 0 < L) :
    ∃ K > 0, ∃ C > 0,
      ∀ {B : Box ι m M r} {p q y z l l' f g}, B.Admissible p → B.Admissible q →
      YPath k B.I.set y → YBound (k+1) B.I.set z H →
      B.PDE p y (l + f) → B.PDE q z (l' + g) →
      YPath k B.I.set (l-l') →
      ∀ {D F e}, ynorm k (y B.I.t₀ - z B.I.t₀) ≤ D →
      YBound k B.I.set (f-g) F → 0 ≤ e →
      (∀ t ∈ B.I.set, ynorm k (l t - l' t) ≤ L * ynorm k (y t - z t)) →
      (∀ t ∈ B.I.set, ynorm m (p t - q t) ≤ ynorm k (y t - z t) + e * B.I.w K t) →
      Env k B.I K (C * (D + B.I.len*F) + e/2) (y-z) := by
  have hm := h.level
  have hk : k-1 ≤ m := by omega
  obtain ⟨P, hP, pcost⟩ := principal_lip ι h
  obtain ⟨A, hA, acost⟩ := act_bound ι (show 3 ≤ k by omega)
  obtain ⟨K, hK, C, hC, en⟩ := frozen_energy ι h lo hi (by positivity : 0 < L+A*P*H)
  refine ⟨K, hK, C, hC, ?_⟩
  intro B p q y z l l' f g hp hq py bz ey ez pl D F e hd bf he bl bp

  -- Difference equation in the p evolution
  have pz := bz.path
  have pf := bf.path
  have low := pz.lower (Nat.le_succ k)
  have pe : YPath k B.I.set (err B p q z) :=
    lift_path (act_path (by omega)
      (((principal_path h hp).sub (principal_path h hq)).lower hk) pz)
  have eq := Box.PDE.sub (by omega) ey (change_p ez) py low
  rw [show l + f - (l' + g - err B p q z) = f-g + ((l-l') + err B p q z) by abel] at eq
  have pn := pl.add pe

  -- Forcing cost
  have nn := (ynorm_nonneg ..).trans (bf.le _ B.I.mem)
  refine en hp (py.sub low) (pf.add pn) eq hd nn he (fun t ht => ?_)
  refine ((pf.has _ ht).ynorm_add_le (pn.has _ ht)).trans (add_le_add (bf.le _ ht) ?_)
  rw [add_mul]
  refine ((pl.has _ ht).ynorm_add_le (pe.has _ ht)).trans (add_le_add ((bl t ht).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg he B.I.w_pos.le)) hL.le
  rw [err, ynorm_lift]
  have cost := acost ((pcost hp hq _ ht).lower (Nat.cast_le.mpr hk)) (pz.has t ht) (bz.le t ht)
  refine cost.le.trans ?_
  rw [← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (bp t ht) (by positivity)

omit lo hi

/-- Compare semilinear solutions (frozen coefficients, cutoff).
Use at level m: then a level-(m+1) solution serves as reference and we
need no bound on y. -/
lemma cut_compare {δ} (d : Radius ι m M r δ) {H} (hH : 0 ≤ H) :
    ∃ K > 0, ∃ C > 0,
      ∀ {B : Box ι m M r} {p q y z f g}, B.Admissible p → B.Admissible q →
      YPath m B.I.set y → YBound (m+1) B.I.set z H →
      B.PDE p y (B.cut δ y + f) → B.PDE q z (B.cut δ z + g) →
      ∀ {D F e}, ynorm m (y B.I.t₀ - z B.I.t₀) ≤ D →
      YBound m B.I.set (f-g) F → Env m B.I K e (p-q) →
      Env m B.I K (C * (D + B.I.len*F) + e/2) (y-z) := by
  have s := Nat.le_succ m
  have := h.pos
  obtain ⟨L, hL, l⟩ := cut_lip h d le_rfl s (by positivity : 0 ≤ M+1)
  obtain ⟨K, hK, C, hC, cmp⟩ := compare_energy ι h le_rfl s hH hL
  refine ⟨K, hK, C, hC, ?_⟩
  intro B p q y z f g hp hq py bz ey ez D F e hd bf he
  have low := bz.path.lower s
  exact cmp hp hq py bz ey ez
    ((cut_path h d le_rfl s py).sub (cut_path h d le_rfl s low)) hd bf he.nonneg
    (fun t ht => l B ht (py.has _ ht) (low.has _ ht) (·.bound) (·.bound))
    (fun t ht => le_add_of_nonneg_of_le (ynorm_nonneg ..) (he t ht))

/-- Compare full quasilinear solution with smoother center at high regularity.
We don't need an a priori high bound for y. This is helpful for the
existence-near-reference argument. -/
lemma high_compare :
    ∃ C > 0,
      ∀ {B : Box ι m M r} {y f g}, B.Admissible y →
      YPath (m+1) B.I.set y → YBound (m+2) B.I.set B.c M →
      B.PDE y y (B.low y + f) → B.PDE B.c B.c (B.low B.c + g) →
      ∀ {e}, ynorm (m+1) (y B.I.t₀ - B.c B.I.t₀) ≤ e →
      YBound (m+1) B.I.set (f-g) e →
      ∀ t ∈ B.I.set, ynorm (m+1) (y t - B.c t) ≤ C * e := by
  have s := Nat.le_succ m
  have hm := h.pos
  obtain ⟨L, hL, l⟩ := low_lip ι h s le_rfl hm.le
  obtain ⟨K, hK, C, hC, cmp⟩ := compare_energy ι h s le_rfl hm.le hL
  refine ⟨C * (1+M) * Real.exp (K*M), by positivity, ?_⟩
  intro B y f g hy py bc ey ec e hd bf t ht
  have hc := center_ok B h
  have low := bc.lower (Nat.le_succ _)
  have est := cmp hy hc py bc ey ec
    ((low_path h s le_rfl Subset.rfl py hy.inside).sub
      (low_path h s le_rfl Subset.rfl low.path hc.inside))
    hd bf (le_refl 0)
    (fun v hv => l (hy.inside _ hv) (hc.inside _ hv) (py.has _ hv)
      (low.path.has _ hv) (low.le _ hv))
    (fun v hv => by simpa using ((py.has _ hv).sub (low.path.has _ hv)).ynorm_lower s)
  refine (est.uniform hK.le B.len t ht).trans ?_
  rw [zero_div, add_zero, mul_right_comm _ _ e, mul_assoc C (1+M) e, add_mul 1, one_mul]
  have nn := (ynorm_nonneg ..).trans hd
  have := B.len
  gcongr

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pick
