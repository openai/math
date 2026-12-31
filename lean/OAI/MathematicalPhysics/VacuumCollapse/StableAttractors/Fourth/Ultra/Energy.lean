module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraNorm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Mono
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg

/-!
# Power bounds on smooth fields; short-time energy

* Basic operations on slice bounds: `HB` means the spatial H norm
  has the indicated power bound; `YB` similarly for Y on pairs.
  Also moderate (`HM`, `YM`) and negligible (`HN`, `YN`) variants.
* Short-time energy estimates with conservative exponents on
  sufficiently short times. `Budget.tame` applies `Wave.linear_energy`;
  see in particular `Budget.step`, `Budget.short_energy`, `Gentle.band`
  and `Budget.compare_negl` for consequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Price

namespace FastFinite

-- Speed up repeated synthesis of finite-dimensionality on coefficient and component types.

attribute [scoped instance high] Module.Finite.pi Module.Finite.self

theorem coeff (ι : Type) [Fintype ι] : FiniteDimensional ℝ (Wave.Coeff ι) :=
  inferInstance

attribute [scoped instance high] coeff

end FastFinite

open scoped FastFinite
open Slab Slab.SM

variable {ι : Type} [Fintype ι]
    {k : Scale} {n m : ℕ} {a b : ℝ}
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-! ## Slice bounds -/

section Scalar

theorem smaller {V : ℋ (Type*)} [∀ [Cur], Norm V] {x : ℋ ℝ} {y : ℋ V}
    (h : k.Bd b x) (hxy : Ev (‖y‖ ≤ x)) : k.Bd b y :=
  h.mono_left (hxy.mono fun hx => hx.trans (le_abs_self _))

theorem smaller' {x y : ℋ ℝ} (h : k.Bd b x)
    (hn : ∀ [Cur], 0 ≤ y) (hxy : Ev (y ≤ x)) : k.Bd b y :=
  smaller h (hxy.mono fun h => (Real.norm_of_nonneg hn).trans_le h)

theorem bd_const_mul {x : ℋ ℝ} (c : ℝ) (h : k.Bd b x) : k.Bd b (c * x) :=
  ((k.const_bd c).mul h).mono (zero_add b).le

end Scalar

section Bounds

/-- Power ball of an internal seminorm (ordinary function here).
Used to share the algebra of these bounds. -/
def costBall {A : Type} [AddCommGroup A] [Module ℝ A]
    (k : Scale) (f : A → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    (ha : ∀ x y, f (x+y) ≤ f x + f y)
    (hs : ∀ c : ℝ, ∀ x, f (c • x) = |c| * f x) : PowerBall k A where
  Bd b x := k.Bd b (f x)
  zero := Scale.Bd.zero.congr (Ev.all hz.symm)
  add hx hy := smaller' (hx.add hy) (hn _) (Ev.all (ha _ _))
  smul hc hx := (hc.norm.mul hx).congr (Ev.all (hs _ _).symm)
  mono := Scale.Bd.mono
  congr hx he := hx.congr (he.mono fun he => congrArg f he)

def hBall (k : Scale) (n : ℕ) : PowerBall k (Sp E) :=
  costBall k (H n) (H_nonneg n) (H_zero n) (H_add_le n) (H_smul n)

def yBall (k : Scale) (n : ℕ) : PowerBall k (Data E) :=
  costBall k (Y n) (Y_nonneg n) (Y_zero n) (Y_add_le n) (Y_smul n)

abbrev HB (k : Scale) (n : ℕ) := (hBall (E := E) k n).Bd
abbrev YB (k : Scale) (n : ℕ) := (yBall (E := E) k n).Bd
abbrev HM (k : Scale) (n : ℕ) := (hBall (E := E) k n).Modt
abbrev YM (k : Scale) (n : ℕ) := (yBall (E := E) k n).Modt
abbrev HN (k : Scale) (n : ℕ) := (hBall (E := E) k n).Negl
abbrev YN (k : Scale) (n : ℕ) := (yBall (E := E) k n).Negl

variable {u : ℋ (Sp E)} {p : ℋ (Data E)}

theorem HB.raw (h : HB k n b u) : k.Bd b (H n u) := h
theorem YB.raw (h : YB k n b p) : k.Bd b (Y n p) := h

theorem HB.lower (h : HB k n b u) (hm : m ≤ n) : HB k m b u :=
  smaller' h.raw (H_nonneg ..) (Ev.all (H_mono hm _))

theorem YB.lower (h : YB k n b p) (hm : m ≤ n) : YB k m b p :=
  smaller' h.raw (Y_nonneg ..) (Ev.all (Y_mono hm _))

theorem YB.fst (h : YB k n b p) : HB k n b p.1 :=
  smaller' h.raw (H_nonneg ..) (Ev.all (H_fst_le ..))

theorem YB.snd (h : YB k n b p) : HB k (n-1) b p.2 :=
  smaller' h.raw (H_nonneg ..) (Ev.all (H_snd_le ..))

theorem yb (h : HB k n b p.1) (h' : HB k (n-1) b p.2) : YB k n b p :=
  h.raw.add h'.raw

theorem HB.compL (h : HB k n b u) (L : E →L[ℝ] F) :
    HB k n b (SM.compL L u) :=
  smaller' (bd_const_mul ‖L‖ h.raw) (H_nonneg ..) (Ev.all (H_compL ..))

theorem HB.derivs (h : HB k n b u) (w : List (Fin 3)) (hm : m+w.length ≤ n) :
    HB k m b (SM.derivs w u) :=
  smaller' (h.lower hm).raw (H_nonneg ..) (Ev.all (H_derivs ..))

theorem HB.deriv (h : HB k n b u) (i : Fin 3) (hm : m+1 ≤ n) :
    HB k m b (SM.deriv i u) :=
  h.derivs [i] hm

theorem HB.eval (h : HB k n b u) (hn : 2 ≤ n) (x : ℋ (X 3)) : k.Bd b (u x) := by
  obtain ⟨C, he⟩ := eval_le_H (E := E)
  exact smaller (bd_const_mul C (h.lower hn).raw) (Ev.all (he ..))

end Bounds

section TorusBounds

open Torus

variable {u : ℋ (Sp E)} {v : ℋ (Sp F)}

theorem HB.hnorm (h : HB k n b u) : k.Bd b (Torus.hnorm n u) := by
  obtain ⟨C, hC⟩ := hnorm_le_H (E := E) n
  exact smaller' (bd_const_mul C h.raw) (hnorm_nonneg ..) (Ev.all (hC _))

theorem HB.of_hnorm (h : k.Bd b (Torus.hnorm n u)) : HB k n b u := by
  obtain ⟨C, hC⟩ := H_le_hnorm (E := E) n
  exact smaller' (bd_const_mul C h) (H_nonneg ..) (Ev.all (hC _))

theorem HB.of_Bd {x : ℋ ℝ} (hx : k.Bd b x) (h : Ev (Torus.Bd n u x)) :
    HB k n b u :=
  HB.of_hnorm (smaller' hx (hnorm_nonneg ..) (h.mono fun h => h.le))

theorem HB.torus (h : HB k n b u) (ha : b < a) :
    Ev (Torus.Bd n u (k.val ^ a)) :=
  (h.hnorm a ha).mono fun hx => ⟨Sp.has .., (le_abs_self _).trans hx⟩

theorem HB.of_derivs
    (h : ∀ w, w.length ≤ n → ∀ x : ℋ (X 3), k.Bd b (SM.derivs w u x)) :
    HB k n b u := by
  obtain ⟨C, -, hC⟩ := torus_bd_contDiff E 3 n
  apply Scale.Bd.close
  intro c hc
  apply HB.of_Bd (bd_const_mul C (k.pow_mag c).bd)
  have e : Ev (∀ w, w.length ≤ n → ∀ x, ‖SM.derivs w u x‖ ≤ k.val ^ c) :=
    Ev.forall_words fun w hw => Ev.forall_iff.mpr fun x => h w hw x c hc
  evt [e]
  exact hC u.per (u.smooth.of_le (by exact_mod_cast le_top (a := (n : ℕ∞))))
    (fun w hw x _ => by rw [← derivs_apply]; exact e w hw x)

theorem HB.bilin {r : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    (hu : HB k n a u) (hv : HB k m b v)
    (B : E →L[ℝ] F →L[ℝ] G) (hn : r ≤ n) (hm : r ≤ m) (ht : r+2 ≤ n+m) :
    HB k r (a+b) (SM.bil B u v) := by
  obtain ⟨C, -, he⟩ := Torus.bd_bilin (E := E) (F := F) (G := G)
    3 n m r (Nat.cast_le.mpr hn) (Nat.cast_le.mpr hm) (by price only) (by price only [ht])
  exact HB.of_Bd ((bd_const_mul (C * ‖B‖) hu.hnorm).mul hv.hnorm)
    (Ev.all (he B (u.has _).bd (v.has _).bd))

theorem HB.bil {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (hu : HB k n a u) (hv : HB k n b v)
    (B : E →L[ℝ] F →L[ℝ] G) (hn : 2 ≤ n) :
    HB k n (a+b) (SM.bil B u v) :=
  hu.bilin hv B le_rfl le_rfl (by omega)

end TorusBounds

section Slices

variable {t : ℋ ℝ} {u : ℋ (St E)}

theorem HB.of_slice
    (h : ∀ w, w.length ≤ n → ∀ x : ℋ (X 3), k.Bd b (SM.derivs w u (X.cons t x))) :
    HB k n b (slice t u) :=
  HB.of_derivs (fun w hw x => (h (w.map Fin.succ) (by simpa using hw) x).congr
    (Ev.all (by intro; rw [derivs_slice, slice_apply])))

theorem HB.slice_derivs (h : HB k n b (slice t u)) {w : List (Fin 4)} (hw : w.count 0 = 0)
    (hlen : m+w.length ≤ n) : HB k m b (slice t (SM.derivs w u)) := by
  have pos (i) (hi : i ∈ w) : i ≠ 0 := fun he => List.count_eq_zero.mp hw (he ▸ hi)
  obtain ⟨v, rfl⟩ : ∃ v : List (Fin 3), v.map Fin.succ = w :=
    ⟨w.pmap Fin.pred pos, by simp [List.map_pmap, List.pmap_eq_map]⟩
  simpa only [derivs_slice] using h.derivs v (by simpa using hlen)

theorem perm_time {w : List (Fin 4)} (hw : 0 < w.count 0) :
    w.Perm (w.erase 0 ++ [0]) :=
  (List.perm_cons_erase (List.count_pos_iff.mp hw)).trans
    (List.perm_append_comm (l₁ := [0]))

theorem YB.slice_derivs (h : YB k n b (data t u)) {w : List (Fin 4)}
    (hw : w.count 0 ≤ 1) (hlen : m+w.length ≤ n) :
    HB k m b (slice t (derivs w u)) := by
  rcases (w.count 0).eq_zero_or_pos with he | he
  · exact h.fst.slice_derivs he hlen
  have hp := perm_time he
  simp only [derivs_perm hp, derivs_append]
  apply h.snd.slice_derivs (by rw [List.count_erase_self]; omega)
  rw [hp.length_eq, List.length_append] at hlen
  simp only [List.length_singleton] at hlen
  omega

end Slices

theorem accel_bound {G : ℋ (Medium ι)} {t : ℋ ℝ} {u : ℋ (St (ι → E))}
    (hg : HB k n a (slice t G)) (hu : YB k (m+2) b (data t u))
    (hm : n ≤ m) (h2 : 2 ≤ m) :
    HB k n (a+b) (slice t (accel G u)) := by
  simp only [accel_eq, map_sum, slice_bil]
  apply PowerBall.Bd.sum
  intro s _
  exact hg.bilin (hu.slice_derivs s.count_time (show m+_ ≤ _ from
    Nat.add_le_add_left s.length_part m)) s.form le_rfl hm (by omega)

section Sums

variable {I : Type*} {s : ℋ (Finset I)} {f : ℋ (I → Sp E)} {p : ℋ (I → Data E)}

theorem HB.sum (hs : k.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → HB k n b (f i)) :
    HB k n (a+b) (∑ i ∈ s, f i) :=
  smaller' (hs.hsum (f := fun i => H n (f i)) h) (H_nonneg ..) (Ev.all (H_sum_le ..))

theorem YB.sum (hs : k.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → YB k n b (p i)) :
    YB k n (a+b) (∑ i ∈ s, p i) :=
  smaller' (hs.hsum (f := fun i => Y n (p i)) h) (Y_nonneg ..) (Ev.all (Y_sum_le ..))

theorem YN.sum (hs : k.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → YN k n (p i)) :
    YN k n (∑ i ∈ s, p i) := by
  obtain ⟨a, ha⟩ := hs
  intro b
  exact (YB.sum ha fun i hi => h i hi (b-a)).mono (by price only)

end Sums

/-!
## Setup for energy

We keep two scale parameters k and k₀:
* k always the scale relative to which we state estimates. High coefficient
  derivatives are inexpensive in k powers.
* k₀ the inverse time step for the applications here. Low coefficients are
  inexpensive even in k₀ powers. k₀ ≤ k. Usually the scales coincide.
-/

variable {k₀ : Scale}

open Wave (WP)

section Gap

private theorem diff_a (p q : WP) (i j : Fin 3) :
    ‖p.a i j - q.a i j‖ ≤ (1 + ‖p‖ + ‖q‖) * ‖p-q‖ := by
  have hd (p : WP) (i : Fin 3) : ‖p.d i‖ ≤ ‖p‖ :=
    (norm_le_pi_norm p.d i).trans (le_max_right ..)
  have hc (p : WP) (i j : Fin 3) : ‖p.c i j‖ ≤ ‖p‖ :=
    (norm_le_pi_norm (p.c i) j).trans ((norm_le_pi_norm p.c i).trans (le_max_left ..))
  calc
    _ = ‖(p-q).c i j + p.d i * (p-q).d j + q.d j * (p-q).d i‖ := by
      simp only [Wave.WP.a, Wave.WP.c, Wave.WP.d, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
      price only
    _ ≤ _ := by
      rw [add_mul, add_mul, one_mul]
      exact (norm_add₃_le ..).trans (add_le_add
        (add_le_add (hc ..) (norm_mul_le_of_le (hd ..) (hd ..)))
        (norm_mul_le_of_le (hd ..) (hd ..)))

theorem diff_quad (p q : WP) (ξ : X 3) :
    |p.quad ξ - q.quad ξ| ≤ 9 * ((1 + ‖p‖ + ‖q‖) * ‖p-q‖) * ‖ξ‖^2 := by
  let M := (1 + ‖p‖ + ‖q‖) * ‖p-q‖
  simp only [Wave.WP.quad, ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, M * ‖ξ‖ * ‖ξ‖ := by
      rw [← Real.norm_eq_abs]
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
      exact norm_mul_le_of_le (norm_mul_le_of_le (diff_a ..) (norm_le_pi_norm ξ i))
        (norm_le_pi_norm ξ j)
    _ = _ := by
      simp only [M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      price only

/-- Cost of strict positivity of the principal spatial form. -/
def Gap (k : Scale) (δ : ℝ) (p : ℋ WP) : Prop :=
  ∀ b > δ, Ev (∀ ξ, ‖ξ‖^2 ≤ k.val ^ b * p.quad ξ)

variable {p q : ℋ WP} {δ : ℝ}

theorem Gap.mono (hp : Gap k δ p) (ha : δ ≤ a) : Gap k a p :=
  fun b hb => hp b (ha.trans_lt hb)

theorem bd_close {V : Type} [SeminormedAddCommGroup V] {x y : ℋ V}
    (hx : k.Bd b x) (hy : k.Bd a (y-x)) (hab : a ≤ b) :
    k.Bd b y :=
  ((hy.mono hab).add hx).congr (Ev.all (sub_add_cancel ..))

theorem Gap.close (hp : Gap k δ p) (hδ : δ < 0.1) (hs : k.Bd 0.1 p)
    (h : k.Bd (-1) (q-p)) : Gap k δ q := by
  intro b hb
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hb hδ)
  have hq := bd_close hs h (by price only)
  let E : ℋ ℝ := 9 * ((1 + ‖q‖ + ‖p‖) * ‖q-p‖)
  have one := (k.const_bd (1 : ℝ)).mono (by price only : (0 : ℝ) ≤ 0.1)
  have he : k.Bd (0.1 + -1) E :=
    bd_const_mul 9 (((one.add hq.norm).add hs.norm).mul h.norm)
  -- The error coefficient E plus k^(-b) is still smaller than k^(-a).
  have small := (he.add_max (k.pow_mag b).inv.bd).ev_lt (k.pow_mag a).inv.lo (by price only [ha'])
  evt [hp a ha, small] with gap small
  intro ξ
  have diff : |q.quad ξ - p.quad ξ| ≤ E * ‖ξ‖^2 := diff_quad ..
  have pp (x) := Real.rpow_pos_of_pos k.pos x
  apply (inv_mul_le_iff₀ (pp _)).mp
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pp _).le)] at small
  have sep := mul_le_mul_of_nonneg_right ((le_abs_self _).trans small.le) (sq_nonneg ‖ξ‖)
  rw [add_mul] at sep
  price only [sep, diff, (inv_mul_le_iff₀ (pp _)).mpr (gap ξ)]

variable {G : ℋ (Medium ι)}

theorem Bounds.Gap (h : Bounds k δ G) (y : ℋ (X 4)) :
    Ultra.Gap k δ (G y).p := by
  intro b hb
  refine Ev.forall_iff.mpr fun ξ => ?_
  evt [h.gap y ξ (b-δ) (sub_pos.mpr hb), h.wave] with hg hw
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg k.pos.le _) ((hw y).quad_nonneg ξ)),
    ← mul_assoc, ← Real.rpow_add k.pos, sub_add_cancel] at hg
  exact (le_abs_self _).trans hg

theorem bounds_of_gap
    (hsym : Ev (∀ y i j, (G y).p.c i j = (G y).p.c j i))
    (hs : ∀ y : ℋ (X 4), k.Bd δ (G y).p)
    (hg : ∀ y : ℋ (X 4), Gap k δ (G y).p) : Bounds k δ G where
  wave := by
    refine Ev.forall_iff.mpr fun y => ?_
    evt [hsym, hg y (δ+1) (by price only)] with hsym h
    exact ⟨hsym y, Wave.WP.quad_pos_of_bound (Real.rpow_pos_of_pos k.pos _) h⟩
  small := hs
  gap := by
    intro y ξ ε hε
    evt [hg y (ε+δ) (by price only [hε])] with h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ k.val^(ε+δ) * (G y).p.quad ξ := h ξ
      _ ≤ _ := by
        rw [Real.rpow_add k.pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg k.pos.le _)

end Gap

/-- Low coefficients and hyperbolicity cost, on a prescribed time range. -/
structure Calm (k₀ : Scale) (T : ℋ (Set ℝ)) (P : ℋ (Medium ι)) : Prop where
  wave : Ev (IsWave P)
  gap (y : ℋ (X 4)) : Ev (y 0 ∈ T) → Gap k₀ 0.00001 (P y).p
  low (y : ℋ (X 4)) : Ev (y 0 ∈ T) → ∀ w, w.length ≤ 5 →
    k₀.Bd 0.00001 (derivs w P y)

/-- Budget for one-step estimates at level n. -/
structure Budget (k k₀ : Scale) (T : ℋ (Set ℝ)) (P : ℋ (Medium ι))
    (n : ℕ) : Prop extends Calm k₀ T P where
  slow : Ev (k₀.val ≤ k.val)
  high (t : ℋ ℝ) : Ev (t ∈ T) → HB k (n-1) (0.00001*n) (slice t P)

/-- Take steps inside the prescribed time range. -/
def Span (k₀ : Scale) (T : ℋ (Set ℝ)) (s t : ℋ ℝ) : Prop :=
  Ev (s ≤ t ∧ t-s ≤ 10/k₀.val ∧ Set.Icc s t ⊆ T)

variable {T : ℋ (Set ℝ)} {s t : ℋ ℝ} {G P : ℋ (Medium ι)}

theorem Span.left (h : Span k₀ T s t) : Ev (s ∈ T) :=
  h.mono fun h => h.2.2 ⟨le_rfl, h.1⟩

theorem Span.right (h : Span k₀ T s t) : Ev (t ∈ T) :=
  h.mono fun h => h.2.2 ⟨h.1, le_rfl⟩

theorem Span.init (h : Span k₀ T s t) {r : ℋ ℝ} (hr : Ev (r ∈ Set.Icc s t)) :
    Span k₀ T s r := by
  evt [h, hr]
  exact ⟨hr.1, (sub_le_sub hr.2 le_rfl).trans h.2.1,
    fun _ hx => h.2.2 ⟨hx.1, hx.2.trans hr.2⟩⟩

omit [FiniteDimensional ℝ E] in
theorem Quiet.derivs {δ : ℝ} {u : ℋ (St E)} (h : Quiet k δ u) (w) (y : ℋ (X 4)) :
    k.Bd (δ * (w.length + 1 : ℝ)) (SM.derivs w u y) :=
  (h w y).congr (Ev.all (derivs_apply ..).symm)

theorem calm_of_quiet
    (hg : Bounds k₀ 0.000001 G) (hq : Quiet k₀ 0.000001 G) :
    Calm k₀ T G where
  wave := hg.wave
  gap y _ := (hg.Gap y).mono (by price only)
  low y _ w hw := (hq.derivs w y).mono (by price only [hw])

theorem Calm.budget (h : Calm k₀ T G)
    (hs : Ev (k₀.val ≤ k.val)) (hq : Quiet k 0.000001 G)
    (hn : 1 ≤ n) : Budget k k₀ T G n where
  toCalm := h
  slow := hs
  high _ _ := HB.of_slice fun w hw _ => (hq.derivs w _).mono (by price only [hn, hw])

theorem Calm.small (h : Calm k₀ T P) {y : ℋ (X 4)} (hy : Ev (y 0 ∈ T)) :
    k₀.Bd 0.00001 (P y).p :=
  (h.low y hy [] (by decide)).mono_left (Ev.all (le_max_left ..))

theorem Calm.close (hg : Calm k₀ T G) (hw : Ev (IsWave P))
    (h : ∀ y : ℋ (X 4), Ev (y 0 ∈ T) → ∀ w, w.length ≤ 5 →
      k₀.Bd (-1) (derivs w (P-G) y)) :
    Calm k₀ T P where
  wave := hw
  gap y hy := (hg.gap y hy).close (by price only) ((hg.small hy).mono (by price only))
    ((h y hy [] (by decide)).mono_left (Ev.all (le_max_left ..)))
  low y hy w hl := bd_close (hg.low y hy w hl)
    ((h y hy w hl).congr (Ev.all (by intro; rw [map_sub, SM.sub_apply]))) (by price only)

theorem smaller_power {V : ℋ (Type*)} [∀ [Cur], Norm V] {x : ℋ V}
    (hx : k.Bd a x) (hk : Ev (k₀.val ≤ k.val)) (hab : a < b) (hb : b ≤ 0) :
    k₀.Bd b x := by
  refine .of_le ?_
  evt [hk, hx _ hab] with hk hx
  exact hx.trans (Real.rpow_le_rpow_of_nonpos k₀.pos hk hb)

variable {d : ℕ}

theorem Admissible.derivs (h : Admissible k n d a G T P)
    {y : ℋ (X 4)} (hy : Ev (y 0 ∈ T)) {w} (hw : w.length ≤ d) :
    k.Bd (-a) (SM.derivs w (P-G) y) :=
  (h.low w y hw hy).congr (Ev.all (derivs_apply ..).symm)

theorem Admissible.refl (h : Ev (IsWave G)) : Admissible k n d a G T G where
  wave := h
  level := .inr (Ev.all rfl)
  lower := Ev.all (fun _ => rfl)
  low w y _ _ := Scale.Bd.zero.congr (Ev.all (by
    intro
    rw [sub_self, ← derivs_apply, map_zero, SM.zero_apply]))
  high t _ := Scale.Bd.zero.congr (Ev.all (by intro; rw [sub_self, map_zero, H_zero]))

theorem Admissible.highHB (h : Admissible k n d a G T P) (ht : Ev (t ∈ T)) :
    HB k (n-1) (-a) (slice t (P-G)) :=
  h.high t ht

theorem Budget.perturb (hg : Budget k k₀ T G n)
    (ha : Admissible k n 5 10 G T P) : Budget k k₀ T P n where
  toCalm := hg.toCalm.close ha.wave fun _ hy _ hw =>
    smaller_power (ha.derivs hy hw) hg.slow (by price only) (by price only)
  slow := hg.slow
  high t ht := (((ha.highHB ht).mono (by price only)).add (hg.high t ht)).congr
    (Ev.all (by intro; rw [map_sub, sub_add_cancel]))

theorem Mild.calm {s : ℋ (Setup ι)} (h : Mild k 0.000001 s) :
    Calm k T s.base :=
  calm_of_quiet h.hyper h.quiet

theorem Mild.budget {s : ℋ (Setup ι)} (h : Mild k 0.000001 s) (hn : 1 ≤ n) :
    Budget k k T s.base n :=
  h.calm.budget (Ev.all le_rfl) h.quiet hn

/-! ## Short-step energy -/

section Travel

open Set

private theorem principal_dt (P : Medium ι) (y : X 4) :
    pd 0 (fun x => (P x).p) y = (derivs [0] P y).p :=
  pd_clm 0 (ContinuousLinearMap.fst ℝ _ _) (P.diffAt y)

theorem Calm.high (h : Calm k₀ T P) (ht : Ev (t ∈ T)) :
    HB k₀ 5 0.00001 (slice t P) :=
  HB.of_slice fun w hw _ => h.low _ ht w hw

private theorem coeff_low {I : ℋ (Set ℝ)} (h : Calm k₀ T P)
    (hst : Ev (I ⊆ T)) :
    Ev (Wave.LinearEq.Low P I (k₀.val ^ (0.0001 : ℝ))) := by
  let M : ℋ ℝ := k₀.val ^ (0.0001 : ℝ)
  have hq : Ev (∀ y, y 0 ∈ T → ∀ ξ, ‖ξ‖^2 ≤ M * (P y).p.quad ξ) :=
    Ev.forall_imp.mpr fun y hy => h.gap y hy _ (by price only)
  have hd : Ev (∀ y, y 0 ∈ T → ‖(derivs [0] P y).p‖ ≤ M) :=
    Ev.forall_imp.mpr fun y hy =>
      ((h.low y hy [0] (by decide)).mono_left (Ev.all (le_max_left ..))) _ (by price only)
  have hb : Ev (∀ t ∈ T, Torus.Bd ↑(5 : ℕ) (slice t P) M) :=
    Ev.forall_imp.mpr fun _ ht => (h.high ht).torus (by price only)
  norm_num only [Nat.cast_ofNat] at hb
  evt [hst, hq, hd, hb, h.wave] with hi hq hd hb hw
  exact {
    one := Real.one_le_rpow k₀.one_lt.le (by price only)
    c1 := fun _ _ => P.cat.fst
    cont := P.smooth.continuous.continuousOn
    good := fun x _ => hw x
    quad := fun _ hx => hq _ (hi hx)
    dt := fun x hx => by
      change ‖pd 0 (fun z => (P z).p) x‖ ≤ _
      rw [principal_dt]
      exact hd _ (hi hx)
    bd := fun _ ht => hb _ (hi ht) }

private theorem coeff_bounds (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Ev (Icc s t ⊆ T)) :
    Ev (Wave.LinearEq.Bounds P .raw (Icc s t) n
      (k₀.val ^ (0.0001 : ℝ)) (k.val ^ (0.0001*n : ℝ))) := by
  have hb : Ev (∀ t ∈ T, Torus.Bd ↑(n-1 : ℕ) (slice t P) (k.val ^ (0.0001*n : ℝ))) :=
    Ev.forall_imp.mpr fun _ ht => (h.high _ ht).torus (by price only [hn])
  simp only [Nat.cast_sub hn, Nat.cast_one] at hb
  evt [hst, hb, coeff_low h.toCalm hst] with hi hb hl
  exact {
    interval := ordConnected_Icc
    compact := isCompact_Icc
    low := hl
    nonneg := Real.rpow_nonneg k.pos.le _
    level := fun _ => by price only [hn]
    high := fun _ _ ht => hb _ (hi ht) }

private theorem ynorm_iff {u : ℋ (St E)} :
    k.Bd b (Wave.ynorm n (Wave.ydata u t)) ↔ YB k n b (data t u) := by
  constructor
  · intro h
    exact yb (HB.of_hnorm
        (smaller' h (Torus.hnorm_nonneg ..) (Ev.all (le_max_left ..))))
      (HB.of_hnorm
        (smaller' h (Torus.hnorm_nonneg ..) (Ev.all (le_max_right ..))))
  · intro h
    exact smaller' (h.fst.hnorm.add h.snd.hnorm)
      (le_max_of_le_left (Torus.hnorm_nonneg ..)) (Ev.all (max_le
        (le_add_of_nonneg_right (Torus.hnorm_nonneg ..))
        (le_add_of_nonneg_left (Torus.hnorm_nonneg ..))))

private theorem lsol {n : ℕ} {a b : ℝ} {G : Medium ι} {u f : St (ι → E)}
    (hn : 1 ≤ n) (hab : a < b) (hu : applyOp G u = f) :
    Wave.LSol n (Icc a b) G f u where
  smooth := fun _ _ => u.cat
  eqn := fun _ _ => sub_eq_iff_eq_add'.mp (congrFun (op_eq_iff.mpr hu) _)
  path := Wave.yPath_ydata hab hn (fun _ _ => u.cat) (fun t _ => (slice t u).per)

private theorem source_ev {f : ℋ (St E)}
    (h : ∀ t' : ℋ ℝ, Ev (t' ∈ Icc s t) → HB k n b (slice t' f)) (ha : b < a) :
    Ev (∀ t' ∈ Icc s t, Torus.hnorm n (Wave.slice f t') ≤ k.val ^ a) :=
  Ev.forall_imp.mpr fun _ ht => ((h _ ht).torus ha).mono fun h => h.le

private theorem duration_bd (h : Span k₀ T s t) : k.Bd 0 (t-s) := by
  refine smaller (k.const_bd 10) ?_
  evt [h]
  price only [h.1, h.2.1, k₀.one_lt]

private theorem prefactor_bd (h : Span k₀ T s t)
    (hk : Ev (k₀.val ≤ k.val)) {C : ℝ} (hC : 0 < C) :
    k.Bd 0.01
      (C * (k₀.val ^ (0.0001 : ℝ))^100 *
        Real.exp (C * (k₀.val ^ (0.0001 : ℝ))^100 * (t-s))) := by
  let z : ℋ ℝ := C * (k₀.val ^ (0.0001 : ℝ))^100
  have hm : k.Bd 0.0001 (k₀.val ^ (0.0001 : ℝ)) := by
    apply Scale.Bd.of_le
    evt [hk]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg k₀.pos.le _)]
    exact Real.rpow_le_rpow k₀.pos.le hk (by price only)
  have hz := bd_const_mul C (hm.pow 100)
  have he : k.Bd 0 (Real.exp (z * (t-s))) := by
    apply smaller' (k.const_bd (Real.exp (10*C))) (Real.exp_nonneg _)
    evt [h]
    apply Real.exp_le_exp.mpr
    dsimp only [z]
    price +logs only [h.2.1, k₀.one_lt, hC]
  exact (hz.mul he).mono (by price only)

/-- Tame step estimate. The high coefficient derivative costs
enter only against a separate low-energy price `a`. -/
theorem Budget.tame (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Span k₀ T s t) {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f))
    (hi : YB k n b (data s u))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Icc s t) → HB k (n-1) b (slice r f))
    (hi' : YB k (min 5 n) a (data s u))
    (hf' : ∀ r : ℋ ℝ, Ev (r ∈ Icc s t) → HB k (min 5 n - 1) a (slice r f))
    {c : ℝ} (hc : 0.1 + max b (0.0001*n+a) ≤ c) :
    YB k n c (data t u) := by
  by_cases hlt : Ev (s < t)
  case neg =>
    have heq : Ev (s = t) := by
      evt [hst, Ev.not_iff.mpr hlt] with hst hn
      exact hst.1.antisymm (not_lt.mp hn)
    exact (hi.mono (by price only [hc])).congr (heq.mono fun h => by rw [h])
  obtain ⟨C, hC, hc'⟩ := Wave.linear_energy E ι n hn
  refine ynorm_iff.mp ?_

  have hd := duration_bd (k := k) hst
  have main := (ynorm_iff.mpr hi).add_max (hd.mul (k.pow_mag (b+0.01)).bd)
  have low := (ynorm_iff.mpr hi').add_max (hd.mul (k.pow_mag (a+0.01)).bd)
  have hw := (hd.mul (k.pow_mag (0.0001*n)).bd).mul low
  have bound := (prefactor_bd hst h.slow hC).mul (main.add_max hw)
  refine smaller' (bound.mono (by price only [hc]))
    (le_max_of_le_left (Torus.hnorm_nonneg ..)) ?_
  have hg := coeff_bounds h hn (hst.mono fun h => h.2.2)
  evt [hg, he, hlt, source_ev hf (by price only : _ < b+0.01),
    source_ev hf' (by price only : _ < a+0.01)] with hg he hlt f₁ f₂
  exact hc' hlt (left_mem_Icc.mpr hlt.le) hg (lsol hn hlt he)
    (Wave.hPath_slice (fun _ _ => f.cat) (fun r _ => (slice r f).per))
    f₁ f₂ t (right_mem_Icc.mpr hlt.le)

theorem Budget.step (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Span k₀ T s t) {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f))
    (hi : YB k n b (data s u))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Icc s t) → HB k (n-1) b (slice r f)) :
    YB k n (b+n) (data t u) :=
  h.tame hn hst he hi hf (hi.lower (min_le_right ..))
    (fun r hr => (hf r hr).lower (by omega)) (by price only [hn])

theorem Budget.step_negl (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Span k₀ T s t) {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp P u = f))
    (hi : YN k n (data s u))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Icc s t) → HN k (n-1) (slice r f)) :
    YN k n (data t u) :=
  fun c => (h.step hn hst he (hi (c-n)) (fun r hr => hf r hr _)).mono (by price only)

theorem solve_data (hw : Ev (IsWave P)) (s : ℋ ℝ) (p : ℋ (Datum ι)) (f : ℋ (Fld ι)) :
    Ev (data s (solve P s (p, f)) = p) :=
  hw.mono fun h => (solve_spec h ..).1

theorem solve_eq (hw : Ev (IsWave P)) (s : ℋ ℝ) (p : ℋ (Datum ι)) (f : ℋ (Fld ι)) :
    Ev (applyOp P (solve P s (p, f)) = f) :=
  hw.mono fun h => op_eq_iff.mp (solve_spec h ..).2

theorem Budget.solve_step (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Span k₀ T s t) {p : ℋ (Datum ι)} {f : ℋ (Fld ι)}
    (hp : YB k n b p)
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Icc s t) → HB k (n-1) b (slice r f)) :
    YB k n (b+n) (data t (solve P s (p, f))) :=
  h.step hn hst (solve_eq h.wave s p f)
    (hp.congr ((solve_data h.wave s p f).mono fun h => h.symm)) hf

theorem Budget.carry_step (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Span k₀ T s t) {p : ℋ (Datum ι)}
    (hp : YB k n b p) :
    YB k n (b+n) (U P s t p) :=
  h.solve_step hn hst hp (f := 0) (fun _ _ =>
    PowerBall.Bd.zero.congr (Ev.all (map_zero _).symm))

end Travel

private theorem unit_pair (n : ℕ) (p : Data E) :
    Y n ((Y n p)⁻¹ • p) ≤ 1 ∧ Y n p • ((Y n p)⁻¹ • p) = p := by
  by_cases hz : Y n p = 0
  · rw [Y_eq_zero.mp hz]
    simp
  · rw [smul_inv_smul₀ hz, Y_smul, abs_of_nonneg (inv_nonneg.mpr (Y_nonneg ..)),
      inv_mul_cancel₀ hz]
    exact ⟨le_rfl, rfl⟩

/-- Relative cost of a true homogeneous step (complex waves). -/
theorem Budget.short_energy (h : Budget k k₀ T P n)
    (hn : 1 ≤ n) (hst : Span k₀ T s t) (p : ℋ (Datum ι)) :
    k.g.Dom (Y n (U P s t p)) (k.val ^ (n+1 : ℝ) * Y n p) := by
  let q : ℋ (Datum ι) := (Y n p)⁻¹ • p
  have hq : YB k n 0 q :=
    smaller' (k.const_bd 1) (Y_nonneg ..) (Ev.all (unit_pair ..).1)
  have hv := (h.carry_step hn hst hq).raw
  have hd := (hv.mono (show (0 : ℝ)+n ≤ n+1 by price only)).dom.mul_real
    (Gauge.Dom.refl (a := Y n p))
  apply hd.congr
  evt []
  have e : Y n p • q = p := (unit_pair ..).2
  rw [mul_comm, ← abs_of_nonneg (Y_nonneg n p), ← Y_smul, ← map_smul, e]

/-! ## Spatial bands -/

/-- Smooth-coefficient budget, allowing all spatial band orders. -/
structure Gentle (k k₀ : Scale) (G : ℋ (Medium ι)) : Prop where
  slow : Ev (k₀.val ≤ k.val)
  quiet : Quiet k 0.000001 G
  calm : Calm k₀ Set.univ G

theorem Calm.sub {T' : ℋ (Set ℝ)} (h : Calm k₀ T P) (hs : Ev (T' ⊆ T)) :
    Calm k₀ T' P where
  wave := h.wave
  gap y hy := h.gap y (by evt [hs, hy]; exact hs hy)
  low y hy := h.low y (by evt [hs, hy]; exact hs hy)

theorem Gentle.budget (h : Gentle k k₀ G) (hn : 1 ≤ n) :
    Budget k k₀ T G n :=
  (h.calm.sub (Ev.all (fun _ => Set.mem_univ _))).budget h.slow h.quiet hn

theorem Mild.gentle {s : ℋ (Setup ι)} (h : Mild k 0.000001 s) :
    Gentle k k s.base :=
  ⟨Ev.all le_rfl, h.quiet, h.calm⟩

def HBand (k : Scale) (x b : ℝ) (u : ℋ (Sp E)) : Prop :=
  ∀ n, HB k n (b+x*n) u

variable {x y : ℝ}

theorem HBand.mono {u : ℋ (Sp E)} (h : HBand k x a u) (hab : a ≤ b) :
    HBand k x b u :=
  fun n => (h n).mono (by price only [hab])

theorem YBand.bound {p : ℋ (Data E)} (h : YBand k x b p) (hn : 1 ≤ n) :
    YB k n (b+x*n) p := h n hn

omit [FiniteDimensional ℝ E] in
theorem YBand.mono {p : ℋ (Data E)} (h : YBand k x a p)
    (hxy : x ≤ y) (hab : a ≤ b) :
    YBand k y b p :=
  fun n hn => (h n hn).mono (by price only [hxy, hab])

/-- Propagate a slice band without changing the exponent. -/
theorem Gentle.band (h : Gentle k k₀ G)
    (hst : Span k₀ T s t) (hx : 1 ≤ x) {u f : ℋ (St (ι → E))}
    (he : Ev (applyOp G u = f))
    (hi : YBand k x b (data s u))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → HBand k x b (slice r f)) :
    YBand k x (b+1) (data t u) := by
  have hf' (n : ℕ) (r : ℋ ℝ) (hr : Ev (r ∈ Set.Icc s t)) :
      HB k (n-1) (b+x*n) (slice r f) :=
    (hf r hr _).mono (by price only [hx])
  intro n hn
  exact (h.budget hn).tame hn hst he (hi.bound hn) (hf' n)
    (hi.bound (by omega)) (hf' _) (by price only [hx])

theorem Gentle.solve_band (h : Gentle k k₀ G)
    (hst : Span k₀ T s t) (hx : 1 ≤ x) {f : ℋ (Fld ι)} {p : ℋ (Datum ι)}
    (hp : YBand k x b p)
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → HBand k x b (slice r f)) :
    YBand k x (b+1) (data t (solve G s (p, f))) :=
  h.band hst hx (solve_eq h.calm.wave s p f)
    (fun _ hn => (hp.bound hn).congr ((solve_data h.calm.wave s p f).mono fun h => h.symm)) hf

theorem Admissible.diff_source (ha : Admissible k n d a G T P)
    (ht : Ev (t ∈ T)) {v : ℋ (St (ι → E))}
    (hv : YBand k x b (data t v)) :
    HB k (n-1) (-a+(b+x*(n+4))) (slice t (accel (P-G) v)) := by
  exact (accel_bound (ha.highHB ht) (hv.bound (show 1 ≤ n+2+2 by omega))
    (by omega) (by omega)).mono (by price only)

theorem diff_source_negl (ha : ∀ A, Admissible k n d A G T P)
    (ht : Ev (t ∈ T)) {v : ℋ (St (ι → E))}
    (hv : YBand k x b (data t v)) :
    HN k (n-1) (slice t (accel (P-G) v)) :=
  fun c => ((ha (b + x*(n+4)-c)).diff_source ht hv).mono (by price only)

/-- Perturbative comparison to a wave already controlled
on a spatial band. Its extra derivatives absorb the operator error. -/
theorem Budget.compare_negl (h : Budget k k₀ T P n)
    (ha : ∀ A, Admissible k n d A G T P)
    (hn : 1 ≤ n) (hst : Span k₀ T s t)
    {u v f g : ℋ (St (ι → E))}
    (hu : Ev (applyOp P u = f)) (hv : Ev (applyOp G v = g))
    (hi : YN k n (data s u - data s v))
    (hf : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → HN k (n-1) (slice r (f-g)))
    (hb : ∀ r : ℋ ℝ, Ev (r ∈ Set.Icc s t) → YBand k x b (data r v)) :
    YN k n (data t u - data t v) := by
  simp only [← map_sub] at hi ⊢
  apply h.step_negl hn hst (f := f-g + accel (P-G) v) _ hi
  · intro r hr
    simp only [map_add]
    exact (hf r hr).add (diff_source_negl ha (hst.init hr).right (hb r hr))
  · evt [hu, hv]
    rw [map_sub, hu, ← hv, ← applyOp_change, sub_add_sub_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
