module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Rigidity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness

/-!
# Parameters in Laurent calculus

Proof of `FamilyTheory`.

The rigidity in `ExpansionTheory` will let us recover the coefficients even
as a liftable family, using finite approximants tested on compact windows.
We also prove analyticity of coefficient recovery on arc families. Both
phenomena have a sharp form with no uniform bounds needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

-- Internal helpers share the ambient contracts.

set_option linter.unusedSectionVars false

noncomputable section

open ZoomCalc Filter

variable [TateTheory] [ExpansionTheory] [NeckTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

variable [Zoom] {A X S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Reps X S] {U : Set X} {e k x z : K} {p q r : ℝ}

local notation "unc" => Function.uncurry

namespace Params

/-! ## A compact window -/

def I : Set K := Set.Icc (-(1/2)) (1/2)

theorem half : ExactPrice 0 ((1:K)/2) := by
  simpa only [map_div₀, map_one, map_ofNat] using ExactPrice.real (show (1:ℝ)/2 ≠ 0 by norm_num)

theorem in_I : delta ⊆ I := by
  intro t ht
  have h := (High.abs_lt ht half.low).le
  rw [abs_of_pos (by norm_num : (0:K)<1/2)] at h
  exact abs_le.mp h

theorem I_sub : I ⊆ logDisk := fun _ ht =>
  half.price.of_abs_le ((abs_le.mpr ht).trans (le_abs_self _))

theorem windowPos (hz : z ∈ I) : 0 < 1 + z := by linarith only [hz.1]

theorem windowUnit (hz : z ∈ I) : ExactPrice 0 (1+z) :=
  ⟨Price.one.add (I_sub hz), half.low.of_abs_le
    (abs_le.mpr (by constructor <;> linarith only [hz.1, le_abs_self (1+z)]))⟩

theorem windowMem (hx : x ∈ belt e) (hz : z ∈ I) : x*(1+z) ∈ belt e :=
  belt_mul hx (windowPos hz) (windowUnit hz)

theorem compact_I : CompactZ I := by
  rw [I, ← Set.uIcc_of_le (by norm_num : -(1/2:K) ≤ 1/2), ← boxZ_set_k]
  exact MeasureZ.compact_set _

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem windowHigh {f : K → A} (hl : LiftsOn f I) (hp : ∀ t ∈ I, High p (f t)) :
    ∃ q, p < q ∧ ∀ t ∈ delta, Price q (f t) := by
  obtain ⟨t,ht,H⟩ := compact_I.exists_isMaxOn ⟨0,in_I zero_mem_delta⟩ (hl.post Cart.lifts_size)
  obtain ⟨q,hq,h⟩ := Cart.high_size.mpr (hp t ht)
  refine ⟨q,hq,fun u hu => Cart.price_size.mp (h.of_abs_le ?_)⟩
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  exact (H (in_I hu)).trans (le_abs_self _)

theorem tate_lifts {g : K → A} (hg : Tate g) : LiftsOn g logDisk := by
  refine .limit fun p => ?_
  obtain ⟨n,a,h⟩ := hg p
  exact ⟨_, .sum (fun k _ => .smul (.pow .id k) (.const (a k))), fun z hz => (h z hz).sub_symm⟩

end

/-! ## High bounds on the disk -/

def Safe (p : ℝ) (g : K → A) : Prop := ∀ z, Price 0 z → High p (g z)

theorem tate_high_I {g : K → A} (hg : Tate g) (hp : ∀ t ∈ I, High p (g t)) :
    ∃ q, p < q ∧ ∀ z, Price 0 z → Price q (g z) := by
  have hl := tate_lifts (hg.linear Cart.coord.toLinearMap)
  obtain ⟨q,hq,h⟩ := windowHigh (hl.mono I_sub) fun t ht => Cart.high_coord.mpr (hp t ht)
  exact ⟨q,hq,hg.sentinel fun t ht => Cart.price_coord.mp (h t ht)⟩

theorem tate_high {g : K → A} (hg : Tate g) (hp : Safe p g) :
    ∃ q, p < q ∧ ∀ z, Price 0 z → Price q (g z) :=
  tate_high_I hg fun t ht => hp t (I_sub ht)

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {g : X → K → A}
  (hg : ∀ x ∈ U, Tate (g x)) (hl : LiftsOn (unc g) (U ×ˢ logDisk))
include hg hl

theorem detect_safe (p : ℝ) : DetectOn U (fun x => Safe p (g x)) := by
  have hl' : LiftsOn (unc g) (U ×ˢ I) := hl.mono fun _ h => ⟨h.1,I_sub h.2⟩
  refine ((DetectOn.high hl' p).forall_compactZ compact_I).congr fun x hx => ⟨fun h => ?_,
    fun h t ht => h t (I_sub ht)⟩
  obtain ⟨_,hq,hp⟩ := tate_high_I (hg x hx) h
  exact fun z hz => (hp z hz).high hq

theorem lifts_taylor (m : ℕ) : LiftsOn (fun x => coeffZ (g x) m) U := by
  refine .glue (fun (j : ℕ) x => Safe (-j) (g x)) (fun j => detect_safe hg hl _) ?_ ?_
  · intro x hx
    obtain ⟨p,hp⟩ := (hg x hx).bound
    obtain ⟨j,hj⟩ := exists_nat_gt (-p)
    exact ⟨j, fun z hz => (hp z hz).high (neg_lt.mp hj)⟩
  intro j
  refine .limit fun p => ?_
  let V := {x ∈ U | Safe (-j) (g x)}
  obtain ⟨n,u,c,hu,_,h⟩ := arc_interp_coeffZ
    (fun x : V => (hg x x.property.1).arc)
    (fun t ht => ⟨_, fun x => (x.property.2 t (delta_subset_logDisk ht)).price⟩)
    zero_lt_one p m
  refine ⟨fun x => ∑ i, c i • g x (u i), .sum (fun i _ => .smul (.const _) ?_),
    fun x hx => (h ⟨x,hx⟩).sub_symm⟩
  exact hl.comp (.pair .id (.const _)) fun x hx => ⟨hx.1, (hu i).mono zero_le_one⟩

theorem lifts_deriv :
    LiftsOn (fun v => prime (g v.1) v.2) (U ×ˢ logDisk) := by
  let line (v : X × K) (t : K) := g v.1 (v.2 + t • (1:K))
  have hT (v) (hv : v ∈ U ×ˢ logDisk) : Tate (line v) :=
    (hg _ hv.1).comp ((Tate.const _).add (Tate.id.smul_const 1)) fun t ht => by
      rw [mem_logDisk, smul_eq_mul,mul_one]; exact Price.add hv.2 ht
  have hL : LiftsOn (unc line) ((U ×ˢ logDisk) ×ˢ logDisk) :=
    hl.comp (.pair (.fst (.fst .id)) (.add (.snd (.fst .id)) (.smul (.snd .id) (.const 1))))
      fun y hy => ⟨hy.1.1, by dsimp only; rw [mem_logDisk, smul_eq_mul,mul_one]; exact Price.add hy.1.2 hy.2⟩
  refine (lifts_taylor hT hL 1).congr fun v _ => ?_
  dsimp only [line]; rw [coeffZ_one]; exact difZ_line ..

theorem detect_killed (p : ℝ) (n : ℕ) : DetectOn U (fun x => Killed p n (g x)) := by
  have ht (n : ℕ) (x) (hx : x ∈ U) := (hg x hx).prime_iterate n
  have h : LiftsOn (fun v => prime^[n] (g v.1) v.2) (U ×ˢ logDisk) := by
    induction n with
    | zero => exact hl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact lifts_deriv (ht n) ih
  exact detect_safe (ht n) h p

theorem killed_compact (hc : CompactZ U) (p : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ U, Killed p n (g x) := by
  have m (x) (hx : x ∈ U) : Monotone (fun n => Killed p n (g x)) :=
    monotone_nat_of_le_succ fun n hn => by
      have ht := (hg x hx).prime_iterate n
      obtain ⟨q,hq,hp⟩ := tate_high ht hn
      intro z hz
      rw [Function.iterate_succ_apply']
      exact (ht.price_deriv hp z hz).high hq
  obtain ⟨n,h⟩ := hc.uniform_cover (detect_killed hg hl p) m fun x hx =>
    ((hg x hx).eventually_killed p).exists
  exact eventually_atTop.mpr ⟨n,fun _ hi x hx => m x hx hi (h x hx)⟩

end

/-! ## Local Taylor approximation

For any price, the Taylor approximation is sufficient once its error tests
small on the compact window. Thus the condition is detectable.
We also solve the indicial equation approximately at the same price
using the same finite Taylor data.
-/

def rem (n : ℕ) (g : K → A) (z : K) := g z - poly n (coeffZ g) z

theorem rem_tate {g : K → A} (hg : Tate g) (n : ℕ) : Tate (rem n g) :=
  hg.sub (tate_poly _ _)

theorem rem_good {g : K → A} (hg : Tate g) (p : ℝ) :
    ∀ᶠ n in atTop, Safe p (rem n g) :=
  let ⟨_,hq⟩ := exists_gt p
  (hg.taylor _).mono fun _ h z hz => (h z hz).high hq

theorem rem_mono {g : K → A} (hg : Tate g) (p : ℝ) : Monotone (fun n => Safe p (rem n g)) :=
  monotone_nat_of_le_succ fun n hn => by
    obtain ⟨q,hq,hp⟩ := tate_high (rem_tate hg n) hn
    have hc := (rem_tate hg n).price_coeffZ hp n
    unfold rem at hc
    rw [hg.arc.coeffZ_sub (tate_poly _ _).arc, coeffZ_poly, ite_eq_right (lt_irrefl _), sub_zero] at hc
    intro z hz
    rw [rem, poly, Finset.sum_range_succ, ← sub_sub]
    exact ((hp z hz).sub (smul_left (pow_unit hz n) hc)).high hq

def basisSol (k : K) (i : ℕ) : K → K := unslope k (fun z => z ^ i)

def approxSol (k : K) (n : ℕ) (g : K → A) (z : K) : A :=
  ∑ i ∈ Finset.range n, basisSol k i z • coeffZ g i

theorem basisSol_tate (hk : RootOK k) (i : ℕ) : Tate (basisSol k i) :=
  (Tate.id.pow i).tate_unslope hk

theorem approxSol_eqn (hk : RootOK k) (n : ℕ) (g : K → A) (hz : Price 0 z) :
    indicial k (approxSol k n g) z = poly n (coeffZ g) z := by
  have hd : HasDifZ (approxSol k n g) z 1
      (∑ i ∈ Finset.range n, difZ (basisSol k i) z 1 • coeffZ g i) :=
    .sum fun i _ => (((basisSol_tate hk i).holAt hz).hasDifZ 1).linear
      (LinearMap.id.smulRight (coeffZ g i))
  rw [indicial, hd.difZ, approxSol, Finset.smul_sum, ← Finset.sum_add_distrib, poly]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : indicial k (basisSol k i) z = z^i := (Tate.id.pow i).indicial_unslope hk hz
  rw [← h, indicial, add_smul, smul_assoc]

theorem approxSol_ok {n : ℕ} {g : K → A} (hg : Tate g) (hk : RootOK k)
    (hn : Safe p (rem n g)) (hz : Price 0 z) :
    Price p (approxSol k n g z - unslope k g z) := by
  have ht : Tate (approxSol k n g) :=
    .sum fun i _ => (basisSol_tate hk i).smul_const _
  have hu := hg.tate_unslope hk
  refine (ht.sub hu).price_of_indicial hk ?_ ?_ z hz
  · intro y hy
    rw [ht.indicial_sub hu k hy, hg.indicial_unslope hk hy, approxSol_eqn hk _ _ hy]
    exact (hn y hy).price.sub_symm
  · rintro rfl
    have he (i) : basisSol 0 i 0 = 0 := (Tate.id.pow i).unslope_zero_zero
    simp only [approxSol, he, zero_smul, Finset.sum_const_zero, hg.unslope_zero_zero, sub_zero]
    exact .zero

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {g : X → K → A}
  (hg : ∀ x ∈ U, Tate (g x)) (hl : LiftsOn (unc g) (U ×ˢ logDisk))
include hg hl

theorem lifts_rem (n : ℕ) :
    LiftsOn (fun v => rem n (g v.1) v.2) (U ×ˢ logDisk) :=
  hl.sub (.sum fun i _ => .smul (.pow (.snd .id) i)
    ((lifts_taylor hg hl i).comp (.fst .id) fun _ hv => hv.1))

theorem detect_rem (p : ℝ) (n : ℕ) :
    DetectOn U (fun x => Safe p (rem n (g x))) :=
  detect_safe (fun x hx => rem_tate (hg x hx) n) (lifts_rem hg hl n) p

theorem lifts_unslope (hk : RootOK k) :
    LiftsOn (fun v => unslope k (g v.1) v.2) (U ×ˢ logDisk) := by
  refine .glue_approx ℕ fun p => ⟨fun n v => Safe p (rem n (g v.1)),
    fun n => (detect_rem hg hl p n).comp (.fst .id) fun _ h => h.1,
    fun v hv => (rem_good (hg _ hv.1) p).exists,
    fun n => ⟨fun v => approxSol k n (g v.1) v.2, ?_,
      fun v hv hn => approxSol_ok (hg _ hv.1) hk hn hv.2⟩⟩
  exact .sum fun i _ => .smul
    ((tate_lifts (basisSol_tate hk i)).comp (.snd .id) fun _ h => h.1.2)
    ((lifts_taylor hg hl i).comp (.fst .id) fun _ h => h.1.1)

end

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem tate_integralZ {μ : MeasureZ X} [μ.Finite] {f : X → K → A}
    (hg : ∀ x ∈ μ.set, Tate (f x)) (hl : LiftsOn (unc f) (μ.set ×ˢ logDisk)) :
    Tate (fun z => ∫ᶻ x, f x z ∂μ) := by
  intro p
  obtain ⟨q,hq⟩ := exists_price μ.mass
  obtain ⟨n,hn⟩ := μ.compact_set.uniform_cover (detect_rem hg hl (p-q))
    (fun x hx => rem_mono (hg x hx) _) fun x hx => (rem_good (hg x hx) _).exists
  refine ⟨n,fun i => ∫ᶻ x, coeffZ (f x) i ∂μ, fun z hz => ?_⟩
  have hr : LiftsOn (fun x => rem n (f x) z) μ.set :=
    (lifts_rem hg hl n).comp (.pair .id (.const z)) fun _ hx => ⟨hx,hz⟩
  have h := price_integralZ_finite hq hr fun x hx => (hn x hx z hz).price
  simp only [add_sub_cancel, rem, poly, integralZ_sub, integralZ_sum, integralZ_smul] at h
  exact h

end

/-! ## Tate arcs -/

section

variable {f : K → K → A} (ht : ∀ t ∈ delta, Tate (f t))
  (ha : ∀ z, Price 0 z → Arc (fun t => f t z))

include ht in
theorem tb (t) (hd : t ∈ delta) : ∃ p, ∀ z : logDisk, Price p (f t z) :=
  let ⟨p,h⟩ := (ht t hd).bound
  ⟨p,fun z => h z z.property⟩

include ht ha

theorem tate_transverse (n : ℕ) : Tate (fun z => coeffZ (fun t => f t z) n) := by
  refine .of_approx fun p => ?_
  obtain ⟨_,u,c,hu,_,h⟩ := arc_interp_coeffZ (fun z : logDisk => ha z z.property)
    (tb ht) zero_lt_one p n
  exact ⟨fun z => ∑ i, c i • f (u i) z, .sum (fun i _ =>
    (ht _ ((hu i).high zero_lt_one)).const_smul _), fun z hz => h ⟨z,hz⟩⟩

theorem arc_taylor (m : ℕ) : Arc (fun t => coeffZ (f t) m) := by
  refine arc_of_linear (fun z : logDisk => ha z z.property) (tb ht)
    fun p => ⟨p, ?_⟩
  intro n t u c hd hu _ h
  have ht0 := (ht t hd).arc
  have ha0 (i) := (ht _ (hu i)).arc
  have ha' : ∀ i ∈ Finset.univ, Arc (fun z => c i • f (u i) z) :=
    fun i _ => .smul (.const _) (ha0 i)
  have h' := (ht0.sub (.sum ha')).price_coeffZ
    (fun z hz => h ⟨z,delta_subset_logDisk hz⟩) m
  rw [ht0.coeffZ_sub (.sum ha'), coeffZ_sum ha'] at h'
  simpa only [(ha0 _).coeffZ_const_smul] using h'

theorem arc_unslope (hk : RootOK k) (z : K) :
    Arc (fun t => unslope k (f t) z) := by
  by_cases hz : Price 0 z
  · refine arc_of_convs (g := fun n t => approxSol k n (f t) z)
      (fun n => .sum (fun i _ => .smul (.const _) (arc_taylor ht ha i))) ?_
    intro t hd p
    have h := ht t hd
    exact (rem_good h p).mono fun _ hn => approxSol_ok h hk hn hz
  · simp_rw [unslope_off hz]
    exact .const _

end

/-! ## Recovering Laurent coefficients on arc families -/

theorem coeff_sum {ι : Type} {s : Finset ι} {f : K → ι → A} (he : Gap e)
    (hf : ∀ i ∈ s, Both e (fun x => f x i)) (j : ℤ) (z : K) :
    coeff e (fun x => ∑ i ∈ s, f x i) j z = ∑ i ∈ s, coeff e (fun x => f x i) j z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := Both.const he (0:A)
    exact zero_of_price fun p => h.price_coeff (fun _ _ => .zero) j z
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hf' : ∀ j ∈ s, Both e (fun x => f x j) :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [(hf i (Finset.mem_insert_self ..)).coeff_add (.sum he hf'), ih hf']

section

variable {f : K → K → A}
  (ht : ∀ t ∈ delta, Both e (f t))
  (ha : ∀ x ∈ belt e, Arc (fun t => f t x))

include ht in
theorem bb (t) (hd : t ∈ delta) : ∃ p, ∀ x : belt e, Price p (f t x) :=
  let ⟨p,h⟩ := (ht t hd).bound
  ⟨p,fun x => h x x.property⟩

include ht ha

theorem arc_coeff (j : ℤ) (z : K) : Arc (fun t => coeff e (f t) j z) := by
  refine arc_of_linear (fun x : belt e => ha x x.property) (bb ht) fun p => ⟨p, ?_⟩
  intro n t u c hd hu _ h
  have ht0 := ht t hd
  have he := ht0.gap
  have hu0 (i) := ht _ (hu i)
  have hS : ∀ i ∈ Finset.univ, Both e (fun x => c i • f (u i) x) :=
    fun i _ => (hu0 i).const_smul _
  have h' := (ht0.sub (.sum he hS)).price_coeff (fun x hx => h ⟨x,hx⟩) j z
  rw [ht0.coeff_sub (.sum he hS), coeff_sum he hS] at h'
  simpa only [(hu0 _).coeff_const_smul] using h'

theorem both_transverse (m : ℕ) : Both e (fun x => coeffZ (fun t => f t x) m) := by
  refine .of_uniform fun p => ?_
  obtain ⟨_,u,c,hu,_,h⟩ := arc_interp_coeffZ (fun x : belt e => ha x x.property)
    (bb ht) zero_lt_one p m
  exact ⟨fun x => ∑ i, c i • f (u i) x, .sum (ht _ zero_mem_delta).gap (fun i _ =>
    (ht _ ((hu i).high zero_lt_one)).const_smul _), fun x hx => h ⟨x,hx⟩⟩

theorem commute (m : ℕ) (j : ℤ) (z : K) :
    coeff e (fun x => coeffZ (fun t => f t x) m) j z =
      coeffZ (fun t => coeff e (f t) j z) m := by
  refine eq_of_price fun p => ?_
  -- simultaneous interpolation
  let arcs : Option (belt e) → K → A
    | none => fun t => coeff e (f t) j z
    | some x => fun t => f t x
  have har : ∀ i, Arc (arcs i)
    | none => arc_coeff ht ha j z
    | some x => ha x x.property
  have hb (t) (hd : t ∈ delta) : ∃ q, ∀ i, Price q (arcs i t) :=
    let ⟨q,h⟩ := (ht t hd).bound
    ⟨q, fun
      | none => (ht t hd).price_coeff h j z
      | some x => h x x.property⟩
  obtain ⟨_,u,c,hu,_,h⟩ := arc_interp_coeffZ har hb zero_lt_one p m
  have hu0 (i) := ht _ ((hu i).high zero_lt_one)
  have hft := both_transverse ht ha m
  have he := hft.gap
  have hS : ∀ i ∈ Finset.univ, Both e (fun x => c i • f (u i) x) :=
    fun i _ => (hu0 i).const_smul _
  have h' := (hft.sub (.sum he hS)).price_coeff (fun x hx => h (some ⟨x,hx⟩)) j z
  rw [hft.coeff_sub (.sum he hS), coeff_sum he hS] at h'
  simp only [(hu0 _).coeff_const_smul] at h'
  exact h'.sub_trans (h none).sub_symm

end

/-! ## Profile arcs -/

theorem arc_synth {a : K → ℤ → K → A}
    (ht : ∀ t ∈ delta, Table (a t))
    (ha : ∀ j z, Price 0 z → Arc (fun t => a t j z))
    (hx : x ∈ belt e) : Arc (fun t => synth e (a t) x) :=
  arc_of_convs (g := fun n t => trunc e (a t) n x)
    (fun _ => .sum fun _ _ => .smul (.const _) (ha _ _ (.log _)))
    fun t hd => (ht t hd).convs_trunc hx

theorem arc_outer {f : K → K → A}
    (ht : ∀ t ∈ delta, Both e (f t))
    (ha : ∀ x ∈ belt e, Arc (fun t => f t x))
    {s : K → K} (hs : Arc s) (h0 : 0 < s 0)
    (hr : ∀ t ∈ delta, Price 0 (s t / s 0))
    (hedge : High 0 (e / s 0) → Arc (fun t => f t (s t))) :
    Arc (fun t => outer e (f t) (s t)) := by
  obtain ⟨p,hp⟩ := exists_exact h0.ne'
  have hq (t) (hd : t ∈ delta) : Price p (s t) := by
    simpa only [zero_add, div_mul_cancel₀ _ h0.ne'] using (hr t hd).mul hp.price
  have hpos (t) (hd : t ∈ delta) : 0 < s t := by
    have h := (hs.high_sub hq hd zero_mem_delta).abs_lt hp.low
    rw [abs_of_pos h0] at h
    linarith only [(abs_lt.mp h).1]
  have hm (b : K) (j) : Arc (fun t => monom b (s t) j) := by
    rcases le_or_gt 0 j with hj|hj
    · simp only [monom_nonneg hj]
      exact hs.pow _
    · simp only [monom_neg hj]
      exact ((Arc.const b).div hs hq hp.low).pow _
  have hl := hs.log hp.low (fun t hd => (hq t hd).sub hp.price)
  have hc (j) : Arc (fun t => coeff e (f t) j (s t).log) :=
    arc_diag (fun t u => coeff e (f t) j (s u).log)
      (fun t hd => ((ht t hd).tate_coeff j).hol hl fun _ _ => Price.log _)
      fun u _ => arc_coeff ht ha j _
  rcases lt_or_ge 0 p with hv|hv
  · refine arc_of_convs (g := fun n t => trunc 0 (coeff e (f t)) n (s t))
      (fun n => .sum fun j _ => .smul (hm 0 j) (hc j)) ?_
    intro t hd
    have hx := mem_belt_zero.mpr ⟨hpos t hd, (hq t hd).high hv⟩
    rw [outer, ite_eq_left hx.2.1]
    exact (ht t hd).table.convs_trunc hx
  · have hy (t) (hd : t ∈ delta) : High 0 (e / s t) := by
      have h : Low p (s t) := by
        simpa only [add_sub_cancel] using hp.low.add (hs.high_sub hq hd zero_mem_delta)
      exact ((ht t hd).gap.high.div h).mono (sub_nonneg.mpr hv)
    have har : Arc (fun t => innerTail e (f t) (s t)) := by
      refine arc_of_convs (g := fun n t => trunc e (innerOnly e (f t)) n (s t))
        (fun n => .sum fun j _ => .smul (hm e j) ?_)
        (fun t hd => (ht t hd).convs_inner (hy t hd))
      unfold innerOnly
      split
      · exact .const _
      · exact hc j
    refine ((hedge (hy _ zero_mem_delta)).sub har).congr fun t hd => ?_
    exact sub_eq_iff_eq_add.mpr ((ht t hd).split_tail (hpos t hd) (hy t hd))

/-! ## Lifting Laurent series -/

theorem lifts_monom {e s : X → K}
    (he : LiftsOn e U) (hs : LiftsOn s U) (hpos : ∀ u ∈ U, 0 < s u) (j) :
    LiftsOn (fun u => monom (e u) (s u) j) U := by
  rcases le_or_gt 0 j with hj|hj
  · simp only [monom_nonneg hj]
    exact hs.pow _
  · simp only [monom_neg hj]
    exact (he.div hs fun u hu => (hpos u hu).ne').pow _

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem lifts_series {e s : X → K} {a : X → ℤ → K → A} {d : X → K × K}
    (he : LiftsOn e U) (hs : LiftsOn s U) (hpos : ∀ u ∈ U, 0 < s u)
    (ha : ∀ j, LiftsOn (fun u => a u j (s u).log) U)
    (hd : LiftsOn d U) (hh : ∀ u ∈ U, High 0 (d u))
    (p : ℝ) (hf : ∀ u ∈ U, ∀ r : ℝ, 0 < r → Price r (d u) →
      Fast (e u) (s u) p r (a u)) :
    LiftsOn (fun u => synth (e u) (a u) (s u)) U := by
  have ht (n) : LiftsOn (fun u => trunc (e u) (a u) n (s u)) U :=
    .sum fun j _ => .smul (lifts_monom he hs hpos j) (ha j)
  let Rpos := {r : ℚ // 0 < (r:ℝ)}
  have : Nonempty Rpos := ⟨1,by norm_num⟩
  refine .glue (fun (r : Rpos) u => High (r.val:ℝ) (d u))
    (fun r => DetectOn.high hd _) ?_ ?_
  · intro u hu
    obtain ⟨_,hb,hp⟩ := hh u hu
    obtain ⟨r,hr,h⟩ := exists_rat_btwn hb
    exact ⟨⟨r,hr⟩,hp.high h⟩
  rintro ⟨r,hr⟩
  refine .limit fun q => ?_
  obtain ⟨n,hn⟩ := (eventually_growth p hr q).exists
  exact ⟨_, (ht n).mono (fun _ h => h.1), fun u h =>
    let hf' := hf u h.1 _ hr h.2.price
    (hf'.remainder (hf'.convs hr) n).sub_symm.mono hn⟩

theorem lifts_belt {e s : X → K} {a : X → ℤ → K → A}
    (he : LiftsOn e U) (hs : LiftsOn s U) (hx : ∀ u ∈ U, s u ∈ belt (e u))
    (ha : ∀ j, LiftsOn (fun u => a u j (s u).log) U)
    (hp : ∀ u ∈ U, Rates p (a u)) :
    LiftsOn (fun u => synth (e u) (a u) (s u)) U :=
  lifts_series he hs (fun u hu => (hx u hu).1) ha
    (hs.pair (he.div hs fun u hu => (hx u hu).1.ne'))
    (fun u hu => (hx u hu).2.1.pair (hx u hu).2.2) p
    fun u hu _ hr hd => (hp u hu).fast hd hr.le

theorem lifts_synth {e : X → K} {a : X → ℤ → K → A}
    (he : LiftsOn e U)
    (ha : ∀ j, LiftsOn (fun v => a v.1 j v.2) (U ×ˢ logDisk))
    (hp : ∃ p, ∀ u ∈ U, Rates p (a u)) :
    LiftsOn (fun v : X × K => synth (e v.1) (a v.1) v.2) {v | v.1 ∈ U ∧ v.2 ∈ belt (e v.1)} :=
  let ⟨_,h⟩ := hp
  lifts_belt (he.comp (.fst .id) fun _ hv => hv.1) (.snd .id) (fun _ hv => hv.2)
    (fun j => (ha j).comp (.pair (.fst .id) (.log (.snd .id) fun _ hv => hv.2.1.ne'))
      fun _ hv => ⟨hv.1,Price.log _⟩)
    fun _ hv => h _ hv.1

theorem lifts {f : K → A} (hf : Both e f) : LiftsOn f (belt e) :=
  let ⟨_,hp⟩ := hf.table.rates
  (lifts_belt (a := fun _ => coeff e f) (.const e) .id (fun _ h => h)
    (fun j => (tate_lifts (hf.tate_coeff j)).comp (.log .id fun _ h => h.1.ne')
      fun _ _ => Price.log _) (fun _ _ => hp)).congr hf.synth_coeff

end

/-! ## Two closure properties -/

theorem high_uniform {f : K → A} (hf : Both e f) (hp : ∀ x ∈ belt e, High p (f x))
    (r : ℝ) (hr : 0 < r) :
    ∃ q, p < q ∧ ∀ x ∈ belt e, Price r x → Price r (e/x) → Price q (f x) := by
  -- First get a better price on a compact window. Then the constant
  -- coefficient has that price; the others gain `r` from radial factors.
  obtain ⟨x,hx⟩ := hf.gap.belt_nonempty
  obtain ⟨q,hq,h⟩ := windowHigh
    ((lifts (hf.linear Cart.coord.toLinearMap)).comp (.mul (.const x) (.add (.const 1) .id))
      fun _ ht => windowMem hx ht)
    fun _ ht => Cart.high_coord.mpr (hp _ (windowMem hx ht))
  refine ⟨min q (p+r), lt_min hq (lt_add_of_pos_right _ hr), fun y hy h₁ h₂ => ?_⟩
  have h0 := hf.window hx (fun t ht => Cart.price_coord.mp (h t ht)) 0 y.log
  rw [monom_zero, one_smul] at h0
  have htail := hf.price_sub_log (fun y hy => (hp y hy).price) hy h₁ h₂
  exact absorb (htail.mono (min_le_right ..)) (h0.mono (min_le_left ..))

theorem both_substitute {f : K → K → A}
    (ht : ∀ t ∈ delta, Both e (f t))
    (ha : ∀ x ∈ belt e, Arc (fun t => f t x))
    (hf : ∃ p, ∀ t ∈ delta, ∀ x ∈ belt e, Price p (f t x))
    {b : K → K} (hb : Both e b) (hm : Set.MapsTo b (belt e) delta) :
    Both e (fun x => f (b x) x) := by
  obtain ⟨p,hp⟩ := hf
  refine .of_approx ⟨p,fun x hx => hp _ (hm hx) x hx⟩ fun r hr q => ?_
  obtain ⟨s,hs,hbs⟩ := high_uniform hb hm r hr
  obtain ⟨n,hn⟩ := (eventually_growth p hs q).exists
  refine ⟨fun x => ∑ i ∈ Finset.range n, b x ^ i • coeffZ (fun t => f t x) i,
    .sum hb.gap (fun i _ => (hb.pow i).smul (both_transverse ht ha i)),
    fun x hx h₁ h₂ =>
      ((ha x hx).price_sub_sum_range (fun t hd => hp t hd x hx) hs
        (hbs x hx h₁ h₂) n).mono hn⟩

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem both_of_euler {F f : K → A} (hl : LiftsOn F (belt e))
    (hd : ∀ x ∈ belt e, HasDifZ F x x (f x)) (hf : Both e f) :
    Both e F := by
  let a := fun j : ℤ => unslope j (coeff e f j)
  obtain ⟨p,hp⟩ := hf.table.rates
  have ha : Table a := ⟨fun j => (hf.tate_coeff j).tate_unslope (.intCast j),
    p, fun j => (hf.tate_coeff j).price_unslope (.intCast j) (hp j)⟩
  let g := synth e a
  have hg : Both e g := ha.both hf.gap
  have hdec : Decodes e a g := ha.decode hf.gap
  have he : Set.EqOn (euler g) f (belt e) := by
    refine hg.both_euler.ext hf ?_
    intro j z hz
    by_cases hs : Seen e j
    · exact (hdec.deriv.coeff_eq hs hz).trans
        ((hf.tate_coeff j).indicial_unslope (.intCast j) hz)
    rw [coeff_missing hs, coeff_missing hs]
  have hd0 (x) (hx : x ∈ belt e) : HasDifZ (fun x => F x - g x) x 1 0 := by
    have hdg : HasDifZ g x x (f x) := by
      rw [← he hx]
      exact (hg.holAt hx).hasDifZ _
    simpa only [smul_eq_mul, inv_mul_cancel₀ hx.1.ne', sub_self, smul_zero]
      using ((hd x hx).sub hdg).dir_smul x⁻¹
  obtain ⟨b,hb⟩ := hf.gap.belt_nonempty
  refine ((Both.const hf.gap (F b - g b)).add hg).congr fun x hx => ?_
  have hi := hf.gap.uIcc_subset hb hx
  exact (sub_eq_iff_eq_add.mp
    (eq_of_hasDifZ_zero (f := fun x => F x - g x) ((hl.sub (lifts hg)).mono hi)
      fun y hy => hd0 y (hi (Set.uIoo_subset_uIcc_self hy)))).symm

end

/-! ## Recovery as a liftable family

Strategy: sample on the compact window. At each price approximate there
by a *finite* Laurent polynomial; one need not know an a priori degree
bound. Closeness to a proposed coefficient is certified by such a
polynomial since recovery is stable in the monomial weight. The
certificate-existence predicate is detectable on parameters, since
testing the residual only requires a compact universal quantifier.
-/

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

-- It suffices to detect strict price neighborhoods of the graph.

theorem lifts_graph {g : X → A}
    (hd : ∀ p, DetectOn (U ×ˢ Set.univ) (fun v => High p (g v.1 - v.2))) :
    LiftsOn g U := by
  -- This implies closed graph.
  have hne : DetectOn (U ×ˢ Set.univ) (fun v => ¬ (g v.1 = v.2)) := by
    have h (p : ℕ) : DetectOn ((U ×ˢ Set.univ) ×ˢ Set.univ)
        (fun v => High p (g v.1.1 - v.2) ∧ ¬ Price p (v.1.2 - v.2)) :=
      ((hd p).comp (.pair (.fst (.fst .id)) (.snd .id)) fun _ hv => ⟨hv.1.1,hv.2⟩).and
        (.not_price (.sub (.snd (.fst .id)) (.snd .id)) p)
    refine (DetectOn.exists_countable (fun p => (h p).exists_cart)).congr ?_
    rintro ⟨x,v⟩ _
    change (∃ (p : ℕ) (a : A), High p (g x - a) ∧ ¬ Price p (v-a)) ↔ g x ≠ v
    constructor
    · rintro ⟨_,_,hh,hv⟩ rfl
      exact hv hh.price
    · intro hne
      obtain ⟨p,hp⟩ := exists_low (sub_ne_zero.mpr hne.symm)
      obtain ⟨n,hn⟩ := exists_nat_gt p
      exact ⟨n,g x, (by rw [sub_self]; exact .zero), fun hh => hp (hh.high hn)⟩
  -- Glue over detectable pieces where the output ranges in a compact box.
  refine .glue (fun (n : ℕ) x => High (-n) (g x - 0))
    (fun n => (hd (-n)).comp (.pair .id (.const 0)) fun _ hx => ⟨hx,trivial⟩) ?_ ?_
  · intro x _
    obtain ⟨p,hp⟩ := exists_price (g x - 0)
    obtain ⟨n,hn⟩ := exists_nat_gt (-p)
    exact ⟨n,hp.high (neg_lt.mp hn)⟩
  intro n
  let b : A := Cart.coord.symm (fun _ => mon (-n))
  refine .of_compact_closed (P := fun v => g v.1 = v.2) (boxZ (-b) b).compact_set
    (hne.mono fun _ h => ⟨h.1.1,trivial⟩) ?_
    ((LiftsOn.id.snd).congr fun _ hv => hv.2.symm)
  intro x hx
  refine ⟨g x, ?_, rfl⟩
  have h := hx.2
  rw [sub_zero] at h
  rw [boxZ_set]
  intro i
  simp only [b, map_neg, LinearEquiv.apply_symm_apply, Pi.neg_apply]
  exact Set.Icc_subset_uIcc (abs_le.mp (Cart.high_iff.mp h i).abs_lt_mon.le)

end

variable {n m : ℕ} {j : ℤ}

-- Finite coefficients in both variables. Pad by zero.

abbrev Sheet (n m : ℕ) (A : Type) := (orders n) → Fin m → A

def columns (c : Sheet n m A) (j : ℤ) : K → A :=
  if h : j ∈ orders n then poly m (fun i => if hi : i < m then c ⟨j,h⟩ ⟨i,hi⟩ else 0)
  else fun _ => 0

theorem columns_tate (c : Sheet n m A) (j) : Tate (columns c j) := by
  unfold columns
  split
  · exact tate_poly _ _
  · exact Tate.const 0

def render (e : K) (c : Sheet n m A) : K → A :=
  trunc e (columns c) n

theorem both_render (he : Gap e) (c : Sheet n m A) : Both e (render e c) :=
  .sum (s := orders n) he fun j _ => (columns_tate c j).term he j

theorem coeff_render (he : Gap e) (c : Sheet n m A) (hj : Seen e j) (hz : Price 0 z) :
    coeff e (render e c) j z = columns c j z := by
  unfold render trunc
  rw [coeff_sum he (fun k _ => (columns_tate c k).term he k)]
  simp only [(columns_tate c _).coeff_term he _ hj hz, Finset.sum_ite_eq]
  split
  · rfl
  next h => rw [columns, dite_eq_right h]

def Fit (p : ℝ) (e x : K) (f : K → A) (c : Sheet n m A) : Prop :=
  ∀ t ∈ I, High p (f (x*(1+t)) - render e c (x*(1+t)))

theorem exists_fit {f : K → A} (hf : Both e f) (hx : x ∈ belt e) (p : ℝ) :
    ∃ (n m : ℕ) (c : Sheet n m A), Fit p e x f c := by
  obtain ⟨q,hq⟩ := exists_gt p
  obtain ⟨r,hr,hd⟩ := exists_deep hx
  obtain ⟨b,hb⟩ := hf.bound
  obtain ⟨n,hn⟩ := (eventually_growth b hr q).exists
  obtain ⟨m,hm⟩ := (eventually_all.mpr fun j : orders n => (hf.tate_coeff j).taylor q).exists
  let c : Sheet n m A := fun j i => coeffZ (coeff e f j) i
  refine ⟨n,m,c, fun t ht => Price.high ?_ hq⟩
  have hw := windowMem hx ht
  have hd' : Deep e r (x*(1+t)) := by
    constructor
    · simpa only [add_zero] using hd.1.mul (windowUnit ht).price
    · rw [← div_div]
      simpa only [sub_zero] using hd.2.div (windowUnit ht).low
  refine ((hf.price_sub_trunc hb hw hd'.1 hd'.2 n).mono hn).sub_trans ?_
  rw [render, trunc, trunc, ← Finset.sum_sub_distrib]
  refine .sum fun j hj => ?_
  rw [← smul_sub, columns, dite_eq_left hj]
  refine smul_left (monom_bound hw j) ?_
  have h (z : K) (hz : Price 0 z) :
      Price q (coeff e f j z - ∑ i ∈ Finset.range m, z ^ i • coeffZ (coeff e f j) i) :=
    hm ⟨j,hj⟩ z hz
  rw [poly, Finset.sum_congr (g := fun i => (x*(1+t)).log ^ i • coeffZ (coeff e f j) i)
    rfl (fun i hi => by rw [dite_eq_left (Finset.mem_range.mp hi)])]
  exact h _ (.log _)

def Test (p : ℝ) (e x : K) (f : K → A) (j : ℤ) (z : K) (v : A) (c : Sheet n m A) : Prop :=
  Fit (p+1) e x f c ∧ High p (monom e x j • columns c j z - v)

theorem test_iff {f : K → A} (hf : Both e f) (hx : x ∈ belt e) (hj : Seen e j)
    (hz : Price 0 z) (v : A) :
    (∃ (n m : ℕ) (c : Sheet n m A), Test p e x f j z v c) ↔
      High p (monom e x j • coeff e f j z - v) := by
  have err {n m} {c : Sheet n m A} (h : Fit (p+1) e x f c) :
      High p (monom e x j • coeff e f j z - monom e x j • columns c j z) := by
    have hg := both_render hf.gap c
    have hw := (hf.sub hg).window hx (fun t ht => (h t (in_I ht)).price) j z
    rw [hf.coeff_sub hg, coeff_render hf.gap c hj hz, smul_sub] at hw
    exact hw.high (lt_add_one p)
  constructor
  · rintro ⟨_,_,_,hfit,h⟩
    exact (err hfit).sub_trans h
  · intro h
    obtain ⟨n,m,c,hfit⟩ := exists_fit hf hx (p+1)
    exact ⟨n,m,c,hfit,(err hfit).sub_symm.sub_trans h⟩

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem lifts_columns {c : X → Sheet n m A} {s : X → K}
    (hc : LiftsOn c U) (hs : LiftsOn s U) (j : ℤ) :
    LiftsOn (fun u => columns (c u) j (s u)) U := by
  by_cases hj : j ∈ orders n
  · simp only [columns, dite_eq_left hj]
    refine .sum fun i hi => .smul (hs.pow _) ?_
    simp only [dite_eq_left (Finset.mem_range.mp hi)]
    exact (hc.apply _).apply _
  · simp only [columns, dite_eq_right hj]
    exact .const _

theorem lifts_render {c : X → Sheet n m A} {e s : X → K}
    (he : LiftsOn e U) (hc : LiftsOn c U) (hs : LiftsOn s U) (hpos : ∀ u ∈ U, 0 < s u) :
    LiftsOn (fun u => render (e u) (c u) (s u)) U := by
  unfold render trunc
  exact .sum fun j _ => .smul (lifts_monom he hs hpos j)
    (lifts_columns hc (hs.log fun u hu => (hpos u hu).ne') j)

variable {e : X → K} {f : X → K → A}
  (he : LiftsOn e U) (hb : ∀ u ∈ U, Both (e u) (f u))
  (hl : LiftsOn (unc f) {v | v.1 ∈ U ∧ v.2 ∈ belt (e v.1)})
include he hb hl

-- Choose a liftable center `x` of the sampling window.

theorem lifts_center {x : X → K} (hx : LiftsOn x U)
    (hmem : ∀ u ∈ U, x u ∈ belt (e u)) (hj : ∀ u ∈ U, Seen (e u) j) :
    LiftsOn (fun v => coeff (e v.1) (f v.1) j v.2) (U ×ˢ logDisk) := by
  let w (u : X) := monom (e u) (x u) j
  have hw : LiftsOn w U := lifts_monom he hx (fun u hu => (hmem u hu).1) j
  have hn (u) (hu : u ∈ U) : w u ≠ 0 :=
    present (hj u hu) (hmem u hu).1.ne'
  let D := U ×ˢ logDisk
  suffices h : LiftsOn (fun v => w v.1 • coeff (e v.1) (f v.1) j v.2) D from
    (((hw.inv hn).comp (.fst .id) (fun _ hv => hv.1)).smul h).congr
      fun _ hv => inv_smul_smul₀ (hn _ hv.1) _
  refine lifts_graph fun p => ?_
  suffices h : ∀ n m, DetectOn ((D ×ˢ Set.univ) ×ˢ Set.univ)
      (fun v : ((X × K) × A) × Sheet n m A =>
        Test p (e v.1.1.1) (x v.1.1.1) (f v.1.1.1) j v.1.1.2 v.1.2 v.2) from
    (DetectOn.exists_countable fun n => DetectOn.exists_countable fun m =>
      (h n m).exists_cart).congr fun v hv =>
        test_iff (p:=p) (hb _ hv.1.1) (hmem _ hv.1.1) (hj _ hv.1.1) hv.1.2 v.2
  intro n m
  unfold Test
  refine .and ?_ (.high
    (.sub (.smul (hw.comp (.fst (.fst (.fst .id))) fun _ hv => hv.1.1.1)
      (lifts_columns (.snd .id) (.snd (.fst (.fst .id))) j)) (.snd (.fst .id))) p)
  let T := (((X × K) × A) × Sheet n m A) × K
  let V : Set T := ((D ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ I
  let u (v : T) := v.1.1.1.1
  let y (v : T) := x (u v) * (1 + v.2)
  have hu : LiftsOn u V := .fst (.fst (.fst (.fst .id)))
  have hm : Set.MapsTo u V U := fun _ hv => hv.1.1.1.1
  have hy : LiftsOn y V := (hx.comp hu hm).mul (.add (.const _) (.snd .id))
  have hm' (v) (hv : v ∈ V) : y v ∈ belt (e (u v)) := windowMem (hmem _ (hm hv)) hv.2
  have hres : LiftsOn (fun v => f (u v) (y v) - render (e (u v)) v.1.2 (y v)) V :=
    (hl.comp (hu.pair hy) (fun v hv => ⟨hm hv, hm' v hv⟩)).sub
      (lifts_render (he.comp hu hm) (.snd (.fst .id)) hy fun v hv => (hm' v hv).1)
  exact (DetectOn.high hres (p+1)).forall_compactZ compact_I

theorem lifts_coeff (he' : (∀ u ∈ U, 0 < e u) ∨ (∀ u ∈ U, e u = 0)) (j : ℤ) :
    LiftsOn (fun v => coeff (e v.1) (f v.1) j v.2) (U ×ˢ logDisk) := by
  rcases he' with he'|he'
  · refine lifts_center he hb hl he.sqrt ?_ (fun u hu => .inr (he' u hu).ne')
    intro u hu
    have h := K.sqrt_pos.mpr (he' u hu)
    have hh : High 0 (e u).sqrt := by
      simpa only [zero_div] using (hb u hu).gap.high.sqrt
    have heq : e u / (e u).sqrt = (e u).sqrt :=
      (div_eq_iff h.ne').mpr (by rw [← sq, K.sq_sqrt (he' u hu).le])
    exact ⟨h, hh, by rw [heq]; exact hh⟩
  · rcases le_or_gt 0 j with hj|hj
    · obtain ⟨x,hx⟩ := Gap.zero.belt_nonempty
      refine lifts_center he hb hl (.const x) ?_ (fun _ _ => .inl hj)
      intro u hu
      rw [he' u hu]
      exact hx
    · refine (LiftsOn.const 0).congr fun v hv => ?_
      rw [he' _ hv.1, coeff_neg_zero hj]
      rfl

theorem lifts_outer (he' : ∀ u ∈ U, 0 < e u)
    (hf : ∃ p, ∀ u ∈ U, ∀ x ∈ belt (e u), Price p (f u x))
    {x : X → K} (hx : LiftsOn x U) (hpos : ∀ u ∈ U, 0 < x u)
    (hedge : LiftsOn (fun u => f u (x u)) {u ∈ U | High 0 (e u / x u)}) :
    LiftsOn (fun u => outer (e u) (f u) (x u)) U := by
  obtain ⟨p,hp⟩ := hf
  have hr (u) (hu : u ∈ U) : Rates p (coeff (e u) (f u)) :=
    fun j z _ => (hb u hu).price_coeff (hp u hu) j z
  have hy := he.div hx (fun u hu => (hpos u hu).ne')
  have hc (j) : LiftsOn (fun u => coeff (e u) (f u) j (x u).log) U :=
    (lifts_coeff he hb hl (.inl he') j).comp
      (.pair .id (hx.log fun u hu => (hpos u hu).ne'))
      fun _ hu => ⟨hu,Price.log _⟩
  refine .glue₂ (.high hx 0) (.high hy 0) (fun u hu => (hb u hu).gap.high_or _) ?_ ?_
  · have hi : {u ∈ U | High 0 (x u)} ⊆ U := fun _ h => h.1
    refine (lifts_belt (a := fun u => coeff (e u) (f u)) (.const 0) (hx.mono hi)
      (fun u h => mem_belt_zero.mpr ⟨hpos u h.1,h.2⟩) (fun j => (hc j).mono hi)
      (fun u h => hr u h.1)).congr fun u h => ?_
    rw [outer, ite_eq_left h.2]
  · let V := {u ∈ U | High 0 (e u / x u)}
    have hi : V ⊆ U := fun _ h => h.1
    have htail : LiftsOn (fun u => innerTail (e u) (f u) (x u)) V := by
      refine lifts_series (a := fun u => innerOnly (e u) (f u)) (he.mono hi) (hx.mono hi)
        (fun u h => hpos u h.1) ?_
        ((hy.pair hy).mono hi) (fun _ h => h.2.pair h.2) p
        (fun u h _ hr' hd => (hr u h.1).inner hd.1 hr'.le)
      intro j
      unfold innerOnly
      split
      · exact .const _
      · exact (hc j).mono hi
    exact (hedge.sub htail).congr fun u h =>
      sub_eq_iff_eq_add.mpr ((hb u h.1).split_tail (hpos u h.1) h.2)

end

/-! ## Integration and expansion -/

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem integrated {μ : MeasureZ X} [μ.Finite] {f : X → K → A}
    (he : Gap e) (hb : ∀ u ∈ μ.set, Both e (f u))
    (hl : LiftsOn (unc f) (μ.set ×ˢ belt e))
    (hf : ∃ p, ∀ u ∈ μ.set, ∀ x ∈ belt e, Price p (f u x)) :
    Decodes e (fun j z => ∫ᶻ u, coeff e (f u) j z ∂μ) (fun x => ∫ᶻ u, f u x ∂μ) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := exists_price μ.mass
  have hc := lifts_coeff (.const e) hb hl
    (he.nonneg.lt_or_eq.imp (fun h _ _ => h) fun h _ _ => h.symm)
  have hs (j) (z) (hz : Price 0 z) : LiftsOn (fun u => coeff e (f u) j z) μ.set :=
    (hc j).comp (.pair .id (.const z)) fun _ hu => ⟨hu,hz⟩
  refine ⟨he, ⟨?_, q+p, ?_⟩, ?_⟩
  · exact fun j => tate_integralZ (fun u hu => (hb u hu).tate_coeff j) (hc j)
  · intro j z hz
    exact price_integralZ_finite hq (hs j z hz) fun u hu => (hb u hu).price_coeff (hp u hu) j z
  intro x hx b
  obtain ⟨r,hr,hd⟩ := exists_deep hx
  filter_upwards [eventually_growth p hr (b-q)] with n hn
  have hlt : LiftsOn (fun u => f u x - trunc e (coeff e (f u)) n x) μ.set :=
    (hl.comp (.pair .id (.const x)) (fun _ hu => ⟨hu,hx⟩)).sub
      (.sum fun j _ => .smul (.const _) (hs j _ (.log _)))
  have h := price_integralZ_finite hq hlt fun u hu =>
    (hb u hu).price_sub_trunc (hp u hu) hx hd.1 hd.2 n
  simp only [trunc, integralZ_sub, integralZ_sum, integralZ_smul] at h
  exact h.sub_symm.mono (sub_le_iff_le_add'.mp hn)

end
end Params

/-! ## Assembly -/

theorem first {B : Type} [AddCommGroup B] [Module K B] (f : B → K → A) (u v : B) (x : K) :
    coeffZ (fun t : K => f (u + t • v) x) 1 = difZ (fun w => f w x) u v :=
  by rw [← difZ_line, coeffZ_one]

omit [Zoom] in
public theorem makeFamilyTheory : FamilyTheory where
  tate_lifts h := Params.tate_lifts h
  high h := Params.tate_high h
  lifts_deriv h := Params.lifts_deriv h
  lifts_unslope h := Params.lifts_unslope h
  detect_killed h := Params.detect_killed h
  killed_compact h := Params.killed_compact h
  lifts_synth he _ := Params.lifts_synth he
  lifts h := Params.lifts h
  lifts_coeff h := Params.lifts_coeff h
  lifts_outer h := Params.lifts_outer h
  tate_difZ ht ha := by simpa only [first] using Params.tate_transverse ht ha 1
  arc_unslope ht := Params.arc_unslope ht
  both_difZ ht ha := by simpa only [first] using Params.both_transverse ht ha 1
  coeff_difZ ht ha j z := by
    have h := Params.commute ht ha 1 j z
    simp only [first] at h
    rw [h, ← difZ_line, coeffZ_one]
  arc_coeff h := Params.arc_coeff h
  arc_synth h ha := fun hx => Params.arc_synth h ha hx
  arc_outer h ha _ := fun hs => Params.arc_outer h ha hs
  tate_integralZ h := Params.tate_integralZ h
  both_integralZ he hb hl hf := (Params.integrated he hb hl hf).both
  coeff_integralZ he hb hl hf j z := by
    rename_i e _
    by_cases h : Seen e j ∧ Price 0 z
    · exact (Params.integrated he hb hl hf).coeff_eq h.1 h.2
    simp only [coeff_dead h, integralZ_zero]
  high_uniform h := Params.high_uniform h
  both_substitute h := Params.both_substitute h
  both_of_euler h := Params.both_of_euler h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Neck.makeFamilyTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck
