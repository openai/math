module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocalDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound -- internal
import Mathlib.Geometry.Manifold.PartitionOfUnity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPEllipticPeriodic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set MeasureTheory Filter
open scoped ContDiff Topology

open Gauge

/-!
# Interior elliptic estimates

Used for preparation (cf. [V], P3).
* `ldom_of_lap`: interior estimate for the Laplacian
* `lap_adjoint`: regularization of annihilators of the range
  of Laplacian + lower order operator

## Interior estimate

Apply `sh_gain` (the torus estimate) to the periodicization of χu.
Write the cutoff commutator in divergence form so we can start from L².
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- begin internal

open Torus

variable {V : Set (X 3)} {χ : X 3 → ℝ} {r : ℋ ℝ}

lemma pd2_mul {u : X 3 → E} {x} (hc : CAt 2 χ x) (hu : CAt 2 u x) (i : Fin 3) :
    pd i (pd i (χ • u)) x = pd i (pd i χ) x • u x +
      (2:ℝ) • (pd i χ x • pd i u x) + χ x • pd i (pd i u) x := by
  rw [two_smul, ← add_assoc]
  exact pd_pd_smul i i hc hu

lemma pd2_mul_div {u : X 3 → E} (hc : WTest V χ) (hu : ContDiff ℝ 2 u) (x) (i : Fin 3) :
    pd i (pd i (χ • u)) x = χ x • pd i (pd i u) x +
      ( (2:ℝ) • pd i (pd i χ • u) x - pd i (pd i χ) x • u x ) := by
  have hdx : pd i (pd i χ • u) x = _ :=
    pd_smul i ((hc.pder i).smooth.differentiable (by simp) x) (hu.differentiable (by decide) x)
  rw [pd2_mul (hc.cd_nat 2).contDiffAt hu.contDiffAt, hdx, two_smul, two_smul]
  abel

lemma lap_roll {u : X 3 → E} (hb : Bornology.IsBounded V)
    (hu : ContDiff ℝ 2 u) (hc : WTest V χ) (x) :
    lap (roll (χ • u)) x = roll (χ • lap u) x +
      ∑ i, ((2:ℝ) • pd i (roll (pd i χ • u)) x - roll (pd i (pd i χ) • u) x) := by
  obtain ⟨F, hF⟩ := roll_local_finset (E := E) hb (Bornology.isBounded_singleton (x := x))
  have h (g : X 3 → E) (hg : tsupport g ⊆ V) :=
    hF ((subset_tsupport g).trans hg) x rfl
  have hd i : pd i (pd i (roll (χ • u))) x = ∑ k ∈ F, pd i (pd i (χ • u)) (x + step k) := by
    change pds [i, i] (roll (χ • u)) x = _
    rw [pds_roll hc.compact.smul_right [i, i] ((hc.cd_nat 2).smul hu)]
    exact h _ ((support_pd _ i).trans ((support_pd _ i).trans (hc.support_smul u)))
  have he i : pd i (roll (pd i χ • u)) x = ∑ k ∈ F, pd i (pd i χ • u) (x + step k) := by
    rw [pd_roll (hc.pder i).compact.smul_right
      ((((hc.pder i).cd_nat 2).smul hu).differentiable (by norm_num))]
    exact h _ ((support_pd _ i).trans ((hc.pder i).support_smul u))

  rw [lap, h _ (hc.support_smul (lap u))]
  simp only [hd, he, fun i => h _ (((hc.pder i).pder i).support_smul u), pd2_mul_div hc hu,
    Pi.smul_apply', lap, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

-- end internal

variable [FiniteDimensional ℝ E]

-- begin internal

lemma interior_dom (j : ℕ) {x} (hx : V ∈ 𝓝 x)
    (hs : V ⊆ Metric.ball x 1)
    {u : ℋ (X 3 → E)} (hu : Ev (ContDiff ℝ 2 u))
    (hl : HDom j (lap u) V r) (hz : HDom 0 u V r) :
    LDom (j+2) u x r := by
  have hb := Metric.isBounded_ball.subset hs
  have grow (n : ℕ) (hn : n ≤ j+2) {χ} (hc : WTest V χ) :
      TDom n (roll (χ • u)) r := by
    induction n generalizing χ with
    | zero => exact hc.sendRoll hz
    | succ n ih =>
      have hs : ↑n-1 ≤ (n:ℝ) := sub_le_self _ zero_le_one
      have hj : ↑n-1 ≤ (j:ℝ) := sub_le_iff_le_add.mpr (by exact_mod_cast show n ≤ j+1 by omega)
      have ih' {ψ} (h : WTest V ψ) := ih (by omega) h
      have hreg {ψ} (h : WTest V ψ) : Ev (ContDiff ℝ 2 (roll (ψ • u))) := by
        evt [hu]; exact contDiff_roll h.compact.smul_right ((h.cd_nat 2).smul hu)
      rw [show (n.succ:ℝ) = (n:ℝ)-1+2 by push_cast; ring]
      refine tGain (m := 1) ?_ (by evt []; exact le_rfl) (by evt []; exact per_roll _) (hreg hc)
      have hd i := tPd (ih' (hc.pder i))
        ((hreg (hc.pder i)).mono (by intro _ h; exact h.of_le (by norm_num))) i
      have h0 := hc.sendRoll hl

      have hd' := RDom.sum Finset.univ fun i _ =>
        ((hd i).const_smul 2).sub ((ih' ((hc.pder i).pder i)).tLower hs)
      apply (((ih' hc).tLower hs).sub ((h0.tLower hj).add hd')).congr
      evt [hu]
      ext x
      simp only [sh, one_smul, lap_roll hb hu hc, Pi.sub_apply, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply]

  obtain ⟨χ, hc, he⟩ := WTest.exists_cutoff isCompact_singleton
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hx))
  apply ((tRead (grow _ le_rfl hc) hb).toLocal hx).congr_cv
  intro y hy
  evt [hy.eventually (he x rfl)] with hy
  exact hc.readRoll hs hy _

-- end internal

/-- Interior estimate for the ordinary Laplacian, integer Sobolev norms.
Pointwise control of the function (along converging points), and order-j
control of the Laplacian, give order-(j+2) control of the function locally. -/
public theorem ldom_of_lap {j : ℕ} {f : ℋ (X 3 → E)} {a : ℋ ℝ} {x : X 3}
    (hc : Ev (∀ y, CAt 2 f y)) (hl : LDom j (lap f) x a)
    (hp : ∀ y : ℋ (X 3), Cv y x → ordinary.Dom (f y) a) :
    LDom (j+2) f x a := /-impl-/ by
  -- On some neighborhood the point bound holds uniformly.
  obtain ⟨S, hS, he⟩ := Spillover.uniform (l := 𝓝 x ×ˢ (atTop : Filter ℝ))
    (fun y => ‖f y.1‖ ≤ y.2 * |a|) (by
      intro y hy
      obtain ⟨C, hC⟩ := hp y.1 (Tendsto.fst hy)
      evt [hC, (Tendsto.snd hy).eventually (eventually_ge_atTop C)] with hC h'
      exact hC.trans (mul_le_mul_of_nonneg_right h' (abs_nonneg _)))
  obtain ⟨A, hA, B, hB, hab⟩ := mem_prod_iff.mp hS
  obtain ⟨C, hC, hb⟩ := ((eventually_ge_atTop 0).and (eventually_mem_set.mpr hB)).exists
  obtain ⟨T, hT, hl⟩ := hl

  let V := A ∩ T ∩ Metric.ball x 1
  have hv : V ∈ 𝓝 x := inter_mem (inter_mem hA hT) (Metric.ball_mem_nhds x one_pos)
  refine interior_dom j hv inter_subset_right
    (hc.mono (fun h => contDiff_iff_contDiffAt.mpr h))
    (hl.hMono (Ev.all (fun h => h.1.2))) ?_

  have vol := (Metric.isBounded_ball.subset (show interior V ⊆ _ from
    interior_subset.trans inter_subset_right)).measure_lt_top (μ := volume)
  refine RDom.of_const (C := Real.sqrt (hWords 3 0).card *
    Real.sqrt (volume.real (interior V)) * C) ?_
  evt [he, hc]
  obtain ⟨m, h⟩ := hNorm_jet (n := 0) (fun y _ => (hc y).lower (by decide)) vol.ne
    (fun w hw y hy => by
      cases w with
      | nil => exact he (y, C) (hab ⟨(interior_subset hy).1.1, hb⟩)
      | cons => simp at hw)
    (mul_nonneg hC (abs_nonneg _))
  rw [mul_assoc]
  exact ⟨⟨m, fun y _ => (hc y).continuousAt.continuousWithinAt⟩, h⟩

/-!
## Representing annihilators

`Bound` below expresses regularity of `T` after multiplying torus
inputs by an interior cutoff. We start with a bound in terms of the
Hʲ norm of the input; the annihilation hypothesis lets us descend
one order at a time. See `descend`.
-/

-- begin internal

variable {s : ℝ}

namespace Adj

/-- A local Hʲ field gives a global Hʲ field after cutoff, and we can
send the result to the torus. -/
lemma cut {j : ℕ} {f : X 3 → E} (hf : ∀ x ∈ V, HAt j f x) (hc : WTest V χ) :
    HOn j (χ • f) univ ∧ Has j (roll (χ • f)) := by
  obtain ⟨K, hk, hi, hs⟩ := exists_compact_between hc.compact isOpen_interior hc.supp
  have hc' : WTest K χ := { hc with supp := hi }
  have hd := LDom.compact hk fun x hx => LDom.const (hf x (interior_subset (hs hx)))
  exact ⟨Ev.const_iff.mp (hc'.hCut hd).hHas, Ev.const_iff.mp (hc'.sendRoll hd).tHas⟩

local notation "Jet" => (Fin 3 → E) × E

def J (p : X 3 → E) (x : X 3) : Jet := ((fun i => pd i p x), p x)

def inc (i : Fin 3) : E →L[ℝ] Jet :=
  (ContinuousLinearMap.inl ℝ _ E).comp (.single ℝ (fun _ => E) i)

variable (E) in
structure Ann (j : ℕ) (V : Set (X 3)) where
  A : X 3 → Jet →L[ℝ] E
  reg : ∀ x ∈ V, HAt j A x
  T : (X 3 → E) →ₗ[ℝ] ℝ
  bound : ∀ F, IsCompact F → F ⊆ V → ∀ {f : ℋ (X 3 → E)} {r}, HDom j f univ r →
    Ev (tsupport f ⊆ F) → ordinary.Dom (T f) r
  ann : ∀ p, ContDiff ℝ ∞ p → HasCompactSupport p → tsupport p ⊆ V →
    T (fun x => lap p x + A x (J p x)) = 0

variable {j : ℕ}

-- Test with χp. Commuting through χ, replace the coefficient A
-- by any B agreeing on the cutoff support.

lemma comm (D : Ann E j V) (hc : WTest V χ) {p : X 3 → E} (hp : ContDiff ℝ ∞ p)
    {B : X 3 → Jet →L[ℝ] E} (he : EqOn B D.A (tsupport χ)) :
    D.T (χ • sh 1 p) =
      D.T (χ • p) + D.T (χ • (fun x => B x (J p x))) +
      ∑ i, (D.T (pd i (pd i χ) • p) + 2 * D.T (pd i χ • pd i p) +
            D.T (pd i χ • (fun x => B x (inc i (p x))))) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_add, ← map_sum]
  rw [← add_zero (D.T (χ • sh 1 p)), ← D.ann (χ • p) (hc.smooth.smul hp)
    hc.compact.smul_right (hc.support_smul p), ← map_add]
  refine congrArg D.T (funext fun x => ?_)
  have hd i : pd i (χ • p) x = _ :=
    pd_smul i (hc.smooth.differentiable (by simp) x) (hp.differentiable (by simp) x)
  have hj : J (χ • p) x = χ x • J p x + ∑ i, pd i χ x • inc i (p x) := by
    ext i <;> simp [J, hd, Pi.smul_apply', inc, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      smul_ite, Pi.single_apply, add_comm]
  have hB : D.A x (J (χ • p) x) = B x (J (χ • p) x) := by
    by_cases hx : x ∈ tsupport χ
    · rw [he hx]
    · have hv : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      have hv' i : pd i χ x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hx ((support_pd χ i) h)).self_of_nhds
      simp [hj, hv, hv']
  have hd2 := pd2_mul (x := x) (hc.cd_nat 2).contDiffAt
    ((contDiff_infty.mp hp 2).contDiffAt)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', Finset.sum_apply,
    sh, one_smul, lap, hd2, hB, smul_sub, Finset.smul_sum, Finset.sum_add_distrib]
  rw [hj, map_add, map_smul, map_sum]
  simp only [map_smul]
  abel

-- Order estimates for the terms on the RHS.

lemma err {p : ℋ (X 3 → E)} {B : ℋ (X 3 → Jet →L[ℝ] E)} {a : ℝ}
    (hp : TDom (s+1) p r) (hc : Ev (ContDiff ℝ 1 p))
    (hB : TDom a B 1) (ha : 2 ≤ a) (hs : |s| ≤ a) :
    TDom s p r ∧ (∀ i, TDom s (pd i p) r) ∧
    TDom s (fun x => B x (J p x)) r ∧
    ∀ i, TDom s (fun x => B x (inc i (p x))) r := by
  have hb := hp.tLower (show s ≤ _ by linarith only)
  have hd i := (tPd hp hc i).tLower (show s ≤ _ by linarith only)
  have h {g : ℋ (X 3 → Jet)} (hg : TDom s g r) : TDom s (fun x => B x (g x)) r :=
    (tBil hB hg ha hs (.id ℝ _)).congr_right (by evt []; exact one_mul _)
  exact ⟨hb, hd, h ((RDom.tPi hd).tPair hb), fun i => h (hb.tClm (inc i))⟩

variable {z : X 3}

def Bound (d : Ann E j V) (U : Set (X 3)) (s : ℝ) : Prop :=
  ∀ χ, WTest U χ → ∀ {f : ℋ (X 3 → E)} {r : ℋ ℝ}, Ev (Has j f) → TDom s f r →
    ordinary.Dom (d.T (χ • f)) r

lemma step_sh {d : Ann E j V} (h : Bound d (V ∩ Metric.ball z 1) s)
    (hc : WTest (V ∩ Metric.ball z 1) χ) (hj : (2:ℝ) ≤ j) (hs : |s| ≤ j)
    {p : ℋ (X 3 → E)} (hp : Ev (Per p ∧ ContDiff ℝ ∞ p)) (hf : TDom (s-1) (sh 1 p) r) :
    ordinary.Dom (d.T (χ • sh 1 p) : ℋ ℝ) r := by
  -- Periodic extension of A.
  obtain ⟨ψ, hψ, h1⟩ := WTest.exists_cutoff hc.compact hc.supp
  have hB := RDom.tConst (cut d.reg (hψ.weaken inter_subset_left)).2
  have he : EqOn (roll (ψ • d.A)) d.A (tsupport χ) :=
    fun {x} hx => hψ.readRoll inter_subset_right (h1 x hx).self_of_nhds d.A

  have hr : Ev (ContDiff ℝ 1 p) := by evt [hp]; exact hp.2.of_le (by simp)
  have hjp : Ev (Has ((j:ℝ)+1) p) := by evt [hp]; exact has_of_smooth _ hp.1 hp.2
  have hsP := tGain hf (by evt []; exact le_rfl) (Ev.and_iff.mp hp).1
    (by evt [hp]; exact contDiff_infty.1 hp.2 2)
  rw [show s-1+2 = s+1 by ring] at hsP

  -- Each RHS term in the commutator: still Hʲ, with Hˢ bounds.
  obtain ⟨aj, bj, cj, ej⟩ := err (RDom.tSelf hjp) hr hB hj (by simp)
  obtain ⟨a, b, c, e⟩ := err hsP hr hB hj hs
  have err1 := (h _ hc aj.tHas a).add (h _ hc cj.tHas c)
  have err2 := Dom.sum Finset.univ fun i _ => ((h _ ((hc.pder i).pder i) aj.tHas a).add
    ((h _ (hc.pder i) (bj i).tHas (b i)).const_mul 2)).add (h _ (hc.pder i) (ej i).tHas (e i))
  apply (err1.add err2).congr
  evt [hp]
  exact (comm d (hc.weaken inter_subset_left) hp.2 he).symm

-- Approximate by shifted images; the error is affordable even at top order j.

lemma approx {g : X 3 → E} (hg : Has j g) (hs : s ≤ j) :
    ∃ p, (Per p ∧ ContDiff ℝ ∞ p) ∧ Bd j (g - sh 1 p) (hnorm s g) := by
  have hex : ∃ v, Per v ∧ ContDiff ℝ ∞ v ∧ Bd j (g - v) (hnorm s g) := by
    rcases (hnorm_nonneg s g).eq_or_lt with h|h
    · have hz := (hg.lower hs).hnorm_eq_zero.mp h.symm
      subst g
      refine ⟨0, hg.per, contDiff_const, ?_⟩
      rw [← h, sub_zero]
      exact bd_zero _
    exact hg.exists_smooth_sub_le h
  obtain ⟨v, hp, hc, hv⟩ := hex
  obtain ⟨p, hp', hc', he⟩ := sh_exists_smooth (le_refl 1) hp hc
  exact ⟨p, ⟨hp', hc'⟩, by rw [he]; exact hv⟩

lemma descend {d : Ann E j V}
    (hj : (10:ℝ) ≤ j) :
    Bound d (V ∩ Metric.ball z 1) (-8) := by
  have main (k : ℕ) (hk : k ≤ j+8) : Bound d (V ∩ Metric.ball z 1) ((j:ℝ)-k) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      intro χ hc f r _ hf
      exact d.bound _ hc.compact (hc.support_sub.trans inter_subset_left)
        (hc.hCut (tRead hf (Metric.isBounded_ball.subset inter_subset_right)))
        (Ev.all (fun {_} => tsupport_smul_subset_left χ f))

    | succ k ih =>
      rw [Nat.cast_succ, ← sub_sub]
      intro χ hc f r hh hf
      have hs : |(j:ℝ)-k| ≤ j := by
        have : (k:ℝ) ≤ j+8 := by exact_mod_cast Nat.le_of_succ_le hk
        exact abs_le.mpr ⟨by linarith only [this, hj], sub_le_self _ (by positivity)⟩
      have hsj := (abs_le.mp hs).2
      have ht := (sub_le_self _ zero_le_one).trans hsj
      obtain ⟨p, hp⟩ := Ev.exists_iff.mp (hh.mono (by intro _ hg; exact approx hg ht))
      obtain ⟨hp, hbd⟩ := Ev.and_iff.mp hp
      have h := (RDom.tOfBd hbd).trans hf.tNorm
      specialize ih (Nat.le_of_succ_le hk)
      have hsh := step_sh ih hc (by linarith only [hj]) hs hp
        ((hf.sub (h.tLower ht)).congr (by evt []; exact sub_sub_cancel ..))
      apply ((ih _ hc h.tHas (h.tLower hsj)).add hsh).congr
      evt []
      rw [← map_add, ← smul_add, sub_add_cancel]
  simpa using main _ le_rfl

-- Extract a regular density for T(χ ·) on periodic tests, using duality.

lemma periodic (d : Ann E j V) (hj : (10:ℝ) ≤ j) (hc : WTest (V ∩ Metric.ball z 1) χ) :
    ∃ q : X 3 → E →L[ℝ] ℝ, Per q ∧ ContDiff ℝ 6 q ∧
      ∀ f, Has j f → d.T (χ • f) = ∫ x, q x (f x) ∂μ 3 := by
  obtain ⟨C, _, h⟩ := Dom.uniform (G := ordinary) (x := fun f => d.T (χ • f))
    (a := fun f => hnorm (-8) f) (p := fun f => Has j f)
    (fun f hf => descend (d := d) hj _ hc hf (RDom.tSelf (by
      evt [hf]; exact hf.lower (by linarith only [hj]))))
  apply Ev.const_iff.mp
  evt [h]
  let T : (X 3 → E) →ₗ[ℝ] ℝ :=
    { toFun := fun f => d.T (χ • f)
      map_add' := fun f g => by rw [smul_add, map_add]
      map_smul' := fun c f => by rw [smul_comm χ, map_smul]; rfl }
  obtain ⟨q, hq, he⟩ := dual_repr (show (2:ℝ) ≤ j by linarith only [hj])
    (zero_le_one.trans h.1) T (fun f hf => by
      rw [← abs_of_nonneg (hnorm_nonneg _ f)]; exact h.2 f hf)
  exact ⟨q, hq.has.per, hq.has.contDiff (k := 6) (by norm_num), he⟩

omit [FiniteDimensional ℝ E] in
lemma pair_int {g : X 3 → E} (h : Continuous g) (hk : HasCompactSupport g)
    {q : X 3 → E →L[ℝ] ℝ} (hq : Continuous q) :
    Integrable (fun x => q x (g x)) := by
  apply (hq.clm_apply h).integrable_of_hasCompactSupport
  exact supp_compact hk.isBounded (closure_mono fun x hx h0 => hx (by simp [h0]))

-- A representative for tests localized by χ. Use the torus density
-- on the support of χ (periodicizing χf, and cutting with ψ ≡ 1 there).

lemma piece (d : Ann E j V)
    (hj : (10:ℝ) ≤ j) (hc : WTest (V ∩ Metric.ball z 1) χ) :
    ∃ q : X 3 → E →L[ℝ] ℝ, ContDiff ℝ 6 q ∧
      ∀ f, (∀ x ∈ V, HAt j f x) → d.T (χ • f) = ∫ x, q x ((χ • f) x) := by
  obtain ⟨ψ, hψ, h1⟩ := WTest.exists_cutoff hc.compact hc.supp
  obtain ⟨v, hp, hv, he⟩ := periodic d hj hψ
  refine ⟨_, hv.const_smul (cvol 3), ?_⟩
  intro f hf
  let g := χ • f
  obtain ⟨hg, hr⟩ := cut hf (hc.weaken inter_subset_left)

  have hEq : ψ • roll g = χ • f := by
    ext x
    rw [Pi.smul_apply']
    by_cases hx : χ x = 0
    · by_cases hx' : ψ x = 0
      · simp [hx, hx']
      · rw [roll_eq (hc.support_smul f) inter_subset_right
          (hψ.support_sub (subset_tsupport _ hx'))]
        simp [hx]
    · have ht := subset_tsupport _ hx
      rw [(h1 x ht).self_of_nhds, one_smul,
        roll_eq (hc.support_smul f) inter_subset_right (hc.support_sub ht)]

  have hk : HasCompactSupport g := hc.compact.smul_right
  have cg : Continuous g := continuousOn_univ.mp hg.continuousOn
  have hroll : roll (fun x => v x (g x)) = fun x => v x (roll g x) := by
    ext x
    rw [roll, roll, ContinuousLinearMap.map_tsum _
      (summable_of_hasFiniteSupport (finite_roll hk x))]
    simp only [hp x]
  conv_lhs => rw [← hEq, he _ hr, ← hroll]
  rw [integral_roll (pair_int cg hk hv.continuous), ← integral_smul]
  rfl

end Adj

-- end internal

/-- Represent a local annihilator of Laplacian plus a lower-order linear
operator, by a regular density on any inner closed set K.

Here `T` has a local Sobolev norm bound (on tests of fixed compact
support); we assume it extended algebraically to all functions. -/
public theorem lap_adjoint {j : ℕ} (hj : 10 ≤ j) {K V : Set (X 3)}
    (hV : IsOpen V) (hK : IsClosed K) (hs : K ⊆ V)
    {A : X 3 → (((Fin 3 → E) × E) →L[ℝ] E)} (ha : ∀ x ∈ V, HAt j A x)
    {T : (X 3 → E) →ₗ[ℝ] ℝ}
    (hb : ∀ F, IsCompact F → F ⊆ V → ∀ {f : ℋ (X 3 → E)} {r}, HDom j f univ r →
      Ev (tsupport f ⊆ F) → ordinary.Dom (T f) r)
    (hz : ∀ p, ContDiff ℝ ∞ p → HasCompactSupport p → tsupport p ⊆ V →
      T (fun x => lap p x + A x ((fun i => pd i p x), p x)) = 0) :
    ∃ q : X 3 → E →L[ℝ] ℝ, COn 6 q univ ∧
      ∀ f, (∀ x ∈ V, HAt j f x) → HasCompactSupport f → tsupport f ⊆ K →
        T f = ∫ x, q x (f x) := /-impl-/ by
  -- Patch torus representatives by a partition of unity over K.
  let d : Adj.Ann E j V := ⟨A, ha, T, hb, hz⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := modelWithCornersSelf ℝ (X 3)) hK (fun z => V ∩ Metric.ball z 1)
    (fun _ => hV.inter Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨x, hs hx, Metric.mem_ball_self one_pos⟩)
  let χ z x := ρ z x
  have hc z : WTest (V ∩ Metric.ball z 1) (χ z) :=
    ⟨(ρ z).contMDiff.contDiff,
      supp_compact (Metric.isBounded_ball.subset inter_subset_right) (hρ z),
      (hρ z).trans (hV.inter Metric.isOpen_ball).interior_eq.symm.subset⟩
  choose q hq he using fun z => Adj.piece d (by exact_mod_cast hj) (hc z)
  refine ⟨fun x => ∑ᶠ z, χ z x • q z x, fun x _ => ?_, ?_⟩
  · exact (ρ.contMDiff_finsum_smul (n := 6) (g := q)
      (fun z _ _ => (hq z).contMDiff.contMDiffAt)).contDiff.contDiffAt
  intro f hf hk hs
  have h := ρ.locallyFinite.finite_nonempty_inter_compact hk
  let F := h.toFinset
  have hF x (hx : f x ≠ 0) z (hz : χ z x ≠ 0) : z ∈ F :=
    h.mem_toFinset.mpr ⟨x, hz, subset_tsupport _ hx⟩

  have e : ∑ z ∈ F, χ z • f = f := by
    ext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply', ← Finset.sum_smul]
    by_cases hx : f x = 0
    · rw [hx, smul_zero]
    · rw [show ∑ z ∈ F, χ z x = 1 from
        ρ.sum_finsupport' x (hs (subset_tsupport _ hx)) fun z hz =>
          hF x hx z ((ρ.mem_finsupport x).mp hz), one_smul]

  change d.T f = _
  conv_lhs => rw [← e, map_sum]
  simp_rw [fun z => he z f hf]
  rw [← integral_finsetSum]
  · congr 1
    ext x
    simp only [Pi.smul_apply']
    by_cases hx : f x = 0
    · simp [hx]
    rw [finsum_eq_sum_of_support_subset _ (s := F), sum_apply]
    · simp
    · exact fun z hz => hF x hx z fun h => hz (by simp [h])
  · intro z _
    have h := Adj.cut hf ((hc z).weaken inter_subset_left)
    exact Adj.pair_int (continuousOn_univ.mp h.1.continuousOn)
      (hc z).compact.smul_right (hq z).continuous

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic
