module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.MeasureTheory.Function.L2Space -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobPolyCost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet

-- internal

/-!
# From slice to spacetime regularity

High integer estimates (`linear_spacetime`, `quasilinear_spacetime`)
via trading time for spatial derivatives as in [V] A6.1, implemented
weakly from the start. Localized; equation only needed in the interior.
No outflow hypothesis; no time continuity needed in the slice Sobolev
bounds; mixed spacetime estimates are concluded, not assumed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Filter Set
open scoped Topology

noncomputable section
open scoped Dominance

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slice bounds on displacement/velocity, uniformly in time. -/
@[expose] public def SliceBound (n : ℕ) (s : Set (X 4)) (u : X 4 → E) (B : ℝ) : Prop :=
  ∀ t, let D := {x | X.cons t x ∈ interior s}
    MemH n (slice u t) D ∧ hNorm n (slice u t) D ≤ B ∧
    MemH (n-1) (slice (pd 0 u) t) D ∧ hNorm (n-1) (slice (pd 0 u) t) D ≤ B

-- begin internal

namespace Cauchy
open MeasureTheory

variable {F B : Type} [NormedAddCommGroup F] [NormedAddCommGroup B]
  [NormedSpace ℝ F] [NormedSpace ℝ B]

/-! ## Bookkeeping for polynomial estimates

Run the argument on varying bounded Lipschitz domains with geometry cost L,
input bound M. At scale `C (L M)^N` with C,N unlimited trial constant
and exponent, any polynomial in L and M counts as subpower cost.
-/

structure Region where
  s : ℋ (Set (X 4))
  L : ℋ ℝ
  M : ℋ ℝ
  geom : Ev (HGeom s L)
  one : Ev (1 ≤ M)

namespace Region

def G (R : Region) : Gauge := (PolyCost.scale (R.L*R.M)).g

lemma costs (R : Region) : R.G.Dom R.L 1 ∧ R.G.Dom R.M 1 := by
  have h : R.G.Dom (R.L*R.M) 1 := PolyCost.subpower _
  have l := R.geom.mono fun h => h.one_le
  exact ⟨by dominance only [l, R.one, h], by dominance only [l, R.one, h]⟩

/-- Bulk estimate with loss. -/
structure H (R : Region) (n : ℕ) (u : ℋ (X 4 → E)) (a : ℋ ℝ) : Prop where
  mem : Ev (MemH n u R.s)
  dom : R.G.Dom (hNorm n u R.s) a

abbrev C (R : Region) (n : ℕ) (u : ℋ (X 4 → E)) : Prop :=
  Ev (COn n u (interior R.s))

/-- Classical bound. -/
def J (R : Region) (n : ℕ) (u : ℋ (X 4 → E)) : Prop :=
  ∃ M : ℋ ℝ, Ev (∀ x ∈ interior R.s, JetBound n u x M) ∧ R.G.Dom M 1

variable {R : Region} {m n : ℕ} {u v : ℋ (X 4 → E)} {a b : ℋ ℝ}

lemma H.finish (h : R.H n u a) (ha : Ev (0 ≤ a)) :
    Ev (MemH n u R.s ∧ hNorm n u R.s ≤ PolyCost.C * (R.L * R.M)^PolyCost.N * a) := by
  refine h.mem.and ?_
  have hl := (R.geom.and R.one).mono fun h => one_le_mul_of_one_le_of_one_le h.1.one_le h.2
  evt [PolyCost.finish_poly _ hl h.dom, ha] with h ha
  rw [Real.norm_of_nonneg (hNorm_nonneg ..), abs_of_nonneg ha] at h
  exact h

lemma trial {P : ℝ → ℕ → Prop} (h : Ev (P PolyCost.C PolyCost.N)) :
    ∃ c > 0, ∃ j, P c j :=
  PolyCost.trial (Ev.of_ex ⟨PolyCost.N, h⟩)

/-! ## Sobolev calculus -/

lemma H.of_bound (hd : R.G.Dom b a) (hm : Ev (MemH n u R.s))
    (hb : Ev (hNorm n u R.s ≤ b)) : R.H n u a := by
  refine ⟨hm, hd.mono_left ?_⟩
  evt [hb]
  simpa [Real.norm_of_nonneg (hNorm_nonneg _ _ _)] using hb.trans (le_abs_self _)

lemma H.lower (h : R.H n u a) (hm : m ≤ n) : R.H m u a :=
  .of_bound h.dom (h.mem.mono fun h => h.of_le hm) (.all (hNorm_of_le _ _ hm))

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ B]

lemma H.ae (h : R.H n u a) (he : Ev (u =ᵐ[volIn R.s] v)) : R.H n v a :=
  ⟨(h.mem.and he).mono fun h => h.1.congr h.2,
    h.dom.congr ((h.mem.and he).mono fun h => h.1.norm_congr h.2)⟩

lemma H.congr (h : R.H n u a) (he : Ev (EqOn u v (interior R.s))) : R.H n v a :=
  h.ae (he.mono fun he => (ae_volIn_interior (s := R.s)).mono fun _ hx => he hx)

lemma H.add (h : R.H n u a) (g : R.H n v a) : R.H n (u + v) a :=
  .of_bound (h.dom.add g.dom) ((h.mem.and g.mem).mono fun h => h.1.add h.2)
    ((h.mem.and g.mem).mono fun h => h.1.norm_add_le h.2)

lemma H.clm (h : R.H n u a) (L : E →L[ℝ] F) : R.H n (L ∘ u) a :=
  .of_bound (h.dom.const_mul ‖L‖) (h.mem.mono fun h => h.clm L)
    (h.mem.mono fun h => h.norm_clm L)

lemma H.pi {ι : Type} [Fintype ι] {w : ℋ (X 4 → ι → E)}
    (h : ∀ i, R.H n (fun x => w x i) a) : R.H n w a := by
  have hm := Ev.mono (eventually_all.mpr fun i => (h i).mem) fun h => memH_pi.mpr h
  exact .of_bound (Gauge.Dom.sum _ fun i _ => (h i).dom) hm (hm.mono fun h => h.norm_pi)

lemma H.pair {w : ℋ (X 4 → F)} (h : R.H n u a) (g : R.H n w a) :
    R.H n (fun x => (u x, w x)) a := by
  refine ((h.clm (ContinuousLinearMap.inl ℝ E F)).add
    (g.clm (ContinuousLinearMap.inr ℝ E F))).congr ?_
  evt []
  intro x _
  exact Prod.ext (add_zero (u x)) (zero_add (w x))

omit [FiniteDimensional ℝ E] in
lemma H.wd (h : R.H (n+1) u a) (i : Fin 4) :
    R.H n (wpd R.s i u) a :=
  .of_bound h.dom (h.mem.mono fun h => h.wpd' i) (.all (hNorm_wpd_le _ _ _ _))

lemma H.pd' (h : R.H (n+1) u a) (hc : R.C 1 u) (i : Fin 4) :
    R.H n (pd i u) a :=
  (h.wd i).congr ((h.mem.and hc).mono fun h => fun {_} _ => congrFun (h.1.pd_eq h.2 i) _)

lemma H.step (h : R.H 0 u a)
    (hd : ∀ i, ∃ v : ℋ (X 4 → E), Ev (IsWpd R.s i u v) ∧ R.H n v a) :
    R.H (n+1) u a := by
  have d' (i) : Ev (IsWpd R.s i u (wpd R.s i u)) ∧ R.H n (wpd R.s i u) a := by
    obtain ⟨v, he, hv⟩ := hd i
    exact ⟨he.mono fun h => h.choose, hv.ae (he.mono fun h => h.unique h.choose)⟩
  refine .of_bound (h.dom.add (Gauge.Dom.sum Finset.univ fun i _ => (d' i).2.dom)) ?_ ?_
  · evt [h.mem, eventually_all.mpr fun i => (d' i).1.and (d' i).2.mem] with h hd
    exact memH_succ_iff.mpr ⟨h.lp, hd⟩
  · evt []
    rw [hNorm_order_zero]
    exact hNorm_succ_le n _ _

lemma H.step_pd (h : R.H 0 u a) (hc : R.C 1 u)
    (hd : ∀ i, R.H n (pd i u) a) : R.H (n+1) u a := by
  refine h.step fun i => ⟨_, ?_, hd i⟩
  evt [hc, (hd i).mem] with hc hd
  exact isWpd_pd (fun x hx => (hc x hx).diff1) hd.lp

lemma H.bilin {w : ℋ (X 4 → F)} (h : R.H m u 1) (g : R.H n w a)
    (T : E →L[ℝ] F →L[ℝ] B) {k : ℕ}
    (hm : k ≤ m) (hn : k ≤ n) (hd : 4 + 2*k < 2*(m+n)) :
    R.H k (fun x => T (u x) (w x)) a := by
  obtain ⟨N, D, -, bd⟩ := hNorm_bilinear E F B 4 m n k hm hn hd
  have dd : R.G.Dom (D * R.L^N * ‖T‖ * hNorm m u R.s * hNorm n w R.s) a := by
    dominance only [R.costs.1, h.dom, g.dom]
  refine .of_bound dd ?_ ?_ <;> evt [R.geom, h.mem, g.mem] with hL h g
  · exact h.bilinear g hL T hm hn hd
  · exact bd T hL h g

end

lemma sqrtVolume (R : Region) :
    Ev (volume (interior R.s) ≠ ⊤) ∧ R.G.Dom (√(volume.real (interior R.s))) 1 := by
  have hv : Ev (volume (interior R.s) ≤ ENNReal.ofReal ((2*R.L)^4)) := by
    evt [R.geom] with h
    have hs : interior R.s ⊆ Metric.closedBall 0 R.L :=
      fun x hx => mem_closedBall_zero_iff.mpr (h.small x (interior_subset hx))
    exact (measure_mono hs).trans (by simp [Real.volume_pi_closedBall _ h.pos.le])
  have hp : Ev (0 ≤ volume.real (interior R.s)) := .all measureReal_nonneg
  have hb : Ev (volume.real (interior R.s) ≤ (2*R.L)^4) :=
    hv.mono fun h => ENNReal.toReal_le_of_le_ofReal (by positivity) h
  exact ⟨hv.mono (fun h => (h.trans_lt ENNReal.ofReal_lt_top).ne),
    by dominance only [hp, hb, R.costs.1]⟩

lemma C.lower (h : R.C n u) (hm : m ≤ n) : R.C m u :=
  h.mono fun h x hx => (h x hx).lower (Nat.cast_le.mpr hm)

lemma J.c (h : R.J n u) : R.C n u := by
  obtain ⟨M, hh, -⟩ := h
  exact hh.mono fun h x hx => (h x hx).smooth

lemma J.lower (h : R.J n u) (hm : m ≤ n) : R.J m u := by
  obtain ⟨M, hh, dM⟩ := h
  exact ⟨M, hh.mono (fun h x hx => (h x hx).lower hm), dM⟩

lemma J.pd (h : R.J (n+1) u) (i : Fin 4) : R.J n (pd i u) := by
  obtain ⟨M, hh, dM⟩ := h
  exact ⟨M, hh.mono (fun h x hx => (h x hx).pd i le_rfl), dM⟩

lemma jid (R : Region) : R.J n id :=
  ⟨R.L, R.geom.mono (fun h x hx => (JetBound.id n x).mono
    (max_le (h.small x (interior_subset hx)) h.one_le)), R.costs.1⟩

lemma J.const (e : E) : R.J n (fun _ => e) :=
  ⟨‖e‖, .all (fun x _ => JetBound.const n x e), by dominance only⟩

lemma J.pair {w : ℋ (X 4 → F)} (h : R.J n u) (g : R.J n w) :
    R.J n (fun x => (u x, w x)) := by
  obtain ⟨M, h, dM⟩ := h
  obtain ⟨N, g, dN⟩ := g
  exact ⟨max M N, (h.and g).mono (fun h x hx =>
      ((h.1 x hx).mono (le_max_left ..)).prodMk ((h.2 x hx).mono (le_max_right ..))),
    by dominance only [dM, dN]⟩

lemma J.pds_bound (h : R.J n u) :
    ∃ M : ℋ ℝ, Ev (∀ w : List (Fin 4), w.length ≤ n →
      ∀ x ∈ interior R.s, ‖pds w u x‖ ≤ M) ∧ Ev (0 ≤ M) ∧ R.G.Dom M 1 := by
  obtain ⟨M, hh, dM⟩ := h
  refine ⟨|M|, ?_, .all (abs_nonneg _), by dominance only [dM]⟩
  evt [hh]
  intro w hw x hx
  exact ((hh x hx).pds w (m := 0) (by simpa)).norm_le.trans (le_abs_self _)

lemma J.h [FiniteDimensional ℝ E] (h : R.J n u) : R.H n u 1 := by
  obtain ⟨M, hh, p, dM⟩ := h.pds_bound
  obtain ⟨h₁, h₂⟩ := Ev.and_iff.mp <| (((h.c.and R.sqrtVolume.1).and hh).and p).mono
    fun ⟨⟨⟨hc, vol⟩, hb⟩, hp⟩ => hNorm_jet hc vol hb hp
  exact .of_bound (by dominance only [R.sqrtVolume.2, dM]) h₁ h₂

lemma J.mult [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ B]
    {w : ℋ (X 4 → F)} (h : R.J n u) (g : R.H n w a) (T : E →L[ℝ] F →L[ℝ] B) :
    R.H n (fun x => T (u x) (w x)) a := by
  obtain ⟨M, hh, p, dM⟩ := h.pds_bound
  obtain ⟨h₁, h₂⟩ := Ev.and_iff.mp <| (((g.mem.and h.c).and p).and hh).mono
    fun ⟨⟨⟨g, hc⟩, hp⟩, hb⟩ => And.intro (g.mult T hc hb) (g.norm_mult T hc hp hb)
  exact .of_bound (by dominance only [g.dom, dM]) h₁ h₂

/-! ## Superposition -/

variable {q : ℋ (E → F)}

/-- Classical derivative bounds on the range only. -/
abbrev Over (R : Region) (n : ℕ) (q : ℋ (E → F)) (u : ℋ (X 4 → E)) : Prop :=
  Ev (∀ x ∈ interior R.s, JetBound n q (u x) R.M)

lemma Over.lower (h : R.Over n q u) (hm : m ≤ n) : R.Over m q u :=
  h.mono fun h x hx => (h x hx).lower hm

lemma Over.comp (h : R.Over n q u) (hu : R.J n u) : R.J n (q ∘ u) := by
  obtain ⟨N, g, dN⟩ := hu
  exact ⟨_, (h.and g).mono (fun h x hx => (h.1 x hx).comp (h.2 x hx)),
    by dominance only [R.costs.2, dN]⟩

lemma Over.fder (h : R.Over (n+1) q u) : R.Over n (fderiv ℝ q) u :=
  h.mono fun h x hx => (h x hx).fderiv le_rfl

lemma Over.chain (h : R.Over (n+1) q u) (hc : R.C 1 u) (i : Fin 4) :
    Ev (EqOn (pd i (q ∘ u)) (fun x => fderiv ℝ q (u x) (pd i u x)) (interior R.s)) := by
  evt [h.lower (Nat.succ_pos n), hc] with h hc
  intro x hx
  exact pd_chain i (h x hx).smooth.diff1 (hc x hx).diff1

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open ContinuousLinearMap in
/-- The superposition is a multiplier one order below the input Sobolev
regularity, using also a first-order classical input bound. Formulate the
product as application of a field w of linear maps to q(u). -/
lemma Over.pair [FiniteDimensional ℝ B] (hq : R.Over n q u)
    (j : R.J 1 u) (hu : R.H (n+1) u 1)
    {w : ℋ (X 4 → F →L[ℝ] B)} (g : R.H n w 1) :
    R.H n (fun x => w x (q (u x))) 1 := by
  induction n using Nat.strong_induction_on generalizing F with | h m ih =>
  by_cases hm : m ≤ 1
  · exact (hq.comp (j.lower hm)).mult g (apply ℝ B)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  specialize @ih n (Nat.lt_succ_self n)
  have j₁ := (hq.lower (Nat.succ_pos n)).comp j
  have u₁ := hu.lower (Nat.le_succ _)
  have q₁ := hq.lower (Nat.le_succ _)
  have h := ih q₁ u₁ (g.lower (Nat.le_succ _))
  refine (h.lower (Nat.zero_le _)).step fun i => ?_
  -- d[w q(u)] = w d[q(u)] + dw q(u).
  have lhs : R.H n (fun x => w x (pd i (q ∘ u) x)) 1 := by
    -- Regroup as (du ⊗ w) paired with (Dq)(u). Both du and w have
    -- n+1 derivatives, so the first factor has n (since n positive);
    -- then apply the induction hypothesis.
    have d := (hu.pd' j.c i).clm (F := (E →L[ℝ] F) →L[ℝ] F) (apply ℝ F)
    have t := g.bilin (B := (E →L[ℝ] F) →L[ℝ] B) d (compL ℝ _ _ _)
      (Nat.le_succ _) (Nat.le_succ _) (by omega)
    refine (ih hq.fder u₁ t).congr ?_
    evt [hq.chain j.c i] with e
    intro x hx
    exact congrArg (w x) (e hx).symm
  have rhs := lhs.add (ih q₁ u₁ (g.wd i))
  refine ⟨_, ?_, rhs⟩
  evt [g.mem, j₁.c, rhs.mem] with hg hc hs
  exact (hg.wpd_deriv i).mult_of_lp (apply ℝ B) (locallyIntegrableOn_of_lp hg.lp) hc hs.lp

/-- Superposition estimate in four dimensions, using the first-order classical
input bound to handle low orders too. -/
lemma Over.post (hq : R.Over n q u) (j : R.J 1 u) (hu : R.H n u 1) :
    R.H n (q ∘ u) 1 := by
  cases n with
  | zero => exact (hq.comp (j.lower (by decide))).h
  | succ n =>
    have h := (hq.lower (Nat.succ_pos n)).comp j
    refine (h.h.lower (Nat.zero_le _)).step_pd h.c fun i => ?_
    -- d[q(u)] = Dq(u) du; the first factor acts as multiplier.
    have hd := (hu.pd' j.c i).clm (F := (E →L[ℝ] F) →L[ℝ] F) (ContinuousLinearMap.apply ℝ F)
    exact (hq.fder.pair j hu hd).congr ((hq.chain j.c i).mono fun e => e.symm)

end Region

namespace Region

/-! ## First-order regularity -/

lemma piWd [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] {f g : X 4 → ι → E}
    {s : Set (X 4)} {i : Fin 4}
    (hf : MemLp f 2 (volIn s)) (hg : MemLp g 2 (volIn s))
    (h : ∀ j, IsWpd s i (fun x => f x j) (fun x => g x j)) : IsWpd s i f g := by
  refine ⟨hg, fun φ hc hk hs => ?_⟩
  have t : WTest s φ := ⟨hc, hk, hs⟩
  funext j
  let L : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj j
  change L _ = -L _
  rw [← L.integral_comp_comm (t.integrable (locallyIntegrableOn_of_lp hg)),
    ← L.integral_comp_comm ((t.pder i).integrable (locallyIntegrableOn_of_lp hf))]
  exact (h j).test t

lemma swapWd {s : Set (X 4)} {i j : Fin 4} {f g k z : X 4 → E}
    (hi : IsWpd s i f g) (hj : IsWpd s j f k) (h : IsWpd s j g z) :
    IsWpd s i k z :=
  (isWpds_singleton.mpr hj).cons_iff.mp
    (((isWpds_singleton.mpr hi).cons_iff.mpr h).perm (.swap i j []))

variable {R : Region} {n : ℕ} {u : ℋ (X 4 → E)} {a : ℋ ℝ}

/-- Spatial weak derivatives in L². -/
structure SpatialH (R : Region) (n : ℕ) (u : ℋ (X 4 → E)) (a : ℋ ℝ) : Prop where
  base : R.H 0 u a
  spatial : ∀ w : List (Fin 3), w.length ≤ n →
    ∃ v : ℋ (X 4 → E), Ev (IsWpds R.s (w.map Fin.succ) u v) ∧ R.H 0 v a

lemma SpatialH.lower (h : R.SpatialH n u a) {k : ℕ} (hk : k ≤ n) : R.SpatialH k u a :=
  ⟨h.base, fun w hw => h.spatial w (hw.trans hk)⟩

def dx (s : Set (X 4)) (u : X 4 → E) (x : X 4) (i : Fin 3) :=
  wpd s i.succ u x

lemma SpatialH.eq (h : R.SpatialH (n+1) u a) (i : Fin 3) :
    Ev (IsWpd R.s i.succ u (wpd R.s i.succ u)) := by
  obtain ⟨v, e, -⟩ := h.spatial [i] (Nat.succ_pos n)
  exact e.mono fun h => (isWpds_singleton.mp h).choose

variable [FiniteDimensional ℝ E]

lemma SpatialH.wd (h : R.SpatialH (n+1) u a) (i : Fin 3) :
    R.SpatialH n (wpd R.s i.succ u) a := by
  constructor
  · obtain ⟨v, e, g⟩ := h.spatial [i] (Nat.succ_pos n)
    exact g.ae ((e.and (h.eq i)).mono fun h => (isWpds_singleton.mp h.1).unique h.2)
  intro w hw
  obtain ⟨v, e, g⟩ := h.spatial (w ++ [i]) (by simpa)
  refine ⟨v, ?_, g⟩
  evt [h.eq i, e] with hi e
  rw [List.map_append] at e
  exact (isWpds_singleton.mpr hi).append_iff.mp e

lemma SpatialH.x (h : R.SpatialH (n+1) u a) : R.H 0 (dx R.s u) a :=
  .pi fun i => (h.wd i).base

lemma H.x (h : R.H (n+1) u a) : R.H n (dx R.s u) a :=
  .pi fun i => h.wd i.succ

lemma SpatialH.swap (h : R.SpatialH (n+2) u a) (i : Fin 3) :
    Ev (IsWpd R.s i.succ (dx R.s u) (dx R.s (wpd R.s i.succ u))) := by
  evt [h.x.mem, (h.wd i).x.mem, eventually_all.mpr h.eq, eventually_all.mpr (h.wd i).eq]
    with f g e e'
  exact piWd f.lp g.lp fun j => swapWd (e i) (e j) (e' j)

variable {c : ℋ (X 4 → F)}

/-- Sufficient hypotheses for a multiplier through order n whose first
derivatives are multipliers through order n−1 (latter for n positive). -/
structure Strong (R : Region) (n : ℕ) (c : ℋ (X 4 → F)) : Prop where
  c1 : R.C 1 c
  reg : R.J n c ∨ R.H (max 4 (n+1)) c 1

lemma Strong.lower (h : R.Strong n c) {m : ℕ} (hm : m ≤ n) :
    R.Strong m c :=
  ⟨h.c1, h.reg.imp (fun j => j.lower hm) (fun s => s.lower (by omega))⟩

variable [FiniteDimensional ℝ F]

lemma Strong.main [FiniteDimensional ℝ B] (h : R.Strong n c)
    (hu : R.H n u a) (T : F →L[ℝ] E →L[ℝ] B) :
    R.H n (fun x => T (c x) (u x)) a := by
  rcases h.reg with j | s
  · exact j.mult hu T
  · exact s.bilin hu T (by omega) le_rfl (by omega)

lemma Strong.error [FiniteDimensional ℝ B] (h : R.Strong (n+1) c)
    (hu : R.H n u a) (T : F →L[ℝ] E →L[ℝ] B) (i : Fin 4) :
    R.H n (fun x => T (pd i c x) (u x)) a := by
  rcases h.reg with j | s
  · exact (j.pd i).mult hu T
  · exact ((s.lower (show max 3 n + 1 ≤ _ by omega)).pd' h.c1 i).bilin
      hu T (by omega) le_rfl (by omega)

variable (T : F →L[ℝ] (Fin 3 → E) →L[ℝ] E) {f : ℋ (X 4 → E)}

/-- First-order system `∂ₜ u = T(c, ∂ₓ u) + f` in weak derivatives. -/
def System (R : Region) (T : F →L[ℝ] (Fin 3 → E) →L[ℝ] E)
    (c : ℋ (X 4 → F)) (u f : ℋ (X 4 → E)) : Prop :=
  Ev (IsWpd R.s 0 u ((fun x => T (c x) (dx R.s u x)) + f))

/-- System completes the desired estimate once obtained on spatial derivatives. -/
lemma complete (hc : R.Strong n c) (hu : R.SpatialH (n+1) u a)
    (hf : R.H n f a) (ht : R.System T c u f)
    (hd : ∀ i : Fin 3, R.H n (wpd R.s i.succ u) a) :
    R.H (n+1) u a := by
  have dxh : R.H n (dx R.s u) a := .pi hd
  refine hu.base.step ?_
  exact fun i => Fin.cases ⟨_, ht, (hc.main dxh T).add hf⟩
    (fun i => ⟨_, hu.eq i, hd i⟩) i

/-- Differentiated system. The extra source term is estimated using the
regularity of u already obtained (one order below target). -/
lemma commute (hc : R.Strong (n+1) c) (hu : R.SpatialH (n+2) u a)
    (hf : R.H (n+1) f a) (ht : R.System T c u f)
    (low : R.H (n+1) u a) (i : Fin 3) :
    ∃ g : ℋ (X 4 → E), R.H n g a ∧ R.System T c (wpd R.s i.succ u) g := by
  -- Error term: space derivative landing on c.
  have e := hc.error low.x T i.succ
  refine ⟨_, e.add (hf.wd i.succ), ?_⟩
  have h₀ := hc.lower (Nat.zero_le _)
  have main := h₀.main hu.x T
  have next := h₀.main (hu.wd i).x T
  unfold System at ht ⊢
  evt [ht, hc.c1, hu.eq i, hu.swap i, hf.mem, hu.x.mem, e.mem, main.mem, next.mem]
    with ht hc hi swap hf x e main next
  refine swapWd ht hi ?_
  rw [← add_assoc, add_comm (fun x => T (c x) (dx R.s (wpd R.s i.succ u) x))]
  exact IsWpd.add main.lp hf.lp
    (swap.mult_of_lp T (locallyIntegrableOn_of_lp x.lp) hc (e.lp.add next.lp))
    (hf.wpd_deriv _)

/-- Bootstrap full regularity in a first-order system from spatial regularity. -/
lemma first_order (hc : R.Strong n c) (hu : R.SpatialH (n+1) u a)
    (hf : R.H n f a) (ht : R.System T c u f) : R.H (n+1) u a := by
  induction n generalizing u f with
  | zero =>
    exact complete T hc hu hf ht fun i => (hu.wd i).base
  | succ n ih =>
    refine complete T hc hu hf ht fun i => ?_
    have hc' := hc.lower (Nat.le_succ _)
    have low := ih hc' (hu.lower (Nat.le_succ _)) (hf.lower (Nat.le_succ _)) ht
    obtain ⟨g, hg, hg'⟩ := commute T hc hu hf ht low i
    exact ih hc' (hu.wd i) hg hg'

lemma first_classical (hc : R.Strong n c) (hu : R.SpatialH (n+1) u a)
    (cu : R.C 1 u) (hf : R.H n f a)
    (he : Ev (∀ x ∈ interior R.s, pd 0 u x = T (c x) (fun i => pd i.succ u x) + f x)) :
    R.H (n+1) u a := by
  have rhs := ((hc.lower (Nat.zero_le _)).main hu.x T).add (hf.lower (Nat.zero_le _))
  refine first_order T hc hu hf ?_
  unfold System
  evt [cu, he, eventually_all.mpr hu.eq, rhs.mem] with cu he eq rhs
  have e : pd 0 u =ᵐ[volIn R.s] (fun x => T (c x) (dx R.s u x)) + f := by
    have eq' i := (eq i).choose_eq_pd_of_COn cu
    refine (ae_volIn_interior (s := R.s)).mono fun x hx => ?_
    rw [he x hx]
    unfold dx
    simp only [Pi.add_apply, eq']
  exact (isWpd_pd (fun x hx => (cu x hx).diff1) (rhs.lp.ae_eq e.symm)).congr .rfl e

end Region

namespace Region

/-! ## Fubini and spatial derivatives -/

def cut (s : Set (X 4)) (t : ℝ) : Set (X 3) := X.cons t ⁻¹' interior s

section
open Extensions

variable {s : Set (X 4)} {φ : X 4 → ℝ}

lemma wtest_cut (h : WTest s φ) (t : ℝ) : WTest (cut s t) (slice φ t) := by
  have c : Continuous (@X.cons 3 t) := continuous_const.xcons continuous_id
  have op : IsOpen (cut s t) := isOpen_interior.preimage c
  have sub : tsupport (slice φ t) ⊆ X.cons t ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ c
  refine ⟨h.smooth.comp (contDiff_const.xcons contDiff_id),
    (h.compact.image X.continuous_tail).of_isClosed_subset (isClosed_tsupport _) ?_, ?_⟩
  · exact fun x hx => ⟨X.cons t x, sub hx, X.tail_cons t x⟩
  · rw [op.interior_eq]
    exact fun x hx => h.supp (sub hx)

/-- Fubini then Cauchy–Schwarz: promote a uniform slice bound to
a bulk bound paying the square root of the time interval length. -/
lemma wtest_fubini (h : WTest s φ) {f : X 4 → E} (hf : Integrable f)
    {M L : ℝ} (hM : 0 ≤ M) (geom : HGeom s L)
    (hb : ∀ t, ‖∫ x, slice f t x‖ ≤ M * lpNorm (slice φ t) 2 volume) :
    ‖∫ x, f x‖ ≤ √(L + L) * M * lpNorm φ 2 volume := by
  let g t := norm2 volume (slice φ t)
  have p := h.lp.comp_measurePreserving (volume_cons 3)
  have eq : norm2 volume g = lpNorm φ 2 volume :=
    (norm2_prod p).symm.trans ((norm2_comp (volume_cons 3) h.lp.aestronglyMeasurable).trans (norm2_eq_lpNorm h.lp.aestronglyMeasurable))
  have mg : MemLp g 2 volume := by
    have i := (norm2_int_sq p).integral_prod_left
    have a : AEStronglyMeasurable g volume := Real.continuous_sqrt.comp_aestronglyMeasurable i.1
    rw [memLp_two_iff_integrable_sq a]
    simp only [g, norm2_sq]
    exact i
  let c := (Icc (-L) L).indicator fun _ => M
  have mc : MemLp c 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr (memLp_const M)
  have ec : norm2 volume c = √(L + L) * M := by
    rw [norm2_indicator measurableSet_Icc, norm2_const, measureReal_restrict_apply_univ,
      Real.norm_of_nonneg hM, Real.volume_real_Icc_of_le (neg_le_self geom.pos.le), sub_neg_eq_add]
  rw [integral_cons hf, ← eq, ← ec]
  refine norm_integral_le_norm2_mul mc mg (.of_forall fun t => (hb t).trans ?_)
  rw [← norm2_eq_lpNorm (wtest_cut h t).lp.aestronglyMeasurable]
  dsimp only [g, c]
  rw [Real.norm_of_nonneg (norm2_nonneg _ _)]
  by_cases ht : t ∈ Icc (-L) L
  · rw [indicator_of_mem ht, Real.norm_of_nonneg hM]
  have z : slice φ t = 0 := funext fun x =>
    show φ (X.cons t x) = 0 from image_eq_zero_of_notMem_tsupport fun hx => ht (abs_le.mp
      ((norm_le_pi_norm (X.cons t x) 0).trans (geom.small _ (interior_subset (h.supp hx)))))
  rw [z, norm2_zero, mul_zero, mul_zero]

/-- Obtain spatial derivatives in bulk L² by using sliced tests. -/
lemma spatial_of_slices [FiniteDimensional ℝ E] {u : X 4 → E} {L M : ℝ} {n : ℕ}
    (geom : HGeom s L) (hc : ContinuousOn u (interior s))
    (hs : ∀ t, MemH n (slice u t) (cut s t) ∧ hNorm n (slice u t) (cut s t) ≤ M)
    (w : List (Fin 3)) (hw : w.length ≤ n) :
    ∃ v, IsWpds s (w.map Fin.succ) u v ∧
      lpNorm v 2 (volIn s) ≤ Module.finrank ℝ E * (√(L + L) * M) := by
  have hM := (hNorm_nonneg ..).trans (hs 0).2
  have hi : LocallyIntegrableOn u (interior s) :=
    hc.locallyIntegrableOn isOpen_interior.measurableSet
  refine isWpds_of_test hi (mul_nonneg (Real.sqrt_nonneg _) hM) fun φ h => ?_
  rw [← List.map_reverse]
  have p := h.pders (w.reverse.map Fin.succ)
  refine wtest_fubini h (p.integrable hi) hM geom fun t => ?_
  unfold slice
  simp_rw [← pds_slice w.reverse h.cAt]
  refine ((hs t).1.isWpds hw |>.test_le (wtest_cut h t)).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((lpNorm_wpds_le _ _ hw).trans (hs t).2) lpNorm_nonneg

end

lemma spatial [FiniteDimensional ℝ E]
    {R : Region} {n : ℕ} {u : ℋ (X 4 → E)} {b a : ℋ ℝ} {m : ℕ} (h : R.C m u)
    (hs : Ev (∀ t, MemH n (slice u t) (cut R.s t) ∧ hNorm n (slice u t) (cut R.s t) ≤ b))
    (db : R.G.Dom b a) :
    R.SpatialH n u a := by
  have hc : Ev (ContinuousOn u (interior R.s)) := h.mono fun g => g.continuousOn
  have wpd (w : List (Fin 3)) (hw : w.length ≤ n) :
      ∃ v : ℋ (X 4 → E), Ev (IsWpds R.s (w.map Fin.succ) u v) ∧ R.H 0 v a := by
    obtain ⟨v, hv⟩ := Ev.exists_iff.mp
      (((R.geom.and hc).and hs).mono fun h => spatial_of_slices h.1.1 h.1.2 h.2 w hw)
    obtain ⟨e, bound⟩ := Ev.and_iff.mp hv
    refine ⟨v, e, H.of_bound
      (b := Module.finrank ℝ E * (√(R.L + R.L) * b)) ?_
      (e.mono fun h => memH_zero_iff.mpr h.lp) ?_⟩
    · dominance only [db, R.costs.1, R.geom.mono (fun h => h.pos)]
    · simpa only [hNorm_order_zero] using bound
  refine ⟨?_, wpd⟩
  obtain ⟨v, e, hv⟩ := wpd [] (Nat.zero_le _)
  refine hv.ae ?_
  evt [hc, e]
  exact ((isWpds_nil (hc.locallyIntegrableOn isOpen_interior.measurableSet)).mp e).2.symm

end Region

/-! ## Wave algebra -/

variable [FiniteDimensional ℝ E]

variable (E) in
open ContinuousLinearMap in
/-- Principal term T for first-order system on the spacetime gradient.
Use the acceleration equation in row zero. In spatial rows use
the commutation of second derivatives, scaled by a dummy coefficient
(set to 1 later) to preserve linearity in coefficients. -/
def matrix : (WP × ℝ) →L[ℝ] (Fin 3 → Fin 4 → E) →L[ℝ] (Fin 4 → E) := by
  refine (piEquivL ℝ _ _).toContinuousLinearMap.comp (ContinuousLinearMap.pi ?_)
  exact Fin.cases ((principal E).comp (fst ℝ _ _))
    (fun i => (snd ℝ WP ℝ).smulRight ((proj 0 : (Fin 4 → E) →L[ℝ] E).comp (proj i)))

def grad (u : X 4 → E) (x : X 4) (i : Fin 4) := pd i u x

omit [FiniteDimensional ℝ E] in
lemma grad_c {u : X 4 → E} {x} (h : CAt 2 u x) : CAt 1 (grad u) x :=
  CAt.pi_iff.mpr fun i => h.pd i le_rfl

lemma matrix_acc {u : X 4 → E} {x p} {e : E} (h : CAt 2 u x)
    (he : pds [0, 0] u x = WP.acc p u x + e) :
    pd 0 (grad u) x =
      matrix E (p, 1) (fun i => pd i.succ (grad u) x) + Pi.single 0 e := by
  have e' (i) : pd i (grad u) x = fun j => pds [i, j] u x :=
    funext fun j => (pd_apply i (grad_c h).diff1 j).symm
  simp only [e']
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.add_apply, Pi.single_eq_same]
    exact he
  | succ i =>
    rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
    change pds [0, i.succ] u x = (1 : ℝ) • pds [i.succ, 0] u x
    rw [one_smul]
    exact pds_perm (.swap _ _ []) h

namespace Region

/-! ## From slices to spacetime -/

variable {n : ℕ}

lemma slice_grad {s : Set (X 4)} {u : X 4 → E} {b : ℝ}
    (hu : COn 1 u (interior s)) (hs : SliceBound (n+1) s u b) (t : ℝ) :
    MemH n (slice (grad u) t) (cut s t) ∧ hNorm n (slice (grad u) t) (cut s t) ≤ 4*b := by
  obtain ⟨hm, hb, hv⟩ := hs t
  let D := cut s t
  change MemH _ _ D at hm
  have c : COn 1 (slice u t) (interior D) :=
    fun _ hx => cAt_slice (hu _ (show _ ∈ D from interior_subset hx))
  have part i : MemH n (slice (pd i u) t) D ∧ hNorm n (slice (pd i u) t) D ≤ b := by
    cases i using Fin.cases with
    | zero => exact hv
    | succ i =>
      have he : wpd D i (slice u t) =ᵐ[volIn D] slice (pd i.succ u) t := by
        rw [hm.pd_eq c i]
        exact (ae_volIn_interior (s := D)).mono fun _ hx =>
          pd_slice i (hu _ (show _ ∈ D from interior_subset hx)).diff1
      have h := hm.wpd' i
      exact ⟨h.congr he, (h.norm_congr he).symm.le.trans ((hNorm_wpd_le _ _ _ _).trans hb)⟩
  have h : MemH n (slice (grad u) t) D := memH_pi.mpr fun i => (part i).1
  refine ⟨h, h.norm_pi.trans ?_⟩
  simpa using! Finset.sum_le_sum (s := Finset.univ) (fun i _ => (part i).2)

variable {R : Region} {u : ℋ (X 4 → E)} {a b : ℋ ℝ}

lemma Strong.pair {p : ℋ (X 4 → E)} (h : R.Strong n p) :
    R.Strong n (fun x => (p x, (1 : ℝ))) :=
  ⟨h.c1.mono (fun c x hx => (c x hx).prodMk contDiffAt_const),
    h.reg.imp (fun j => j.pair (J.const 1)) (fun s => s.pair (J.const 1).h)⟩

variable {p : ℋ (X 4 → WP)} {f : ℋ (X 4 → E)}

/-- Slice bounds and wave equation imply spacetime regularity, provided
we can bootstrap estimates on coefficients and source. -/
lemma wave (hn : 1 ≤ n) (hu : R.C 2 u) (hs : Ev (SliceBound n R.s u b))
    (db : R.G.Dom b a)
    (he : Ev (∀ x ∈ interior R.s, pds [0, 0] u x = (p x).acc u x + f x))
    (boot : ∀ k, k+2 ≤ n → R.H (k+1) u a → R.Strong k p ∧ R.H k f a) :
    R.H n u a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have h₁ := hu.lower (by decide : 1 ≤ 2)
  have c : R.C 1 (grad u) := hu.mono fun h x hx => grad_c (h x hx)
  have space : R.SpatialH n (grad u) a :=
    spatial c ((h₁.and hs).mono fun h => slice_grad h.1 h.2) (db.const_mul 4)
  have base := (spatial hu (hs.mono fun h t => ⟨(h t).1, (h t).2.1⟩) db).base
  have raise {k} (dg : R.H k (grad u) a) : R.H (k+1) u a :=
    base.step_pd h₁ fun i => dg.clm (ContinuousLinearMap.proj i)
  -- Bootstrap the gradient regularity from 0 to n.
  suffices ∀ m ≤ n, R.H m (grad u) a from raise (this n le_rfl)
  intro m hm
  induction m with
  | zero => exact space.base
  | succ k ih =>
    obtain ⟨hp, hf⟩ := boot k (Nat.succ_le_succ hm) (raise (ih (by omega)))
    exact first_classical (matrix E) hp.pair (space.lower hm) c
      (hf.clm (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E) 0))
      ((hu.and he).mono fun h x hx => matrix_acc (h.1 x hx) (h.2 x hx))

lemma H.jet (h : R.H (n+1) u a) (hc : R.C 2 u) :
    R.H n (jet u (pd 0 u)) a := by
  refine H.pi ?_
  rintro (_ | i)
  · exact h.lower (Nat.le_succ _)
  · simp only [jet_pd]; exact h.pd' (hc.lower (by decide)) i

omit [FiniteDimensional ℝ E] in
lemma J.jet (h : R.J 2 u) : R.J 1 (jet u (StableAttractors.pd 0 u)) := by
  obtain ⟨D, hh, dD⟩ := h
  refine ⟨D, ?_, dD⟩
  evt [hh]
  intro x hx
  have h := hh x hx
  refine JetBound.pi h.nonneg ?_
  rintro (_ | i)
  · exact h.lower (by decide)
  · simp only [jet_pd]; exact h.pd i le_rfl

def along (u : X 4 → E) (x : X 4) := (x, u x)

lemma H.along' (h : R.H n u 1) : R.H n (along u) 1 :=
  R.jid.h.pair h

end Region
end Cauchy

-- end internal

end

open Wave.Cauchy Cauchy.Region -- internal

/-! ## Standard estimates -/

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (ι) [Fintype ι]

/-- Slice regularity implies spacetime regularity, linear case. -/
public theorem linear_spacetime [FiniteDimensional ℝ E] (n : ℕ) (hn : 6 ≤ n) :
    ∃ C > 0, ∃ N : ℕ,
    ∀ {s : Set (X 4)} {L : ℝ} (_ : HGeom s L)
      (A : LinearEq ι) {u f : X 4 → ι → E} (_ : COn 2 u (interior s))
      (_ : ∀ x ∈ interior s, pds [0, 0] u x = (A x).acc u x + f x)
      {M : ℝ} (_ : 1 ≤ M)
      (_ : ∀ x ∈ interior s, JetBound 1 (fun z => (A z).p) x M)
      (_ : MemH (n-1) (fun x => (A x).p) s)
      (_ : hNorm (n-1) (fun x => (A x).p) s ≤ M)
      (_ : MemH (n-2) (fun x => (A x).low) s)
      (_ : hNorm (n-2) (fun x => (A x).low) s ≤ M)
      {B} (_ : SliceBound n s u B) (_ : MemH (n-2) f s),
    MemH n u s ∧ hNorm n u s ≤ C * (L * M)^N * (B + hNorm (n-2) f s) := /-impl-/ by
  refine trial ?_
  evintro s L geom A u f cu eu M hM cp hp bp hl bl B hs hf
  let R : Region := ⟨s, L, M, geom, hM⟩
  let a : ℋ ℝ := B + hNorm (n-2) f s
  have pB := hs.mono fun h => (hNorm_nonneg ..).trans (h 0).2.1
  have pf : Ev (0 ≤ hNorm (n-2) f s) := .all (hNorm_nonneg ..)
  have dB : R.G.Dom B a := by unfold a; dominance only [pB, pf]
  have g : R.H (n-2) f a := H.of_bound .refl hf (pB.mono fun h => le_add_of_nonneg_left h)
  have p : R.H (n-1) (fun x => (A x).p) 1 := H.of_bound R.costs.2 hp bp
  have c : R.J 1 (fun x => (A x).p) := ⟨M, cp, R.costs.2⟩
  have l : R.H (n-2) (fun x => (A x).low) 1 := H.of_bound R.costs.2 hl bl
  suffices R.H n u a from this.finish ((pB.and pf).mono fun h => add_nonneg h.1 h.2)
  -- Use the slice bounds. It remains to check the coefficient/source
  -- estimates for bootstrapping from order k+1 to k+2.
  refine wave (p := fun x => (A x).p)
    (f := (fun x => (A x).lower (jet u (pd 0 u) x)) + f)
    (by omega) cu hs dB (eu.mono fun h x hx => (h x hx).trans (add_assoc _ _ _)) ?_
  intro k hk hu
  exact ⟨⟨c.c, .inr (p.lower (by omega))⟩,
    (l.bilin (hu.jet cu) (lower E ι) (by omega) le_rfl (by omega)).add (g.lower (by omega))⟩

/-- Slice regularity implies spacetime regularity, quasilinear case. -/
public theorem quasilinear_spacetime (n : ℕ) (hn : 6 ≤ n) :
    ∃ C > 0, ∃ N : ℕ,
    ∀ {s : Set (X 4)} {L : ℝ} (_ : HGeom s L)
      (Q : QEq ι) {u f : X 4 → ι → ℝ} {M : ℝ} (_ : 1 ≤ M)
      (_ : ∀ x ∈ interior s, pds [0, 0] u x = Q.acc u x + f x)
      (_ : ∀ x ∈ interior s, JetBound 2 u x M)
      (_ : ∀ x ∈ interior s, JetBound (n-1) Q.wp (x, u x) M)
      (_ : ∀ x ∈ interior s, JetBound (n-2) Q.low (x, jet u (pd 0 u) x) M)
      (_ : SliceBound n s u M) (_ : MemH (n-2) f s) (_ : hNorm (n-2) f s ≤ M),
    MemH n u s ∧ hNorm n u s ≤ C * (L * M)^N := /-impl-/ by
  refine trial ?_
  evintro s L geom Q u f M hM eu cu cp cl hs hf bf
  let R : Region := ⟨s, L, M, geom, hM⟩
  have g : R.H (n-2) f 1 := H.of_bound R.costs.2 hf bf
  have j : R.J 2 u := ⟨M, cu, R.costs.2⟩
  have p : R.Over (n-1) Q.wp (along u) := cp
  have l : R.Over (n-2) Q.low (along (jet u (pd 0 u))) := cl
  have ju := R.jid.pair j
  have jp := (p.lower (by omega : 2 ≤ n-1)).comp ju
  suffices R.H n u 1 by simpa only [mul_one] using this.finish (.all zero_le_one)
  -- Use the slice bounds. It remains to check the coefficient/source
  -- estimates for bootstrapping from order k+1 to k+2.
  refine wave (p := Q.wp ∘ along u) (f := Q.low ∘ along (jet u (pd 0 u)) + f)
    (by omega) j.c hs R.costs.2 (eu.mono fun h x hx => (h x hx).trans (add_assoc _ _ _)) ?_
  intro k hk hu
  refine ⟨⟨(jp.lower (by decide)).c, ?_⟩, ?_⟩
  -- Principal coefficient already has classical bounds through order 2;
  -- for higher k use its H^(k+1) bound by superposition (it depends only
  -- on the point and the displacement).
  · by_cases h : k ≤ 2
    · exact .inl (jp.lower h)
    · right
      exact (p.lower (by omega)).post (ju.lower (by decide)) (hu.along'.lower (by omega))
  -- Lower order term needs only H^k; may involve first derivatives.
  · exact ((l.lower (by omega)).post (R.jid.pair j.jet) (hu.jet j.c).along').add
      (g.lower (by omega))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
