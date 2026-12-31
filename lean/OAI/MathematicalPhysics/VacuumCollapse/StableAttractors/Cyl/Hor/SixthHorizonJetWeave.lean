module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor.SixthHorizonThread
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import Mathlib.Analysis.Normed.Operator.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# High-regularity estimates and limiting graphs for horizon persistence

Internal to persistence. The input families and uniform geometry/steps
for propagation are in `Thread`.

* Add a supply of higher derivative bounds on the seed and on bounded-time
  transitions. We get bounds on propagated jets (`Route.bounds`) by
  differentiating the graph transform and using the bunching coefficient.
* Take a limit in the actual geometry (losing one derivative). A
  `Fleet` consists of eventual actual invariant graphs (`Mesh`) and C¹
  matches in every window with comparison to a frozen attractor. We get
  such a family by transferring late-propagation estimates to the limits.
  If the supply bounds are uniform we get high matching too.
* For joint regularity (including time), use finite propagation and the
  inverse function theorem.
* Show that the graph is Legendrian using transport of the canonical
  form, and defines an actual horizon `radius B` (`Fleet.landing`,
  `Landing.horizon`). Get C¹ comparison (`Fleet.trace`).
* Show attraction (under a mild condition on the coordinate correction)
  by contracting deviations from the graph, using freezing at late times
  as well as the frozen global attraction. Thus the graph gives the
  canonical horizon (`Fleet.canonical`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set Filter Topology

variable {k n : ℕ} {s : Side}

/-! ## Jet bound for transforming a graph -/

section

variable {E F D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A bound for orders 1 through n at one point. -/
def Priced (n : ℕ) (f : E → F) (x : E) (R : ℝ) : Prop :=
  ∀ i ∈ Icc 1 n, ‖dn i f x‖ ≤ R

variable {f : E → F} {x : E} {R : ℝ}

lemma Priced.mono (h : Priced n f x R) {j : ℕ} {S : ℝ}
    (hj : j ≤ n) (hs : R ≤ S) : Priced j f x S :=
  fun i hi => (h i ⟨hi.1, hi.2.trans hj⟩).trans hs

def lowPrice (n : ℕ) (R : ℝ) :=
  max 1 (∑ i ∈ Finset.range (n+1), faa i R R)

lemma Priced.comp {g : F → D} (hf : Priced n f x R) (hg : Priced n g (f x) R)
    (hR : 1 ≤ R) (rf : CAt n f x) (rg : CAt n g (f x)) :
    Priced n (g ∘ f) x (lowPrice n R) := by
  have h0 : 0 ≤ R := by positivity
  intro i hi
  have le : (i : ℕ∞) ≤ n := by exact_mod_cast hi.2
  have h := dn_bound hi.1 (rg.lower le) (rf.lower le) zero_le_one h0 hR
    (hg.mono hi.2 le_rfl) (fun j hj => by simpa using hf.mono hi.2 le_rfl j hj)
  rw [one_pow, mul_one] at h
  exact h.trans ((Finset.single_le_sum (fun j _ => faa_nonneg (n := j) h0 h0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2))).trans (le_max_right ..))

lemma Priced.post (hf : Priced n f x R) (rf : CAt n f x)
    {L : F →L[ℝ] D} (hL : ‖L‖ ≤ 1) : Priced n (L ∘ f) x R := by
  intro i hi
  rw [dn_post L (rf.lower (by exact_mod_cast hi.2))]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf i hi)

lemma transfer (L : E [×n]→L[ℝ] F) {U V : E →L[ℝ] E} (e : ∀ v, U (V v) = v) :
    ‖L‖ ≤ ‖L.compContinuousLinearMap (fun _ => U)‖ * ‖V‖ ^ n := by
  let L' := L.compContinuousLinearMap (fun _ => U)
  have : L'.compContinuousLinearMap (fun _ => V) = L := by
    ext1 v
    change L (fun i => U (V (v i))) = L v
    simp [e]
  simpa [this] using L'.norm_compContinuousLinearMap_le (fun _ => V)

lemma Priced.one (h : Priced n f x R) (hn : 1 ≤ n) : ‖fderiv ℝ f x‖ ≤ R := by
  rw [← norm_iteratedFDeriv_one]
  exact h 1 ⟨le_rfl, hn⟩

lemma priced_less (h : Priced (n-1) f x R) (i) (hi : i ∈ Ico 1 n) :
    ‖dn i f x‖ ≤ R * 1^i := by
  rw [one_pow, mul_one]
  exact h i ⟨hi.1, Nat.le_sub_one_of_lt hi.2⟩

/-- Depends only on n and an input bound R; formula unimportant. -/
def error (n : ℕ) (R : ℝ) :=
  (1 + R) * faa n R R + faa n R (lowPrice (n-1) R)

lemma error_nonneg (hR : 0 ≤ R) : 0 ≤ error n R :=
  add_nonneg (mul_nonneg (by positivity) (faa_nonneg hR hR))
    (faa_nonneg hR (zero_le_one.trans (le_max_left ..)))

local infixr:80 " ∘ₘ " => ContinuousLinearMap.compContinuousMultilinearMap

/-- Estimate the top jet of the regraphed slice transferred to source parameters.
Only normal displacement enters as principal coefficient. Split the chain
rules for:

    T ∘ f = g ∘ Q,     Q = π ∘ T ∘ f

where f, g are source and target graphs (with redundant independent
variable), T the transition, π the projection, Q the angular map.
We use the Faà di Bruno bounds `dn_principal1` on the left and
`dn_principal2` (also extracting the top outer derivative) on the right. -/
lemma graph_jet {g : E → F} {π : F →L[ℝ] E} {T : F → F}
    (hn : 1 < n) (hπ : ‖π‖ ≤ 1) (hR : 1 ≤ R)
    (reg : CAt n f x) (rT : CAt n T (f x))
    (hf : Priced (n-1) f x R) (hT : Priced n T (f x) R) :
    let Q := π ∘ T ∘ f
    CAt n g (Q x) →
    Priced (n-1) g (Q x) R →
    g ∘ Q =ᶠ[𝓝 x] T ∘ f →
    ‖(dn n g (Q x)).compContinuousLinearMap (fun _ => fderiv ℝ Q x)‖ ≤
      ‖fderiv ℝ (fun p => T p - g (π (T p))) (f x)‖ * ‖dn n f x‖ + error n R := by
  intro Q rg hg eq
  let A := fderiv ℝ T (f x)
  let B := fderiv ℝ g (Q x)
  let L := ContinuousLinearMap.id ℝ F - B.comp π
  let J := dn n (T ∘ f) x
  let H := (dn n g (Q x)).compContinuousLinearMap (fun _ => fderiv ℝ Q x)
  have hpos : 1 ≤ (n : ℕ∞) := by exact_mod_cast hn.le
  have h0 : 0 ≤ R := by positivity
  have du : CAt n (T ∘ f) x := rT.comp x reg
  have rq : CAt n Q x := π.contDiff.contDiffAt.comp x du
  have low : (n-1 : ℕ) ≤ n := by omega
  have low' : ((n-1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast low
  have hq := (hf.comp (hT.mono low le_rfl) hR (reg.lower low') (rT.lower low')).post
    (du.lower low') hπ
  -- Top derivative J by both routes, up to lower order errors:
  -- J ≃ A Dⁿf ≃ B DⁿQ + H,   DⁿQ = π J,
  -- so H ≃ (1 - Bπ) J ≃ (1 - Bπ) A Dⁿf.
  have e₁ : ‖J - A ∘ₘ dn n f x‖ ≤ faa n R R := by
    simpa using dn_principal1 hn rT reg zero_le_one h0 hR hT (priced_less hf)
  have e₂ : ‖J - B ∘ₘ dn n Q x - H‖ ≤ faa n R (lowPrice (n-1) R) := by
    have bds := dn_principal2 hn rg rq zero_le_one h0 (le_max_left ..)
      (fun i hi => hg i ⟨hi.1, Nat.le_sub_one_of_lt hi.2⟩) (priced_less hq)
    have ej : dn n (g ∘ Q) x = J := (eq.iteratedFDeriv ℝ n).eq_of_nhds
    rwa [one_pow, mul_one, ej] at bds
  have elim : J - B ∘ₘ dn n Q x = L ∘ₘ J := by
    rw [dn_post π du]
    ext1; rfl
  rw [elim] at e₂
  have hl : ‖L‖ ≤ 1 + R :=
    (norm_sub_le ..).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((B.opNorm_comp_le π).trans ((mul_le_of_le_one_right (norm_nonneg _) hπ).trans
        (hg.one (by omega)))))
  -- Crucially (1 - Bπ) A = D(slip).
  have t := (rT.diff hpos).hasFDerivAt
  have e : fderiv ℝ (fun p => T p - g (π (T p))) (f x) = L.comp A :=
    (t.sub ((rg.diff hpos).hasFDerivAt.comp (f x) (π.hasFDerivAt.comp (f x) t))).fderiv
  rw [e, error, ← add_assoc]
  refine (norm_le_norm_add_norm_sub _ H).trans (add_le_add ?_ e₂)
  refine (norm_le_norm_add_norm_sub' ..).trans
    (add_le_add ((L.comp A).norm_compContinuousMultilinearMap_le _) ?_)
  have e₃ : L ∘ₘ J - L.comp A ∘ₘ dn n f x = L ∘ₘ (J - A ∘ₘ dn n f x) := by
    ext1
    exact (L.map_sub ..).symm
  rw [e₃]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul hl e₁ (norm_nonneg _) (by positivity))

end

def Tally (n : ℕ) (G : Loom) (M : ℝ) : Prop :=
  ∀ θ ∈ shell 3, Priced n (wrap G) θ M

/-! ## Bounding propagated jets

The route controls geometry and bunching; the supply assumption controls
high jets of seed and transitions of bounded duration. The bound is uniform
for routes with the same constants.
-/

structure Supply (k : ℕ) (s : Side) (g : GField) (c : Corr)
    (G : Loom) (K C : ℝ) : Prop where
  seed : Tally (depth k) G C
  steps : ∀ a b, dur s a b ∈ Icc 0 K →
    ∀ z ∈ bandSpot, jump g c a b z ∈ bandSpot → ∀ θ ∈ shell 3,
      Priced (depth k) (carry g c a b) (θ, z) C

def raise (n : ℕ) (R : ℝ) := max R (R*R + 2 * (error n R * R^n))

/-- Absorb the error and either an initial-step cost or a bunched
fraction of the target bound. -/
lemma absorb {R A d : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hd : d ≤ R)
    (src : A ≤ R ∨ d < 1/2 ∧ A ≤ raise n R) :
    d * A + error n R * R^n ≤ raise n R := by
  have le : R*R + 2 * (error n R * R^n) ≤ raise n R := le_max_right ..
  rcases src with h | ⟨half, h⟩
  · exact le_trans (add_le_add (mul_le_mul hd h hA hR)
      (le_mul_of_one_le_left (mul_nonneg (error_nonneg hR) (pow_nonneg hR _)) (by norm_num))) le
  · have cost := mul_le_mul half.le h hA (by norm_num)
    linarith only [cost, le, mul_nonneg hR hR]

section

variable {g : GField} {c : Corr} {a b : ℝ} {G H : Loom} {K C R : ℝ} {X₀ : Loom}

lemma Tally.mono (t : Tally n G R) {j : ℕ} (hj : j ≤ n) (hle : R ≤ K) : Tally j G K :=
  fun θ h => (t θ h).mono hj hle

/-- Recurrence step from slice G to slice H. The source must either
have a low-cost top jet already, or have the step cheap and have the bound
we want for the target. (In both cases lower jets of both are in the
budget R.) -/
lemma Woven.advance (W : Woven (depth k) g c a b G H) (P : Patch k s g c)
    (sup : Supply k s g c X₀ K C)
    (hn : 1 < n) (hk : n ≤ depth k) (hR : 1 ≤ R) (hK : K ≤ R) (hC : C ≤ R)
    (time : dur s a b ∈ Icc 0 K) (rates : Rates k g c a b G H K)
    (hG : Tally (n-1) G R) (hH : Tally (n-1) H R)
    (src : Tally n G R ∨ Cheap k g c a b G H ∧ Tally n G (raise n R)) :
    Tally n H (raise n R) := by
  intro φ hp i hi
  rcases hi.2.lt_or_eq with h | h
  · exact (hH _ hp i ⟨hi.1, Nat.le_sub_one_of_lt h⟩).trans (le_max_left ..)
  subst i
  -- Estimate in the source coordinates via graph_jet.
  let θ := wind g c b a H φ
  have ht := W.symm.wind_mem P hp
  have ne : θ ≠ 0 := ne_zero_of_mem_shell ht
  let Q := wind g c a b G
  have e : Q θ = φ := W.symm.wind_back P (ne_zero_of_mem_shell hp)
  have hq := W.wind_mem P ht
  have kn : (n : ℕ∞) ≤ depth k := by exact_mod_cast hk
  let T := carry g c a b
  let r := ‖fderiv ℝ (slip T H) (wrap G θ)‖
  let D := ‖dn n (wrap G) θ‖
  let w := ‖fderiv ℝ (wind g c b a H) (Q θ)‖
  have hπ := ContinuousLinearMap.norm_fst_le ℝ (X 3) (Phase 3)
  have band : jump g c a b (G θ) ∈ bandSpot := by
    rw [← W.wind_graph P ne]
    exact W.stop.band (W.wind_ne P ne)
  have step := sup.steps _ _ time _ (W.start.band ne) band θ ht
  have hj := graph_jet hn hπ hR
    ((wrap_reg (W.start.reg ne)).lower kn) ((W.carry_reg P ne).lower kn)
    (hG _ ht) (step.mono hk hC)
    ((wrap_reg (W.stop.reg (W.wind_ne P ne))).lower kn) (hH _ hq)
    ((eventually_ne_nhds ne).mono fun _ hn => W.carry_graph P hn)
  -- Now transfer the estimate back, at cost w ^ n.
  rw [← e]
  refine (transfer _ (W.wind_inverse P ne)).trans ?_
  have q := rates _ hq
  have wle := q.2.1.trans hK
  have coef : r * w ^ n ≤ coeff k g c a b G H θ (Q θ) :=
    compound_slip (norm_nonneg _) (norm_nonneg _) hk
  have hr := zero_le_one.trans hR
  calc
    _ ≤ (r * D + error n R) * w ^ n := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = r * w ^ n * D + error n R * w ^ n := by rw [add_mul, mul_right_comm r]
    _ ≤ _ * D + error n R * R ^ n :=
      add_le_add (mul_le_mul_of_nonneg_right coef (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) wle _) (error_nonneg hr))
    _ ≤ _ := absorb hr (norm_nonneg _) ((q.2.2 _ ht).trans hK)
      (src.imp (fun t => t _ ht _ hi) (fun p => ⟨p.1 _ ht _ hq, p.2 _ ht _ hi⟩))

end

/-- Chosen to majorize 1, K, C at every stage. -/
def ceiling (K C : ℝ) : ℕ → ℝ
  | 0 => max 1 (max K C)
  | n+1 => raise (n+1) (ceiling K C n)

lemma ceiling_min (K C : ℝ) (n : ℕ) :
    1 ≤ ceiling K C n ∧ K ≤ ceiling K C n ∧ C ≤ ceiling K C n := by
  rw [← max_le_iff, ← max_le_iff]
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left ..)

/-- Bound on the propagated jet, uniform given only the route and supply
costs. Induct on n for all times; within that, induct on elapsed time
using the last bunched step (or a direct step from the seed). -/
theorem Route.bounds {K C : ℝ} {g : GField} {c : Corr} {G : Loom} {S : Set ℝ}
    (R : Route k s g c G S K) (sup : Supply k s g c G K C)
    {a : ℝ} (ha : a ∈ S) (hn : 1 ≤ n) (hk : n ≤ depth k) :
    ∀ b, 0 ≤ dur s a b → Tally n (sail g c G a b) (ceiling K C n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro b hb θ ht i hi
    obtain rfl := le_antisymm hi.2 hi.1
    rw [dn, norm_iteratedFDeriv_one]
    apply le_trans _ (ceiling_min K C 1).2.1
    rcases (R.checkpoint _ ha _ hb).step with ⟨_, h⟩ | ⟨_, _, _, h, _⟩
    · exact (h θ ht).1
    · exact (h θ ht).1
  | succ n hn low =>
    have kn : n ≤ depth k := le_trans (Nat.le_succ _) hk
    have hn' : 1 < n+1 := Nat.succ_lt_succ hn
    specialize low kn
    obtain ⟨h₁, hK, hC⟩ := ceiling_min K C n
    refine strong_steps (dur s a) ?_
    intro b ih hb
    have Q := R.checkpoint _ ha _ hb
    rw [ceiling]
    rcases Q.step with ⟨h, rates⟩ | ⟨x, hx, h, rates, cheap⟩
    · exact Q.weave.advance R.patch sup hn' hk h₁ hK hC ⟨hb, h⟩ rates
        (sup.seed.mono kn hC) (low b hb) (.inl (sup.seed.mono hk hC))
    · have W := (R.checkpoint _ ha _ hx).woven Q.toBloom
      refine W.advance R.patch sup hn' hk h₁ hK hC ⟨zero_le_one.trans h.1, h.2⟩ rates
        (low x hx) (low b hb) (.inr ⟨cheap, ih x hx ?_ hx⟩)
      rw [le_sub_iff_add_le, ← dur_add s a x b]
      exact add_le_add le_rfl h.1

/-! ## Compactness of slices -/

section

variable {G : ℋ Loom} {M : ℝ} (sl : Ev (Slice (n+1 : ℕ) G)) (t : Ev (Tally (n+1) G M))
include sl t

lemma tally_shell {φ : ℋ (X 3)} (hp : Ev (φ ∈ shell 3)) :
    ordinary.Sym ↑(n+1) (wrap G) φ (fun _ => 1) 1 := by
  obtain ⟨_, _, cv⟩ := exists_cv_mem ((isCompact_shell 3).prod disk_compact)
    (x := wrap G φ) (by evt [sl, hp]; exact ⟨hp, (sl.spot (ne_zero_of_mem_shell hp)).disk⟩)
  refine Gauge.Drift.sym ⟨?_, ?_⟩ cv.dom
  · intro m hm
    evt [sl, hp]
    exact (wrap_reg (sl.reg (ne_zero_of_mem_shell hp))).lower hm
  · intro w ne hw _
    simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
    refine ⟨M * ∏ i : Fin w.length, ‖axis (X 3) (w.get i)‖, ?_⟩
    evt [sl, t, hp]
    rw [pds_eq_iter w ((wrap_reg (sl.reg (ne_zero_of_mem_shell hp))).lower hw), abs_one, mul_one]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact t _ hp _ ⟨List.length_pos_iff.mpr ne, by exact_mod_cast hw⟩

/-- Symbol bound for Ascoli on punctured space: pull the bound on the sphere
back under angular projection. -/
lemma tally_sym (θ₀ : X 3) (hn : θ₀ ≠ 0) (θ : ℋ (X 3)) (ct : Cv θ θ₀) :
    ordinary.Sym (n+1) G θ (fun _ => 1) 1 := by
  have ht := ct.ev (eventually_ne_nhds hn)
  rw [← Nat.cast_add_one]
  have fits := (CvJet.fixed (k := (n+1 : ℕ)) (contDiffAt_ang hn) ct).sym.drift.fits_one
  refine ((tally_shell sl t (ht.mono ang_mem)).snd.comp fits).congr ?_
  evt [sl, ht]
  exact (eventually_ne_nhds ht).mono fun _ h => (sl.round _ h).symm

/-- Ascoli compactness on punctured space, in jets one order down. -/
lemma tally_tracks : ∃ H, Tracks n G H := by
  obtain ⟨H, hH⟩ := exists_cvJet (isOpen_ne_fun continuous_id continuous_const)
    (tally_sym sl t)
  exact ⟨H, fun _ _ ct hn => hH _ hn _ ct⟩

lemma tally_upgrade {H : Loom} (tr : Tracks 1 G H) : Tracks n G H :=
  fun _ _ ct hn => cvJet_of_pointwise (isOpen_ne_fun continuous_id continuous_const)
    (tally_sym sl t) (fun _ hn => (tr cv_const hn).val) _ hn _ ct

end

lemma Tracks.tally {G : ℋ Loom} {H : Loom} {M : ℝ}
    (tr : Tracks n G H) (t : Ev (Tally n G M)) : Tally n H M := by
  intro θ ht i hi
  have j := tr.wrapJet cv_const (ne_zero_of_mem_shell ht)
  exact le_of_tendsto (cv_dnorm (j.lower (by exact_mod_cast hi.2))) (t.mono fun t => t _ ht i hi)

/-! ## Limit from arbitrarily early starts -/

/-- Regularity after one Ascoli passage. -/
abbrev height (k : ℕ) := k + 11

lemma height_pos : (1 : ℕ∞) ≤ height k := by
  exact_mod_cast (show 1 ≤ k + 11 by omega)

lemma height_le : (height k : ℕ∞) ≤ depth k := by
  exact_mod_cast (show k + 11 ≤ k + 12 by omega)

abbrev Net := ℝ → Loom

/-- Invariant graph in the actual geometry. -/
structure Mesh (k : ℕ) (s : Side) (g : GField) (c : Corr)
    (B : Net) : Prop where
  patch : Patch k s g c
  woven (a b : ℝ) : Woven (height k) g c a b (B a) (B b)

lemma Mesh.slice {g : GField} {c : Corr} {B : Net} (m : Mesh k s g c B) (a : ℝ) :
    Slice (height k) (B a) := (m.woven a a).start

lemma Tracks.slice {n m : ℕ∞} {G : ℋ Loom} {H : Loom}
    (tr : Tracks n G H) (hp : 1 ≤ n) (sl : Ev (Slice m G)) :
    Slice n H := by
  have band {θ : X 3} (hn : θ ≠ 0) : H θ ∈ bandSpot :=
    (tr cv_const hn).val.mem_closed compact_bandSpot.isClosed (sl.mono fun sl => sl.band hn)
  refine ⟨⟨hp, ?_, fun hn => (tr cv_const hn).reg, band⟩, ?_⟩
  · intro θ hn
    have ht := ne_zero_of_mem_shell (ang_mem hn)
    exact cvEq (tr cv_const ht).val (tr cv_const hn).val (sl.mono fun sl => sl.round θ hn)
  · intro θ hn
    have d := az_diff (bandSpot_ne (band hn))
    exact cvEqK ((tr cv_const hn).val.post d.continuousAt) (sl.mono fun sl => sl.angle hn)

section

variable {g : GField} {c : Corr} {a b : ℝ}

lemma wire_limit_pos (P : Patch k s g c)
    {z y : ℋ (Phase 3)} {z₀ y₀ : Phase 3}
    (cz : Cv z z₀) (cy : Cv y y₀)
    (w : Ev (Wire g c a b z y)) (hz : Spot z₀) (hab : 0 ≤ dur s a b) :
    Wire g c a b z₀ y₀ := by
  have fwd := P.forward hz hab
  rw [← cvEq (cz.post (fwd.jump_reg P).continuousAt) cy (w.mono fun w => w.go P)]
  exact fwd

lemma wire_limit (P : Patch k s g c)
    {z y : ℋ (Phase 3)} {z₀ y₀ : Phase 3}
    (cz : Cv z z₀) (cy : Cv y y₀)
    (w : Ev (Wire g c a b z y)) (hz : Spot z₀) (hy : Spot y₀) :
    Wire g c a b z₀ y₀ := by
  rcases le_total 0 (dur s a b) with h | h
  · exact wire_limit_pos P cz cy w hz h
  · apply Wire.symm
    refine wire_limit_pos P cy cz (w.mono Wire.symm) hy ?_
    rw [show dur s b a = -dur s a b by simp [dur, ← mul_neg]]
    exact neg_nonneg.mpr h

lemma threads_limit {n m : ℕ∞} (P : Patch k s g c)
    {G H : ℋ Loom} {G₀ H₀ : Loom}
    (tg : Tracks n G G₀) (th : Tracks n H H₀)
    (sg : Slice n G₀) (sh : Slice n H₀)
    (wv : Ev (Woven m g c a b G H)) : Threads g c a b G₀ H₀ := by
  intro θ hn
  let φ : ℋ (X 3) := ang (wind g c a b G θ)
  have hp : Ev (φ ∈ shell 3) := wv.mono fun W => ang_mem (W.wind_ne P hn)
  obtain ⟨φ₀, h₀, cp⟩ := exists_cv_mem (isCompact_shell 3) hp
  have ne := ne_zero_of_mem_shell h₀
  refine ⟨φ₀, ne, wire_limit P (tg cv_const hn).val (th cp ne).val ?_ (sg.spot hn) (sh.spot ne)⟩
  evt [wv]
  rw [show φ = ang _ from rfl, wv.stop.round _ (wv.wind_ne P hn)]
  exact wv.wire P hn

end

def profile (G : Loom) (θ : X 3) := (G θ, fderiv ℝ G θ)

/-- At each time and parameter, the first jet is in the closure
of those from arbitrarily early starts. -/
def Approached (s : Side) (g : GField) (c : Corr) (G : Loom) (S : Set ℝ) (B : Net) : Prop :=
  ∀ t θ, θ ≠ 0 → ∀ L E, IsClosed E →
    (∀ a ∈ S, L ≤ dur s a t → profile (sail g c G a t) θ ∈ E) → profile (B t) θ ∈ E

lemma Cofinal.early {S : Set ℝ} (h : Cofinal s S) :
    ∃ a : ℋ ℝ, Ev (a ∈ S) ∧ ∀ t : ℝ, Long (dur s a t) := by
  have : Ev (∃ a ∈ S, big ≤ dur s a 0) := .all (h big)
  obtain ⟨a, ha⟩ := Ev.exists_iff.mp this
  refine ⟨a, ha.mono And.left, fun t R => ?_⟩
  evt [ha, big_long (R - dur s 0 t)] with ha hl
  rw [← dur_add s a 0 t]
  exact sub_le_iff_le_add.mp (hl.trans ha.2)

/-- In the actual geometry, take a sequence of starts tending to
the distant past. We analyze the sail as observed at a fixed cut t,
and take a limit at each t. This works with a supply cost C of
any size, losing just one derivative. -/
lemma Route.limit {K C : ℝ} {g : GField} {c : Corr} {G : Loom} {S : Set ℝ}
    (R : Route k s g c G S K) (sup : Supply k s g c G K C) :
    ∃ B : Net, Mesh k s g c B ∧ Approached s g c G S B ∧
      ∀ t, Tally (height k) (B t) (ceiling K C (depth k)) := by
  let M := ceiling K C (depth k)
  obtain ⟨a, ha, hl⟩ := R.cofinal.early
  have bl (t : ℝ) : Ev (Bloom k s g c G a t) := by
    evt [ha, hl t 0] with ha ht
    exact (R.checkpoint _ ha _ ht).toBloom
  have tally (t : ℝ) : Ev (Tally (depth k) (sail g c G a t) M) := by
    evt [ha, hl t 0] with ha ht
    exact R.bounds sup ha (by unfold depth; omega) le_rfl _ ht
  have (t : ℝ) : ∃ H, Tracks (height k) (sail g c G a t) H :=
    tally_tracks ((bl t).mono Bloom.slice) (tally t)
  choose B tr using this
  have sl (t : ℝ) : Slice (height k) (B t) :=
    (tr t).slice height_pos ((bl t).mono Bloom.slice)
  have threads (x y : ℝ) : Threads g c x y (B x) (B y) :=
    threads_limit (m := depth k) R.patch (tr x) (tr y) (sl x) (sl y) (by
      evt [bl x, bl y] with bx by'
      exact bx.woven by')
  refine ⟨B, ⟨R.patch, fun x y => ⟨sl x, sl y, threads x y, threads y x⟩⟩, ?_, ?_⟩
  · intro t θ hn L E he bound
    have jet := tr t cv_const hn
    have cv : Cv (profile (sail g c G a t) θ) (profile (B t) θ) :=
      jet.val.prodMk_nhds (jet.fderiv_cv height_pos)
    apply cv.mem_closed he
    evt [ha, hl t L] with ha ht
    exact bound _ ha ht
  · exact fun t => (tr t).tally ((tally t).mono fun a => a.mono
      (by unfold height depth; omega) le_rfl)

/-! ## Meshes matching the freezes -/

/-- Family of actual invariant graphs with C¹ comparison on slices. -/
structure Fleet (k : ℕ) (s : Side) (g : ℋ GField) (c : ℋ Corr) (B : ℋ Net) : Prop where
  freezes : Freezes k s g c
  mesh : Ev (Mesh k s g c B)
  tracks ⦃t D : ℋ ℝ⦄ ⦃g₀ : GField⦄ ⦃h₀ : Horizon⦄ ⦃t₀ : ℝ⦄ :
    Around 0 s g c D g₀ h₀ → Cv (t-D) t₀ → Tracks 1 (B t) (horLift s h₀ t₀)

def High (k : ℕ) (B : ℋ Net) : Prop :=
  ∃ M : ℝ, Ev (∀ t, Tally (height k) (B t) M)

section

variable {g : ℋ GField} {c : ℋ Corr} {B : ℋ Net}

namespace Family

variable {G : ℋ Loom} {S : ℋ (Set ℝ)} (F : Family k s g c G S)
include F

/-- Transfer C¹ comparison for late propagations to the meshes.
Indeed, in a frozen window the first jets on late sails belong to any
fixed closed neighborhood of the target jet. Then so does the mesh's. -/
lemma fleet (mesh : Ev (Mesh k s g c B)) (ap : Ev (Approached s g c G S B)) :
    Fleet k s g c B := by
  refine ⟨F.freezes, mesh, ?_⟩
  intro t D g₀ h₀ t₀ M ct θ θ₀ cv hn
  have ht := cv.ev (eventually_ne_nhds hn)
  have cprof : Cv (profile (B t) θ) (profile (horLift s h₀ t₀) θ₀) := by
    refine (closed_nhds_basis _).tendsto_right_iff.mpr fun E he => ?_
    have all : Ev (∀ a ∈ S, big ≤ dur s a t → profile (sail g c G a t) θ ∈ E) := by
      simp only [Ev.forall_iff, Ev.imp_iff]
      intro a ha hb
      have long : Long (dur s a t) := by
        intro x
        evt [big_long x, hb] with hx hb
        exact hx.trans hb
      have j := F.tracks ha long M ct cv hn
      exact j.val.prodMk_nhds (j.fderiv_cv le_rfl) he.1
    change Ev (profile (B t) θ ∈ E)
    evt [ap, ht, all]
    exact ap t θ ht big E he.2 all
  refine jetOne ?_ (M.att.hbase.lift_reg _ hn) (cprof.post continuousAt_fst)
    (fun _ => (cprof.post continuousAt_snd).clm_apply cv_const)
  evt [mesh, ht]
  exact ((mesh.slice t).reg ht).lower height_pos

/-- Application of Route.limit to our family. C may vary (even tend to
infinity); if taken standard we get a standard high-jet bound. -/
lemma exists_fleet {K : ℝ} {C : ℋ ℝ} (R : Ev (Route k s g c G S K))
    (sup : Ev (Supply k s g c G K C)) :
    ∃ B : ℋ Net, Fleet k s g c B ∧
      Ev (∀ t, Tally (height k) (B t) (ceiling K C (depth k))) := by
  have : Ev (∃ B, Mesh k s g c B ∧ Approached s g c G S B ∧
      ∀ t, Tally (height k) (B t) (ceiling K C (depth k))) := by
    evt [R, sup]
    exact R.limit sup
  obtain ⟨B, h⟩ := Ev.exists_iff.mp this
  exact ⟨B, F.fleet (h.mono And.left) (h.mono fun h => h.2.1), h.mono fun h => h.2.2⟩

end Family

namespace Fleet

variable (F : Fleet k s g c B)
    {D a b : ℋ ℝ} {g₀ : GField} {h₀ : Horizon} {a₀ b₀ : ℝ}
include F

lemma high_tracks (high : High k B)
    (M : Around 0 s g c D g₀ h₀) (ca : Cv (a-D) a₀) :
    Tracks (k+10 : ℕ) (B a) (horLift s h₀ a₀) := by
  obtain ⟨_, t⟩ := high
  exact tally_upgrade (F.mesh.mono fun m => m.slice _) (t.mono fun t => t _) (F.tracks M ca)

lemma patches : Ev (Patch k s g c) := F.mesh.mono Mesh.patch

lemma scene {j : ℕ} (M : Around j s g c D g₀ h₀)
    (ca : Cv (a-D) a₀) (cb : Cv (b-D) b₀) :
    Scene j (height k) s g c a b (B a) (B b) D g₀ h₀ a₀ b₀ :=
  ⟨M, ca, cb, F.mesh.mono fun m => m.woven .., F.tracks M.basic ca, F.tracks M.basic cb⟩

end Fleet

/-! ## Adding time as a variable

We get joint regularity and comparisons by evolving a single slice for
variable time and inverting the (time, angle) map locally. Use this both
in the actual meshes and to compare to the freezes. First the general
calculus of inverting here.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma open_invertible : IsOpen {L : E →L[ℝ] E | L.IsInvertible} := by
  have := FiniteDimensional.complete ℝ E
  exact ContinuousLinearEquiv.isOpen

variable {ι : Type} [Axes E ι]

lemma pd_factor {x : E} {f : E → E} {h : E → F}
    (rf : CAt 1 f x) (rh : CAt 1 h (f x))
    (inv : (fderiv ℝ f x).IsInvertible) (i : ι) :
    pd i h ∘ f =ᶠ[𝓝 x]
      fun y => fderiv ℝ (h ∘ f) y ((fderiv ℝ f y).inverse (axis E i)) := by
  have away : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).IsInvertible :=
    (rf.continuousAt_fderiv (by simp)) (open_invertible.mem_nhds inv)
  change CAt (1 : ℕ) _ _ at rf rh
  filter_upwards [away, rf.ev_nat, rf.continuousAt.eventually rh.ev_nat] with y iy ry hy
  rw [fderiv_comp y (hy.diff le_rfl) (ry.diff le_rfl), ContinuousLinearMap.comp_apply,
    iy.self_apply_inverse]
  rfl

variable [Fintype ι]
    {f : ℋ (E → E)} {f₀ : E → E} {h : ℋ (E → F)} {h₀ : E → F}
    {x y b : ℋ E} {x₀ y₀ : E}

/-- Cancel an invertible change of coordinates in converging jets. -/
lemma factor_jet (pos : (1 : ℕ∞) ≤ n) (j : CvJet n f x f₀ x₀)
    (c : CvJet n (h ∘ f) x (h₀ ∘ f₀) x₀)
    (inj : ∀ v, fderiv ℝ f₀ x₀ v = 0 → v = 0) :
    CvJet n h (f x) h₀ (f₀ x₀) := by
  -- Both h and h₀ are regular by the ordinary inverse function theorem.
  have := FiniteDimensional.complete ℝ E
  have inv : (fderiv ℝ f₀ x₀).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f₀ x₀).toLinearMap
      ((injective_iff_map_eq_zero _).mpr inj)).toContinuousLinearEquiv, rfl⟩
  have ev : Ev ((fderiv ℝ f x).IsInvertible) :=
    (j.fderiv_cv pos).ev (open_invertible.mem_nhds inv)
  have r₀ := regular_factor j.reg pos inj c.reg
  have reg : Ev (CAt n h (f x)) := by
    evt [ev, j.uc n le_rfl, c.uc n le_rfl] with i rf rc
    exact regular_factor rf pos (fun v e => i.injective (by rw [e, map_zero])) rc
  -- Apply induction with h replaced by each partial derivative.
  -- After precomposition with f, that derivative has an explicit
  -- converging expression by pd_factor.
  clear pos inj
  induction n generalizing h h₀ with
  | zero =>
    exact CvJet.of_zero (fun i hi => reg.mono fun r => r.lower hi) r₀ c.val
  | succ n ih =>
    push_cast at *
    have le : (1 : ℕ∞) ≤ n+1 := le_add_self
    refine CvJet.of_pd (fun i hi => reg.mono fun r => r.lower hi) r₀ c.val ?_
    intro i
    refine ih (j.lower le_self_add) ?_ (r₀.pd i le_rfl) (reg.mono fun r => r.pd i le_rfl)
    have d := (j.fderivJet le_rfl).smooth inv.contDiffAt_map_inverse
    refine ((c.fderivJet le_rfl).eval (d.eval (CvJet.const (cvK (axis E i))))).congr ?_
      (pd_factor (j.reg.lower le) (r₀.lower le) inv i)
    evt [reg, ev, j.uc 1 le] with reg ev rf
    exact pd_factor rf (reg.lower le) ev i

/-- Cancellation when changes of coordinates converge only after subtracting
translations, as in sliding time windows. -/
lemma factor_jet_shift (pos : (1 : ℕ∞) ≤ n)
    (j : CvJet n (fun z => f z - b) x f₀ x₀)
    (c : CvJet n (h ∘ f) x (h₀ ∘ f₀) x₀)
    (inj : ∀ v, fderiv ℝ f₀ x₀ v = 0 → v = 0)
    (eq : Ev (f x = y)) (e₀ : f₀ x₀ = y₀) :
    CvJet n h y h₀ y₀ := by
  subst y₀
  have e : Ev (f x - b + b = y) := by simpa only [sub_add_cancel] using eq
  apply (CvJet.translate_iff e).mp
  refine factor_jet (f := fun z => f z - b) pos j ?_ inj
  simpa only [Function.comp_def, sub_add_cancel] using c

end

abbrev Param := ℝ × X 3

def joint (B : Net) (p : Param) := B p.1 p.2

def chart (f : Param → Phase 3) (p : Param) : Param :=
  (p.1, len p.2 • az (f p))

/-- Alternate description f by a reference slice at a. The parameter
change is the identity on that slice. -/
structure Frame (B : Net) (a : ℝ) (f : Param → Phase 3) : Prop where
  away {θ : X 3} : θ ≠ 0 → (f (a, θ)).1 ≠ 0
  fixed {θ : X 3} : θ ≠ 0 → chart f (a, θ) = (a, θ)
  link {p : Param} : p.2 ≠ 0 → joint B (chart f p) = f p

namespace Frame

variable {N : Net} {a : ℝ} {f : Param → Phase 3} {θ : X 3}
    (F : Frame N a f) (hn : θ ≠ 0)
include F hn

lemma chart_reg {m : ℕ∞} (rf : CAt m f (a, θ)) :
    CAt m (chart f) (a, θ) :=
  contDiffAt_fst.prodMk (((contDiffAt_len hn).comp (f := Prod.snd) (a, θ) contDiffAt_snd).smul
    ((az_reg (F.away hn)).comp _ rf))

lemma rank (rf : CAt 1 f (a, θ)) :
    ∀ v, fderiv ℝ (chart f) (a, θ) v = 0 → v = 0 := by
  apply skew_kernel ((F.chart_reg hn rf).diff le_rfl).snd
  have e : (fun y => (chart f (a, y)).2) =ᶠ[𝓝 θ] id :=
    (eventually_ne_nhds hn).mono fun _ hn => congrArg Prod.snd (F.fixed hn)
  rw [e.fderiv_eq, fderiv_id]
  exact fun _ h => h

lemma germ : (joint N ∘ chart f) =ᶠ[𝓝 (a, θ)] f :=
  (continuousAt_snd.eventually (eventually_ne_nhds hn)).mono fun _ hn => F.link hn

lemma reg {m : ℕ∞} (pos : 1 ≤ m) (rf : CAt m f (a, θ)) : CAt m (joint N) (a, θ) := by
  rw [← F.fixed hn]
  exact regular_factor (F.chart_reg hn rf) pos (F.rank hn (rf.lower pos))
    (rf.congr_of_eventuallyEq (F.germ hn))

end Frame

variable {D a : ℋ ℝ} {a₀ : ℝ} {θ : ℋ (X 3)} {θ₀ : X 3}

lemma paramJet {m : ℕ∞} (ca : Cv (a-D) a₀) (ct : Cv θ θ₀) :
    CvJet m (fun p : Param => (p.1-D, p.2)) (a, θ) (fun p => p) (a₀, θ₀) := by
  have c : Cv ((a, θ) - (D, 0)) (a₀, θ₀) := by simpa using ca.prodMk_nhds ct
  simpa only [Prod.sub_def, sub_zero] using (CvJet.sub_id (k := m) c)

lemma frame_jet (pos : (1 : ℕ∞) ≤ n)
    {f : ℋ (Param → Phase 3)} {f₀ : Param → Phase 3} {N₀ : Net}
    (F : Ev (Frame B a f)) (F₀ : Frame N₀ a₀ f₀)
    (ca : Cv (a-D) a₀) (ct : Cv θ θ₀) (hn : θ₀ ≠ 0)
    (j : CvJet n f (a, θ) f₀ (a₀, θ₀)) :
    CvJet n (joint B) (a, θ) (joint N₀) (a₀, θ₀) := by
  have ht := ct.ev (eventually_ne_nhds hn)
  refine factor_jet_shift (x := (a, θ)) (f := chart f) (b := (D, 0)) pos ?_
    (j.congr ?_ (F₀.germ hn)) (F₀.rank hn (j.reg.lower pos)) ?_ (F₀.fixed hn)
  · simp only [chart, Prod.mk_sub_mk, sub_zero]
    have t := paramJet (m := n) ca ct
    exact t.fst.prodMk ((t.snd.smooth (contDiffAt_len hn)).smul
      (j.smooth (az_reg (F₀.away hn))))
  · evt [F, ht]; exact F.germ ht
  · evt [F, ht]; exact F.fixed ht

def push (g : GField) (c : Corr) (B : Net) (a : ℝ) (p : Param) :=
  jump g c a p.1 (B a p.2)

def push₀ (s : Side) (g : GField) (h : Horizon) (a : ℝ) (p : Param) :=
  dflow g a p.1 (horLift s h a p.2)

namespace Mesh

variable {g : GField} {c : Corr} {B : Net} (m : Mesh k s g c B)
include m

lemma frame (a : ℝ) : Frame B a (push g c B a) where
  away hn := by
    rw [push, (m.patch.self ((m.slice a).spot hn) a).go m.patch]
    exact (m.slice a).away hn
  fixed hn := Prod.ext rfl (wind_self m.patch (m.slice a) a hn)
  link hn := (m.woven ..).wind_graph m.patch hn

lemma reg (a : ℝ) {θ : X 3} (hn : θ ≠ 0) :
    CAt (height k) (joint B) (a, θ) := by
  apply (m.frame a).reg hn height_pos
  have reg := (m.patch.self ((m.slice a).spot hn) a).reg m.patch
  exact (reg.lower height_le).comp (f := fun p : Param => (a, p.1, B a p.2)) (a, θ)
    (contDiffAt_const.prodMk (contDiffAt_fst.prodMk
      (((m.slice a).reg hn).comp (f := Prod.snd) _ contDiffAt_snd)))

end Mesh

variable {g₀ : GField} {h₀ : Horizon}

lemma Base.frame (H : Base s g₀ h₀) (a : ℝ) :
    Frame (horLift s h₀) a (push₀ s g₀ h₀ a) where
  away hn := ((H.point a hn).move a).ne
  fixed hn := by
    simp [chart, push₀, dflow_self, dir_of_freq (H.point a hn).unit, H.az_lift a hn,
      len_smul_ang]
  link {p} hn := by
    unfold chart joint
    rw [H.hor.lift_smul _ _ (len_pos.mpr hn)]
    exact ((H.point a hn).move p.1).lift

/-- Compare jointly if given comparison on the slice and of the corrected
flow with variable times (at a zero-duration segment). Used both with
n = 1 here and for strong comparison later. -/
lemma Fleet.joint_aux (F : Fleet k s g c B) (H : Base s g₀ h₀)
    (pos : (1 : ℕ∞) ≤ n)
    (ca : Cv (a-D) a₀) (ct : Cv θ θ₀) (hn : θ₀ ≠ 0)
    (j : CvJet n (B a) θ (horLift s h₀ a₀) θ₀)
    (cross : CvJet n (crossing g c) (a, a, B a θ)
      (fun p => dflow g₀ p.1 p.2.1 p.2.2) (a₀, a₀, horLift s h₀ a₀ θ₀)) :
    CvJet n (joint B) (a, θ) (joint (horLift s h₀)) (a₀, θ₀) := by
  refine frame_jet pos (F.mesh.mono fun m => m.frame _) (H.frame _) ca ct hn ?_
  have t := paramJet (m := n) ca ct
  refine cross.comp_shift (x := (a, θ)) (x₀ := (a₀, θ₀))
    (f := fun p : Param => (a, p.1, B a p.2))
    (f₀ := fun p => (a₀, p.1, horLift s h₀ a₀ p.2)) (b := (D, D, 0)) ?_
  simp only [Prod.mk_sub_mk, sub_zero]
  exact (CvJet.const ca).prodMk (t.fst.prodMk (t.snd.thenPost j))

lemma Fleet.cross (F : Fleet k s g c B)
    (M : Around 0 s g c D g₀ h₀)
    {b : ℋ ℝ} {b₀ : ℝ} (ca : Cv (a-D) a₀) (cb : Cv (b-D) b₀)
    (ct : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    CvJet 1 (crossing g c) (a, b, B a θ)
      (fun p => dflow g₀ p.1 p.2.1 p.2.2) (a₀, b₀, horLift s h₀ a₀ θ₀) :=
  M.crossingJet ca cb ((F.scene M ca cb).wire ct hn)
    (F.tracks M ca ct hn).val (M.att.hbase.point _ hn)

lemma Fleet.jointJet (F : Fleet k s g c B)
    (M : Around 0 s g c D g₀ h₀)
    (ca : Cv (a-D) a₀) (ct : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    CvJet 1 (joint B) (a, θ) (joint (horLift s h₀)) (a₀, θ₀) :=
  F.joint_aux (n := 1) M.att.hbase le_rfl ca ct hn (F.tracks M ca ct hn) (F.cross M ca ca ct hn)

end

/-! ## Legendrian property

The canonical form on our graph transports with frequency factor. Once
we have steps back with factor-times-tangent sufficiently small at each
time, we can successively tighten a bound on the form on slices. Thus
it vanishes; transport now also gives vanishing on spacetime tangents.
-/

/-- Graph in raw phase coordinates. -/
def raw (c : Corr) (B : Net) (p : Param) :=
  undo c (p.1, joint B p)

/-- Parameter transition to the slice at b. -/
def dest (g : GField) (c : Corr) (B : Net) (b : ℝ) (p : Param) :=
  wind g c p.1 b (B p.1) p.2

def form (g : GField) (c : Corr) (B : Net) (p v : Param) :=
  theta g 0 p.1 (raw c B p) (v.1, fderiv ℝ (raw c B) p v)

def FormBound (g : GField) (c : Corr) (B : Net) (M : ℝ) : Prop :=
  ∀ a θ, θ ∈ shell 3 → ∀ v, ‖form g c B (a, θ) (0, v)‖ ≤ M * ‖v‖

def Legend (g : GField) (c : Corr) (B : Net) : Prop :=
  ∀ p v, p.2 ≠ 0 → form g c B p v = 0

def Tight (k : ℕ) (g : GField) (c : Corr) (B : Net) : Prop :=
  ∀ a, ∃ b, Cheap k g c b a (B b) (B a)

/-- A halving property of a bound lets us tighten it indefinitely. -/
lemma tighten (P : ℝ → Prop) {M : ℝ} (hm : 0 ≤ M) (head : P M)
    (step : ∀ x, 0 ≤ x → P x → P ((1/2) * x)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ n, P (u n) := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const M
  rw [zero_mul] at lim
  refine ⟨_, lim, fun n => ?_⟩
  induction n with
  | zero => simpa using head
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact step _ (by positivity) ih

namespace Mesh

variable {g : GField} {c : Corr} {B : Net} {p : Param}
    {a b : ℝ} {θ : X 3} (m : Mesh k s g c B)
include m

lemma raw_spot (hn : p.2 ≠ 0) : Spot (raw c B p) :=
  m.patch.undo_spot _ ((m.slice p.1).spot hn)

lemma to_dest (hn : p.2 ≠ 0) (b : ℝ) :
    Wire g c p.1 b (B p.1 p.2) (B b (dest g c B b p)) :=
  (m.woven ..).wire m.patch hn

lemma dest_ne (hn : p.2 ≠ 0) (b : ℝ) : dest g c B b p ≠ 0 :=
  (m.woven ..).wind_ne m.patch hn

lemma raw_diff (hn : p.2 ≠ 0) : DifferentiableAt ℝ (raw c B) p :=
  ((m.patch.undo_reg p.1 ((m.slice p.1).spot hn)).diff depth_pos).comp p
    (differentiableAt_fst.prodMk ((m.reg p.1 hn).diff height_pos))

lemma dest_diff (hn : p.2 ≠ 0) (b : ℝ) : DifferentiableAt ℝ (dest g c B b) p := by
  let f (p : Param) := (p.1, b, joint B p)
  have rf : DifferentiableAt ℝ f p := differentiableAt_fst.prodMk
    ((differentiableAt_const _).prodMk ((m.reg p.1 hn).diff height_pos))
  have w := m.to_dest hn b
  have rc := ((w.reg m.patch).diff depth_pos).comp (f := f) p rf
  have ne : ((crossing g c ∘ f) p).1 ≠ 0 := by
    change (jump g c p.1 b (B p.1 p.2)).1 ≠ 0
    rw [w.go m.patch]
    exact (m.slice _).away (m.dest_ne hn b)
  exact ((differentiableAt_len hn).comp (f := Prod.snd) p differentiableAt_snd).smul
    ((az_diff ne).differentiableAt.comp p rc)

lemma transport (hn : p.2 ≠ 0) (b : ℝ) (v : Param) :
    form g c B p v =
      factor g p.1 b (raw c B p) *
      form g c B (b, dest g c B b p) (0, fderiv ℝ (dest g c B b) p v) := by
  have F : Flows g 0 p.1 b (raw c B p) := (m.to_dest hn b).seg.flows
  let U := raw c B
  let Q := dest g c B b
  have e : (fun p : Param => dflow g p.1 b (U p)) =ᶠ[𝓝 p] fun p => U (b, Q p) :=
    (continuousAt_snd.eventually (eventually_ne_nhds hn)).mono fun _ hn =>
      (m.to_dest hn b).follow
  -- Apply contact along this flow to both this identity and
  -- its derivative (including allowed variation of start time).
  have mv := Moves.of_diff (v := v) (m.raw_diff hn)
  have q := Moves.of_diff (v := v) (m.dest_diff hn b)
  have t := Moves.const p v b
  have lhs := ((Moves.id p v).fst.pair (t.pair mv)).trans (.of_diff (F.dreg.diff le_rfl))
  have rhs := (t.pair q).trans (.of_diff (m.raw_diff (m.dest_ne hn b)))
  have contact := F.ext_dcontact v.1 0 (fderiv ℝ U p v)
  rw [lhs.eq rhs e, e.eq_of_nhds, F.freq_flow, (m.raw_spot hn).unit, mul_one] at contact
  exact contact.symm

lemma halve (tight : Tight k g c B) {M : ℝ} (hm : 0 ≤ M) (old : FormBound g c B M) :
    FormBound g c B ((1/2) * M) := by
  intro a θ ht v
  obtain ⟨b, cheap⟩ := tight a
  have hn := ne_zero_of_mem_shell ht
  let p := (a, θ)
  let r := factor g a b (raw c B p)
  let d := fderiv ℝ (wind g c a b (B a)) θ
  have hr : 0 < r := (m.to_dest (p := p) hn b).seg.flows.factor_pos
  have hu : r * ‖d‖ ≤ 1/2 :=
    le_trans (compound_factor hr.le (norm_nonneg _)) (cheap _ ht _ ht).le
  rw [m.transport (p := p) hn b, norm_mul, Real.norm_of_nonneg hr.le,
    ← fderiv_right (m.dest_diff (p := p) hn b)]
  have mem : dest g c B b p ∈ shell 3 := (m.woven ..).wind_mem m.patch ht
  calc
    _ ≤ r * (M * ‖d v‖) := mul_le_mul_of_nonneg_left (old _ _ mem _) hr.le
    _ ≤ r * (M * (‖d‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d.le_opNorm v) hm) hr.le
    _ = (r * ‖d‖ * M) * ‖v‖ := by rw [mul_comm _ M, mul_assoc, mul_assoc, mul_left_comm r M]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hm) (norm_nonneg _)

lemma legend (tight : Tight k g c B)
    {M : ℝ} (hm : 0 ≤ M) (head : FormBound g c B M) : Legend g c B := by
  obtain ⟨u, lim, bnd⟩ := tighten _ hm head (fun _ => m.halve tight)
  have vanish : FormBound g c B 0 := fun a θ ht v =>
    ge_of_tendsto (lim.mul_const ‖v‖) (Eventually.of_forall fun n => bnd n a θ ht v)
  -- Transport a spacetime tangent to a slice tangent (same cut).
  have shell_zero (p v : Param) (ht : p.2 ∈ shell 3) : form g c B p v = 0 := by
    rw [m.transport (ne_zero_of_mem_shell ht) p.1]
    have mem : dest g c B p.1 p ∈ shell 3 := (m.woven ..).wind_mem m.patch ht
    apply mul_eq_zero_of_right
    simpa using vanish p.1 _ mem (fderiv ℝ (dest g c B p.1) p v)
  intro p v hn
  -- Off the shell just normalize the angular parameter.
  let A (p : Param) := (p.1, ang p.2)
  have d := (Moves.id p v).fst.pair
    ((Moves.id p v).snd.trans (.of_diff (differentiableAt_ang hn)))
  have ht := ang_mem hn
  have e : raw c B =ᶠ[𝓝 p] raw c B ∘ A := by
    filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hn)] with q hq
    simp only [raw, joint, A, Function.comp_apply, (m.slice q.1).round _ hq]
  have ra := m.raw_diff (p := A p) (ne_zero_of_mem_shell ht)
  rw [form, e.eq_of_nhds, ((d.trans (.of_diff ra)).congr e).velocity]
  exact shell_zero (A p) (v.1, fderiv ℝ ang p.2 v.2) ht

lemma form_bound {M : ℝ}
    (h : ∀ a θ, θ ∈ shell 3 → ‖fderiv ℝ (joint B) (a, θ)‖ ≤ M) :
    FormBound g c B (2 * M) := by
  intro a θ ht v
  have hn := ne_zero_of_mem_shell ht
  let p := (a, θ)
  let w := ((0 : ℝ), v)
  -- Only the spatial component of the variation enters;
  -- hence it doesn't matter that Dundo may be large.
  let d := fderiv ℝ (joint B) p w
  have e : (fderiv ℝ (raw c B) p w).1 = d.1 :=
    (Moves.of_diff (m.raw_diff hn)).fst.eq
      (Moves.of_diff ((m.reg a hn).diff height_pos)).fst .rfl
  rw [form, theta, taut, e, mul_zero, sub_zero]
  refine (snd_dot_bound (m.raw_spot (p := p) hn).unit (d.2, d.1)).trans ?_
  rw [Prod.norm_mk, max_comm, mul_assoc, show ‖v‖ = ‖w‖ by simp [w, Prod.norm_mk]]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (h a θ ht) (norm_nonneg _))) (by norm_num)

end Mesh

lemma Fleet.legend {g : ℋ GField} {c : ℋ Corr} {B : ℋ Net} (F : Fleet k s g c B) :
    Ev (Legend g c B) := by
  have tight : Ev (Tight k g c B) := by
    apply Ev.forall_iff.mpr
    intro a
    obtain ⟨_, _, _, _, M, ca⟩ := around F.freezes F.patches a
    obtain ⟨T, _, h⟩ := frozen_small M.att
    have cb := cv_bwd s ca (cvK T)
    exact Ev.exists_iff.mpr ⟨bwd s a T, (F.scene M cb ca).coeff_small (h _ _ (dur_bwd ..))⟩
  have bnd : Ev (∀ a θ, θ ∈ shell 3 → ‖fderiv ℝ (joint B) (a, θ)‖ ≤ big) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro a θ ht
    obtain ⟨_, _, _, _, M, ca⟩ := around F.freezes F.patches a
    obtain ⟨_, ht, ct⟩ := exists_cv_mem (isCompact_shell _) ht
    have j := F.jointJet M.basic ca ct (ne_zero_of_mem_shell ht)
    exact big_long.bounds (j.fderiv_cv le_rfl).norm
  evt [F.mesh, tight, bnd] with m tight bnd
  exact m.legend tight (mul_nonneg (by norm_num) big_pos.le) (m.form_bound bnd)

/-! ## From the graph to a horizon

Read off a horizon function `radius`, then use Legendrianity for
nullness. First decompose any variation at the horizon as a variation
from the parametric graph plus a radial vector (`displacement_diff`).
The spacetime null covector from the lift annihilates the former;
testing on the latter identifies the conormal and gives the desired
orientation (`cov_apply`, `scaled`).
-/

open Classical in
def radius (B : Net) (x : X 4) :=
  if X.tail x = 0 then (0.25 : ℝ) else len (B (x 0) (X.tail x)).1

structure Landing (k : ℕ) (s : Side) (g : GField) (c : Corr) (B : Net) : Prop
    extends Mesh k s g c B where
  legend : Legend g c B
  inside (a θ) : θ ≠ 0 → len (B a θ).1 ∈ Ioo 0.24 0.26
  positive (a θ) : θ ≠ 0 → 0 < s.sign * ((raw c B (a, θ)).2 ⬝ᵥ ang θ)

abbrev split4 := (X.consEquiv 3).symm

lemma radius_eq {x : X 4} (B : Net) (hn : X.tail x ≠ 0) :
    radius B x = len (joint B (split4 x)).1 := ite_eq_right hn

lemma radius_germ {x : X 4} (B : Net) (hn : X.tail x ≠ 0) :
    radius B =ᶠ[𝓝 x] fun y => len (joint B (split4 y)).1 :=
  ((split4.continuous.continuousAt.snd).eventually (eventually_ne_nhds hn)).mono
    fun _ => radius_eq B

namespace Landing

variable {g : GField} {c : Corr} {B : Net} (m : Landing k s g c B)
include m

variable {x : X 4} {θ : X 3}

lemma range (x : X 4) : radius B x ∈ Ioo 0.24 0.26 := by
  unfold radius
  split
  · constructor <;> norm_num
  · exact m.inside _ _ ‹_›

lemma regular (hn : X.tail x ≠ 0) : CAt (height k) (radius B) x :=
  (((contDiffAt_len ((m.slice (x 0)).away hn)).comp (g := len) (split4 x) (m.reg _ hn).fst).comp x
    split4.contDiff.contDiffAt).congr_of_eventuallyEq (radius_germ B hn)

lemma pos (a : ℝ) (hn : θ ≠ 0) :
    horPos (radius B) a θ = (B a θ).1 := by
  rw [horPos, radius_eq (x := X.cons a θ) B hn, ← (m.slice a).angle hn]
  exact len_smul_ang _

lemma radial (a : ℝ) (θ : X 3) :
    radius B (X.cons a θ) = radius B (X.cons a (ang θ)) := by
  by_cases hn : θ = 0
  · simp [hn]
  have ha := ne_zero_of_mem_shell (ang_mem hn)
  simp [radius, hn, ha, (m.slice a).round θ hn]

lemma displacement_id (hn : X.tail x ≠ 0) :
    X.tail x = (raw c B (split4 x)).1 + gap (radius B) x • ang (X.tail x) := by
  change X.tail x = (B (x 0) (X.tail x)).1 + _
  rw [← m.pos (x 0) hn, horPos, X.cons_tail, ← add_smul, gap, add_sub_cancel, rad, len_smul_ang]

variable (zero : gap (radius B) x = 0)
include zero

lemma away : X.tail x ≠ 0 :=
  rad_pos.mp ((sub_eq_zero.mp zero).symm ▸ lt_trans (by norm_num) (m.range x).1)

lemma position : (raw c B (split4 x)).1 = X.tail x := by
  simpa [zero] using (m.displacement_id (m.away zero)).symm

lemma displacement_diff (v : X 4) :
    X.tail v = (fderiv ℝ (raw c B) (split4 x) (split4 v)).1 +
      fderiv ℝ (gap (radius B)) x v • ang (X.tail x) := by
  have hn := m.away zero
  have dg : DifferentiableAt ℝ (gap (radius B)) x :=
    ((rad_cAt (rad_pos.mpr hn)).diff le_rfl).sub ((m.regular hn).diff height_pos)
  have t := Moves.of_has (v := v) (split4.hasFDerivAt (x := x))
  have r := (t.trans (.of_diff (m.raw_diff hn))).fst
  have a := t.snd.trans (.of_diff (differentiableAt_ang hn))
  have d := r.add ((Moves.of_diff dg).smul a)
  simp only [zero, zero_smul, zero_add] at d
  exact t.snd.eq d
    ((X.continuous_tail.continuousAt.eventually (eventually_ne_nhds hn)).mono
      fun _ h => m.displacement_id h)

lemma cov_apply (v : X 4) :
    cov (g x) 0 (raw c B (split4 x)).2 ⬝ᵥ v =
      fderiv ℝ (gap (radius B)) x v *
        ((raw c B (split4 x)).2 ⬝ᵥ ang (X.tail x)) := by
  have w := m.legend (split4 x) (split4 v) (m.away zero)
  unfold form theta taut H event at w
  rw [m.position zero, show (split4 x).1 = x 0 from rfl,
    show (split4 v).1 = v 0 from rfl, X.cons_tail] at w
  rw [cov, X.dot_tail, X.cons_zero, X.tail_cons, m.displacement_diff zero v,
    dotProduct_add, dotProduct_smul, smul_eq_mul, sub_eq_zero.mp w]
  simp

lemma scaled : ∃ r > (0 : ℝ),
    normal s (radius B) x = cov (g x) 0 (r • (raw c B (split4 x)).2) := by
  let p := (raw c B (split4 x)).2
  let d := p ⬝ᵥ ang (X.tail x)
  have hd : 0 < s.sign * d := m.positive _ _ (m.away zero)
  let r := (s.sign * d)⁻¹
  have hr : 0 < r := inv_pos.mpr hd
  have rd : r * d = s.sign := by
    apply mul_left_cancel₀ s.sign_ne
    rw [s.sign_mul_sign, mul_left_comm]
    exact inv_mul_cancel₀ hd.ne'
  have scale := cov_dil (g x) 0 hr.le p
  rw [mul_zero] at scale
  refine ⟨r, hr, Eq.trans ?_ scale.symm⟩
  funext i
  have t := m.cov_apply zero (Pi.single i 1)
  rw [dotProduct_single, mul_one] at t
  change cov (g x) 0 p i = pd i (gap (radius B)) x * d at t
  change s.sign * pd i _ x = r * cov _ _ p i
  rw [t, mul_left_comm r, rd, mul_comm]

lemma null :
    Lightlike (g x) dtCov ((g x).inv.mv (normal s (radius B) x)) := by
  have hz := m.raw_spot (p := split4 x) (m.away zero)
  have hx := m.patch.good.good x (by
    change len (X.tail x) ≤ 1
    rw [← m.position zero]
    exact hz.lt.le)
  obtain ⟨r, hr, scale⟩ := m.scaled zero
  rw [scale]
  exact lightlike_vel hx.eventually_temporal.self_of_nhds
    (smul_ne_zero hr.ne' (ne_of_freq_eq hz.unit))

omit zero

lemma horizon : IsHorizon (height k) s g univ (radius B) where
  radial x := (congrArg (radius B) (X.cons_tail x).symm).trans (m.radial _ _)
  axis _ := by simp [radius]
  reg _ _ hn := m.regular (rad_pos.mp hn)
  range x _ := m.range x
  null _ _ := m.null

lemma lift (a : ℝ) (hn : θ ≠ 0) :
    horLift s (radius B) a θ = raw c B (a, θ) := by
  let y := (B a θ).1
  have hz : gap (radius B) (X.cons a y) = 0 := by
    rw [show y = horPos (radius B) a θ from (m.pos _ hn).symm]
    exact m.horizon.gap_pos_eq (mem_univ _) hn
  have e : raw c B (split4 (X.cons a y)) = raw c B (a, θ) :=
    congrArg (fun z => undo c (a, z)) ((m.slice a).at_pos hn)
  obtain ⟨r, hr, w⟩ := m.scaled hz
  rw [e] at w
  have hp : (raw c B (a, θ)).2 ∈ shell 3 := (m.raw_spot hn).unit
  rw [horLift, m.pos a hn, w, cov, X.tail_cons, ang_smul hr, ang_of_mem hp]
  rfl

lemma corrected (a : ℝ) (hn : θ ≠ 0) :
    c.act (a, horLift s (radius B) a θ) = B a θ := by
  rw [m.lift _ hn]
  exact m.patch.act_undo _ ((m.slice _).spot hn)

lemma flow (a b : ℝ) (hn : θ ≠ 0) :
    horFlow s g (radius B) a b θ = az (jump g c a b (B a θ)) := by
  rw [horFlow, m.lift _ hn]; rfl

end Landing

/-! ## Comparison of the horizon -/

namespace Fleet

variable {g : ℋ GField} {c : ℋ Corr} {B : ℋ Net} (F : Fleet k s g c B)
include F

lemma landing : Ev (Landing k s g c B) := by
  have h : Ev (∀ a θ, θ ≠ 0 →
      len (B a θ).1 ∈ Ioo 0.24 0.26 ∧
      0 < s.sign * ((raw c B (a, θ)).2 ⬝ᵥ ang θ)) := by
    refine Ev.forall_iff.mpr fun a => Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun hn => ?_
    obtain ⟨_, a₀, _, _, M, ca⟩ := around F.freezes F.patches a
    obtain ⟨t, ht, ct⟩ := exists_cv_mem (isCompact_shell _) (hn.mono ang_mem)
    have ne := ne_zero_of_mem_shell ht
    have cv := (F.tracks M.basic ca ct ne).val.congr_ev
      (y := B a θ) (by evt [F.mesh, hn] with m hn; exact (m.slice a).round θ hn)
    have H := M.att.horizon
    have cr := M.cv_undo ca (by
      evt [F.mesh, hn] with m hn; exact (m.slice a).spot hn) cv
    exact (((cv.post continuousAt_fst).post continuous_len.continuousAt).ev
        (isOpen_Ioo.mem_nhds (H.len_lift (mem_univ a₀) ne))).and
      (Cv.ev ((cv_dot cr.snd_nhds ct).const_mul s.sign)
        (lt_mem_nhds (H.lift_sign (by decide) (mem_univ a₀) ne)))
  evt [F.mesh, F.legend, h] with m lg h
  exact ⟨m, lg, fun a θ hn => (h a θ hn).1, fun a θ hn => (h a θ hn).2⟩

variable {D a b : ℋ ℝ} {θ : ℋ (X 3)} {a₀ b₀ : ℝ} {θ₀ : X 3}
    {g₀ : GField} {h₀ : Horizon}

omit F in
lemma radiusJet {n : ℕ∞} (H : Base s g₀ h₀)
    (ct : Cv θ θ₀) (hn : θ₀ ≠ 0)
    (j : CvJet n (joint B) (a, θ) (joint (horLift s h₀)) (a₀, θ₀)) :
    CvJet n (radius B) (X.cons a θ) h₀ (X.cons a₀ θ₀) := by
  have js := j.preClm (x := X.cons a θ) (x₀ := X.cons a₀ θ₀)
    split4.toContinuousLinearEquiv.toContinuousLinearMap
  have ne : (joint (horLift s h₀) (split4 (X.cons a₀ θ₀))).1 ≠ 0 :=
    (H.point a₀ hn).ne
  refine (js.fst.smooth (contDiffAt_len ne)).congr ?_ ?_
  · evt [ct.ev (eventually_ne_nhds hn)] with ht
    exact radius_germ B ht
  · filter_upwards [X.continuous_tail.continuousAt.eventually
      (eventually_ne_nhds hn)] with x hx
    refine Eq.trans ?_ (H.hor.len_pos_eq (mem_univ (x 0)) hx).symm
    rw [X.cons_tail]

lemma trace (M : Around 0 s g c D g₀ h₀) :
    HorTrace s g (radius B) c D g₀ h₀ := by
  constructor
  · intro _ _ _ _ ca ct hn
    exact radiusJet M.att.hbase ct hn (F.jointJet M ca ct hn)
  · intro a _ θ _ ca ct hn
    refine (F.jointJet M ca ct hn).congr ?_ .rfl
    evt [F.landing, ct.ev (eventually_ne_nhds hn)] with m ht
    exact (continuousAt_snd.eventually (eventually_ne_nhds ht)).mono
      fun _ h => m.corrected _ h
  · intro a b a₀ b₀ θ θ₀ ca cb ct hn
    -- Feed the corrected graph into the corrected crossing; read out
    -- endpoint angle. Subtract D from time coordinates when composing.
    let q : ℋ (ℝ × ℝ × X 3) := (a, b, θ)
    let q₀ := (a₀, b₀, θ₀)
    have e : Cv (q-(D, D, 0)) q₀ := by
      simp only [q, Prod.mk_sub_mk, sub_zero]
      exact ca.prodMk_nhds (cb.prodMk_nhds ct)
    have i := CvJet.sub_id (k := 1) e
    have j := (F.jointJet M ca ct hn).comp_shift
      (f := fun p => (p.1, p.2.2))
      (f₀ := fun p => (p.1, p.2.2))
      (x := q) (x₀ := q₀) (b := (D, 0)) (i.fst.prodMk i.snd.snd)
    have cross := (F.cross M ca cb ct hn).comp_shift
      (f := fun p => (p.1, p.2.1, B p.1 p.2.2))
      (f₀ := fun p => (p.1, p.2.1, horLift s h₀ p.1 p.2.2))
      (x := q) (x₀ := q₀) (b := (D, D, 0)) (by
        simp only [Prod.mk_sub_mk, sub_zero]
        exact i.fst.prodMk (i.snd.fst.prodMk j))
    refine (cross.smooth (az_reg ((M.att.hbase.point a₀ hn).move b₀).ne)).congr ?_ .rfl
    evt [F.landing, ct.ev (eventually_ne_nhds hn)] with m ht
    exact (continuousAt_snd.snd.eventually (eventually_ne_nhds ht)).mono
      fun _ h => m.flow _ _ h

end Fleet

/-! ## Attraction

We verify global attraction directly on sufficiently long segments:

1. They end near the graph (by comparison).
2. We find a step near the end such that deviation from the graph,
   in corrected coordinates, shrinks by half: the step ends at the
   endpoint, and is in a window with strict frozen bunching. We
   get a local contraction from the derivative estimate on `slip`.
3. In each actual geometry this lets us tighten any late bound,
   giving attraction at arbitrary tolerances (after also using
   `StableUndo`).

We need only that "sufficiently long" be consistent in each actual
geometry, so use an infinite duration when transferring Steps 1–2.
-/

/-- Locate an actual phase in graph coordinates. -/
def parcel (c : Corr) (b : ℝ) (y : Phase 3) : Both :=
  (az y, c.act (b, y))

def dev (c : Corr) (B : Net) (b : ℝ) (y : Phase 3) :=
  ‖parcel c b y - wrap (B b) (az y)‖

/-- Sufficient condition to pass from decay in corrected coordinates to
actual attraction. -/
def StableUndo (c : Corr) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ b z y, z ∈ bandSpot → y ∈ bandSpot → dist z y < δ →
    dist (undo c (b, z)) (undo c (b, y)) < ε

def Approaching (s : Side) (g : GField) (c : Corr) (B : Net) (T : ℝ) : Prop :=
  ∀ x b z, Segment g x b z (tube 1) → T ≤ dur s x b →
    dflow g x b z ∈ bandSpot ∧
    dev c B b (dflow g x b z) ≤ 1 ∧
    ∃ a ∈ uIcc x b, dur s a b ≤ T ∧
      dev c B b (dflow g x b z) ≤ (1/2) * dev c B a (dflow g x a z)

lemma Landing.attracts {g : GField} {c : Corr} {B : Net} (m : Landing k s g c B)
    (un : StableUndo c) {T : ℝ} (hp : 0 < T) (app : Approaching s g c B T) :
    Attracts s g (radius B) := by
  let P (M : ℝ) := ∃ L ≥ T, ∀ x b z, Segment g x b z (tube 1) → L ≤ dur s x b →
    dev c B b (dflow g x b z) ≤ M
  have head : P 1 := ⟨T, le_rfl, fun _ _ _ seg h => (app _ _ _ seg h).2.1⟩
  have step (M) (_ : 0 ≤ M) (old : P M) : P ((1/2)*M) := by
    obtain ⟨L, hL, h⟩ := old
    have le := hL.trans (le_add_of_nonneg_right hp.le)
    refine ⟨L+T, le, fun x b z seg hl => ?_⟩
    obtain ⟨a, ha, ht, d⟩ := (app _ _ _ seg (le.trans hl)).2.2
    have hl' : L ≤ dur s x a :=
      le_of_add_le_add_right ((add_le_add le_rfl ht).trans (hl.trans (dur_add s x a b).ge))
    exact d.trans (mul_le_mul_of_nonneg_left (h _ _ _ (seg.mono ha) hl') (by norm_num))
  -- Thus deviations can be made arbitrarily small sufficiently late.
  -- Return to raw coordinates using the uniform continuity hypothesis.
  obtain ⟨_, lim, bnd⟩ := tighten P zero_le_one head step
  intro ε he
  obtain ⟨δ, hd, u⟩ := un ε he
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨L, hL, h⟩ := bnd n
  refine ⟨L, hp.trans_le hL, fun x b z hl seg => ?_⟩
  let y := dflow g x b z
  have hy : y ∈ bandSpot := (app _ _ _ seg (hL.trans hl.le)).1
  have hc : c.act (b, y) ∈ bandSpot :=
    ⟨(m.patch.act_spot b (band_spot hy)).disk, hy.2⟩
  have ht := ang_mem (bandSpot_ne hy)
  have ne : az y ≠ 0 := ne_zero_of_mem_shell ht
  have d : dist (c.act (b, y)) (B b (az y)) < δ := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (h _ _ _ seg hl.le)) hn
  have done := u b _ _ hc ((m.slice b).band ne) d
  rw [m.patch.undo_act b (band_spot hy)] at done
  refine ⟨az y, ht, ?_⟩
  rw [m.lift b ne]
  exact done

variable {g : ℋ GField} {c : ℋ Corr} {B : ℋ Net}
    {D a b x : ℋ ℝ} {g₀ : GField} {h₀ : Horizon} {a₀ b₀ : ℝ}

/-- Forward, we have comparison in the monad of a frozen point,
even with inputs not on the shell (in momentum the jump only depends on
direction). -/
lemma Around.jump_forward (M : Around k s g c D g₀ h₀)
    (ca : Cv (a-D) a₀) (cb : Cv (b-D) b₀) (hab : Ev (0 ≤ dur s a b))
    {z : ℋ (Phase 3)} {z₀ : Phase 3} (cz : Cv z z₀) (p : Point s g₀ h₀ a₀ z₀) :
    CvJet 1 (jump g c a b) z (dflow g₀ a₀ b₀) z₀ := by
  have jd := CvJet.fixed (k := 1) ((dir_reg p.snd_ne).lower le_top) cz
  have pp : Point s g₀ h₀ a₀ (dir z₀) := by rwa [dir_of_freq p.unit]
  have hz := ((cz.post continuousAt_fst).post continuous_len.continuousAt).ev
    (gt_mem_nhds p.spot.lt)
  have hn := (cz.post continuousAt_snd).ev (eventually_ne_nhds p.snd_ne)
  have w : Ev (Wire g c a b (dir z) (jump g c a b (dir z))) := by
    evt [M.patches, hz, hn, hab] with P hz hn hab
    exact P.forward ⟨hz, freq_dir hn⟩ hab
  refine (jd.thenPost (M.jumpJet ca cb w jd.val pp)).congr ?_
    ((p.seg b₀).flows.eventually_fixed.mono fun _ w => w.dflow_dir.symm)
  evt []
  exact Eventually.of_forall fun x => by
    simp [jump, undo, show dir x = (x.1, ang x.2) from rfl, recall_ang]

namespace Fleet

variable (F : Fleet k s g c B)
include F
variable {z : ℋ (Phase 3)}

/-- Late arrival: in a frozen window long segments end in the band
with infinitesimal deviation; point and reference graph converge to
the same point on the frozen graph. -/
lemma reached (M : Around k s g c D g₀ h₀) (ca : Cv (a-D) a₀)
    (seg : Ev (Segment g x a z (tube 1))) (hl : Long (dur s x a)) :
    let y : ℋ (Phase 3) := dflow g x a z
    Ev (y ∈ bandSpot) ∧
    ∃ θ ∈ shell 3, Cv (parcel c a y) (wrap (horLift s h₀ a₀) θ) ∧
      Cv (wrap (B a) (az y)) (wrap (horLift s h₀ a₀) θ) := by
  intro y
  obtain ⟨y₀, _, cy⟩ := exists_cv_mem disk_compact (seg.mono disk_end)
  have p : Point s g₀ h₀ a₀ y₀ :=
    ⟨M.att.hbase, enter M.cmp.toRayCmp M.att.hbase.hor M.att.attracts seg hl ca cy⟩
  have ct : Cv (az y) (az y₀) := cy.post (az_diff p.ne).continuousAt
  refine ⟨p.band cy (seg.mono disk_end), az y₀, p.az_mem, ?_,
    ((F.tracks M.basic ca).wrapJet ct p.az_ne).val⟩
  rw [wrap, p.lift]
  exact ct.prodMk_nhds (M.act ca (seg.mono disk_end) cy)

/-- Deviation contracts on late steps where the frozen coefficient
is small. Here `T` is the slip across that step: applying it to
`parcel` gives a vector of norm the new deviation; it vanishes at
the corresponding point on the graph; and it's contracting between
these two inputs by jet comparison on a whole monad. -/
lemma contract (M : Around k s g c D g₀ h₀)
    (ca : Cv (a-D) a₀) (cb : Cv (b-D) b₀) (hab : Ev (0 ≤ dur s a b))
    (small : ∀ θ ∈ shell 3, ∀ φ ∈ shell 3, frozenCoeff k s g₀ h₀ a₀ b₀ θ φ < 1/2)
    (seg : Ev (Segment g x b z (tube 1))) (ha : Ev (a ∈ uIcc x b))
    (hl : Long (dur s x a)) :
    Ev (dev c B b (dflow g x b z) ≤ (1/2) * dev c B a (dflow g x a z)) := by
  let y : ℋ (Phase 3) := dflow g x a z
  obtain ⟨band, θ, ht, cy, cw⟩ := F.reached M ca (by evt [seg, ha]; exact seg.mono ha) hl
  have hn := ne_zero_of_mem_shell ht
  let T : ℋ (Both → Both) := slip (carry g c a b) (B b)
  let T₀ := slip (send (dflow g₀ a₀ b₀)) (horLift s h₀ b₀)
  let p₀ := wrap (horLift s h₀ a₀) θ
  have d : ‖fderiv ℝ T₀ p₀‖ < 1/2 :=
    lt_of_le_of_lt ((le_max_left ..).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_max_left ..)))) (small _ ht _ ht)
  have cv (p : ℋ Both) (cp : Cv p p₀) : CvJet 1 T p T₀ p₀ := by
    have q := M.att.hbase.point a₀ hn
    have j := M.jump_forward ca cb hab cp.snd_nhds q
    exact (F.scene M ca cb).slipJet hn
      (sendJet cp.snd_nhds j cp.fst_nhds hn (q.move b₀).ne)
  have lip := cv_lipschitz cv cv_const d cw cy
  evt [F.mesh, band, seg, ha, lip] with m band seg ha lip
  have hu : az y ∈ shell 3 := ang_mem (bandSpot_ne band)
  have zero : T (wrap (B a) (az y)) = 0 :=
    sub_eq_zero.mpr ((m.woven ..).carry_graph m.patch (ne_zero_of_mem_shell hu)).symm
  have go : carry g c a b (parcel c a y) = parcel c b (dflow g x b z) := by
    simp only [carry, send, parcel, len_of_mem_shell hu, one_smul, jump]
    rw [m.patch.undo_act a (band_spot band), (seg.mono ha).flows.dflow_change seg.flows]
    rfl
  rw [zero, sub_zero] at lip
  unfold T slip at lip
  rw [go] at lip
  exact lip

lemma approaching : Ev (Approaching s g c B big) := by
  simp only [Approaching, Ev.forall_iff, Ev.imp_iff]
  intro x b z seg ld
  have hl : Long (dur s x b) := by intro t; evt [ld, big_long t] with ld h; exact h.trans ld
  obtain ⟨_, b₀, g₀, h₀, M, cb⟩ := around F.freezes F.patches b
  obtain ⟨band, _, _, cy, cw⟩ := F.reached M cb seg hl
  have tiny : Cv (dev c B b (dflow g x b z)) 0 := by
    simpa only [sub_self, norm_zero] using! (cy.sub cw).norm
  refine band.and ((tiny.ev (ge_mem_nhds zero_lt_one)).and ?_)
  obtain ⟨T, hT, small⟩ := frozen_small M.att
  let a : ℋ ℝ := bwd s b T
  have ca := cv_bwd s cb (cvK T)
  have ha : Ev (a ∈ uIcc x b) := (hl T).mono fun h => bwd_mem (zero_le_one.trans hT) h
  have hab : Ev (0 ≤ dur s a b) := by evt []; simpa [a, dur_bwd] using zero_le_one.trans hT
  have contraction := F.contract M ca cb hab (small _ _ (dur_bwd ..)) seg ha (hl.bwd T)
  evt [ha, big_long T, contraction] with ha le h
  exact ⟨a, ha, (dur_bwd ..).le.trans le, h⟩

lemma canonical (un : Ev (StableUndo c)) :
    Ev (radius B = theHorizon s g ∧ IsHorizon (k+10) s g univ (theHorizon s g) ∧
      Attracts s g (theHorizon s g)) := by
  evt [F.landing, un, F.approaching] with m un app
  have atc := m.attracts un big_pos app
  have h : IsHorizon (k+10) s g univ (radius B) :=
    m.horizon.of_le (by exact_mod_cast (show k+10 ≤ height k by unfold height; omega))
  rw [← eq_theHorizon m.patch.basic (h.of_le le_add_self) atc]
  exact ⟨rfl, h, atc⟩

end Fleet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor
