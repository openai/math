module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import Mathlib.Data.Set.Finite.List -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary

-- internal

/-!
# From uniform partial derivative bounds to slice estimates

Space-periodic fields on a time slab.

Shared strip/brick API (including hop, SPer) for E5 and Wave.FIR;
the strip, hops, brick section incorporates the Geometry API
developed for Sixth/E5.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Torus
open scoped Topology Matrix.Norms.Elementwise

/-! ## Estimates in terms of partial derivatives -/

namespace JetsBd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ∞} {f g : X 4 → E} {W : Set (X 4)} {C D : ℝ} {n : ℕ}

lemma lower (h : JetsBd k f W C) {l : ℕ∞} (hl : l ≤ k) : JetsBd l f W C := /-impl-/
  ⟨h.smooth.lower hl, fun w hw => h.bound w (hw.trans hl)⟩

lemma mono (h : JetsBd k f W C) (hle : C ≤ D) : JetsBd k f W D := /-impl-/
  ⟨h.smooth, fun w hw x hx => (h.bound w hw x hx).trans hle⟩

lemma norm_le (h : JetsBd k f W C) {x : X 4} (hx : x ∈ W) : ‖f x‖ ≤ C := /-impl-/
  h.bound [] (by simp) x hx

lemma zero : JetsBd k (0 : X 4 → E) W 0 := /-impl-/
  ⟨fun _ _ => contDiffAt_const, fun w _ _ _ => by simp [Pi.zero_def]⟩

lemma add (h : JetsBd k f W C) (hg : JetsBd k g W D) : JetsBd k (f + g) W (C + D) := /-impl-/ by
  refine ⟨fun x hx => (h.smooth x hx).add (hg.smooth x hx), fun w hw x hx => ?_⟩
  rw [Pi.add_def, pds_add w ((h.smooth _ hx).lower hw) ((hg.smooth _ hx).lower hw)]
  exact (norm_add_le ..).trans (add_le_add (h.bound w hw x hx) (hg.bound w hw x hx))

lemma smul (h : JetsBd k f W C) (r : ℝ) : JetsBd k (r • f) W (‖r‖ * C) := /-impl-/ by
  let L := r • ContinuousLinearMap.id ℝ E
  refine ⟨fun x hx => (h.smooth x hx).clm L, fun w hw x hx => ?_⟩
  change ‖pds w (fun y => L (f y)) x‖ ≤ _
  rw [pds_clm L w ((h.smooth _ hx).lower hw)]
  exact (norm_smul_le r _).trans (by gcongr; exact h.bound w hw x hx)

lemma of_jetBound (h : ∀ x ∈ W, JetBound n f x C) : JetsBd n f W C := /-impl-/
  ⟨fun x hx => (h x hx).smooth, fun w hw x hx =>
    ((h x hx).pds w (m := 0) (by simpa using hw)).norm_le⟩

lemma jetBound (h : JetsBd n f W C) {x : X 4} (hx : x ∈ W) :
    JetBound n f x (4 ^ n * C) := /-impl-/ by
  simpa using JetBound.of_pds (by decide) (h.smooth x hx)
    (fun w hw => h.bound w (by exact_mod_cast hw) x hx)

lemma eventually_compact (h : COn n f W) (hc : IsCompact W) :
    ∀ᶠ C in atTop, JetsBd n f W C := /-impl-/ by
  have : ∀ᶠ C in atTop, ∀ w : List (Fin 4), w.length ≤ n → ∀ x ∈ W, ‖pds w f x‖ ≤ C := by
    refine (eventually_all_finite (List.finite_length_le _ n)).mpr fun w hw => ?_
    change w.length ≤ n at hw
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
      (h.pds w (l := 0) (by simpa)).continuousOn
    exact (eventually_ge_atTop C).mono fun _ hd x hx => (hC x hx).trans hd
  exact this.mono fun C hC => ⟨h, fun w hw => hC w (by simpa using hw)⟩

lemma subset (h : JetsBd k f W C) {V : Set (X 4)} (hs : V ⊆ W) : JetsBd k f V C := /-impl-/
  ⟨fun _ hx => h.smooth _ (hs hx), fun w hw x hx => h.bound w hw x (hs hx)⟩

lemma sum {α : Type*} {W : Set (X 4)} {f : α → X 4 → E} {C : α → ℝ}
    (s : Finset α) (h : ∀ i, JetsBd k (f i) W (C i)) :
    JetsBd k (∑ i ∈ s, f i) W (∑ i ∈ s, C i) := /-impl-/
  sum_induction₂ (fun z b => JetsBd k z W b) add zero (fun i _ => h i)

end JetsBd

namespace FIR

/-! ## Strip, hops, brick -/

section
variable {a b : ℝ} {x : X 4}

/-- Closed time slab, no spatial restriction. -/
abbrev strip (a b : ℝ) := slab (Icc a b)

theorem strip_closed (a b) : IsClosed (strip a b) := /-impl-/
  isClosed_Icc.preimage (continuous_apply 0)

theorem strip_regular (hab : a < b) : strip a b ⊆ closure (interior (strip a b)) := /-impl-/
  slab_Icc_thick hab

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X 4 → E} {k : ℕ∞}

theorem jets_strip (hab : a < b) (hx : x ∈ strip a b)
    (hu : CAt k u x) (hv : CAt k v x) (he : u =ᶠ[𝓝[strip a b] x] v) :
    JEq x k u v := /-impl-/
  ⟨hu, hv, fun w hw =>
    pds_eq_boundary (strip_regular hab hx) he w (hu.lower hw) (hv.lower hw)⟩

theorem jets_strip_all (hab : a < b) (hu : COn k u (strip a b))
    (hv : COn k v (strip a b)) (he : EqOn u v (strip a b)) (hx : x ∈ strip a b) :
    JEq x k u v := /-impl-/
  jets_strip hab hx (hu x hx) (hv x hx) (eventually_mem_nhdsWithin.mono fun _ hy => he hy)

/-- Spatial lattice translation. -/
def hop (x : X 4) (m : Z 3) := x + X.cons 0 (step m)

@[simp] theorem hop_time (x m) : hop x m 0 = x 0 := /-impl-/ by simp [hop]
@[simp] theorem hop_tail (x m) : (hop x m).tail = x.tail + step m := /-impl-/ by simp [hop]
theorem hop_cons (x m) : hop x m = X.cons (x 0) (x.tail + step m) := /-impl-/
  X.ext_tail (by simp) (by simp)

variable {A : Type} {f : X 4 → A} {I : Set ℝ}

theorem hop_slab (hx : x ∈ slab I) (m) : hop x m ∈ slab I := /-impl-/ by
  change hop x m 0 ∈ I
  rw [hop_time]; exact hx

theorem hop_cube (x) : ∃ m, (hop x m).tail ∈ cube 3 := /-impl-/ by
  simpa only [hop_tail] using (existsUnique_cube x.tail).exists

theorem hop_eq (hp : Per (slice f (x 0))) (m) : f (hop x m) = f x := /-impl-/ by
  simpa only [hop_cons, slice, X.cons_tail] using hp x.tail m

theorem per_hop {t} (h : ∀ x : X 4, x 0 = t → ∀ m, f (hop x m) = f x) : Per (slice f t) := /-impl-/ by
  intro y m
  simpa only [hop_cons, X.tail_cons, X.cons_zero, slice] using h (X.cons t y) (by simp) m

/-- Spatially periodic at times in I. -/
abbrev SPer (I : Set ℝ) (f : X 4 → A) := ∀ t ∈ I, Per (slice f t)

lemma SPer.comp {G : Type} (h : SPer I f) (g : A → G) : SPer I (g ∘ f) := /-impl-/
  fun r hr => (h r hr).comp g

theorem SPer.hop_eq (h : SPer I f) (hx : x ∈ slab I) (m) : f (hop x m) = f x := /-impl-/
  FIR.hop_eq (h _ hx) m

theorem cAt_translate {d} (h : CAt k u (x + d)) : CAt k (fun y => u (y + d)) x := /-impl-/
  h.comp x (contDiffAt_id.add contDiffAt_const)

theorem SPer.pds (hp : SPer (Icc a b) u) (hab : a < b) (hc : COn k u (strip a b))
    (w) (hw : w.length ≤ k) : SPer (Icc a b) (pds w u) := /-impl-/ by
  intro t ht
  refine per_hop ?_
  rintro y rfl m
  have e := (jets_strip_all hab (fun z hz => cAt_translate (hc _ (hop_slab hz m))) hc
    (fun _ hz => hp.hop_eq hz m) (x := y) ht).jets w hw
  rwa [pds_comp_add_right] at e

/-- Restrict the strip to a closed spatial cube. -/
abbrev brick (a b : ℝ) := cyl (closure (cube 3)) a b

theorem compact_brick (a b) : IsCompact (brick a b) := /-impl-/ by
  exact (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod (isBounded_cube 3).isCompact_closure)

theorem hop_brick (hx : x ∈ strip a b) : ∃ m, hop x m ∈ brick a b := /-impl-/
  (hop_cube x).imp fun m hm => ⟨hop_slab hx m, subset_closure hm⟩

theorem SPer.of_brick (h : SPer (Icc a b) f) (P : A → Prop) (hb : ∀ x ∈ brick a b, P (f x))
    (x : X 4) (hx : x ∈ strip a b) : P (f x) := /-impl-/ by
  obtain ⟨m, hm⟩ := hop_brick hx
  rw [← h.hop_eq hx m]
  exact hb _ hm

omit [NormedSpace ℝ E] in
theorem SPer.bound (hp : SPer (Icc a b) u) (hc : ContinuousOn u (strip a b)) :
    ∃ M, ∀ x ∈ strip a b, ‖u x‖ ≤ M := /-impl-/ by
  obtain ⟨M, hM⟩ := (compact_brick a b).exists_bound_of_continuousOn (hc.mono fun _ hx => hx.1)
  exact ⟨M, hp.of_brick (‖·‖ ≤ M) hM⟩

end

/-! ## Basic periodic estimates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t u : ℝ}

lemma brick_sub : brick t u ⊆ strip t u := /-impl-/ fun _ h => h.1

lemma slab_cons {r : ℝ} (hr : r ∈ Icc t u) (x : X 3) : X.cons r x ∈ strip t u := /-impl-/ by
  simpa [strip, slab]

lemma brick_cons {r : ℝ} (hr : r ∈ Icc t u) {x : X 3} (hx : x ∈ closure (cube 3)) :
    X.cons r x ∈ brick t u := /-impl-/ by
  simp [brick, cyl, hr.1, hr.2, hx]

variable {f : X 4 → E} {k : ℕ∞}

lemma SPer.bd (h : SPer (Icc t u) f) (htu : t < u) (hf : COn k f (strip t u))
    {C : ℝ} (hb : JetsBd k f (brick t u) C) : JetsBd k f (strip t u) C := /-impl-/
  ⟨hf, fun w hw => (h.pds htu hf _ hw).of_brick (‖·‖ ≤ C) (hb.bound w hw)⟩

lemma SPer.ev_bd (h : SPer (Icc t u) f) (htu : t < u) {n : ℕ} (hf : COn n f (strip t u)) :
    ∀ᶠ C in atTop, JetsBd n f (strip t u) C := /-impl-/
  (JetsBd.eventually_compact (n := n) (fun x hx => hf x (brick_sub hx)) (compact_brick _ _)).mono
    fun _ => h.bd htu hf

lemma slice_cd {r : ℝ} (hr : r ∈ Icc t u) (hp : SPer (Icc t u) f)
    (hf : COn k f (brick t u)) : ContDiff ℝ k (slice f r) := /-impl-/ by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨j, hj⟩ := (existsUnique_cube x).exists
  have e : (fun y => slice f r (y + step j)) = slice f r := funext fun y => hp _ hr y j
  rw [← e]
  change CAt k (slice f r ∘ (· + step j)) x
  exact (cAt_slice (hf _ (brick_cons hr (subset_closure hj)))).comp x
    (contDiffAt_id.add contDiffAt_const)

variable (E) [FiniteDimensional ℝ E]

lemma slice_bd (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {t u} {f : X 4 → E}, SPer (Icc t u) f →
    ∀ {C}, JetsBd n f (brick t u) C → ∀ r ∈ Icc t u, Bd n (slice f r) (K * C) := /-impl-/ by
  obtain ⟨K, hK, h⟩ := torus_bd_contDiff E 3 n
  refine ⟨K, hK, fun {t u f} hp {C} hb r hr => h (hp r hr) ?_ (fun w hw x hx => ?_)⟩
  · simpa using slice_cd hr hp hb.smooth
  · have hx' := brick_cons hr (subset_closure hx)
    rw [pds_slice w ((hb.smooth _ hx').lower (by simpa))]
    exact hb.bound _ (by simpa) _ hx'

end FIR

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
