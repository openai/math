module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Smallness estimates for canonical fields

A canonical field is determined by its restriction to the chamber.

* Smallness there and high regularity globally imply smallness globally
  in lower regularity.
* There is also a finer estimate to propagate smallness of values or
  first jets when higher derivatives are merely polynomially bounded.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching

open Set Branching.Ground SmoothBranching.Ground SmoothBranching.Gauge Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open scoped FastGround

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Hy (Ground E)} {T : Hy (Set ℝ)} {st : Stencil 3} {O : Hy (Set (V 3))}
  {A B : Hy ℝ} {k : ℕ} {b : Budget}

/-! ## Interpolation -/

namespace Ultra.GBound
open SmoothBranching.Ultra.GBound

theorem iso_interp_univ {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (hu : GBound R (Iso 0 univ) u A) (hv : GBound R (Iso k univ) u B)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) {m : ℕ} (hm : m ≤ k * θ) :
    GBound R (Iso m univ) u (|A|^(1-θ) * |B|^θ) := by
  simp only [Iso, mem_univ, ofPred_true] at *
  simpa only [zero_add] using! ofNorm_valid.evValid.cube_interpolate
    (f := u.uncurry) (.const k) hu (by simp only [zero_add]; exact hv)
    (.of_forall hθ) (.of_forall hm)

variable [FiniteDimensional ℝ E] [ParaExtraAPI]

theorem tor_canon {g : Hy (V 3 → E)}
    (hg : g ≲g[b, torGauge (sob 5)] B) (hO : Ev (st.Inward O))
    (hc : Ev (st.extendPhys O g = g))
    (hs : ∀ x : Hy (V 3), Ev (x ∈ O) → ‖g x‖ ≲[b] A) :
    g ≲g[b, torGauge (sob 0)] A := by
  obtain ⟨C,_,e⟩ := ParaExtraAPI.tor_canon_local (E := E) st
  norm_num only at e
  obtain ⟨a,ha,ha0,h⟩ := ofNorm_valid.evValid.uniform_const
    (· ∈ O) g A (fun x hx => gbound_ofNorm_iff.mpr (hs x hx))
  exact ⟨_, filter_all _i => e ¡hO ¡hg.mem ¡hc ¡ha0 ¡h,
    by simpa only [one_mul] using (b.of_bound (.const C)).mul ha⟩

/-- Canonical interpolation. If high regularity on the full torus and
small values on the chamber, infer smallness globally at half order. -/
theorem iso_canon_interp [RegAPI] {δ : Hy ℝ}
    (hu : u ≲g[b, Iso k univ] 1) (hk : 6 ≤ k)
    (hp : Ev (u.Per univ)) (hO : Ev (st.Inward O))
    (hc : Ev (∀ t, st.extendPhys O (u t) = u t))
    (hs : ∀ (t : Hy ℝ) (x : Hy (V 3)), Ev (x ∈ O) → ‖u t x‖ ≲[b] δ^4) :
    u ≲g[b, Iso (k/2) univ] δ := by
  have he := ((hu.iso_of_le hk).iso_tri (k := 5) hp).tri_ws_zero
  norm_num only at he
  have hz : u ≲g[b, WS ((0:ℕ)+2) 0 univ] δ^2 := by
    refine ws_zero fun t ht => ?_
    have h := he.cube_apply ht
    refine (((h.tor_canon hO (hc.mono fun h => h _) (hs t)).tor_interp h
      (θ := 1/2) (by constructor <;> norm_num)).tor_of_le ?_).trans ?_
    · norm_num
    · ugrow []
  refine (hz.ws_rg.rg_iso.iso_interp_univ hu
    (θ := 1/2) (by constructor <;> norm_num) ?_).trans ?_
  · have : (↑(k/2) : ℝ)*2 ≤ k := by exact_mod_cast Nat.div_mul_le_self k 2
    linarith
  · ugrow []

end Ultra.GBound

/-! ## Logarithmically tame estimate -/

namespace Ultra

/-- Two budgets allowing a dyadic cutoff: the index is affordable even
at fine budget; the scale is negligible even at coarse budget. -/
structure LogPair (b c : Budget) : Prop where
  le : b ≤ c
  cut : ∃ N : Hy ℕ, Nat.cast N ≲[b] 1 ∧ 1 ≺[c] dyad N

theorem Huge.logPair_of {H : Hy ℝ} (h : Huge k H)
    (hle : b ≤ Budget.poly k H) (hb : Real.log H ≲[b] 1) :
    LogPair b (Budget.poly k H) := by
  let N : Hy ℕ := ⌈Real.log H ^ 2⌉₊
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hle, N, ?_, h.strict_poly_iff.mpr (fun d hd => ?_)⟩
  · have hN : Ev ((N:ℝ) < Real.log H ^ 2 + 1) :=
      .of_forall (Nat.ceil_lt_add_one (sq_nonneg _))
    refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (hN.mono fun h => h.le)) (.add ?_ .rfl)
    simpa only [sq,one_mul] using hb.mul hb
  have hd' := hd.map (fun a => a / Real.log 2)
  filter_upwards [h.log _ hd', h.log.pos, h.pos] with _ h hl hpos
  rw [abs_one, abs_of_pos (dyad_pos _), mul_one, Real.rpow_def_of_pos hpos,
    ← Real.lt_log_iff_exp_lt (dyad_pos _), dyad, Real.log_pow]
  calc Real.log H * d
    _ < Real.log H * (Real.log H * Real.log 2) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ h2).mp h) hl
    _ ≤ (N:ℝ) * Real.log 2 := by
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) h2.le

theorem Huge.logPair {H : Hy ℝ} (h : Huge k H) :
    LogPair (Budget.subpow k H) (Budget.poly k H) :=
  h.logPair_of (Budget.subpow_le_poly ..) h.log_subpow

variable {R : Hy ℝ → Hy ℝ → Prop} {c : Budget}

theorem LogPair.split [hr : GRel R b] (h : LogPair b c)
    {D : Hy ℝ} (hA : R A D) (hB : B ≲[c] D) :
    ∃ N : Hy ℕ, R ((N+1)*A + (dyad N)⁻¹*B) D := by
  obtain ⟨N, hn, he⟩ := h.cut
  have ht : (dyad N)⁻¹*B ≺₀[b] D := by
    ugrow [he, hB, h.le]
  refine ⟨N, GRel.add ?_ ?_⟩
  · simpa only [one_mul] using GRel.mul_right (hn.add .rfl) hA
  rcases hr.either with rfl | rfl
  · exact GRel.bound ht
  · exact ht

end Ultra

namespace Micro.Stencil
open SmoothBranching.Micro.Stencil

/-- Points within stencil reach from x. -/
def halo {n : ℕ} (st : Stencil n) (x : V n) : Set (V n) :=
  ⋃ i, Metric.ball x (st.patch i).reach

theorem Narrow.halo_subset {n : ℕ} {st : Stencil n} {r : ℝ} (h : st.Narrow r)
    (x : V n) : st.halo x ⊆ Metric.ball x r :=
  iUnion_subset fun i => Metric.ball_subset_ball (h i).le

end Micro.Stencil

namespace Ground

/-- Point and jet estimates for canonical fields, losing a logarithm. -/
class CanonLogAPI : Prop where
  canon_tame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (st : Stencil 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {T}, Span T →
      ∀ {u : Ground E} {B}, WS 5 1 T u B → u.Class 1 T →
      (∀ t ∈ T, st.extendPhys O (u t) = u t) →
      ∀ {t}, t ∈ T → ∀ (x : V 3) {A : ℝ}, 0 ≤ A → ∀ N : ℕ,
        let bound := C * ((N+1)*A + (dyad N)⁻¹*B)
        ((∀ z ∈ O ∩ st.halo x, ‖u t z‖ ≤ A) → ‖u t x‖ ≤ bound) ∧
        ((∀ z ∈ O ∩ st.halo x, ‖u.j1 t z‖ ≤ A) → ‖u.j1 t x‖ ≤ bound)

/-- Inputs for the logarithmically tame estimates. -/
structure CanonData (c : Budget) (st : Stencil 3) (O : Hy (Set (V 3)))
    (T : Hy (Set ℝ)) (u : Hy (Ground E)) (A : Hy ℝ)
    [FiniteDimensional ℝ E] : Prop where
  span : Ev (Span T)
  inward : Ev (st.Inward O)
  cd : Ev (u.Class 1 T)
  canon : Ev (∀ t ∈ T, st.extendPhys O (u t) = u t)
  coarse : u ≲g[c, WS 5 1 T] A

variable [FiniteDimensional ℝ E] {c : Budget}

namespace CanonData

theorem trans (h : CanonData c st O T u B) (hb : B ≲[c] A) :
    CanonData c st O T u A :=
  ⟨h.span,h.inward,h.cd,h.canon,h.coarse.trans hb⟩

theorem of_iso [RegAPI] (hu : u ≲g[c, Iso 7 T] A) (hp : Ev (u.Per T))
    (hT : Ev (Span T)) (hO : Ev (st.Inward O)) (hc : Ev (u.Class 1 T))
    (he : Ev (∀ t ∈ T, st.extendPhys O (u t) = u t)) :
    CanonData c st O T u A :=
  ⟨hT,hO,hc,he,(hu.iso_tri hp).tri_ws (by norm_num) (by decide)⟩

theorem of_iso_univ [RegAPI] (hu : u ≲g[c, Iso 7 univ] A) (hp : Ev (u.Per univ))
    (hO : Ev (st.Inward O)) (he : Ev (∀ t, st.extendPhys O (u t) = u t)) :
    CanonData c st O univ u A := by
  refine of_iso hu hp (.of_forall Span.univ) hO ?_ (he.mono fun h t _ => h t)
  filter_upwards [hu.mem] with _ hu
  obtain ⟨_,hu⟩ := hu
  exact Iso_class (Iso_of_le hu (by decide)) isOpen_univ

variable {R : Hy ℝ → Hy ℝ → Prop}

private theorem tame_transfer {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Hy (V 3 → F)} {S : Hy (Set (V 3))} {x : Hy (V 3)}
    [GRel R b] (hlog : LogPair b c) (hB : B ≲[c] A)
    (hs : ∀ z : Hy (V 3), Ev (z ∈ S) → R ‖g z‖ A)
    (C : ℝ) (h : Ev (∀ a : ℝ, 0 ≤ a → (∀ z ∈ S, ‖g z‖ ≤ a) →
      ∀ N : ℕ, ‖g x‖ ≤ C * ((N+1)*a + (dyad N)⁻¹*B))) :
    R ‖g x‖ A := by
  obtain ⟨a,ha,ha0,he⟩ := ofNorm_valid.evValid.uniform_const
    (· ∈ S) g A (fun z hz => gbound_ofNorm_iff.mpr (hs z hz))
  obtain ⟨N,hN⟩ := hlog.split ha hB
  refine GRel.pre (.of_le (.of_forall (norm_nonneg _))
    (filter_all _i => (¡h) _ ¡ha0 ¡he N)) ?_
  simpa only [one_mul] using GRel.mul_right (b.of_bound (.const C)) hN

variable [CanonLogAPI] {t : Hy ℝ} {x : Hy (V 3)}

theorem val_rel [GRel R b] (h : CanonData c st O T u A) (hlog : LogPair b c)
    (ht : Ev (t ∈ T))
    (hs : ∀ z : Hy (V 3), Ev (z ∈ O ∩ st.halo x) → R ‖u t z‖ A) :
    R ‖u t x‖ A := by
  obtain ⟨C,_,hc⟩ := CanonLogAPI.canon_tame (E := E) st
  obtain ⟨_,hu,hB⟩ := h.coarse
  refine tame_transfer hlog hB hs C ?_
  filter_upwards [hu, ht, h.span, h.inward, h.cd, h.canon] with _ hu ht hT hO hd he _ ha hs N
  exact (hc hO hT hu hd he ht x ha N).1 hs

theorem jet_rel [GRel R b] (h : CanonData c st O T u A) (hlog : LogPair b c)
    (ht : Ev (t ∈ T))
    (hs : ∀ z : Hy (V 3), Ev (z ∈ O ∩ st.halo x) → R ‖u.j1 t z‖ A) :
    R ‖u.j1 t x‖ A := by
  obtain ⟨C,_,hc⟩ := CanonLogAPI.canon_tame (E := E) st
  obtain ⟨_,hu,hB⟩ := h.coarse
  refine tame_transfer hlog hB hs C ?_
  filter_upwards [hu, ht, h.span, h.inward, h.cd, h.canon] with _ hu ht hT hO hd he _ ha hs N
  exact (hc hO hT hu hd he ht x ha N).2 hs

theorem val_small (h : CanonData c st O T u 1) (hlog : LogPair b c)
    (ht : Ev (t ∈ T))
    (hs : ∀ z : Hy (V 3), Ev (z ∈ O ∩ st.halo x) → ‖u t z‖ ≺[b] 1) :
    ‖u t x‖ ≺[b] 1 := by
  have e : ‖u t x‖ ≺₀[b] 1 := h.val_rel hlog ht fun z hz => (hs z hz).little
  ugrow [e]

theorem jet_small (h : CanonData c st O T u 1) (hlog : LogPair b c)
    (ht : Ev (t ∈ T))
    (hs : ∀ z : Hy (V 3), Ev (z ∈ O ∩ st.halo x) → ‖u.j1 t z‖ ≺[b] 1) :
    ‖u.j1 t x‖ ≺[b] 1 := by
  have e : ‖u.j1 t x‖ ≺₀[b] 1 := h.jet_rel hlog ht fun z hz => (hs z hz).little
  ugrow [e]

end CanonData
end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
