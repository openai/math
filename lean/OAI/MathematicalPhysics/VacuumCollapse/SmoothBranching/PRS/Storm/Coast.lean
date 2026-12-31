module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabS2API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI

/-!
# Outward chamber geometry

We use the core wave theory separately for two geometries (support in a
closed ball, or no inner support condition on an open ball). Both
geometries have a temporal condition on radius at the rim, making this a
pure inflow or pure outflow problem (PRS II.A). This interface collects
basic regularity, geometric hypotheses, and the ray decay test over a
chamber. The base regularity covers the prerequisites for the geometric
and microlocal theory but higher hypotheses can be used in high-level
wellposedness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set WJ Ha Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

def base : ℕ := 300000

variable {I : Type}

def topA (L : Ground (LC I ℝ)) : Ground (Mat 4 4) :=
  fun t x => (L t x).a

variable [Fintype I]

structure Sea (P : ℝ) (L : Ground (LC I ℝ)) : Prop where
  period : 1 ≤ P
  smooth : L.Class base univ
  per : L.Per univ
  time : Function.Periodic L P
  high : (topA L).Class (base + 1) univ
  good : ∀ t x, GoodA (L t x).a

structure Coast (back : Bool) (r P : ℝ) (L : Ground (LC I ℝ)) : Prop extends Sea P L where
  radius : r ∈ Icc 0.11 0.14
  flux : Efflux (mach L .off).g (if back then 1 else -1) {r}

/-- The strict per-trapped-ray growth bound, on the cosphere over the chamber.
The rate convention is that of the core, at energy order `j`. -/
abbrev Icicle [DecidableEq I] (back : Bool) (r P : ℝ) (L : Ground (LC I ℝ)) (j α : ℝ) : Prop :=
  (mach L .off).Cold (shop back r) P j α

/-! ## Shop facts -/

variable {back : Bool} {r P : ℝ} {L : Ground (LC I ℝ)}

theorem radius_range (hr : r ∈ Icc 0.11 0.14) : r ∈ Icc 0.05 0.25 :=
  Icc_subset_Icc (by norm_num) (by norm_num) hr

theorem radius_pos (hr : r ∈ Icc 0.11 0.14) : 0 < r :=
  lt_of_lt_of_le (by norm_num) hr.1

theorem radius_small (hr : r ∈ Icc 0.11 0.14) : r < 1/2 :=
  lt_of_le_of_lt hr.2 (by norm_num)

theorem shop_periodic : (shop back r).Periodic P := by
  cases back <;> exact fun _ => rfl

theorem shop_accepts [PanelAPI] (hr : r ∈ Icc 0.11 0.14) :
    (shop back r).Accepts (shop back r).st := by
  cases back
  · exact ⟨Shop.inward_univ _, fun _ => PanelAPI.forOuter.2 _ (radius_range hr)⟩
  · exact ⟨PanelAPI.forBall.2 _ (radius_range hr), fun _ => Shop.inward_empty _⟩

theorem shop_good [PanelAPI] (hr : r ∈ Icc 0.11 0.14) : (shop back r).Good := by
  have h := shop_accepts (back := back) hr
  refine ⟨h.out, fun t => ⟨_, h.inner t⟩, ?_⟩
  cases back <;> simp [shop, fshop, bshop]

theorem inflate_copies (K : Set (V 3)) : He.inflate (copies K) = He.inflate K := by
  refine Subset.antisymm ?_ (He.inflate_mono (subset_copies K))
  rintro _ ⟨z, ⟨⟨k, hk⟩, hz⟩, rfl⟩
  exact ⟨deckPhase k z, ⟨hk, hz⟩, He.sky_deck z k⟩

theorem shop_active (hr : r ∈ Icc 0.11 0.14) :
    (shop back r).active = He.inflate {x | rad x ≤ r} := by
  cases back
  · change He.inflate (closure univ \ outer r) = _
    rw [closure_univ, outer, ← compl_eq_univ_sdiff, compl_compl, inflate_copies]
  · change He.inflate (closure (ball r) \ ∅) = _
    rw [closure_ball (radius_pos hr) (radius_small hr), sdiff_empty, inflate_copies]

variable {T : Set ℝ}

theorem Sea.g_per (h : Sea P L) (t : ℝ) :
    TPer (fun x => (mach L .off).g (tx t x)) := by
  intro x k
  change (L.uncurry _).a⁻¹ = (L.uncurry _).a⁻¹
  rw [Ground.uncurry_tx, Ground.uncurry_tx, h.per t (mem_univ _)]

theorem Coast.past_out [PanelAPI] (h : Coast back r P L) :
    Shop.Past (mach L .off).g T (fun _ => (shop back r).out) := by
  cases back
  · exact Shop.past_univ
  · exact PanelAPI.past_ball (radius_pos h.radius) (radius_small h.radius) h.g_per h.flux

theorem Coast.past_inner [PanelAPI] (h : Coast back r P L) :
    Shop.Past (mach L .off).g T (shop back r).inner := by
  cases back
  · exact PanelAPI.past_outer (radius_pos h.radius) (radius_small h.radius) h.g_per h.flux
  · exact Shop.past_empty

/-! ## Contract -/

class GeometryAPI : Prop where
  rim {r : ℝ} :
    r ∈ Icc 0.11 0.14 → ∃ st : Stencil 4, st.Inward {q | sp q ∈ outer r}
  post_high {I : Type} [Fintype I] {back : Bool} {r P : ℝ} {L : Ground (LC I ℝ)} :
    Coast back r P L →
    ∀ {s : ℝ} {k : ℕ}, Machine.threshold ≤ s → s + 1 ≤ k → L.Class k univ →
      (mach L .off).Post (shop back r) P s
  good_open {I : Type} [Fintype I] {P : ℝ} {L : Ground (LC I ℝ)} :
    Sea P L → ∃ ε > 0, ∀ t x (A : Mat 4 4),
      Matrix.IsSymm A → A 0 0 = -1 → ‖A - (L t x).a‖ ≤ ε → GoodA A
  flux_open {I : Type} [Fintype I] {P σ : ℝ} {L : Ground (LC I ℝ)} {J : Set ℝ} :
    Sea P L → IsCompact J → J ⊆ Ioi 0 → Efflux (mach L .off).g σ J →
    ∃ ε > 0, ∀ {L' : Ground (LC I ℝ)}, Sea P L' →
      (∀ t x, rad x ∈ J → ‖(L' t x).a - (L t x).a‖ ≤ ε) →
      Efflux (mach L' .off).g σ J
  ice_open {I : Type} [Fintype I] [DecidableEq I] {back : Bool}
      {r P j α : ℝ} {L : Ground (LC I ℝ)} :
    Coast back r P L → Icicle back r P L j α →
    ∃ ε > 0, ∀ {L' : Ground (LC I ℝ)}, Coast back r P L' →
      (∀ t x, ‖(topA L').j1 t x - (topA L).j1 t x‖ ≤ ε) →
      (∀ t x, ‖(L' t x).b - (L t x).b‖ ≤ ε) →
      Icicle back r P L' j α

variable [GeometryAPI]

theorem Coast.post_high (h : Coast back r P L)
    {s : ℝ} {k : ℕ} (hs : Machine.threshold ≤ s) (hk : s + 1 ≤ k)
    (hL : L.Class k univ) :
    (mach L .off).Post (shop back r) P s :=
  GeometryAPI.post_high h hs hk hL

theorem Coast.post (h : Coast back r P L) :
    (mach L .off).Post (shop back r) P Machine.threshold :=
  h.post_high le_rfl (by norm_num [Machine.threshold, base]) h.smooth

theorem Coast.persist (h : Coast back r P L) :
    ∃ ε > 0, ∀ {L' : Ground (LC I ℝ)}, Sea P L' →
      (∀ t x, ‖(L' t x).a - (L t x).a‖ ≤ ε) →
      Coast back r P L' := by
  obtain ⟨ε, he, H⟩ := GeometryAPI.flux_open h.toSea isCompact_singleton
    (singleton_subset_iff.mpr (radius_pos h.radius)) h.flux
  exact ⟨ε, he, fun hs he => ⟨hs, h.radius, H hs fun t x _ => he t x⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
