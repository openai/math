module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Symbol

/-!
# Elliptic regularity API

Under `[RegTheory]`:

* `schauder`, `schauderSide`: local Schauder estimate and
  regularity gain, including at a boundary under mixed conditions.
* `holomorphic_extension`: analytic elliptic regularity with
  uniform bounds.

We formulate the estimates as germ theorems at an arbitrary point in
the ultrapower. Estimates on halos imply estimates on standard
neighborhoods by saturation (cf. `hc_halo_iff`). This also lets us
extract uniform standard scales and constants when needed.

For both results we use the stability condition from `Reg.Symbol`, and
here include `BulkTest.stable`, `BoundaryTest.stable`, to verify it.

All of this pertains to `C^{k,α}`, not the little Hölder spaces or
other completions of smooth functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Ultra

namespace Reg

variable {n : ℕ}

def halfHalo (ν : Fin n) (x y : Hy (V n)) : Prop := Halo x y ∧ Ev (y ∈ half ν)

def planeHalo (ν : Fin n) (x y : Hy (V n)) : Prop := Halo x y ∧ Ev (y ∈ plane ν)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal extension obeying the bound. -/
def HCWithin (α : ℝ) (k : ℕ) (U : Hy (V n) → Prop)
    (u : Hy (V n → E)) (C : Hy ℝ) : Prop :=
  ∃ v : Hy (V n → E), HC α k U v C ∧ ∀ x : Hy (V n), U x → Ev (u x = v x)

end

/-- Bounded holomorphic germ at a possibly nonstandard point. -/
def HolBound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (x : Hy X) (f : Hy (X → Y)) : Prop :=
  ∀ y : Hy X, Halo x y → Ev (DifferentiableAt ℂ f y) ∧ ‖f y‖ ≲ 1

abbrev CV (n : ℕ) := Fin n → ℂ

def complexify (x : V n) : CV n := fun i => (x i : ℂ)

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Principal symbol of the linearization. -/
def linPrincipal (op : X × State n E → G) (z : X × State n E) : BulkSym n E G :=
  principal ((fderiv ℝ op z).comp (.inr ..))

theorem linPrincipal_apply (op : X × State n E → G) (z) (H) :
    linPrincipal op z H = fderiv ℝ op z (0, 0, 0, H) := rfl

end
end Reg

open Ell.Reg

/-! ## Contract -/

-- shorthand for the recurring finite-dimensional space assumptions

local macro "∀fd " E:ident ", " t:term : term =>
  `(∀ {$E : Type} [NormedAddCommGroup $E] [NormedSpace ℝ $E] [FiniteDimensional ℝ $E], $t)

class RegTheory : Prop where
  stable_of_test :
    ∀fd E, ∀fd G, ∀ {n : ℕ} {α : ℝ} {A : BulkSym n E G} {g : Mat n n},
    BulkTest g A → SPD g → α ∈ Ioo 0 1 → Stable α A
  stableSide_of_test :
    ∀fd E, ∀fd G, ∀fd F,
    ∀ {n : ℕ} {α : ℝ} {A : BulkSym n E G} {B : BoundarySym n E F} {ν : Fin n} {g : Mat n n},
    BoundaryTest ν A B → BulkTest g A → SPD g → α ∈ Ioo 0 1 → StableSide α ν A B

  /-- Local Schauder estimate, interior.
  We require some a priori `2+α` regularity, with *any* internal cost
  (so the a priori bound could be arbitrarily bad).
  The estimate then requires only size control on u and its image under L;
  the same cost `C` controls the solution with full regularity gain. -/
  schauder :
    ∀fd E, ∀fd G,
    ∀ {n k : ℕ} {α : ℝ} {x : Hy (V n)} {A : BulkSym n E G} {C : Hy ℝ}
      {L : Hy (V n → Bulk n E G)} {f : Hy (V n → G)} {u : Hy (V n → E)},
    α ∈ Ioo 0 1 → Stable α A → Halo A (principal (L x)) →
    HAt α k x L →
    HC α k (Halo x) f C →
    (∃ M : Hy ℝ, HC α 2 (Halo x) u M) →
    (∀ y : Hy (V n), Halo x y → ‖u y‖ ≲ C) →
    (∀ y : Hy (V n), Halo x y → Ev (L y (state u y) = f y)) →
    HC α (k+2) (Halo x) u C

  /-- Local Schauder estimate at a boundary. The boundary operators
  and data are given with extensions. Bulk operator, data and solution
  estimates are on the closed half-space. -/
  schauderSide :
    ∀fd E, ∀fd G, ∀fd F,
    ∀ {n k : ℕ} {α : ℝ} {ν : Fin n} {x : Hy (V n)}
      {A : BulkSym n E G} {B : BoundarySym n E F} {C : Hy ℝ}
      {L : Hy (V n → Bulk n E G)} {N : Hy (V n → Boundary n E F)}
      {f : Hy (V n → G)} {g : Hy (V n → F)} {u : Hy (V n → E)},
    α ∈ Ioo 0 1 → Ev (x ∈ plane ν) →
    StableSide α ν A B → Halo A (principal (L x)) → Halo B (boundaryPrincipal (N x)) →
    HC α k (halfHalo ν x) L 1 →
    HC α (k+1) (halfHalo ν x) N 1 →
    HC α k (halfHalo ν x) f C →
    HC α (k+1) (halfHalo ν x) g C →
    (∃ M : Hy ℝ, HC α 2 (halfHalo ν x) u M) →
    (∀ y : Hy (V n), halfHalo ν x y → ‖u y‖ ≲ C) →
    (∀ y : Hy (V n), halfHalo ν x y → Ev (L y (state u y) = f y)) →
    (∀ y : Hy (V n), planeHalo ν x y → Ev (N y (u y, grad u y) = g y)) →
    HCWithin α (k+2) (halfHalo ν x) u C

  /-- Analytic elliptic regularity for a fully nonlinear system,
  with uniform radius on controlled families of solutions (both u
  and op can depend on the ultrafilter index). The operator need only
  be holomorphic with uniform bounds locally; the principal symbol at
  the point of interest is assumed close to a stable one. -/
  holomorphic_extension :
    ∀fd E, ∀fd G, ∀ [NormedSpace ℂ E] [NormedSpace ℂ G],
    ∀ {n : ℕ} {α : ℝ} {x : Hy (V n)} {A : BulkSym n E G}
      {op : Hy (CV n × State n E → G)} {u : Hy (V n → E)},
    α ∈ Ioo 0 1 →
    Stable α A → Halo A (linPrincipal op (complexify x, state u x)) →
    HolBound (complexify x, state u x) op →
    HAt α 2 x u →
    (∀ y : Hy (V n), Halo x y → Ev (op (complexify y, state u y) = 0)) →
    ∃ v : Hy (CV n → E), HolBound (complexify x) v ∧
      ∀ y : Hy (V n), Halo x y → Ev (v (complexify y) = u y)

namespace Reg

export RegTheory (schauder schauderSide holomorphic_extension)

alias BulkTest.stable := RegTheory.stable_of_test
alias BoundaryTest.stable := RegTheory.stableSide_of_test

open Filter
open scoped Topology

section
variable {X : Type*} [PseudoMetricSpace X]

theorem halo_saturate_nat (P : Hy (X → ℕ → Prop)) {x : Hy X}
    (h : ∀ (y : Hy X) (N : Hy ℕ), Halo x y → Near atTop N → Ev (P y N)) :
    ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, Ev (∀ y ∈ Metric.ball x r, P y n) := by
  by_contra hc
  obtain ⟨N, hN, hn⟩ :=
    overspill (fun n => ¬ ∀ y ∈ Metric.ball x (1 / ((n:ℝ)+1)), P y n)
      (fun n => ev_not.mpr fun e => hc ⟨_, by positivity, _, e⟩)
  apply ev_not.mp hn
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => h y N ?_ hN
  refine halo_iff.mpr fun r hr => ?_
  filter_upwards [hy, hN.ev
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hr))]
    with _ hy hle using Metric.ball_subset_ball hle hy

theorem halo_saturate (P : Hy (X → Prop)) {x : Hy X}
    (h : ∀ y : Hy X, Halo x y → Ev (P y)) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ y ∈ Metric.ball x r, P y) := by
  obtain ⟨r, hr, _, he⟩ :=
    halo_saturate_nat (fun y _ => P y) (fun y _ hy _ => h y hy)
  exact ⟨r, hr, he⟩

theorem halo_saturate_on (s : Hy (Set X)) (P : Hy (X → Prop)) {x : Hy X}
    (h : ∀ y : Hy X, (Halo x y ∧ Ev (y ∈ s)) → Ev (P y)) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ y ∈ Metric.ball x r ∩ s, P y) := by
  obtain ⟨r, hr, he⟩ :=
    halo_saturate (fun y => y ∈ s → P y)
      (fun y hy => ev_imp.mpr fun em => h y ⟨hy, em⟩)
  exact ⟨r, hr, he.mono fun e _ hy => e _ hy.1 hy.2⟩

end

theorem holBound_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {x : Hy X} {f : Hy (X → Y)} :
    HolBound x f ↔
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ,
      Ev (∀ y ∈ Metric.ball x r, DifferentiableAt ℂ f y ∧ ‖f y‖ ≤ C) := by
  constructor
  · intro h
    obtain ⟨r, hr, N, he⟩ :=
      halo_saturate_nat (fun y n => DifferentiableAt ℂ f y ∧ ‖f y‖ ≤ n) (by
        intro y m hy hm
        refine (h y hy).1.and ?_
        obtain ⟨d, _, e⟩ := (h y hy).2
        filter_upwards [e, near_atTop.mp (hm.map tendsto_natCast_atTop_atTop) d]
          with _ h le
        simpa using le_trans (by simpa using h : ‖f y‖ ≤ d) le)
    exact ⟨r, hr, N, he⟩
  · rintro ⟨r, hr, C, he⟩ y hy
    have h : Ev (DifferentiableAt ℂ f y ∧ ‖f y‖ ≤ C) := by
      filter_upwards [he, hy.ball hr] with _ e hy using e _ hy
    exact ⟨h.left, (Bound.of_le (.of_forall (norm_nonneg _)) h.right).trans (.const _)⟩

variable {n : ℕ}

theorem convex_half (ν : Fin n) : Convex ℝ (half ν) :=
  convex_halfSpace_ge (f := fun x : V n => x ν) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

theorem uniqueDiffOn_half (ν : Fin n) : UniqueDiffOn ℝ (half ν) := by
  apply uniqueDiffOn_convex (convex_half ν)
  refine ⟨fun _ => 1, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (continuous_apply ν).continuousAt (le_mem_nhds zero_lt_one)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : Hy (V n → E)} {x : Hy (V n)} {C : Hy ℝ} {s : Hy (Set (V n))}
  {α : ℝ} {k : ℕ} {ν : Fin n}

theorem HC.congrOn (h : HC α k (fun y => Halo x y ∧ Ev (y ∈ s)) u C)
    (hs : Ev (UniqueDiffOn ℝ s))
    (hd : ∀ y : Hy (V n), (Halo x y ∧ Ev (y ∈ s)) → Ev (ContDiffAt ℝ k v y))
    (he : ∀ y : Hy (V n), (Halo x y ∧ Ev (y ∈ s)) → Ev (u y = v y)) :
    HC α k (fun y => Halo x y ∧ Ev (y ∈ s)) v C := by
  obtain ⟨r, hr, d, hd', e⟩ := hc_halo_on_iff.mp h
  obtain ⟨r', hr', e'⟩ := halo_saturate_on s (fun y => ContDiffAt ℝ k v y ∧ u y = v y)
    (fun y hy => (hd y hy).and (he y hy))
  refine hc_halo_on_iff.mpr ⟨min r r', lt_min hr hr', d, hd', ?_⟩
  filter_upwards [e, e', hs] with _ e e' hs
  have hev : Metric.ball x (min r r') ∩ s ⊆ Metric.ball x r' ∩ s :=
    inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right ..))
  apply (e.subset (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left ..)))).congrOn
  · rw [inter_comm]
    exact hs.inter Metric.isOpen_ball
  · exact fun _ hy => (e' _ (hev hy)).1
  · exact fun _ hy => (e' _ (hev hy)).2

theorem HC.congrHalo (h : HC α k (Halo x) u C)
    (he : ∀ y : Hy (V n), Halo x y → Ev (u y = v y)) :
    HC α k (Halo x) v C := by
  obtain ⟨r, hr, d, hd, e⟩ := hc_halo_iff.mp h
  obtain ⟨r', hr', e'⟩ := halo_saturate (fun y => u y = v y) he
  refine hc_halo_iff.mpr ⟨min r r', lt_min hr hr', d, hd, ?_⟩
  filter_upwards [e, e'] with _ e e'
  exact (e.subset (Metric.ball_subset_ball (min_le_left ..))).congr fun _ hy =>
    mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun _ hz =>
      e' _ (Metric.ball_subset_ball (min_le_right ..) hz)

theorem HC.toWithin {U : Hy (V n) → Prop} (h : HC α k U u C) :
    HCWithin α k U u C :=
  ⟨u, h, fun _ _ => .of_forall rfl⟩

theorem HCWithin.hc_half (h : HCWithin α k (halfHalo ν x) u C)
    (hd : ∀ y : Hy (V n), halfHalo ν x y → Ev (ContDiffAt ℝ k u y)) :
    HC α k (halfHalo ν x) u C :=
  let ⟨_, hv, e⟩ := h
  hv.congrOn (.of_forall (uniqueDiffOn_half _)) hd fun y hy => (e y hy).mono Eq.symm

end

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem line (z h : E) : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add z

private theorem of_line {f : E → G} {z h : E} (hd : DifferentiableAt ℝ f z) (g : G)
    (e : ∀ᶠ t : ℝ in 𝓝 0, f (z + t • h) = f z + t • g) : fderiv ℝ f z h = g := by
  have hd' : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • h) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  exact (hd'.comp_hasDerivAt 0 (line z h)).unique ((line (f z) g).congr_of_eventuallyEq e)

/-- Computing the symbol on a direction using the operator's affine dependence. -/
theorem linPrincipal_of_affine
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {op : X × State n E → G} {z} (hd : DifferentiableAt ℝ op z)
    (H : Hess n E) (g : G)
    (e : ∀ᶠ t : ℝ in 𝓝 0, op (z + (0, 0, 0, t • H)) = op z + t • g) :
    linPrincipal op z H = g := by
  rw [linPrincipal_apply]
  refine of_line hd g ?_
  simpa only [Prod.smul_mk, smul_zero] using e

end

end Reg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
