module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Jet

/-!
# Gauging the tangent station

See Aj1. This file sets up the basic problem data: an operator `F` on
first jets of radius as a function of time and angle, describing
outflow, and its linearization at the reference null graph `Γ`.
The latter is governed by the generator field `(1,B)` and a scalar
`a` (instantaneous transverse expansion rate with radius as
transverse coordinate). The goal `Gauge` is a periodic normalization
(radius = Γ − Ls − Ds²) with two key properties:

* The adjusted rate is everywhere nonpositive, strictly negative
  except at the pin.
* The constant positive levels (pre surfaces) are strictly outflow
  for all sufficiently small levels, with at least quadratic margin.

This is used not just for a gate as in Aj1, but also in the
construction of the perturbed null graph.

Besides sphere dynamics, the key hypothesis is `HasRibbon`, our form
of the saddle-node hypothesis. We state it in terms of a ribbon of
jets and their return; see below for motivation/compatibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Function Set
open scoped ContDiff Topology

local notation "X" => ℝ × V 3
local notation "Y" => ℝ × (X →L[ℝ] ℝ)

/-- Outflow residual evaluated on a radial graph.
Only used at unit angles. The desired strict sign is negative. -/
def res (F : X × Y → ℝ) (g : X → ℝ) (q : X) : ℝ :=
  F (q, g q, fderiv ℝ g q)

/-- Reparametrizing radial position. -/
def sheet (Γ L D : X → ℝ) (s : ℝ) (q : X) : ℝ :=
  Γ q - s * L q - s ^ 2 * D q

/-- Transverse rate in normalization `L`. -/
def rate (B : X → V 3) (a L : X → ℝ) (q : X) : ℝ :=
  a q - fderiv ℝ L q (1, B q) / L q

/-- Operator and linearization assumptions. -/
structure Linearization (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ) (B : X → V 3) (a : X → ℝ) :
    Prop where
  period : ∀ q y, F (q + (P, 0), y) = F (q, y)
  Γ_period : Periodic Γ (P, 0)
  cd (q : X) (hq : rad q.2 = 1) : ContDiffAt ℝ 2 F (q, Γ q, fderiv ℝ Γ q)
  Γ_cd : ContDiff ℝ 3 Γ
  zero (q : X) (hq : rad q.2 = 1) : res F Γ q = 0
  lin (q : X) (hq : rad q.2 = 1) (r : ℝ) (j : X →L[ℝ] ℝ) :
    fderiv ℝ F (q, Γ q, fderiv ℝ Γ q) (0, r, j) = j (1, B q) - a q * r

/-- Gauge conclusions. -/
structure Gauge (n : ℕ) (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ)
    (B : X → V 3) (a : X → ℝ) (pin : ℝ → V 3) (L D : X → ℝ) : Prop where
  L_cd : ContDiff ℝ n L
  D_cd : ContDiff ℝ n D
  L_period : Periodic L (P, 0)
  D_period : Periodic D (P, 0)
  pos (q : X) : 0 < L q
  neg (q : X) (hq : rad q.2 = 1) (off : q.2 ≠ pin q.1) : rate B a L q < 0
  zero (t : ℝ) : rate B a L (t, pin t) = 0
  upper : ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : X, rad q.2 = 1 →
    res F (sheet Γ L D s) q ≤ c * s ^ 2

/-- Projecting to the sphere. -/
def proj (q : X) : X := (q.1, angle q.2)

/-- Intrinsic residual of a family, by radial extension from the sphere. -/
def ribbonRes (F : X × Y → ℝ) (G : ℝ × X → ℝ) (p : ℝ × X) : ℝ :=
  res F (fun q => G (p.1, q)) (proj p.2)

/-!
### Compatibility of the ribbon hypothesis with Ac1.1

Here is why this is an available station input. Shoot a curve of rays
through the pin, parametrized initially by `s`, with expansion-time
return through two jets

`s ↦ s − (c/2) s²`,  `c > 0`,

in the pre orientation. Ac1.1 gives this from the center curve of the
saddle-node; it is a statement solely about its two-jet and the
two-jet of the ray return. The initial curve here can be a smooth one
realizing that two-jet. Thus `G` below does not require any
high-regularity center manifold.

Write `(x_s(t), r_s(t), p_s(t))` for the resulting angle-radius
trajectory and angle covector. We use slope convention for `p`, so
normalized contact is `−dr + p dx` (pre displacements pair positively).
We only need this family as a germ along `s = 0`: at every time
there is a neighborhood in `s,t` on which we can follow the ray.
The seam return relation then propagates in two jets to all `t` by
periodicity.

Define `G(s,t,x)` as `Γ(t,x)` plus the correction, suppressing time,

`r_s − Γ(x_s) + (p_s − d_sphere Γ(x_s)) · (x − x_s)`,

where we extend sphere covectors by zero radially. This matches
`(r_s, p_s)` in value and sphere derivative at `x_s`. At `s=0`
the correction vanishes since the pin lies in the lift of `Γ`.
The two-jet return propagates to `G`, giving the identities in
`Ribbon`. Transversality `ps G < 0` at the pin is positive contact
pairing of the transported center vector. Indeed, differentiating
`G(s,t,x_s) = r_s` in `s` gives

`−ps G = −∂s r_s + p_s · ∂s x_s`.

Finally the residual and its first derivatives vanish at the ray.
In local angular coordinates write `F = j_time + R(t,x,r,p)`,
`p = j_angle`. The characteristic equations are

`x' = R_p`, `r' = p x' − R`, `p' = − R_x − R_r p`.

Taking a time derivative of `G(s,t,x_s) = r_s` thus gives
`F = 0` there, and similarly differentiating angular gradient
matching in time gives `G_tx + G_xx x' = p'`, i.e. that the angular
gradient of the residual vanishes there. Its time derivative then
vanishes too. In `Ribbon` we package this by evaluating the
spherically extended residual jet at `y s := (t, x_s(t))`.

For the regularity here, take station graphs with at least n+3
derivatives, metrics sufficiently smooth to have C^(n+2) ray
flows.
-/

/-- Ribbon expressing tangency and the saddle-node sign at the pin.
See compatibility argument above. -/
structure Ribbon (n : ℕ) (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ)
    (pin : ℝ → V 3) (G : ℝ × X → ℝ) (c : ℝ) : Prop where
  cd (q : X) : ContDiffAt ℝ (n + 2) G (0, q)
  base (q : X) : G (0, q) = Γ q
  stationary (t : ℝ) : ∃ y : ℝ → X, y 0 = (t, pin t) ∧
    ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ y s ∧ jetc (ribbonRes F G) (s, y s) = 0
  transverse (t : ℝ) : ps G (0, t, pin t) < 0
  loop (q : X) : ps G (0, q + (P, 0)) = ps G (0, q)
  jump (q : X) : ps (ps G) (0, q + (P, 0)) = ps (ps G) (0, q) - c * ps G (0, q)
  pos : 0 < c

/-- Our local saddle-node hypothesis. -/
def HasRibbon (n : ℕ) (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ) (pin : ℝ → V 3) : Prop :=
  ∃ G c, Ribbon n P F Γ pin G c

variable {n : ℕ} {P : ℝ} {F : X × Y → ℝ} {Γ : X → ℝ}
  {B : X → V 3} {a : X → ℝ} {pin : ℝ → V 3} {L D : X → ℝ} {q : X}

lemma proj_mem (q : X) : rad (proj q).2 = 1 := rad_angle _

lemma proj_eq (hq : rad q.2 = 1) : proj q = q := Prod.ext rfl (angle_eq hq)

lemma cd_proj {m : ℕ∞ω} (hq : rad q.2 = 1) : ContDiffAt ℝ m proj q :=
  contDiffAt_fst.prodMk ((contDiffAt_angle
    (rad_pos_iff.mp (hq.symm ▸ zero_lt_one))).comp q contDiffAt_snd)

/-! ### Periodic cylinder -/

/-- Closed fundamental cylinder. -/
def cycle (P : ℝ) : Set X := Icc 0 P ×ˢ {x | rad x = 1}

lemma compact_cycle (P : ℝ) : IsCompact (cycle P) := isCompact_Icc.prod (isCompact_rad_eq 1)

lemma shift_cycle (hP : 0 < P) (hq : rad q.2 = 1) :
    ∃ k : ℤ, q + k • (P, (0 : V 3)) ∈ cycle P := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hP q.1 0
  have ht : q.1 + k • P ∈ Ico 0 P := by simpa only [zero_add] using hk
  refine ⟨k, Ico_subset_Icc_self ht, ?_⟩
  change rad (q.2 + k • (0 : V 3)) = 1
  rwa [smul_zero, add_zero]

lemma cycle_all (hP : 0 < P) {M : X → Prop} (hp : Periodic M (P, 0))
    (h : ∀ q ∈ cycle P, M q) (q : X) (hq : rad q.2 = 1) : M q := by
  obtain ⟨k, hk⟩ := shift_cycle hP hq
  exact (hp.zsmul k q).mp (h _ hk)

lemma cycle_eventually (hP : 0 < P) {E : Type*} [TopologicalSpace E]
    {x : E} {M : E → X → Prop} (hp : ∀ z, Periodic (M z) (P, 0))
    (h : ∀ q : X, rad q.2 = 1 → ∀ᶠ z in 𝓝 (x, q), rad z.2.2 = 1 → M z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ q : X, rad q.2 = 1 → M y q := by
  have near : ∀ᶠ y in 𝓝 x, ∀ q ∈ cycle P, rad q.2 = 1 → M y q :=
    (compact_cycle P).eventually_forall_of_forall_eventually (fun q hq => h q hq.2)
  exact near.mono fun y hy => cycle_all hP (hp y) (fun q hq => hy q hq hq.2)

lemma period_df {f : X → ℝ} (hp : Periodic f (P, 0)) :
    Periodic (fderiv ℝ f) (P, 0) := fun q => by
  rw [← fderiv_comp_add_right, hp.funext]

lemma period_sheet (hp : Periodic Γ (P, 0)) (hl : Periodic L (P, 0))
    (hd : Periodic D (P, 0)) (s : ℝ) : Periodic (sheet Γ L D s) (P, 0) := fun q => by
  rw [sheet, sheet, hp q, hl q, hd q]

lemma sheet_zero (Γ L D : X → ℝ) : sheet Γ L D 0 = Γ := by
  funext q
  simp [sheet]

lemma cd_sheet {m : ℕ∞ω} (cg : ContDiff ℝ m Γ) (cl : ContDiff ℝ m L) (cd : ContDiff ℝ m D) :
    ContDiff ℝ m (fun p : ℝ × X => sheet Γ L D p.1 p.2) :=
  ((cg.comp contDiff_snd).sub (contDiff_fst.mul (cl.comp contDiff_snd))).sub
    ((contDiff_fst.pow 2).mul (cd.comp contDiff_snd))

lemma cd_sheet_fixed {m : ℕ∞ω} (cg : ContDiff ℝ m Γ)
    (cl : ContDiff ℝ m L) (cd : ContDiff ℝ m D) (s : ℝ) :
    ContDiff ℝ m (sheet Γ L D s) :=
  (cg.sub (contDiff_const.mul cl)).sub (contDiff_const.mul cd)

lemma period_res (period : ∀ q y, F (q + (P, 0), y) = F (q, y))
    {g : X → ℝ} (hp : Periodic g (P, 0)) : Periodic (res F g) (P, 0) := fun q => by
  rw [res, res, period, hp q, period_df hp q]

lemma period_rate (hp : Periodic a (P, 0)) (hb : Periodic B (P, 0))
    (hl : Periodic L (P, 0)) : Periodic (rate B a L) (P, 0) := fun q => by
  rw [rate, rate, hp q, hb q, hl q, period_df hl q]

lemma cd_rate {m : ℕ∞ω} (ca : ContDiffAt ℝ m a q) (cb : ContDiffAt ℝ m B q)
    (cl : ContDiffAt ℝ (m + 1) L q) (pos : 0 < L q) :
    ContDiffAt ℝ m (rate B a L) q :=
  ca.sub (((cl.fderiv_right le_rfl).clm_apply (contDiffAt_const.prodMk cb)).div
    (cl.of_le le_self_add) pos.ne')

lemma Gauge.nonpos (g : Gauge n P F Γ B a pin L D) (q : X) (hq : rad q.2 = 1) :
    rate B a L q ≤ 0 := by
  by_cases off : q.2 = pin q.1
  · have eq : (q.1, pin q.1) = q := Prod.ext rfl off.symm
    exact eq ▸ (g.zero q.1).le
  · exact (g.neg q hq off).le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj
