module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Travel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# Comparing second jets across the shift

We keep exact track of a TT Hessian term as in Mn2.3. Recall
the displacement in R-scaled coordinates has size r, derivative
cost r q and second derivative cost r M; these have to be used
together with gains in the pulses themselves near the glint directions.

This comparison also verifies the shape of the new fields. We
apply it further to the gauge and to the terms assigned to a site
in the residual before macro termination.

* `Duet`: both quantities estimated through jets; cost of their
  difference.
* `scraped` derivatives: remove pure rank, Jacobian/Hessian in
  cylindrical scaling.
* Compare for old and new pulses. Also make the quill estimates
  on new pulses with ordinary TT rank terms.
* `Bridge`: passing from old to new in an equation term, except
  principal part. Comes in two versions, shifted and not shifted
  (for coarse shell).
* Including lag estimates, we achieve gauge comparison and reduce
  the residual payment to that for the difference of the two
  ranks acting in their respective principal coefficients.
* The principal cancellation in frame slots.
* Conclusion of the delayed-array estimates assuming delay potentials.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg Filter
open SmoothBranching.Cyl hiding back
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology ContDiff

sb_fix_matrix

local macro:max "H" : term => `(Ten ℝ)
local macro:max "X" : term => `(V 4)

open SmoothBranching.WJ Matrix

/-! ## Estimating comparisons -/

variable [Zoom]

/-- A comparison at scale l, with jets including nil parameters.
First function is old data; second is new data. Both have size A,
and they differ by B. -/
structure Duet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Hy X) (l A B : Hy ℝ) (u v : Hy (Nil E)) : Prop where
  old : AtScale poly x l A u
  now : AtScale poly x l A v
  diff : AtScale poly x l B (fun t y => v t y - u t y)

namespace Duet

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : Hy X} {l A B C D : Hy ℝ}
  {u v u' v' : Hy (Nil E)}

lemma same (h : AtScale poly x l A u) : Duet x l A 0 u u :=
  ⟨h, h, by simp only [sub_self]; exact Joint.zero⟩

lemma of_old (hu : AtScale poly x l A u)
    (hd : AtScale poly x l B (fun t y => v t y - u t y)) (hb : B ≲[poly] A) :
    Duet x l A B u v :=
  ⟨hu, by simpa only [sub_add_cancel] using (hd.mono hb).add hu, hd⟩

lemma mono (h : Duet x l A B u v) (he : A ≲[poly] C ∧ B ≲[poly] D) :
    Duet x l C D u v :=
  ⟨h.old.mono he.1, h.now.mono he.1, h.diff.mono he.2⟩

lemma narrow (h : Duet x l A B u v) (m : Meter poly x l) {c : Hy ℝ} (hc : c ≲[poly] l) :
    Duet x c A B u v :=
  ⟨m.narrow h.old hc, m.narrow h.now hc, m.narrow h.diff hc⟩

lemma transport (h : Duet x l A B u v)
    (e : Here x (fun t y => u' t y = u t y ∧ v' t y = v t y)) :
    Duet x l A B u' v' :=
  ⟨h.old.transport (e.imp fun _ _ => And.left), h.now.transport (e.imp fun _ _ => And.right),
   h.diff.transport (e.imp fun _ _ g => by rw [g.1, g.2])⟩

lemma trans (h : Duet x l A B u v) (g : Duet x l A B v v') :
    Duet x l A B u v' :=
  ⟨h.old, g.now, by simpa only [sub_add_sub_cancel] using g.diff.add h.diff⟩

lemma symm (h : Duet x l A B u v) : Duet x l A B v u :=
  ⟨h.now, h.old, by simpa only [neg_sub] using h.diff.neg⟩

lemma alter (h : Duet x l A B u v) (hd : AtScale poly x l C (fun t y => v' t y - v t y))
    {D' : Hy ℝ} (g : A ≲[poly] D ∧ B ≲[poly] D' ∧ C ≲[poly] D' ∧ C ≲[poly] D) :
    Duet x l D D' u v' :=
  (h.mono ⟨g.1, g.2.1⟩).trans
    ((of_old (h.now.mono g.1) hd g.2.2.2).mono ⟨.refl _, g.2.2.1⟩)

lemma add_now (h : Duet x l A B u v) (hd : AtScale poly x l C v')
    {D' : Hy ℝ} (g : A ≲[poly] D ∧ B ≲[poly] D' ∧ C ≲[poly] D' ∧ C ≲[poly] D) :
    Duet x l D D' u (fun t y => v t y + v' t y) :=
  h.alter (by simpa only [add_sub_cancel_left]) g

lemma map (h : Duet x l A B u v) (L : E →L[ℝ] F) :
    Duet x l A B (fun t y => L (u t y)) (fun t y => L (v t y)) :=
  ⟨h.old.map L, h.now.map L, by simpa only [map_sub] using h.diff.map L⟩

lemma prod {w z : Hy (Nil F)} (h : Duet x l A B u v) (g : Duet x l A B w z) :
    Duet x l A B (fun t y => (u t y, w t y)) (fun t y => (v t y, z t y)) :=
  ⟨h.old.prodMk g.old, h.now.prodMk g.now, h.diff.prodMk g.diff⟩

lemma add (h : Duet x l A B u v) (g : Duet x l A B u' v') :
    Duet x l A B (fun t y => u t y + u' t y) (fun t y => v t y + v' t y) :=
  ⟨h.old.add g.old, h.now.add g.now,
    (h.diff.add g.diff).transport (Here.all fun _ _ => add_sub_add_comm ..)⟩

lemma add' (h : Duet x l A B u v) (g : Duet x l C D u' v') :
    Duet x l (|A|+|C|) (|B|+|D|) (fun t y => u t y + u' t y) (fun t y => v t y + v' t y) :=
  (h.mono (by ugrow [])).add (g.mono (by ugrow []))

variable {ι : Type} [Fintype ι]

lemma pi {u v : Hy (Nil (ι → E))}
    (h : ∀ i, Duet x l A B (fun t y => u t y i) (fun t y => v t y i)) :
    Duet x l A B u v :=
  ⟨.pi fun i => (h i).old, .pi fun i => (h i).now, .pi fun i => (h i).diff⟩

lemma apply {u v : Hy (Nil (ι → E))} (h : Duet x l A B u v) (i : ι) :
    Duet x l A B (fun t y => u t y i) (fun t y => v t y i) :=
  ⟨h.old.apply i, h.now.apply i, h.diff.apply i⟩

lemma sum {u v : Hy (ι → Nil E)} (h : ∀ i, Duet x l A B (u i) (v i)) :
    Duet x l A B (fun t y => ∑i, u i t y) (fun t y => ∑i, v i t y) :=
  ⟨.sum (fun i _ => (h i).old), .sum (fun i _ => (h i).now),
    by simp only [← Finset.sum_sub_distrib]; exact .sum (fun i _ => (h i).diff)⟩

lemma act {p q : Hy (Nil (E →L[ℝ] F))}
    (h : Duet x l A B p q) (g : Duet x l C D u v) :
    Duet x l (A * C) (|B * C|+|A * D|) (fun t y => p t y (u t y)) (fun t y => q t y (v t y)) := by
  refine ⟨h.old.act g.old, h.now.act g.now, ?_⟩
  apply (((h.diff.act g.now).mono (by ugrow [])).add
    ((h.old.act g.diff).mono (by ugrow []))).transport
  exact Here.all fun _ _ => by rw [_root_.sub_apply, map_sub, sub_add_sub_cancel]

lemma smul {p q : Hy (Nil ℝ)} (h : Duet x l A B p q) (g : Duet x l C D u v) :
    Duet x l (A * C) (|B * C|+|A * D|) (fun t y => p t y • u t y) (fun t y => q t y • v t y) :=
  (h.map (ContinuousLinearMap.lsmul ℝ ℝ)).act g

lemma mv {n m : ℕ} {p q : Hy (Nil (Mat n m))} {u v : Hy (Nil (V m))}
    (h : Duet x l A B p q) (g : Duet x l C D u v) :
    Duet x l (A * C) (|B * C|+|A * D|) (fun t y => p t y *ᵥ u t y) (fun t y => q t y *ᵥ v t y) :=
  (h.map mulVecB).act g

protected lemma hit {p q : Hy (Nil X)} {u v : Hy (Nil (Fin 4 → E))}
    (h : Duet x l A B p q) (g : Duet x l C D u v) :
    Duet x l (A * C) (|B * C|+|A * D|) (fun t y => hit (p t y) (u t y)) (fun t y => hit (q t y) (v t y)) :=
  .sum fun i => (h.apply i).smul (g.apply i)

end Duet

/-! ## Exact residues -/

/-- Package a covector and frame-action to write the principal terms. -/
structure Bow where
  cov : X
  mat : Mat 10 10

omit [Zoom] in
section

abbrev Bow.first (b : Bow) (v : H) := quill b.cov (b.mat *ᵥ v)
abbrev Bow.second (b : Bow) (v : H) := double b.cov (b.mat *ᵥ v)

/-- Two derivatives minus principal. -/
def scraped (f : Fabric) (x : X) (b : Bow) (u v : H) :=
  (slope f x - b.first u, bend f x - b.second v)

/-- Expected value per shuttle pull. -/
def scrap (q : Shuttle) (h : Half) (c e f : Fabric) (z : X) :=
  (q.first (f z) (husk h c f z),
   q.second (f z) (row f z) (husk₂ h e f z))

variable {f g : Fabric} {x : X}

lemma scraped_congr (h : f =ᶠ[𝓝 x] g) (b : Bow) (u v : H) :
    scraped f x b u v = scraped g x b u v := by
  rw [scraped, scraped, slope_congr h, bend_congr h]

lemma scraped_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (ξ : X) (a b : Mat 10 10) (u v : H) :
    scraped (fun y => f y + g y) x ⟨ξ, a + b⟩ u v =
      scraped f x ⟨ξ, a⟩ u v + scraped g x ⟨ξ, b⟩ u v := by
  rw [scraped, scraped, scraped, slope_add hf hg, bend_add hf hg, Prod.mk_add_mk,
    ←add_sub_add_comm, ←add_sub_add_comm]
  simp only [Bow.first, Bow.second, add_mulVec]
  congr 2
  · funext i; exact smul_add ..
  · funext i j; exact smul_add ..

lemma scraped_eq {τ : X → X} {p : X → Mat 10 10}
    (ht : ContDiffAt ℝ 2 τ x) (hp : ContDiffAt ℝ 2 p x)
    (hf : ContDiffAt ℝ 2 f (τ x)) (hz : 0 < ρ (τ x))
    (h : Half) (c e : Fabric) :
    scraped (fun y => p y *ᵥ f (τ y)) x ⟨slope (fun y => s h (τ y)) x, p x⟩
        (tip h c (τ x)) (tip h e (τ x)) =
      scrap (shuttle τ p x) h c e f (τ x) :=
  Prod.ext (Shuttle.slope_split ht hp hf hz h c) (Shuttle.bend_split ht hp hf hz h e)

end

variable [Depth] [Bench]

/-- The original reed and frame. -/
def plain : Hy (Kit → Lift → Half → X → Bow) :=
  fun d i h y => ⟨reed d i h y, project d i y⟩

/-- New reed and corrected frame. -/
def played : Hy (Kit → Lift → Half → Fabric → X → Bow) :=
  fun d i h f y => ⟨reedNew d i h f y, project d i y + post d i h f y⟩

/-- L of Mn2. -/
def loss : Hy (Kit → Lift → X → ℝ) :=
  fun d i x => glint d i x + crossing d i x

variable {d : Hy Kit} {k : Hy Keys} {s : Hy Suite} {K : Hy Kiln} {v : Hy (Nil H)}
  {i : Hy Lift} {h : Hy Half} {x : Hy X}

local macro:max "music" : term => `(answer (relay d s K) v)
local macro:max "pot" : term => `((fun t => K (v t) i h))

local macro:max "R₀" : term => `(age d i x)
local macro:max "d₀" : term => `(thin d i x)
local macro:max "eₓ" : term => `(aspect d i x)
local macro:max "q₀" : term => `(glint d i x)
local macro:max "M₀" : term => `(cost d i x)
local macro:max "w₀" : term => `(nibWidth d i x)
local macro:max "V₀" : term => `(volume d i x)
local macro:max "J₀" : term => `(AtScale poly x d₀)

local macro:max "χ" : term => `(fun t => slip d i h (pot t))
local macro:max "τ" : term => `(fun t => replay d i h (pot t))
local macro:max "y₁" : term => `(τ 0 x)
local macro:max "f₀" : term => `(original d s i)
local macro:max "f₁" : term => `(rough h f₀)
variable [Early] [Slow] [Brief]

local macro:max "L₀" : term => `(loss d i x)
local macro:max "bₛ" : term => `(plain d i h)
local macro:max "b₀" : term => `(fun t y => bₛ (τ t y))
local macro:max "b₁" : term => `(fun t => played d i h (pot t))
local macro:max "a₁" : term => `(fun t y => tip h (nib f₀) (χ t y))
local macro:max "a₂" : term => `(fun t y => tip h (nib₂ f₀) (χ t y))
local macro:max "D₀" : term => `(Duet x d₀)

namespace Stand

variable (p : Stand d k s K v i x)
include p

/-- The rates needed in this comparison. -/
lemma fares :
    Ev (0 < r ∧ r ≤ d₀ ∧ d₀ ≤ R₀ ∧ eₓ = d₀ / R₀ ∧ 1 ≤ q₀ ∧
      q₀ ≤ L₀ ∧ q₀ ^ 2 ≤ M₀ ∧ 0 < w₀ ∧ V₀=√b * r / R₀) ∧
    R₀ ≲[subp] 1 ∧ eₓ * L₀ ≲ 1 ∧ eₓ * M₀ ≲ q₀ ∧
    eₓ ≲ w₀ ^ 2 ∧ q₀ * w₀ ^ 2 ≲ 1 ∧ M₀ * w₀ ^ 2 ≲ L₀ := by
  unfold loss volume
  ugrow [p.rates, p.cost_rate p.venue, p.nib_tick]

lemma pays_loss [PairAPI] [Deep] : L₀ ≲[poly] charge d i x := by
  unfold loss; ugrow [p.fares, p.charge_eq, p.cost_rate p.venue, p.charge_cross]

end Stand

/-- Verify a comparison of rates at a Stand. -/
scoped macro "fares_at " p:term:max : tactic =>
  `(tactic| ugrow [($p).fares,subp_poly,b_tick])

/-! ## Evaluating the synthetic fields -/

-- Extract axial gain for row f₀ using cinder and jump.

lemma Choir.row_size (c : Choir d k s) (hw : weak = false) (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Solo subp (V₀ * w₀ ^ 2 / d₀) d₀ (row f₀) (back d i x) := by
  have a := (c.stable hw p hc).joint
  have n : Ev (R₀ ≠ 0) := by ugrow [p.rates]
  have b := (c.jump_jet hw p hc).joint
  refine (Joint.pi (w := fun _ => row f₀) fun j => ?_).solo
  apply ((b.pd p.thin_nz j).add
    (((a.pd n j).narrow n (by ugrow [p.rates])).mono (by ugrow [p.rates, p.nib_tick]))).transport
  near_here [a.diff_here n, b.diff_here p.thin_nz]
  intro _ t y h₁ h₂
  rw [←pd_fun_add h₂ h₁]
  simp only [jump, cinder, sub_add_cancel]

section
variable [Deep]
namespace Active

variable (p : Active d k s K v i h x)
include p

lemma raw_jet : J₀ V₀ (fun t y => f₀ (χ t y)) :=
  p.read_raw.mono_budget subp_poly

lemma raw_row : J₀ (V₀ * w₀ ^ 2 / d₀) (fun t y => row f₀ (χ t y)) :=
  ((p.slip_read (p.row_size p.hw p.there.toSight p.across)).mono_budget subp_poly).mono
    (by ugrow [p.width_kept, p.there.volume_eq, p.thickness, subp_poly])

lemma rough_row : J₀ (V₀ * w₀ ^ 2 / d₀) (fun t y => row f₁ (χ t y)) :=
  .pi fun j =>
    ((p.slip_read ((p.rough_size p.hw p.there.toSight p.across).pd p.there.thin_nz j)).mono_budget
      subp_poly).mono (by ugrow [p.width_kept, p.there.volume_eq, p.thickness, subp_poly])

lemma nib_jet : J₀ (V₀ * w₀ ^ 2 / d₀) (fun t y => nib f₀ (χ t y)) :=
  p.raw_row.apply 0

lemma nib₂_jet : J₀ (V₀ * w₀ ^ 2 / d₀ ^ 2) (fun t y => nib₂ f₀ (χ t y)) :=
  ((p.slip_read (((p.row_size p.hw p.there.toSight p.across).joint.apply 0).pd
    p.there.thin_nz 0).solo).mono_budget subp_poly).mono
      (by ugrow [p.width_kept, p.there.volume_eq, p.thickness, subp_poly])

omit [Deep] in
lemma sky_tt : J₀ 1 (fun _ y => tt (sky d i h y)) :=
  p.regular_poly (((p.solo_sky p.cone).joint.then_left (tt_all (sky_unit p.cone))).solo)

omit [Deep] in
lemma tip_jet {A : Hy ℝ} {c : Hy Fabric}
    (hc : J₀ A (fun t y => c (χ t y))) :
    J₀ A (fun t y => tip h c (χ t y)) :=
  ((p.sky_tt.mv hc).mono (by ugrow [])).transport
    (Here.all fun _ _ => by simp only [tip, slip_set, bearing_setS, sky])

lemma first_tip : J₀ (V₀ * w₀ ^ 2 / d₀) a₁ := p.tip_jet p.nib_jet
lemma second_tip : J₀ (V₀ * w₀ ^ 2 / d₀ ^ 2) a₂ := p.tip_jet p.nib₂_jet

omit [Deep] in
lemma second_tip_tt :
    Here x (fun t y => TT (sky d i h y) (a₂ t y)) := by
  have g : Here x (fun _ y => sky d i h y ⬝ᵥ sky d i h y = 1) :=
    p.conic p.cone fun _ _ => sky_dot
  near_here [g]
  intro _ t y e
  simp only [tip, slip_set, bearing_setS]; exact tt_TT e _

lemma raw_ink :
    Ink subp r h (volume d i y₁) (nib f₀) (nib₂ f₀) f₀ (back d i y₁) :=
  p.ink p.hw p.there.toSight p.across

lemma part_ink :
    Ink subp r h (volume d i y₁) (nib f₀) (nib₂ f₀) f₁ (back d i y₁) :=
  p.rough_ink p.hw p.there.toSight p.across

lemma husks {f : Hy Fabric}
    (hf : Ink subp r h (volume d i y₁) (nib f₀) (nib₂ f₀) f (back d i y₁)) :
    J₀ (V₀ / R₀) (fun t y => husk h (nib f₀) f (χ t y)) ∧
    J₀ (V₀ / (R₀ * d₀)) (fun t y => husk₂ h (nib₂ f₀) f (χ t y)) :=
  ⟨((p.slip_read (hf.first.small r_pos)).mono
    (by ugrow [p.there.volume_eq, p.there.compared])).mono_budget subp_poly,
  ((p.slip_read (hf.second.small r_pos)).mono
    (by ugrow [p.there.volume_eq, p.there.compared, p.thickness])).mono_budget subp_poly⟩

end Active

/-! ## The three shuttles -/

local macro:max "s₀" : term => `(fun t y => standard d i (τ t y))
local macro:max "s₁" : term => `(fun t => shuttle (χ t) (project d i))
local macro:max "s₂" : term => `(fun t => shuttle (χ t) (post d i h (pot t)))

namespace Active

variable (p : Active d k s K v i h x)
include p

-- Regular data replayed there compared to here

lemma regular_duet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Hy ℝ} {f : Hy (X → E)}
    (hf : ∀ y : Hy X, Next d i x (r * R₀) y→Solo subp A (age d i y * rad y) f y) :
    D₀ A (r * A) (fun t y => f (τ t y)) (fun _ => f) :=

  .of_old
    (p.replay_pull subp_poly (p.there.regular_poly (hf _ p.there)))
    (p.lag fun y n => (hf y n).joint.mono_budget subp_poly)
    (by ugrow [r_poly])

lemma compare_mat :
    D₀ 1 r (fun t y => (s₀ t y).P) (fun t y => (s₁ t y).P) :=
  (p.regular_duet fun _ n => n.solo_project).mono (by ugrow [])

lemma compare_der :
    D₀ (1 / R₀) (r * (1 / R₀)) (fun t y => (s₀ t y).P') (fun t y => (s₁ t y).P') :=
  p.regular_duet fun _ n => ((n.ageMeter.slope n.solo_project.joint).mono (by ugrow [n.compared])).solo

lemma compare_sec :
    D₀ (1 / R₀ ^ 2) (r * (1 / R₀ ^ 2)) (fun t y => (s₀ t y).P'') (fun t y => (s₁ t y).P'') :=
  p.regular_duet fun _ n => ((n.ageMeter.bend n.solo_project.joint).mono (by ugrow [n.compared])).solo

lemma compare_jac :
    D₀ 1 (r * q₀) (fun t y => (s₀ t y).J) (fun t y => (s₁ t y).J) :=
  (p.regular_duet (A := 1) fun _ n => ((n.ageMeter.slope n.solo_back.joint).mono (by ugrow [])).solo).alter
    p.slip_compare.1 (by fares_at p)

lemma compare_curve :
    D₀ ((1 + r * M₀) / R₀) (r * M₀ / R₀) (fun t y => (s₀ t y).K) (fun t y => (s₁ t y).K) :=
  (p.regular_duet (A := 1 / R₀) fun _ n =>
    ((n.ageMeter.bend n.solo_back.joint).mono (by ugrow [n.compared])).solo).alter
    p.slip_compare.2 (by fares_at p)

lemma post_flies :
    Flying poly x d₀ ((1 + r * M₀) / R₀) (r * q₀) (r * M₀ / R₀) (r * M₀ / (R₀ * d₀)) s₂ :=
  ⟨p.compare_jac.now, p.compare_curve.now, p.post_fine.jet,
    p.post_fine.slope.mono (by ugrow [p.fare_rate]),
    p.post_fine.bend.mono (by ugrow [p.fare_rate])⟩

end Active

/-! ## Comparing the scraps -/

local macro:max "o₀" : term => `(fun t y => scrap (s₀ t y) h (nib f₀) (nib₂ f₀) f₀ (χ t y))
local macro:max "o₁" : term => `(fun t y => scrap (s₁ t y) h (nib f₀) (nib₂ f₀) f₀ (χ t y))
local macro:max "o₂" : term => `(fun t y => scrap (s₂ t y) h (nib f₀) (nib₂ f₀) f₁ (χ t y))

namespace Active
open SmoothBranching.Extensions

variable (p : Active d k s K v i h x)
include p

lemma scrap_first :
    D₀ (V₀ / R₀) (V₀ * r * L₀ / R₀) (fun t y => (o₀ t y).1) (fun t y => (o₁ t y).1) :=
  .pi fun j =>
    (((p.compare_der.apply j).mv (.same p.raw_jet)).add'
     (p.compare_mat.mv ((p.compare_jac.apply j).hit (.same (p.husks p.raw_ink).1)))).mono (by fares_at p)

lemma post_first :
    J₀ (V₀ * r * L₀ / R₀) (fun t y => (o₂ t y).1) :=
  (p.post_flies.first p.read_rough (p.husks p.part_ink).1).mono (by fares_at p)

lemma post_second :
    J₀ (V₀ * r * L₀ / (R₀ * d₀)) (fun t y => (o₂ t y).2) :=
  (p.post_flies.second p.read_rough p.rough_row (p.husks p.part_ink).2).mono (by fares_at p)

lemma scrap_second :
    D₀ (V₀ / (R₀ * d₀)) (V₀ * r * L₀ / (R₀ * d₀)) (fun t y => (o₀ t y).2) (fun t y => (o₁ t y).2) := by
  refine Duet.pi fun j => Duet.pi fun k => ?_
  have pair (j k) := (p.compare_der.apply k).mv ((p.compare_jac.apply j).hit (.same p.raw_row))
  have curve := ((p.compare_curve.apply j).apply k).hit (.same p.raw_row)
  have direct := (p.compare_jac.apply k).hit
    ((p.compare_jac.apply j).hit (.same (p.husks p.raw_ink).2))
  have cross (j k) := (pair j k).mono (C := V₀ / (R₀ * d₀)) (D := V₀ * r * L₀ / (R₀ * d₀)) (by fares_at p)
  have bend := Duet.add (curve.mono (C := V₀ / (R₀ * d₀)) (D := V₀ * r * L₀ / (R₀ * d₀)) (by fares_at p))
    (direct.mono (by fares_at p))
  exact (((((p.compare_sec.apply j).apply k).mv (.same p.raw_jet)).mono (by fares_at p)).add
    (cross j k)).add ((cross k j).add ((p.compare_mat.mv bend).mono (by fares_at p)))

-- Local data at replay

lemma there_facts :
    Here x (fun t y =>
      ContDiffAt ℝ 2 (back d i) (τ t y) ∧
      ContDiffAt ℝ 2 (project d i) (τ t y) ∧
      ContDiffAt ℝ 2 f₀ (χ t y) ∧ ContDiffAt ℝ 2 f₁ (χ t y) ∧
      0 < ρ (χ t y) ∧ s.h i =ᶠ[𝓝 (τ t y)] carry d i f₀) := by
  have g : Here y₁ (fun _ y =>
      ContDiffAt ℝ 2 (back d i) y ∧
      ContDiffAt ℝ 2 (project d i) y ∧
      ContDiffAt ℝ 2 f₀ (back d i y) ∧ ContDiffAt ℝ 2 f₁ (back d i y) ∧
      0 < ρ (back d i y) ∧ s.h i =ᶠ[𝓝 y] carry d i f₀) := by
    filter_upwards [p.there.local_carry_cd p.raw_ink.size, p.there.local_carry_cd p.part_ink.size,
      p.there.eventually_cone p.across, p.there.eventually_carried (s.h i)]
      with _ a b c e
    filter_upwards [continuous_snd.continuousAt.eventually
      (a.and (b.and (c.and e.eventuallyEq_nhds)))] with y ⟨a, b, c, e⟩
      using ⟨a.1, a.2.1, a.2.2, b.2.2, c.pos, e⟩
  near_here [p.there_nhds g, p.there_back]
  intro _ t y g e
  rwa [←e]

lemma old_eq :
    Here x (fun t y => scraped (s.h i) (τ t y) (b₀ t y) (a₁ t y) (a₂ t y) = o₀ t y) := by
  near_here [p.there_facts, p.there_back]
  rintro _ t y ⟨a, b, c, _, g, e⟩ z
  rw [scraped_congr e]
  dsimp only at c g z ⊢
  rw [←z] at c g ⊢
  exact scraped_eq a b c g ..

lemma new_eq :
    Here x (fun t y => scraped (music i t) y (b₁ t y) (a₁ t y) (a₂ t y) = o₁ t y + o₂ t y) := by
  near_here [p.there_facts, p.slip_jet.cd2 p.thinMeter.nz, p.solo_project.joint.cd2 p.ageMeter.nz,
    p.post_fine.jet.cd2 p.thinMeter.nz, p.formula.halo]
  rintro _ t y ⟨_, _, a, b, g, _⟩ c m n e
  refine (scraped_congr e ..).trans ?_
  refine (scraped_add (m.matrix_mulVec (a.comp y c)) (n.matrix_mulVec (b.comp y c)) ..).trans ?_
  exact congrArg₂ (·+·) (scraped_eq c m a g ..) (scraped_eq c n b g ..)

lemma slope_residue :
    D₀ (V₀ / R₀) (V₀ * r * L₀ / R₀)
      (fun t y => slope (s.h i) (τ t y) - (b₀ t y).first (a₁ t y))
      (fun t y => slope (music i t) y - (b₁ t y).first (a₁ t y)) :=
  (p.scrap_first.add_now p.post_first (by fares_at p)).transport
    ((p.old_eq.both p.new_eq).imp fun _ _ g => ⟨congrArg Prod.fst g.1, congrArg Prod.fst g.2⟩)

/-- The comparison for second derivatives apart from pure rank. -/
lemma bend_residue :
    D₀ (V₀ / (R₀ * d₀)) (V₀ * r * L₀ / (R₀ * d₀))
      (fun t y => bend (s.h i) (τ t y) - (b₀ t y).second (a₂ t y))
      (fun t y => bend (music i t) y - (b₁ t y).second (a₂ t y)) :=
  (p.scrap_second.add_now p.post_second (by fares_at p)).transport
    ((p.old_eq.both p.new_eq).imp fun _ _ g => ⟨congrArg Prod.snd g.1, congrArg Prod.snd g.2⟩)

end Active

/-! ## Rank estimates and shape -/

/-- Comparing two choices of rank data. -/
structure ChordBow (x : Hy X) (l B : Hy ℝ) (u v : Hy (Nil Bow)) : Prop where
  cov : Duet x l 1 B (fun t y => (u t y).cov) (fun t y => (v t y).cov)
  mat : Duet x l 1 B (fun t y => (u t y).mat) (fun t y => (v t y).mat)

namespace ChordBow

omit [Depth] [Bench] [Early] [Slow] [Brief] [Deep]
variable {l A B : Hy ℝ} {u v : Hy (Nil Bow)} (g : ChordBow x l B u v) {f : Hy (Nil H)}
include g

lemma first (hf : AtScale poly x l A f) :
    Duet x l A (B * A) (fun t y => (u t y).first (f t y)) (fun t y => (v t y).first (f t y)) :=
  .pi fun j =>
    ((g.cov.apply j).smul (g.mat.mv (.same hf))).mono (by ugrow [])

lemma second (hf : AtScale poly x l A f) :
    Duet x l A (B * A) (fun t y => (u t y).second (f t y)) (fun t y => (v t y).second (f t y)) :=
  .pi fun j => .pi fun k =>
    (((g.cov.apply j).smul (g.cov.apply k)).smul (g.mat.mv (.same hf))).mono (by ugrow [])

end ChordBow

namespace Active

variable (p : Active d k s K v i h x)
include p

omit [Deep] in
lemma chord_here : ChordBow x d₀ (r * q₀) (fun _ => bₛ) b₁ where
  cov := .of_old (p.regular_poly (p.solo_reed p.cone)) p.reed_change (by fares_at p)
  mat := (Duet.same (p.regular_poly p.solo_project)).add_now p.post_fine.jet (by fares_at p)

lemma chord_there : ChordBow x d₀ (r * q₀) b₀ b₁ where
  cov := ((p.regular_duet fun _ n => n.solo_reed (n.cone p.cone (by ugrow [p.narrow]))).mono
    (by fares_at p)).trans p.chord_here.cov
  mat := (p.compare_mat.mono (by fares_at p)).trans p.chord_here.mat

/-- Full comparison for first derivatives. -/
lemma slope_compare :
    D₀ (V₀ / d₀) (V₀ * r / d₀)
      (fun t y => slope (s.h i) (τ t y))
      (fun t => slope (music i t)) :=
  ((p.slope_residue.mono (by fares_at p)).add
    ((p.chord_there.first p.first_tip).mono (by fares_at p))).transport
      (.all fun _ _ => ⟨(sub_add_cancel ..).symm, (sub_add_cancel ..).symm⟩)

lemma quills :
    Quills d i h x V₀ (music i)
      (fun t y => nib f₀ (χ t y)) (fun t y => nib₂ f₀ (χ t y)) where
  first := p.nib_jet.mono (by fares_at p)
  second := p.nib₂_jet.mono (by fares_at p)
  slope_err := by
    apply (p.slope_residue.now.add
      ((p.chord_here.first p.first_tip).diff.mono (by fares_at p))).transport
    apply Here.all
    intro _ t y
    simp only [sub_add_sub_cancel, projectTT, ←mulVec_mulVec, tip, slip_set, bearing_setS]; rfl
  bend_err := by
    apply (p.bend_residue.now.add
      ((p.chord_here.second p.second_tip).diff.mono (by fares_at p))).transport
    apply Here.all
    intro _ t y
    simp only [sub_add_sub_cancel, projectTT, ←mulVec_mulVec, tip, slip_set, bearing_setS]; rfl

end Active

namespace Stand

variable (p : Stand d k s K v i x)
include p

omit [Deep] in
lemma thin_active (he : eₓ ≺[poly] 1) : ∃ h : Hy Half, Active d k s K v i h x := by
  obtain ⟨h, hc⟩ := p.cone he
  exact ⟨h, p, p.gated hc he⟩

lemma shaped : Fluted d i x V₀ (music i) where
  size := p.size
  shape hc he := ⟨_, _, Active.quills ⟨p, p.gated hc he⟩⟩

end Stand

lemma Recital.music_mold (p : Recital d k s K v) :
    NilMold d √b music :=
  ⟨p.music_plays, fun hi => (p.stand hi).shaped⟩

/-! ## Bringing in the operator slots

For both gauge and residual we bridge two computations. The old one
is on raw single data, either here (if coarse) or at replay. The new
one is here, on modified data. We will leave out a pure rank Hessian
contribution on each side.
-/

open Slot SmoothBranching.Render
open scoped FastSlots

section
variable (d k s K v i x)

structure Bridge (σ : Hy (Nil X)) (g j : Hy (Nil (Hess H))) : Prop extends Stand d k s K v i x where
  conditions : Here x (fun t y =>
    Ground d.g (pole d) (σ t y) ∧ ContDiffAt ℝ 2 (s.h i) (σ t y))
  state_jet : D₀ 1 r (fun t y => background d (σ t y)) (fun _ => background d)
  low : D₀ V₀ (V₀ * r) (fun t y => s.h i (σ t y)) (music i)
  middle : D₀ (V₀ / d₀) (V₀ * r / d₀) (fun t y => slope (s.h i) (σ t y)) (fun t => slope (music i t))
  high : D₀ (V₀ / (R₀ * d₀)) (V₀ * r * L₀ / (R₀ * d₀))
    (fun t y => bend (s.h i) (σ t y) - g t y)
    (fun t y => bend (music i t) y - j t y)
  lag_F (hl : Ev (lat x ≤ stop)) :
    J₀ (r ^ 2) (fun t y => strongF d s i y - strongF d s i (σ t y))
  lag_C :
    J₀ (V₀ * r / d₀) (fun t y => C d.g (pole d) (s.h i) y - C d.g (pole d) (s.h i) (σ t y))

end

omit [Deep] in
lemma Piece.conditions (p : Piece d k s K) (q : Sight d i x) :
    Here x (fun _ y => Ground d.g (pole d) y ∧ ContDiffAt ℝ 2 (s.h i) y) :=
  (ground p.hd.toPost q.ne).both ((p.toChoir.fluted p.hw q).size.cd2 q.thinMeter.nz)

omit [Deep] in
lemma Piece.base_here (p : Piece d k s K) (q : Sight d i x) :
    Solo subp 1 (R₀ * rad x) (background d) x :=
  ((unit_meter q.ne).narrow ((background_jet p.hd.toPost q.ne).mono_budget mac_subp) q.ageMeter.size).solo

omit [Zoom] [Depth] [Early] [Slow] [Deep] in
lemma stop_margin : Ev (stop < protect) ∧ protect - stop ≐[mac] 1 := by
  simp only [protect, stop, add_sub_add_left_eq_sub,
    show ∀ a : ℝ, a / 4 - a / 8 = a / 8 by intro; ring]
  simp only [add_lt_add_iff_left]
  constructor
  · filter_upwards [gap_tick.1] with _ h; linarith only [h]
  · ugrow [gap_tick]

lemma Next.latitude {y : Hy X} (n : Next d i x (r * R₀) y) (hl : Ev (lat x ≤ stop)) :
    Ev (lat y ≤ protect) := by
  have e : Ev (lat y - lat x ≤ protect - stop) := by
    ugrow [n.start.rates, n.delta, lat_diff (y := y) n.start.rad_pos, stop_margin, r_poly, mac_subp, subp_poly]
  filter_upwards [e, hl] with _ e h
  linarith only [e, h]

lemma Active.bridge (p : Active d k s K v i h x) :
    Bridge d k s K v i x τ
      (fun t y => (b₀ t y).second (a₂ t y)) (fun t y => (b₁ t y).second (a₂ t y)) where
  toStand := p.toStand
  conditions := p.there_nhds (p.conditions p.there.toSight)
  state_jet := (p.regular_duet fun _ n => p.base_here n.toSight).mono (by ugrow [])
  low := .of_old
    (((p.replay_pull le_rfl (p.toChoir.fluted p.hw p.there.toSight).size).mono
      (by ugrow [p.there.volume_eq])).mono_budget subp_poly)
    p.music_lag (by fares_at p)
  middle := p.slope_compare
  high := p.bend_residue
  lag_F hl := (p.lag (f := fun _ => strongF d s i) (fun _ n =>
    (n.ageMeter.of_unit (p.regular_at p.hw n.toSight (n.latitude hl)).joint).mono_budget subp_poly)).mono
      (by ugrow [b_tick])
  lag_C := (p.lag_thin (A := V₀ / R₀) (f := fun _ => C d.g (pole d) (s.h i))
    fun _ n =>
      ((p.toChoir.fluted p.hw n.toSight).gauge_jet p.hd n.toSight).mono
        (by ugrow [n.volume_eq, n.compared])).mono (by fares_at p)

namespace Duet

omit [Depth] [Bench] [Early] [Slow] [Brief] [Deep]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B l : Hy ℝ} {f g : Hy (Nil E)}

private lemma derivs (w : Duet x l A B f g) (m : Meter poly x l) :
    Here x (fun t y =>
      slope (g t) y - slope (f t) y = slope (fun z => g t z - f t z) y ∧
      bend (g t) y - bend (f t) y = bend (fun z => g t z - f t z) y) := by
  near_here [w.diff.cd2 m.nz, w.old.cd2 m.nz]
  intro _ t y a b
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, ←slope_add a b, ←bend_add a b]
  simp only [sub_add_cancel, and_self]

protected lemma slope (w : Duet x l A B f g) (m : Meter poly x l) :
    Duet x l (A / l) (B / l) (fun t => slope (f t)) (fun t => slope (g t)) :=
  ⟨m.slope w.old, m.slope w.now, (m.slope w.diff).transport ((w.derivs m).imp fun _ _ => And.left)⟩

protected lemma bend (w : Duet x l A B f g) (m : Meter poly x l) :
    Duet x l (A / l ^ 2) (B / l ^ 2) (fun t => bend (f t)) (fun t => bend (g t)) :=
  ⟨m.bend w.old, m.bend w.now, (m.bend w.diff).transport ((w.derivs m).imp fun _ _ => And.right)⟩

end Duet

namespace Stand

variable (p : Stand d k s K v i x)
include p

lemma low_coarse (he : 1 ≲[poly] eₓ) :
    D₀ V₀ (V₀ * r) (fun _ => s.h i) (music i) :=
  .of_old (p.toChoir.fluted p.hw p.toSight).size_poly
    (p.change.mono (by ugrow [he, p.fares])) (by fares_at p)

lemma bridge_coarse (he : 1 ≲[poly] eₓ) : Bridge d k s K v i x (fun _ y => y) 0 0 where
  toStand := p
  conditions := p.conditions p.toSight
  state_jet := (Duet.same (p.regular_poly (p.base_here p.toSight))).mono (by ugrow [])
  low := p.low_coarse he
  middle := (p.low_coarse he).slope (p.thinMeter.loosen subp_poly)
  high := by
    simp only [Pi.zero_apply, sub_zero]
    exact ((p.low_coarse he).bend (p.thinMeter.loosen subp_poly)).mono (by ugrow [he, p.fares])
  lag_F _ := by simp only [sub_self]; exact .zero
  lag_C := by simp only [sub_self]; exact .zero

lemma exists_bridge : ∃ σ g j, Bridge d k s K v i x σ g j := by
  by_cases he : 1 ≲[poly] eₓ
  · exact ⟨_, _, _, p.bridge_coarse he⟩
  obtain ⟨h, a⟩ := p.thin_active he
  exact ⟨_, _, _, a.bridge⟩

end Stand

/-! ## Halos on either side -/

section
omit [Depth] [Bench] [Early] [Slow] [Brief] [Deep]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f g : Hy (Nil E)} {A l : Hy ℝ} {c : Hy E}

lemma Halo.duet (hf : Halo poly x l f c) (hg : Halo poly x l g c)
    (hd : AtScale poly x l A (fun t y => g t y - f t y)) {M : E → F}
    (hm : Ev (ContDiffAt ℝ ∞ M c)) :
    Duet x l 1 A (fun t y => M (f t y)) (fun t y => M (g t y)) :=
  ⟨hf.smooth hm, hg.smooth hm, hg.diff hf hm hd⟩

lemma Halo.neighbor (hf : Halo poly x l f c)
    (hd : AtScale poly x l A (fun t y => g t y - f t y)) (ha : A ≺[poly] 1) :
    Halo poly x l g c where
  large := hf.large
  nz := hf.nz
  jet := (Duet.of_old hf.jet hd (by ugrow [ha])).now
  std := hf.std
  near := by
    have h : Ev (‖g 0 x - c‖ ≤ ‖g 0 x - f 0 x‖+‖f 0 x - c‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
    ugrow [h, hf.near, hf.large, hd.val, ha]

end

lemma Recital.with_music (p : Recital d k s K v) :
    WithMacro d √b v music :=
  ⟨p.hd, .refl _, p.canvas, p.music_mold⟩

variable {σ : Hy (Nil X)} {g j : Hy (Nil (Hess H))}

namespace Bridge

variable (p : Bridge d k s K v i x σ g j)
include p

omit [Deep] in
lemma first_jet :
    D₀ (V₀ / d₀) (V₀ * r / d₀)
      (fun t y => rj1 (s.h i) (σ t y))
      (fun t => rj1 (music i t)) :=
  (p.low.mono (by fares_at p)).prod p.middle

lemma states :
    ∃ z : Hy State, Ev (Slot.Good z) ∧
      Halo poly x d₀ (fun t y => background d (σ t y)) z ∧
      Halo poly x d₀ (fun _ => background d) z := by
  obtain ⟨z, hz, h⟩ := Slot.halo p.hd.toPost mac_poly (p.thinMeter.loosen subp_poly)
  exact ⟨_, hz, h.neighbor p.state_jet.symm.diff r_poly, h⟩

lemma value_shadow :
    Halo poly x d₀ (fun t y => s.h i (σ t y)) 0 := by
  have h : Halo poly x d₀ (music i) 0 :=
    ⟨mac_poly, p.thinMeter.nz, p.low.now.mono (by fares_at p), .const 0,
      by simp only [sub_zero]; ugrow [p.size.val, p.fares, b_tick, mac_subp]⟩
  exact h.neighbor p.low.symm.diff (by ugrow [p.fares, r_poly, b_tick])

end Bridge

/-! ## Gauge comparison -/

namespace Bridge

variable (p : Bridge d k s K v i x σ g j)
include p

lemma gauge_replay :
    J₀ (V₀ * r / d₀) (fun t y =>
      C d.g (pole d) (music i t) y - C d.g (pole d) (s.h i) (σ t y)) := by
  obtain ⟨z, _, a, b⟩ := p.states
  have e := a.duet b p.state_jet.diff (.of_forall (detector_cd z))
  apply ((e.act p.first_jet).diff.mono (by ugrow [])).transport
  near_here [p.conditions, ground p.hd.toPost p.ne]
  exact fun _ _ a b => by rw [a.1.gauge, b.gauge]

end Bridge

lemma Stand.gauge_change (p : Stand d k s K v i x) :
    J₀ (V₀ * r / d₀) (fun t => C d.g (pole d) (music i t) - C d.g (pole d) (s.h i)) := by
  obtain ⟨_, _, _, q⟩ := p.exists_bridge
  apply (q.gauge_replay.sub q.lag_C).transport
  exact Here.all fun _ _ => (sub_sub_sub_cancel_right ..).symm

local macro:max "C₀" : term => `(charge d i x)
local macro:max "Jᵦ" : term => `(AtScale poly x r)

lemma Stand.dye_change (p : Stand d k s K v i x) (hl : Ev (lat x ∈ Set.Icc cap stop)) :
    Jᵦ (r ^ 2 * fee d x) (fun t => C d.g (pole d) (music i t) - s.dye i) := by
  have hc : Ev (Crown x) := by
    filter_upwards [hl, box_tick.1] with _ hl h
    exact le_trans (sub_le_self _ (inv_nonneg.mpr (le_trans zero_le_one h))) hl.1
  have h := p.color_gain p.hw p.toSight ((hl.and stop_margin.1).mono
    fun g => ⟨g.1.1, g.1.2.trans g.2.le⟩)
  apply p.thin_boost subp_poly
  apply ((p.gauge_change.mono (by ugrow [p.venue.high_age p.view hc, p.venue.pays_fee p.view,
    subp_poly, p.fares, b_tick])).add
      ((h.mono_budget subp_poly).mono (by ugrow [p.venue.fee_tick x]))).transport
  exact Here.all fun _ _ => (sub_add_sub_cancel ..).symm

lemma Recital.music_gauge (p : Recital d k s K v) (hx : Ev (x ≠ 0)) (hl : Ev (lat x ∈ Set.Icc cap stop)) :
    Jᵦ (r ^ 2 * fee d x) (fun t => C d.g (pole d) (gust music t) - chorus s.dye) :=
  p.music_mold.gauge_sub p.hd hx p.color fun _ hi => (p.stand hi).dye_change hl

/-! ## Term comparison up to principal -/

def shorn (f : Fabric) (x : X) (w : Hess H) : Jet2 H :=
  (rj1 f x, bend f x - w)

def leader (p : Input) (w : Hess H) : H :=
  alpha p (0, w)

def footer (p : Input) (f : Fabric) (x : X) (w : Hess H) : H :=
  alpha p (shorn f x w) + bilin p (slope f x) (slope f x)

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Deep] in
lemma leader_add_footer (p : Input) (w : Hess H) (f : Fabric) (x : X) :
    leader p w + footer p f x w = term p f x := by
  rw [leader, footer, shorn, ← add_assoc, ←map_add, Prod.mk_add_mk, zero_add, add_sub_cancel]
  rfl

/-- State and value for the site by itself. -/
abbrev singleInput : Hy (Kit → Suite → Lift → X → Slot.Input) :=
  fun d s i y => (background d y, s.h i y)

local macro:max "p₀" : term => `(fun t y => singleInput d s i (σ t y))
local macro:max "p₁" : term => `(total d v music)
local macro:max "ext₀" : term => `(fun t => stream (fun j => music j t) (v t) i)
local macro:max "Dᵦ" : term => `(Duet x r)

/-- The estimate to verify at each visible site. -/
def Settled (d : Hy Kit) (s : Hy Suite) (v : Hy (Nil H)) (f : Hy (Gusts H))
    (i : Hy Lift) (x : Hy X) : Prop :=
  AtScale poly x r (r ^ 2 * ledger d x)
    (fun t y => term (total d v f t y) (f i t) y - strongF d s i y)

omit [Slow] [Brief] [Deep] in
lemma total_split :
    Here x (fun t y => (p₁ t y).2 = r • ext₀ t y + music i t y) :=
  r_pos.mono fun h => .of_forall fun _ => by
    simp only [gust, stream, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_inv_smul₀ h.ne',
      add_assoc, sub_add_cancel]

omit [Deep] in
lemma Stand.duet_boost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Hy ℝ} {f g : Hy (Nil E)} (p : Stand d k s K v i x) (h : D₀ A B f g) :
    Dᵦ A B f g :=
  h.narrow (p.thinMeter.loosen subp_poly) (by ugrow [p.rates])

local macro:max "bill" : term => `(r^2 * ledger d x)

namespace Bridge

variable (p : Bridge d k s K v i x σ g j)
include p

lemma inputs :
    ∃ z : Hy State, Ev (Slot.Good z) ∧
      Halo poly x r p₀ (z, 0) ∧ Halo poly x r p₁ (z, 0) := by
  obtain ⟨z, hz, a, b⟩ := p.states
  have e := (boost_meter (β := poly) p.ne).nz
  have n : r ≲[poly] d₀ := by fares_at p
  exact ⟨_, hz, (a.pair p.value_shadow).narrow le_rfl e n,
    p.with_music.halo p.ne (b.narrow le_rfl e n)⟩

lemma old_term [Gravity.API] :
    Here x (fun t y =>
      strongF d s i (σ t y) = term (p₀ t y) (s.h i) (σ t y)) := by
  obtain ⟨z, hz, a, _⟩ := p.inputs
  near_here [p.conditions, a.safe hz]
  exact fun _ _ c e => c.1.F_eq c.2 e

variable [PairAPI]

lemma units :
    Dᵦ (V₀ / (R₀ * d₀)) (V₀ * r * C₀ / (R₀ * d₀))
      (fun t y => shorn (s.h i) (σ t y) (g t y))
      (fun t y => shorn (music i t) y (j t y)) :=
  p.duet_boost ((p.first_jet.mono (by ugrow [p.fares, p.pays_loss, subp_poly])).prod
    (p.high.mono (by ugrow [p.pays_loss])))

lemma input_gap : Jᵦ (r * C₀) (fun t y => p₁ t y - p₀ t y) := by
  apply ((p.duet_boost p.state_jet).diff.mono (by ugrow [p.fares, p.charge_eq])).prodMk
  apply ((p.ext_charge.const_smul (.refl _)).add
    ((p.duet_boost p.low).diff.mono (by ugrow [p.fares, p.charge_eq, b_tick]))).transport
  near_here [total_split (x := x) (d := d) (s := s) (i := i) (v := v) (K := K)]
  exact fun _ _ e => by rw [←add_sub_assoc, ←e]

lemma coefficient_pair :
    Dᵦ 1 (r * C₀) (fun t y => alpha (p₀ t y)) (fun t y => alpha (p₁ t y)) ∧
    Dᵦ 1 (r * C₀) (fun t y => bilin (p₀ t y)) (fun t y => bilin (p₁ t y)) := by
  obtain ⟨z, hz, a, b⟩ := p.inputs
  exact ⟨a.duet b p.input_gap (hz.mono alpha_cd), a.duet b p.input_gap (hz.mono bilin_cd)⟩

lemma footer_gap :
    Jᵦ bill (fun t y =>
      footer (p₁ t y) (music i t) y (j t y) - footer (p₀ t y) (s.h i) (σ t y) (g t y)) := by
  obtain ⟨a, b⟩ := p.coefficient_pair
  have s := p.duet_boost p.middle
  exact ((a.act p.units).add' ((b.act s).act s)).diff.mono
    (by ugrow [p.fares, p.charge_eq, b_tick])

lemma settle [Gravity.API] (hl : Ev (lat x ≤ stop))
    (h : Jᵦ bill (fun t y => leader (p₁ t y) (j t y) - leader (p₀ t y) (g t y))) :
    Settled d s v music i x := by
  unfold Settled
  apply ((h.add p.footer_gap).sub
    ((p.thin_boost subp_poly (p.lag_F hl)).mono (by ugrow [p.venue.ledger_one x]))).transport
  near_here [p.old_term]
  exact fun _ _ e => by rw [←add_sub_add_comm, leader_add_footer, leader_add_footer, e, sub_sub_sub_cancel_right]

end Bridge

lemma Stand.settle_coarse [PairAPI] [Gravity.API] (p : Stand d k s K v i x)
    (he : 1 ≲[poly] eₓ) (hl : Ev (lat x ≤ stop)) :
    Settled d s v music i x := by
  apply (p.bridge_coarse he).settle hl
  simp only [leader, Pi.zero_apply, Prod.mk_zero_zero, map_zero, sub_self]
  exact .zero

end

/-!
# Principal cancellation

Fine comparison still needs cancellation between old and new leaders.
In frame slots we use the first variation of the symbol and the
polarization correction per Mn2.3. Applying them together to the TT tip
gives an exact zero. Product estimates on the remaining terms.

* Frame conversion of leaders.
* Symbol input estimate (using foreign estimate).
* Symbol variation on the tip.
* Settlement and conclusions on delayed arrays.
-/

open Slot SmoothBranching.Render
open scoped FastSlots

/-! ## Leaders in frame slots -/

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
section

-- Avoid a matrix double-inverse when writing encode.

def key (M : Mat 4 4) (a : ℝ) : Mat 10 10 :=
  -(a ^ 2 • ((|M⁻¹.det| • (action M)ᵀ) * W))

lemma leader_frame {s : State} {M : Mat 4 4} (g : Framed s M)
    {w : Bow} {a : ℝ} {ξ : X}
    (he : Mᵀ *ᵥ w.cov = a • ξ)
    {u v : H} (hv : action M *ᵥ w.mat *ᵥ u = v)
    (m : H) :
    leader (s, m) (w.second u) = key M a *ᵥ Λ (action M *ᵥ m) ξ *ᵥ v := by
  rw [leader, Bow.second, g.alpha_frame, he, hv, Λ_smul, smul_mulVec, mulVec_smul,
    encode, weigh, mat_inv_inv g.det, ←action_eq, key, neg_mulVec, smul_mulVec]

-- Sign is locally constant (as in Pulse.Dials).

private lemma abs_jet {β : Budget} {x : Hy X} {u : Hy (X → ℝ)} {A : Hy ℝ}
    (j : AllJetAt β A u x) (g : Ev (u x ≠ 0)) :
    AllJetAt β A (fun y => |u y|) x := by
  have c := (j 0).cd
  rcases ev_or.mp (g.mono fun a => a.lt_or_gt) with h|h
  · exact j.neg.congr ((c.and h).mono fun b =>
      (b.1.continuousAt.eventually (gt_mem_nhds b.2)).mono fun _ => abs_of_neg)
  · exact j.congr ((c.and h).mono fun b =>
      (b.1.continuousAt.eventually (lt_mem_nhds b.2)).mono fun _ => abs_of_pos)

end

def outputKey : Hy (Kit → Lift → Half → X → Mat 10 10) :=
  fun d i h y => key (mount d i y) (pitch d i h y)

local macro:max "Jᵦ" : term => `(AtScale poly x r)
local macro:max "p₁" : term => `(total d v music)
local macro:max "p₀" : term => `(fun t y => singleInput d s i (τ t y))

lemma Sight.solo_out (p : Sight d i x) (hc : Ev (Cone d i h x)) :
    Solo subp 1 (R₀ * rad x) (outputKey d i h) x := by
  have j : Solo subp 1 (R₀ * rad x) (fun y => |(mount d i y)⁻¹.det|) x :=
    (abs_jet (jet_det p.solo_minv) (by simp only [smul_zero, add_zero]; exact p.here.mdet.mono det_inv_ne)).mono
      (by ugrow [])
  have e := p.solo_readout
  unfold readout at e
  unfold outputKey key
  pjet [p.solo_pitch hc, e, j]

-- Uncurried symbol on framed inputs.

abbrev call : H × X → Mat 10 10 := Function.uncurry Λ

-- old/new leaders; base/new tip vectors

local macro:max "old₀" : term => `(fun t y => leader (p₀ t y) ((b₀ t y).second (a₂ t y)))
local macro:max "new₁" : term => `(fun t y => leader (p₁ t y) ((b₁ t y).second (a₂ t y)))
local macro:max "N₁" : term => `(fun t => pen d i h (pot t))
local macro:max "plus₁" : term => `(fun t y => a₂ t y + r • (N₁ t y *ᵥ a₂ t y))

-- old/base/new symbol inputs, direction from replacement

local macro:max "ω₀" : term => `(sky d i h)
local macro:max "κ₀" : term => `(fun y => wick (ω₀ y))
local macro:max "B₁" : term => `(fun t => replacement d i h (pot t))
local macro:max "δ₁" : term => `(fun t => tug d i h (pot t))
local macro:max "F₀" : term => `(fun t y => (readout d i (τ t y) *ᵥ (p₀ t y).2, κ₀ y))
local macro:max "Fₛ" : term => `(fun y => ((0 : H),κ₀ y))
local macro:max "F₁" : term => `(fun t y => (readout d i y *ᵥ (p₁ t y).2, κ₀ y + r • δ₁ t y))
local macro:max "F₂" : term => `(fun t y => (B₁ t y,δ₁ t y))

local macro:max "Mₛ" : term => `(mount d i)
local macro:max "outₛ" : term => `(outputKey d i h)

lemma Piece.rank_data (p : Piece d k s K) (q : Sight d i x) (hc : Ev (Cone d i h x)) :
    Here x (fun _ y =>
      Framed (background d y) (Mₛ y) ∧ readout d i y * project d i y = 1 ∧
        (Mₛ y)ᵀ *ᵥ reed d i h y = pitch d i h y • κ₀ y) :=
  q.conic hc fun _ j a =>
    (Slot.framed p.hd.toPost j).and ((j.read_project.mono And.left).and
      (j.reed_frame (p.venue.lift_length q.has) a))

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma old_frame [Deep] :
    Here x (fun t y => old₀ t y = outₛ (τ t y) *ᵥ call (F₀ t y) *ᵥ a₂ t y) := by
  near_here [p.there_nhds (p.rank_data p.there.toSight p.across), p.there_sky]
  rintro _ t y ⟨g, hm, he⟩ hs
  dsimp only at he hs
  rw [hs] at he
  apply leader_frame g he
  rw [mulVec_mulVec]
  exact (congrArg (· *ᵥ _) hm).trans (one_mulVec _)

lemma new_frame :
    Here x (fun t y => new₁ t y = outₛ y *ᵥ call (F₁ t y) *ᵥ plus₁ t y) := by
  near_here [p.rank_data p.toSight p.cone, p.reedNew_frame]
  rintro _ t y ⟨g, hm, _⟩ he
  apply leader_frame g he
  dsimp only [played, post]
  unfold readout at hm
  rw [mulVec_mulVec, Matrix.mul_add, ←Matrix.mul_assoc, hm, Matrix.one_mul,
    add_mulVec, one_mulVec, smul_mulVec]

end Active

/-! ## Symbol inputs -/

local macro:max "Dᵦ" : term => `(Duet x r)
local macro:max "haloₛ" : term => `(Halo poly x r)

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma direction : Jᵦ q₀ F₂ :=
  p.thin_boost subp_poly (p.replacement_fine.jet.prodMk p.tug_fine.jet)

lemma wick_halo : ∃ c : Hy X, haloₛ (fun _ => κ₀) c := by
  have g := (isCompact_rad_eq (n := 3) 1).image
    (continuous_iff_continuousAt.mpr fun _ => (wick_cd (n := ∞) contDiffAt_id).continuousAt)
  obtain ⟨c, hs, _, hn⟩ := nearAt_of_isCompact (k := 2) (x := κ₀ x)
    (.const (wick '' {w|rad w = 1})) (by apply Filter.Eventually.of_forall; intro; exact g)
    ((sky_unit p.cone).mono fun h => Set.mem_image_of_mem wick h)
  exact ⟨_, mac_poly, (boost_meter (β := poly) p.ne).nz,
    p.thin_boost subp_poly (p.regular_poly (p.sky_reg p.cone fun _ => wick_cd contDiffAt_id)),
    hs, by simpa only [dist_eq_norm] using (nearAt_nhds_iff hs).mp hn⟩

lemma base_input :
    ∃ z : Hy (H × X), Ev (ContDiffAt ℝ ∞ call z) ∧ haloₛ (fun _ => Fₛ) z := by
  obtain ⟨c, h⟩ := p.wick_halo
  exact ⟨(0, c), .of_forall (Λ_cd contDiffAt_fst contDiffAt_snd det_mink_add_zero),
    Halo.pair ⟨mac_poly, h.nz, .zero, .const 0, by simp; ugrow []⟩ h⟩

variable [Deep]

lemma outputs :
    Dᵦ 1 r (fun t y => outₛ (τ t y)) (fun _ => outₛ) :=
  (p.duet_boost (p.regular_duet fun _ n => n.solo_out (n.cone p.cone (by ugrow [p.narrow])))).mono
    (by ugrow [])

lemma read_low :
    Dᵦ V₀ (V₀ * r) (fun t y => (F₀ t y).1) (fun t y => readout d i y *ᵥ music i t y) :=
  (p.duet_boost ((p.regular_duet fun _ n => n.solo_readout).mv p.bridge.low)).mono (by ugrow [])

lemma old_cost : Jᵦ V₀ (fun t y => F₀ t y - Fₛ y) := by
  simp only [Prod.mk_sub_mk, sub_zero, sub_self]
  exact p.read_low.old.prodMk .zero

variable [PairAPI]

lemma input_expansion (he : eₓ ≺[poly] 1) :
    Jᵦ (r * (eₓ * M₀)) (fun t y => F₁ t y - F₀ t y - r • F₂ t y) := by
  apply ((((p.foreign he).const_smul (.refl _)).add
    (p.read_low.diff.mono (by fares_at p))).prodMk .zero).transport
  near_here [total_split (d := d) (s := s) (K := K) (v := v) (i := i) (x := x)]
  intro _ t y e
  dsimp only at e ⊢
  rw [e, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_sub_mk, mulVec_add, mulVec_smul,
    add_sub_cancel_left, sub_self, smul_sub, add_sub_assoc, add_sub_right_comm]

lemma input_delta (he : eₓ ≺[poly] 1) :
    Jᵦ (r * q₀) (fun t y => F₁ t y - F₀ t y) := by
  simpa only [sub_add_cancel] using
    ((p.input_expansion he).mono (by fares_at p)).add (p.direction.const_smul (.refl r))

end Active

variable [Deep] [PairAPI]

/-! ## Symbol evaluations -/

local macro:max "Λ₀" : term => `(fun t y => call (F₀ t y))
local macro:max "Λ₁" : term => `(fun t y => call (F₁ t y))
local macro:max "Λₛ" : term => `(fun y => call (Fₛ y))
local macro:max "Λ₂" : term => `(fun t y => δΛ (ω₀ y) (F₂ t y))

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma symbols (he : eₓ ≺[poly] 1) (hq : r * q₀ ≺[poly] 1) :
    Jᵦ V₀ (fun t y => Λ₀ t y - Λₛ y) ∧
    Jᵦ (eₓ * q₀) (fun t y => Λ₁ t y - Λₛ y) ∧
    Jᵦ (r * eₓ * M₀) (fun t y => Λ₁ t y - Λ₀ t y - r • Λ₂ t y) := by
  obtain ⟨z, hz, b⟩ := p.base_input
  have o := b.neighbor p.old_cost (by ugrow [he, p.fares, b_tick])
  have g := p.input_delta he
  have n := o.neighbor g hq

  have og : Jᵦ (eₓ * q₀) (fun t y => F₀ t y - Fₛ y) := p.old_cost.mono (by fares_at p)
  have ng : Jᵦ (eₓ * q₀) (fun t y => F₁ t y - Fₛ y) := by
    simpa only [sub_add_sub_cancel] using (g.mono (by fares_at p)).add og
  refine ⟨o.diff b hz p.old_cost, n.diff b hz ng, ?_⟩
  have der := b.smooth (hz.mono fun a => a.fderiv_right (by simp))
  apply (((n.linearize o b hz g ng og).mono (by fares_at p)).add
    ((der.act_one (p.input_expansion he)).mono (by ugrow []))).transport
  exact Here.all fun _ _ => by
    rw [map_sub _ _ (_ • _), map_smul, sub_add_sub_cancel]; rfl

omit [Deep] [PairAPI] in
lemma cancellations :
    Here x (fun t y =>
      Λₛ y *ᵥ a₂ t y = 0 ∧ (Λ₂ t y + Λₛ y * N₁ t y) *ᵥ a₂ t y = 0) := by
  have u : Here x (fun _ y => ω₀ y ⬝ᵥ ω₀ y = 1) :=
    p.conic p.cone fun _ _ => sky_dot
  near_here [u, p.tuned, p.second_tip_tt]
  intro _ t y g c e
  refine ⟨?_, polarize_Λ g c e⟩
  change Λ 0 (κ₀ y) *ᵥ _ = 0
  rw [←e.tt_eq, mulVec_mulVec]
  dsimp only
  rw [Λ_tt g, zero_mulVec]

end Active

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] [Deep] [PairAPI] in
lemma expand_tip (a b c d n : Mat 10 10) (w : H) (s : ℝ) (h : (d + c * n) *ᵥ w = 0) :
    b *ᵥ (w + s • (n *ᵥ w)) - a *ᵥ w =
      (b - a - s • d) *ᵥ w + s • ((b - c) *ᵥ n *ᵥ w) := by
  rw [add_mulVec, ←mulVec_mulVec, add_eq_zero_iff_eq_neg] at h
  rw [mulVec_add, mulVec_smul, sub_mulVec, sub_mulVec, smul_mulVec, sub_mulVec,
    h, smul_neg, smul_sub]
  abel

local macro:max "tip₀" : term => `(V₀*w₀^2/d₀^2)

namespace Active

variable (p : Active d k s K v i h x)
include p

lemma on_tip (he : eₓ ≺[poly] 1) (hq : r * q₀ ≺[poly] 1) :
    Jᵦ (V₀ * tip₀) (fun t y => Λ₀ t y *ᵥ a₂ t y) ∧
    Jᵦ (r * eₓ * M₀ * tip₀) (fun t y => Λ₁ t y *ᵥ plus₁ t y - Λ₀ t y *ᵥ a₂ t y) := by
  obtain ⟨o, n, c⟩ := p.symbols he hq
  have t := p.thin_boost subp_poly p.second_tip
  have v := (p.thin_boost subp_poly p.pen_fine.jet).mv t
  refine ⟨(o.mv t).transport (p.cancellations.imp fun _ _ g => by rw [sub_mulVec, g.1, sub_zero]), ?_⟩
  exact ((c.mv t).add (((n.mv v).const_smul (.refl r)).mono (by fares_at p))).transport
    (p.cancellations.imp fun _ _ g => expand_tip _ _ _ _ _ _ _ g.2)

lemma principal_small (he : eₓ ≺[poly] 1) (hq : r * q₀ ≺[poly] 1) :
    Jᵦ (r * eₓ * M₀ * tip₀) (fun t y => new₁ t y - old₀ t y) := by
  obtain ⟨o, n⟩ := p.on_tip he hq
  apply (((p.outputs.now.mv n).mono (by ugrow [])).add
    ((p.outputs.diff.mv o).mono (by fares_at p))).transport
  near_here [p.old_frame, p.new_frame]
  exact fun _ _ a b => by rw [a, b, mulVec_sub, sub_mulVec, sub_add_sub_cancel]

lemma principal (he : eₓ ≺[poly] 1) :
    Jᵦ (r * eₓ * M₀ * tip₀) (fun t y => new₁ t y - old₀ t y) := by
  by_cases hq : 1 ≲[poly] r * q₀
  · -- Here r e M itself can pay for 1, so no cancellation required.
    have c := p.bridge.coefficient_pair.1
    have g := p.duet_boost (p.chord_there.second p.second_tip)
    exact ((c.now.act_one (Joint.zero.prodMk g.now)).sub
      (c.old.act_one (Joint.zero.prodMk g.old))).mono (by ugrow [hq, p.fares, subp_poly])
  · exact p.principal_small he hq

end Active

lemma Stand.settle [Gravity.API] (p : Stand d k s K v i x) (hl : Ev (lat x ≤ stop)) :
    Settled d s v music i x := by
  by_cases he : 1 ≲[poly] eₓ
  · exact p.settle_coarse he hl
  obtain ⟨h, a⟩ := p.thin_active he
  exact a.bridge.settle hl ((a.principal he).mono (by ugrow [p.fares, p.pays_loss, p.charge_eq, b_tick]))

/-! ## The delayed arrays -/

variable [Gravity.API]

lemma Recital.response (p : Recital d k s K v) : Response d k s v music where
  mold := p.music_mold
  inset := p.music_inset
  residual hx hl :=
    p.with_music.residual hx p.slopeGain (by ugrow [b_tick]) p.plays_strongF
      fun _ hi => (p.stand hi).settle hl
  gauge := p.music_gauge

lemma Piece.visit (p : Piece d k s K) : StrongVisit d k s (relay d s K) where
  zero := by
    filter_upwards [p.silent p.hw, p.zero_strongF p.hw] with _ a b g
      using ⟨fun _ => relay_zero (a g).1, b g, (a g).2⟩
  tilt := p.tilt
  response hv := Recital.response ⟨p, hv⟩
  regular := p.regular p.hw
  dye := p.dye p.hw

variable {a : Hy Lot} {S : Hy Songs} {P : Hy (Param → Kiln)}

lemma Concert.run (c : Concert a S P) :
    StrongRun a S (fun t => relay (a.d t) (S.row t) (P t)) where
  visit h := (c.piece h).visit
  regular := c.strongF_carols c.hw
  dye := c.dye_carols
  fields := c.carols

lemma Tour.strongRun [KilnAPI] (m : Tour a S) (hw : weak = false) :
    ∃ f : Hy (Param → Relay), StrongRun a S f := by
  obtain ⟨_, g⟩ := KilnAPI.forge hw m
  exact ⟨_, Concert.run ⟨m, g, hw⟩⟩

end

section
open SmoothBranching SmoothBranching.Rig

theorem delayAPI [Render.Gravity.API] [PairAPI] [KilnAPI] : DelayAPI where
  weakRun hw _ ha _ hs := Tour.weakRun ⟨ha, hs⟩ hw
  strongRun hw _ ha _ hs := Tour.strongRun ⟨ha, hs⟩ hw
  crown hd _ ha _ hv _ hf := WithMacro.crownJets ⟨hd, ha, hv, hf⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Dome.delayAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
