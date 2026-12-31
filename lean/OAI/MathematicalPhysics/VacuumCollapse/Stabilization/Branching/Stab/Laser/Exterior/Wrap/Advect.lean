module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

open scoped Names

open_stabilization_methods

/-!
# Reading out moving-frame expansions

The slow expansion is given after advection by a near-identity map
`Y = id + ξ`. We extract consequences for the Eulerian variations.
We keep the high-order version for the slow remainder after subtracting
the corresponding cusp (for the upper buffer).

First we give the differentiated advection calculation:
* `Shot` toggles between whole slow field and remainder. `Mark`/`MarkD`
  track the leading columns from the expansion.
* `gap_jet`, `gapD_jet` estimate the deficit after frame correction.
  For nil there is a cancellation: the input following variation has
  the material correction for displacement derivative, and to first
  order that term is exactly the same for the leading column.
Then:
* `Canvas` includes bounds on the guide even on the halo needed for
  displacing it. At low orders this uses global regularity, and off
  tip it uses a slightly taller wedge (long times reduce modulo echo).
* Taylor (`taylor_shift`) and the first calculations give leading terms
  also in the Eulerian chart.
* We finalize the regular-site results and most of the general metadata.
  (`Stripe` and `Honed` will be treated separately.)
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

inductive Shot
| field
| rem

namespace Shot

variable {θ : Turf} (s : Shot) (l d : Lilt θ)

def take : Shot → Lilt θ → TenField
  | field => Lilt.g
  | rem => Lilt.rem

def depth : Shot → Board θ → ℝ → ℝ
  | field, b, _ => b.baseDrop
  | rem, _, n => n

lemma take_sub : s.take (l - d) = s.take l - s.take d := by
  cases s
  · rfl
  · exact sub_sub_sub_comm _ _ _ _

lemma take_smul (r : ℝ) : s.take (r • l) = r • s.take l := by
  cases s
  · rfl
  · exact (smul_sub _ _ _).symm

lemma film : s.take l.film = s.take l ∘ l.Y := by cases s <;> rfl

lemma dfilm {b : Board θ} {x} (hl : b.Lit l l) (hx : x ∈ b.E) :
    s.take (l.dfilm d) x = s.take d (l.Y x) + fderiv ℝ (s.take l) (l.Y x) (d.ξ x) := by
  cases s
  · rfl
  · have hy := mem_image_of_mem l.Y hx
    change _ = _ + fderiv ℝ (l.g - l.cusp) _ _
    rw [fderiv_sub ((hl.g _ hy).differentiableAt (by simp)) ((hl.cusp _ hy).differentiableAt (by simp))]
    exact add_sub_add_comm _ _ _ _

end Shot

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : Hy (E → F)} {k : ℕ} {x : Hy E} {a b r : Hy ℝ}

lemma relax_jet (h : JetAt .base k a f x) (ha : a ≲ b) :
    JetAt .base k b f x := h.mono (Budget.of_bound _ ha)

lemma peel (hs : a ≲ b) (hg : JetAt .base k 1 g x)
    (hf : JetAt .base k a (f - b • g) x) :
    JetAt .base k b f x := by
  have j := hg.const_smul (c := b) .rfl
  simp only [mul_one] at j
  exact ((relax_jet hf hs).add j).congr (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma diff_loc (hf : Ev (ContDiffAt ℝ ↑(k+1) f x)) :
    Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) :=
  hf.mono fun h => (h.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

lemma advection_correct {S v w : Hy (E → E)}
    (hS : AllJetAt .base b (S - id) x) (hb : b ≲ 1) (hs : b * b ≲ r)
    (hf : JetAt .base (k+1) 1 f (S x)) (hg : JetAt .base (k+1) 1 g x)
    (hc : JetAt .base (k+1) b (f ∘ S - g) x)
    (hv : JetAt .base k b v x) (hw : JetAt .base k r (v - b • w) x) :
    JetAt .base k r (fun z => fderiv ℝ f (S z) (v z) - b • fderiv ℝ g z (w z)) x := by
  have hdf := hf.fderiv.comp_centered (f := S) (center_move hS hb k) (.const k)
  have h₁ := (hS (k+1)).fderiv.clm_apply hv (.const k)
  have hd := hdf.clm_apply (relax_jet h₁ hs) (.const k)
  have he := hg.fderiv.clm_apply hw (.const k)
  simp only [one_mul] at hd he
  refine (((relax_jet (hc.fderiv.clm_apply hv (.const k)) hs).sub hd).add he).congr ?_
  filter_upwards [diff_loc hf.cd, diff_loc hg.cd, diff_loc (hS (k+1)).cd] with _ hf hg h
  have h' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ S z :=
    h.mono fun _ h => by simpa using h.add differentiableAt_id
  filter_upwards [h'.self_of_nhds.continuousAt.eventually hf, hg, h'] with z hf hg h
  dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  rw [fderiv_sub (hf.comp z h) hg, fderiv_comp z hf h, fderiv_sub h differentiableAt_id]
  simp only [sub_apply, Pi.smul_apply, fderiv_id, ContinuousLinearMap.coe_comp,
    Function.comp_apply, id_eq,
    ContinuousLinearMap.coe_id', map_sub, map_smul]
  abel

end

lemma unfee {θ : Turf} {b : Board θ} {z : Hy ℂ} (hz : Ev (‖z‖ = 1)) {r : Hy ℝ} {x : Hy Sp}
    (β : Budget) : r * b.fee z x ≲[β] r :=
  .of_ev_eq (hz.mono fun h => by rw [fee, fare_of_unit _ h, mul_one])

attribute [local instance] makeOuter makeData

-- Elementary lemmas in the common campaign context.

set_option linter.unusedSectionVars false
variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Layout.Suit] [Tracks] [Aperture.Data]
variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]
variable {e : Cal.Env}

local notation "P" => Cue e
local notation "B" => board e
local notation "pa" => Finale.path e
local notation "m" => Finale.env e
local notation "U" => disk e
local notation "Φ" => Beam.φ (Layout.Suit.beam e)
local notation "r₀" => Process.root e
local notation "τ₀" => Base.show0 e
local notation "l(" q ")" => Scroll.l (Process.path e q)
local notation "σ" => Scale.σ pulse

local notation "H" => (e.θ.prominence : ℝ)

namespace Knot

variable (h : Knot e) {p : Hy (Cue e)} (hp : Ev (p ∈ disk e)) {x : Hy Sp} (hx : Ev (x ∈ (board e).E))

def Scope (s : Shot) (x : Hy Sp) (k : ℕ) :=
  1 ≲ ‖(B).tag.coord x‖ ∨ (k : ℝ) ≤ s.depth B H

lemma Scope.pred {s : Shot} {k : ℕ} (g : Scope (e := e) s x (k+1)) : Scope (e := e) s x k :=
  g.imp_right (le_trans (by simp))

variable {s : Shot} {k : ℕ}

include h hp hx

lemma shot_grade {a : Hy ℝ} {n : ℝ} {z : Hy ℂ} {f : Hy (P → Lilt e.θ)}
    (hf : (B).LiltGrade .base a z U n f) (hz : Ev (‖z‖ = 1)) (hn : H ≤ n)
    (g : Scope (e := e) s x k) :
    JetAt .base k a (fun u => s.take (f u.1) u.2) (p, x) := by
  cases s
  · exact (h.axle.soft_jet hf.g hf.under hp hx k g).mono (unfee hz _)
  · exact (h.axle.soft_jet hf.rem hf.under hp hx k (g.imp_right (·.trans hn))).mono (unfee hz _)

lemma shot_pulled (g : Scope (e := e) s x k) :
    JetAt .base k 1 (fun u => s.take l(u.1) (l(u.1).Y u.2)) (p, x) := by
  simpa only [Shot.film] using! h.shot_grade hp hx h.compliant.roll.lilt
    (.of_forall norm_one) (by simp) g

lemma shot (g : Scope (e := e) s x k) :
    JetAt .base k 1 (fun u => s.take l(u.1) u.2) (p, l(p).Y x) :=
  (h.pleat.motion _).euler hp (f := fun p => s.take l(p)) (h.shot_pulled hp hx g)

omit hp in
lemma shot_root (g : Scope (e := e) s x k) :
    JetAt .base k 1 (s.take r₀) x := by
  refine (fix_jet (h.shot_pulled Loom.zero hx g)).congr ?_
  exact h.compliant.start.mono fun t => by
    dsimp only
    rw [t.slow, h.compliant.origin.Y]; exact .rfl

omit h hp hx in section
lemma lump {a b : Hy ℝ} (ha : a ≺ σ) (hb : b ≺ σ) :
    ∃ c : Hy ℝ, c ≺ σ ∧ a ≲ c ∧ b ≲ c := by
  by_cases h : a ≲ b
  · exact ⟨_, hb, h, .rfl⟩
  · exact ⟨_, ha, .rfl, (show b ≺ a from h).bound⟩

lemma sq_lt : σ * σ ≺ σ := by ugrow [Loom.sigma_near, pulse.σ_pos]

structure Mark (c : Hy (P → Lilt e.θ)) (a : Hy ℝ) : Prop where
  lt : a ≺ σ
  sq : σ * σ ≲ a
  ahead : (B).Ahead U r₀ (fun p => l(p)) c
  reads : Ev (∀ p ∈ U, (B).Reads (voicing (Album.Base.beam e p)) (c p))
  diff : ∃ r : Hy ℝ, r ≲ a ∧
    (B).LiltGrade .base r 1 U H (fun p => l(p).film - (r₀).film - σ • (r₀).dfilm (c p))

end

omit hp hx in
lemma mark : ∃ c a, Mark (e := e) c a := by
  obtain ⟨c, g, hc⟩ := h.compliant.ahead
  obtain ⟨r, _, hr, d⟩ := g.diff
  obtain ⟨a, ha, h₁, h₂⟩ := lump hr sq_lt
  exact ⟨c, a, ha, h₂, g, hc, r, h₁, d⟩

def gap (s : Shot) (c : Hy (P → Lilt e.θ)) : Hy (P → TenField) :=
  fun p => s.take (l(p).film - (r₀).film - σ • (r₀).dfilm (c p))

variable {c : Hy (Cue e → Lilt e.θ)} {a : Hy ℝ}

lemma gap_jet (gc : Mark c a) (g : Scope (e := e) s x k) :
    JetAt .base k a (Function.uncurry (gap s c)) (p, x) := by
  obtain ⟨_, hr, d⟩ := gc.diff
  exact relax_jet (h.shot_grade hp hx d (.of_forall norm_one) le_rfl g) hr

omit hp hx in
lemma gap_apply [UIdx] (p : P) {x : Sp} (hx : x ∈ (B).E) :
    gap s c p x = s.take l(p) (l(p).Y x) - s.take r₀ x -
      σ • (s.take (c p) x + fderiv ℝ (s.take r₀) x ((c p).ξ x)) := by
  simp only [gap, Shot.take_sub, Shot.take_smul, Shot.film, Pi.sub_apply, Pi.smul_apply,
    Shot.dfilm _ _ _ h.root_proper.lit hx, h.compliant.origin.Y]
  rfl

omit hx in
lemma gap_ξ (gc : Mark c a) (x : Hy Sp) :
    AllJetAt .base a (fun u => l(u.1).ξ u.2 - σ • (c u.1).ξ u.2) (p, x) := by
  obtain ⟨_, hr, d⟩ := gc.diff
  intro k
  refine (relax_jet ((d.ξ p hp x k).mono (unfee (.of_forall norm_one) _)) hr).congr
    (.of_forall (.of_forall fun z => ?_))
  change _ = l(z.1).ξ z.2 - (r₀).ξ z.2 - _
  rw [h.compliant.origin.ξ, Pi.zero_apply, sub_zero]
  rfl

lemma shot_diff (g : Scope (e := e) s x k) :
    JetAt .base k σ (fun u => s.take l(u.1) (l(u.1).Y u.2) - s.take r₀ u.2) (p, x) := by
  obtain ⟨c, a, gc⟩ := h.mark
  apply peel gc.lt.bound (h.shot_grade hp hx gc.ahead.rate (.of_forall norm_one) le_rfl g)
  refine (h.gap_jet hp hx gc g).congr (.of_forall (.of_forall fun z => ?_))
  simp only [Function.uncurry, gap, Shot.take_sub, Shot.take_smul, Shot.film, h.compliant.origin.Y]
  rfl

/-! ## Nil responses -/

variable {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
local notation "rq" => Request.nil p ζ i
local notation "dr" => Finale.response rq
local notation "dl(" j ")" => Scroll.l (Process.response rq j)

omit h hp hx in section

variable (p ζ) in
structure MarkD (d : Hy (Duo (Lilt e.θ))) (a : Hy ℝ) : Prop where
  lt : a ≺ σ
  sq : σ * σ ≲ a
  ahead : (B).AheadPair ζ U r₀ (fun _ => l(p)) (fun _ j => dl(j)) (fun _ => d)
  reads : Ev (∀ j, (B).Reads (voicing (Album.Base.echo e ζ i (Duo.key j))) (d j))
  diff (j) : ∃ r : Hy ℝ, r ≲ a ∧
    (B).LiltGrade .base r ζ U H (fun _ => l(p).dfilm dl(j) - σ • (r₀).dfilm (d j))

variable (p ζ) in
def gapD (s : Shot) (d : Hy (Duo (Lilt e.θ))) : Hy (Duo TenField) :=
  fun j => s.take dl(j) ∘ l(p).Y - σ • s.take (d j)

end
include hz

omit hx in
lemma markD : ∃ d a, MarkD p ζ i d a := by
  obtain ⟨d, g, hd⟩ := h.compliant.pair_ahead (Loom.nil hp hz i)
  obtain ⟨r, _, hr, d₁⟩ := g.diff false
  obtain ⟨s, _, hs, d₂⟩ := g.diff true
  obtain ⟨b, hb, h₁, h₂⟩ := lump hr hs
  obtain ⟨a, ha, h₃, h₄⟩ := lump hb sq_lt
  refine ⟨d, a, ha, h₄, g, hd, ?_⟩
  rintro (_|_)
  · exact ⟨r, h₁.trans h₃, d₁⟩
  · exact ⟨s, h₂.trans h₃, d₂⟩

variable {d : Hy (Duo (Lilt e.θ))}

omit h hx in
lemma gapD_ξ (gd : MarkD p ζ i d a) (j) (x : Hy Sp) :
    AllJetAt .base a (dl(j).ξ - σ • (d j).ξ) x := by
  obtain ⟨_, hr, f⟩ := gd.diff j
  exact fun k => relax_jet ((fix_jet (f.ξ p hp x k)).mono (unfee hz _)) hr

omit hx in
lemma dξ (j) (x : Hy Sp) : AllJetAt .base σ dl(j).ξ x := by
  obtain ⟨d, a, gd⟩ := h.markD hp hz i
  exact fun k => peel gd.lt.bound
    ((fix_jet ((gd.ahead.rate j).ξ p hp x k)).mono (unfee hz _))
    (gapD_ξ hp hz i gd j x k)

lemma gapD_jet (gd : MarkD p ζ i d a) (j) (g : Scope (e := e) s x (k+1)) :
    JetAt .base k a (gapD p ζ i s d j) x := by
  have hc := advection_correct (S := l(p).Y) (f := s.take l(p))
    (fun n => fix_jet (h.forward hp x n)) Loom.sigma_near.bound gd.sq
    (fix_jet (h.shot hp hx g)) (h.shot_root hx g) (fix_jet (h.shot_diff hp hx g))
    (h.dξ hp hz i j x k) (gapD_ξ hp hz i gd j x k)
  obtain ⟨_, hr, f⟩ := gd.diff j
  refine ((relax_jet (fix_jet (h.shot_grade hp hx f hz le_rfl g.pred)) hr).sub hc).congr ?_
  filter_upwards [hx, h.licensed hp] with _ hx hl
  filter_upwards [h.axle.isOpen_E.eventually_mem hx] with z hz
  simp only [gapD, Pi.sub_apply, Function.comp_apply, Pi.smul_apply, Shot.take_sub, Shot.take_smul,
    Shot.dfilm _ _ _ h.root_proper.lit hz, Shot.dfilm _ _ _ hl.lit hz,
    h.compliant.origin.Y, id_eq, smul_add]
  abel

end Knot

/-! ## Regularity of the guide in a halo -/

def beamlet (p : P) : TenField := ((Album.Base.beam e) p).band.u.uncurry

def shaft (ζ : ℂ) (i : OKey e) (j : Bool) : TenField :=
  (Album.Base.echo e ζ i (Duo.key j)).band.u.uncurry

variable (e) in
def Daylight (x : Hy Sp) := Ev (x ∈ (B).D ∩ (B).fleet.clear)

variable (e) in
def Visible (x : Hy Sp) := 1 ≲ ‖(B).tag.coord x‖

variable (e) in
def Reach (x : Hy Sp) (k : ℕ) := Visible e x ∨ k ≤ e.θ.S / 2 + 10

variable (e) in
structure Canvas : Prop extends Knot e where
  wears : Wears (B).fleet (Layout.Suit.beam e)
  base_jet {x y : Hy Sp} (hx : Ev (x ∈ (B).D)) (hy : ‖y-x‖ ≺ 1)
    {k} (hk : Reach e x k) :
    JetAt .base k 1 (B).key.base y
  beam_jet {x y : Hy Sp} (hx : Ev (x ∈ (B).D)) (hy : ‖y-x‖ ≺ 1)
    {k} (hk : Reach e x k) {p : Hy P} (hp : Ev (p ∈ U)) :
    JetAt .base k 1 (Function.uncurry beamlet) (p, y)
  shaft_jet {x y : Hy Sp} (hx : Ev (x ∈ (B).D)) (hy : ‖y-x‖ ≺ 1)
    (hv : Visible e x) {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e) (j : Bool) :
    AllJetAt .base 1 (shaft ζ i j) y
  phase_jet {x y : Hy Sp} (hx : Daylight e x) (hy : ‖y-x‖ ≺ 1)
    (hv : Visible e x) : AllJetAt .base 1 Φ y

namespace Knot

variable (h : Knot e)
include h

local notation "step" => Fleet.step (fleet B)
local notation "outer" => Mold.D (M B) (tag B) 1.5 1.5

lemma step_eq (k : ℤ) : step k = k • tx (B).P 0 := by
  rw [Fleet.step, h.axle.period, ← Int.cast_smul_eq_zsmul ℝ k]
  simpa only [smul_zero] using! tx_smul (B).P (0 : V 3) k

variable {x y : Hy Sp}

lemma lands (hx : Ev (x ∈ (B).D)) (hy : ‖y-x‖ ≺ 1) :
    ∃ z ∈ closure (B).D, ∃ k : Hy ℤ, Near (𝓝 z) (x + step k) ∧ Near (𝓝 z) (y + step k) := by
  choose k hk using fun t => (existsUnique_add_zsmul_mem_Ico h.axle.P_pos t 0).exists
  have hu : Ev (‖x + step (k (x 0))‖ ≤ max (B).P 0.25) := by
    filter_upwards [hx] with _ hx
    rw [← tx_sp (x + _), norm_tx]
    apply max_le_max
    · rw [h.step_eq]
      change ‖x 0 + k (x 0) • (B).P‖ ≤ _
      rw [Real.norm_of_nonneg (hk _).1]
      simpa using (hk (x 0)).2.le
    · rw [sp_add, Fleet.step, sp_tx, add_zero]
      exact h.axle.sp_bound ((show (B).M.f x < 1 from hx.1).le.trans (by norm_num))
  obtain ⟨z, hz⟩ := exists_near_of_norm_le hu
  refine ⟨z, hz.closed isClosed_closure (hx.mono fun h' => subset_closure
    (h.axle.fleet_core.perD h' _)), _, hz, ?_⟩
  simpa [← add_assoc] using (show Near (𝓝 0) (y-x) from
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr hy)).add hz

lemma see {z : Sp} {k : Hy ℤ} (hx : Near (𝓝 z) (x + step k)) :
    Visible e x ↔ (B).tag.coord z ≠ 0 := by
  have g : Near (𝓝 ((B).tag.coord z)) ((B).tag.coord x) :=
    (hx.map h.axle.coord_cd.continuous.continuousAt).congr
      (.of_forall (by intro; rw [h.step_eq]; exact h.axle.tag_per.zsmul _ _))
  constructor
  · exact fun hx hz => near_zero_iff.mp (by simpa [hz] using g.norm) hx
  · intro hz
    by_contra hn
    exact hz (norm_eq_zero.mp (tendsto_nhds_unique g.norm (near_zero_iff.mpr hn)))

lemma visible_iff (hx : Ev (x ∈ (B).D)) (hy : ‖y-x‖ ≺ 1) :
    Visible e y ↔ Visible e x := by
  obtain ⟨z, _, k, h₁, h₂⟩ := h.lands hx hy
  rw [h.see h₁, h.see h₂]

lemma tall {z : Sp} (hz : z ∈ closure (B).D) (hv : (B).tag.coord z ≠ 0) : z ∈ outer :=
  h.plan.built.fit.choose_spec.2.nested (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hz hv

lemma wide_sub : outer ⊆ (B).M.D (B).tag 2 2 :=
  Mold.D_subset _ h.axle.sector_valid.weights (by norm_num) (by norm_num)

omit h in
lemma land_jet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {y v : Hy E} {z : E} {n : ℕ}
    (hp : Ev (Function.Periodic f v)) (hz : Near (𝓝 z) (y + v))
    (hc : ContDiffAt ℝ n f z) : JetAt .base n 1 f y :=
  (JetAt.of_near hc hz).slide (.of_forall (sub_neg_eq_add y v)) (hp.mono fun h =>
    .of_forall fun z => by beta_reduce; rw [sub_neg_eq_add, h])

omit h in
lemma beam_cd {z : Sp} {n : ℕ} (hf : ∀ p : P, ContDiffAt ℝ n (beamlet p) z) (p : P) :
    ContDiffAt ℝ n (Function.uncurry beamlet) (p, z) := by
  let b := Module.finBasis ℝ P
  have eq : Function.uncurry (beamlet (e := e)) =
      fun v => ∑ i, b.coord i v.1 • beamlet (b i) v.2 := by
    funext v
    let L : P →ₗ[ℝ] Ten ℝ := {
      toFun p := beamlet p v.2
      map_add' p q := by unfold beamlet; rw [map_add]; rfl
      map_smul' c p := by unfold beamlet; rw [map_smul]; rfl }
    simpa only [map_sum, map_smul] using! congrArg L (b.sum_repr v.1).symm
  rw [eq]
  exact ContDiffAt.sum fun i _ =>
    ((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp _ contDiffAt_fst).smul
      ((hf _).comp _ contDiffAt_snd)

lemma voice (p : P) : Laser.Band.Voice (B).τ (B).venue (Album.Base.beam e p).band :=
  h.album.real p (.const _)

lemma base_low {k} (hk : k ≤ e.θ.S/2+10) (z : Sp) : ContDiffAt ℝ k (B).key.base z := by
  obtain ⟨_, g⟩ := h.socket.on_air.sound
  exact (Ground.Iso_class (k := k) (Ground.Iso_of_le g
    ((Nat.succ_le_succ hk).trans (by unfold Turf.sound; upar at h.valid.tower))) isOpen_univ).at trivial

lemma beam_low [StateAPI] (hr : (B).τ.Ready)
    {k} (hk : k ≤ e.θ.S/2+10) (p : P) (z : Sp) : ContDiffAt ℝ k (beamlet p) z := by
  have b := Laser.Band.tsupport_tape (ev_const.mp (h.voice p).melody.box)
  obtain ⟨_, g⟩ := (ev_const.mp (h.voice p).loop).volume hr
    ⟨_, h.plan.venue_pos, fun _ hy => (b (subset_closure hy)).1⟩
  exact (Ground.Iso_class (k := k) (Ground.Iso_of_le (Body.volume_iff.mp g).1
    ((Nat.succ_le_succ hk).trans (by upar at h.valid.tower))) isOpen_univ).at trivial

lemma base_per : Function.Periodic (B).key.base (tx (B).P 0) := by
  intro z
  change (B).τ.tip.u.uncurry _ = _
  rw [Ground.uncurry_apply, sp_add, sp_tx, add_zero]
  exact congrFun (h.socket.on_air.periodic.u (z 0)) _

lemma beam_per (p : P) : Function.Periodic (beamlet p) (tx (B).P 0) := by
  intro z
  let u := Laser.Band.u (Album.Base.beam e p).band
  have hh : u (z 0 + ((1 : ℤ) : ℝ) * (B).P) = u (z 0) :=
    congrArg (fun s => s.u (z 0)) (ev_const.mp (h.voice p).loop).2.1
  rw [Int.cast_one, one_mul] at hh
  change u.uncurry _ = _
  rw [Ground.uncurry_apply, sp_add, sp_tx, add_zero]
  exact congrFun hh _

lemma canvas [Requested] [Optics.Threats] [Layout.World]
    [StateAPI] [Cal.SiteCore] [Cal.SiteData] [Stage] [Gear.Climate]
    [Wedge.StageAPI] [Wedge.RegularityAPI] [RenderBaseAPI] [StoryAPI] [LatchAPI] [PaletteAPI]
    [Layout.Wedges]
    (he : Requested.valid e) : Canvas e := by
  have r := RenderBaseAPI.rendered he
  have v := h.plan.vocal r
  have c : (B).fleet.Core outer :=
    (Layout.Wedges.license he).core h.plan.built (fun _ hx => v.smooth_i hx) (by norm_num) (by norm_num)
  refine ⟨h, (Layout.World.valid he).safe.jacket.toWears, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy n hn
    obtain ⟨z, hz, k, h₁, h₂⟩ := h.lands hx hy
    apply land_jet (.of_forall (by intro; rw [h.step_eq]; exact h.base_per.zsmul _)) h₂
    rcases hn with hv|hn
    · exact (v.sounds.away.std_contDiffAt (h.wide_sub (h.tall hz ((h.see h₁).mp hv)))).of_le
        (WithTop.coe_le_coe.mpr le_top)
    exact h.base_low hn z
  · intro x y hx hy n hn p hp
    obtain ⟨z, hz, k, h₁, h₂⟩ := h.lands hx hy
    obtain ⟨q, hq⟩ := exists_near_of_norm_le ((Loom.mem.mpr hp).mono fun g => g.le)
    refine land_jet (v := (0, step k)) (z := (q, z)) (.of_forall ?_) ?_ (beam_cd (fun p => ?_) q)
    · intro _ a
      rw [h.step_eq]
      change beamlet (a.1+0) _ = _
      rw [add_zero]
      exact (h.beam_per a.1).zsmul _ _
    · exact (hq.prodMk h₂).congr (.of_forall (Prod.ext (add_zero _).symm rfl))
    · rcases hn with hv|hn
      · exact ((v.sounds_song (h.plan.voice (h.voice p)).1).away.std_contDiffAt
          (h.wide_sub (h.tall hz ((h.see h₁).mp hv)))).of_le (WithTop.coe_le_coe.mpr le_top)
      exact h.beam_low r.bare.ready hn p z
  · intro x y hx hy hv ζ hζ i j
    have note := h.plan.choir StateAPI.st_valid (h.album.nil ζ hζ i)
      (Bound.const ‖Duo.key j‖)
    refine (v.sounds_song note.input).away.jet_coord ?_
      (Budget.of_bound _ ((h.visible_iff hx hy).mpr hv))
    obtain ⟨z, hz, k, h₁, h₂⟩ := h.lands hx hy
    have ho : IsOpen outer := (h.plan.built.fit.choose_spec.2.roomy_D
      (by norm_num) (by norm_num)).isOpen
    refine (h₂.mem (ho.mem_nhds (h.tall hz ((h.see h₁).mp hv)))).mono fun g => h.wide_sub ?_
    simpa [Fleet.step_neg] using! c.perD g (-k)
  · intro x y hx hy hv n
    obtain ⟨z, hz, k, h₁, h₂⟩ := h.lands (hx.mono fun g => g.1) hy
    have he' : z ∈ closure (B).fleet.clear :=
      h₁.closed isClosed_closure (hx.mono fun g => subset_closure
        (((B).fleet.add_step_mem_clear ..).mpr g.2))
    have j := (Layout.World.valid he).safe.jacket
    exact land_jet (.of_forall (by intro; rw [h.step_eq]; exact j.per_φ.zsmul _)) h₂
      ((j.cd_core c (h.tall hz ((h.see h₁).mp hv)) (c.clear_exterior he')).2.of_le
        (WithTop.coe_le_coe.mpr le_top))

end Knot

end

/-! ## Eulerian estimates -/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section

variable {X E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma split_seg {x y : E} {a b : X} {z : E × X}
    (h : z ∈ segment ℝ (x, a) (y, b)) :
    z.1 ∈ segment ℝ x y ∧ z.2 ∈ segment ℝ a b := by
  obtain ⟨i, j, h₁, h₂, h₃, rfl⟩ := h
  exact ⟨⟨i, j, h₁, h₂, h₃, rfl⟩, ⟨i, j, h₁, h₂, h₃, rfl⟩⟩

variable {f g : Hy (X → E)} {h : Hy (E → F)} {x : Hy X}
variable {k : ℕ} {a : Hy ℝ}

lemma cont_center (hf : JetAt .base k 1 (fun y => f y - f x) x) :
    Ev (ContinuousAt f x) :=
  hf.cd.mono fun hc => by simpa using hc.continuousAt.add_const (f x)

lemma taylor_shift [CompleteSpace F]
    (hfg : JetAt .base k a (f-g) x)
    (hf : JetAt .base k 1 (fun y => f y - f x) x)
    (hg : JetAt .base k 1 (fun y => g y - g x) x)
    (hh : ∀ z : Hy E, Ev (z ∈ segment ℝ (f x) (g x)) → JetAt .base (k + 2) 1 h z) :
    JetAt .base k (a*a)
      (fun y => h (f y) - h (g y) - fderiv ℝ h (g y) (f y - g y)) x := by
  have hd : JetAt .base k a (fun y => (f y, g y) - (g y, g y)) x :=
    hfg.prodMk (by simpa using JetAt.zero)
  have hc (z : Hy (E×E)) (hz : Ev (z ∈ segment ℝ (f x, g x) (g x, g x))) :
      JetAt .base (k+1) 1 (chord h) z := by
    apply JetAt.chord (x := z.1) (y := z.2)
    refine fun w hw => hh _ ((hz.and hw).mono fun ⟨hz, hw⟩ => ?_)
    obtain ⟨h₁, h₂⟩ := split_seg hz
    simp only [segment_same, mem_singleton_iff] at h₂
    exact (convex_segment ..).segment_subset h₁ (h₂.symm ▸ right_mem_segment ..) hw
  have j := hd.comp_sub_centered (hf.prodMk hg) (hg.prodMk hg) hc (.const k)
  simp only [one_mul, chord_diag] at j
  apply (j.clm_apply hfg (.const k)).congr
  have ht : Ev (∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ 1 h z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (hh z hz).cd.mono fun g => g.of_le (by exact_mod_cast (show 1 ≤ k+2 by omega))
  filter_upwards [ht, cont_center hf, cont_center hg] with _ ht hf hg
  exact ((hf.prodMk_nhds hg).eventually (eventually_chord_apply_sub ht)).mono fun y hy => by
    exact congrArg (· - fderiv ℝ h (g y) (f y - g y)) hy.symm

end

attribute [local instance] makeOuter makeData

-- Elementary lemmas in the common campaign context.

set_option linter.unusedSectionVars false
variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Layout.Suit] [Tracks] [Aperture.Data]
variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]
variable {e : Cal.Env}

local notation "P" => Cue e
local notation "B" => board e
local notation "pa" => Finale.path e
local notation "m" => Finale.env e
local notation "U" => disk e
local notation "Φ" => Beam.φ (Layout.Suit.beam e)
local notation "r₀" => Process.root e
local notation "τ₀" => Base.show0 e
local notation "l(" q ")" => Scroll.l (Process.path e q)
local notation "σ" => Scale.σ pulse

namespace Canvas

open Knot

variable (h : Canvas e) {p : Hy (Cue e)} (hp : Ev (p ∈ disk e))
variable {k : ℕ} {x y : Hy Sp}

lemma near_self (x : Hy Sp) : ‖x-x‖ ≺ 1 := near_zero_iff.mp (by simp; exact Near.const _)

include h

lemma scope (hk : Reach e x k) : Scope (e := e) .field x k := by
  refine hk.imp id fun g =>
    (Nat.cast_le (α := ℝ)).mpr g |>.trans ?_
  unfold Shot.depth baseDrop
  upar at h.valid.tower

lemma guide [UIdx] (p : P) :
    guideU e p = (B).key.base + σ • beamlet p := by
  have hh : ((Album.Base.zero e).band.u).uncurry = (B).key.base :=
    congrArg (fun t => t.u.uncurry) h.album_take
  rw [← hh]; rfl

lemma guide_zero [UIdx] : guideU e 0 = (B).key.base := by
  have hz : beamlet (0:P) = 0 := by rw [beamlet, map_zero]; rfl
  rw [h.guide, hz, smul_zero, add_zero]

lemma root_base {x} (hx : x ∈ (B).E) : (r₀).g x = (B).key.base x :=
  h.compliant.origin.field hx

lemma root_deriv {x} (hx : x ∈ (B).E) :
    fderiv ℝ (r₀).g x = fderiv ℝ (B).key.base x :=
  EventuallyEq.fderiv_eq ((h.axle.isOpen_E.eventually_mem hx).mono fun _ hy => h.root_base hy)

include hp

lemma move_seg (hy : Ev (y ∈ segment ℝ (l(p).Y x) x)) : ‖y-x‖ ≺ 1 :=
  Bound.trans_strict (.of_abs_le (hy.mono fun hy => by
    rw [abs_norm, abs_norm]
    apply mem_closedBall_iff_norm.mp
    exact (convex_closedBall ..).segment_subset
      (mem_closedBall_iff_norm.mpr le_rfl)
      (Metric.mem_closedBall_self (norm_nonneg _)) hy)) (h.y_near hp x)

def jointY : Hy (P × Sp → Sp) := fun u => l(u.1).Y u.2

lemma joint_move (x : Hy Sp) :
    AllJetAt .base σ (fun u => (u.1, jointY u) - u) (p, x) :=
  (show AllJetAt .base σ (fun u => u.1-u.1) (p, x) by simpa using AllJetAt.zero).prodMk
    (h.forward hp x)

lemma joint_y (x : Hy Sp) :
    AllJetAt .base 1 (fun u => jointY u - jointY (p, x)) (p, x) :=
  (center_move (h.joint_move hp x) Loom.sigma_near.bound).snd

lemma beam_shift (hx : Ev (x ∈ (B).D)) (hk : Reach e x (k+1)) :
    JetAt .base k σ (fun u => beamlet u.1 (jointY u) - beamlet u.1 u.2) (p, x) := by
  have hh (z : Hy (P × Sp)) (hz : Ev (z ∈ segment ℝ (p, l(p).Y x) (p, x))) :
      JetAt .base (k+1) 1 (Function.uncurry beamlet) z :=
    h.beam_jet hx (h.move_seg hp (hz.mono fun g => (split_seg g).2)) hk
      ((hz.and hp).mono fun ⟨g, hp⟩ => by
        have he := (split_seg g).1
        rw [segment_same, mem_singleton_iff] at he; rw [he]; exact hp)
  simpa only [one_mul] using!
    (h.joint_move hp x k).comp_sub_centered (g := id)
      (center_move (h.joint_move hp x) Loom.sigma_near.bound k) (center_id _ k) hh (.const k)

lemma shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Hy (Sp → E)} (hf : ∀ y : Hy Sp, ‖y-x‖ ≺ 1 → JetAt .base (k+1) 1 f y) :
    JetAt .base k σ (fun u => f (jointY u) - f u.2) (p, x) := by
  simpa only [one_mul] using!
    (h.forward hp x k).comp_sub_centered (h.joint_y hp x k) (center_id _ k).snd
      (fun y hy => hf y (h.move_seg hp hy)) (.const k)

omit h hp in
lemma pred (hk : Reach e x (k+1)) : Reach e x k :=
  hk.imp_right (le_trans (Nat.le_succ _))

lemma slow_jet (hx : Ev (x ∈ (B).E)) (hk : Reach e x (k+2))
    {c : Hy (P → Lilt e.θ)} {a : Hy ℝ} (gc : Mark c a) :
    JetAt .base k a (fun u => l(u.1).g u.2 - guideU e u.1 u.2) (p, l(p).Y x) := by
  apply (h.pleat.motion _).euler hp (f := fun p => l(p).g - guideU e p)
  have hd := hx.mono fun g => g.1
  have gap := h.gap_jet hp hx gc (h.scope (pred (pred hk)))
  have t := taylor_shift (f := jointY) (h.forward hp x k) (h.joint_y hp x k)
    (center_id _ k).snd (fun y hy => h.base_jet hd (h.move_seg hp hy) hk)
  have b := (h.beam_shift hp hd (pred hk)).const_smul (c := σ) .rfl
  have j := ((h.base_jet hd (near_self _) (pred hk)).fderiv.comp_centered
    (f := Prod.snd) (center_id (p, x) k).snd (.const k)).clm_apply (h.gap_ξ hp gc x k) (.const k)
  simp only [one_mul] at j
  refine ((gap.sub (relax_jet (t.add b) gc.sq)).sub j).congr ?_
  filter_upwards [hp, hx, gc.reads] with _ hp hx hr
  filter_upwards [continuousAt_fst.eventually (h.pleat.openU.eventually_mem hp),
    continuousAt_snd.eventually (h.axle.isOpen_E.eventually_mem hx)] with u hu hz
  have hc : (c u.1).g u.2 = beamlet u.1 u.2 := (hr _ hu).field hz
  have he : jointY u - u.2 = l(u.1).ξ u.2 := add_sub_cancel_left _ _
  simp only [Pi.sub_apply, Pi.add_apply, Function.uncurry, h.gap_apply _ hz, Shot.take, hc,
    h.root_base hz, h.root_deriv hz, h.guide, Pi.smul_apply, map_sub, map_smul, he,
    smul_add, smul_sub]
  abel

local notation "back " y:max => Z e p y

lemma daylight (hy : Ev (y ∈ outside e B p)) : Daylight e (back y) := by
  have g := h.registration hp
  filter_upwards [hy, g.right, g.domain (back y), g.clear (back y)] with _ hy hr hd hc
  rw [hr] at hd hc
  exact ⟨hd.mp hy.1, hc.mp hy.2⟩

lemma entry (hy : Ev (y ∈ outside e B p)) : Ev (back y ∈ (B).E) :=
  (h.daylight hp hy).mono fun g => ⟨g.1, h.axle.fleet_core.clear_subset g.2⟩

lemma aft (y : Hy Sp) : Ev (l(p).Y (back y) = y) := (h.fit hp).mono fun g => g.right _

lemma aft_p (y : Hy Sp) : Ev ((p, l(p).Y (back y)) = (p, y)) := (h.aft hp y).mono (congrArg _)

lemma aft_t (y : Hy Sp) (t : Hy ℝ) : Ev ((l(p).Y (back y), t) = (y, t)) :=
  (h.aft hp y).mono (congrArg (·, t))

lemma aft_pt (y : Hy Sp) (t : Hy ℝ) : Ev ((p, l(p).Y (back y), t) = (p, y, t)) :=
  (h.aft_t hp y t).mono (congrArg _)

lemma back_near (y : Hy Sp) : ‖y-back y‖ ≺ 1 :=
  Bound.trans_strict (.of_ev_eq (.of_forall (norm_sub_rev ..))) (h.z_near hp y)

lemma vis (hy : Ev (y ∈ outside e B p)) (hv : OffTip e B y) : Visible e (back y) :=
  (h.visible_iff ((h.entry hp hy).mono fun g => g.1)
    (h.back_near hp y)).mp
    (by_contradiction hv)

lemma slow (hy : Ev (y ∈ outside e B p)) (hk : Reach e (back y) (k+2)) :
    Small k σ (fun u => (rep e u.1).g u.2 - guideU e u.1 u.2) (p, y) := by
  obtain ⟨_, _, gc⟩ := h.mark
  exact small_of_jet ((h.slow_jet hp (h.entry hp hy) hk gc).congr_point (h.aft_p hp y)) gc.lt

lemma fixed_current {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (Sp → F)} {a : Hy ℝ}
    (hf : JetAt .base k a (f ∘ l(p).Y) (back y)) :
    JetAt .base k a f y := by
  have j : AllJetAt .base σ ((Z e p)-id) y := fun k => fix_jet (h.backward hp y k)
  exact (hf.comp_centered (center_move j Loom.sigma_near.bound k) (.const k)).congr
    ((h.registration hp).right.mono fun hr => .of_forall fun w => congrArg _ (hr w).symm)

section

variable {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
local notation "rq" => Request.nil p ζ i
local notation "dr" => Finale.response rq
local notation "dl(" j ")" => Scroll.l (Process.response rq j)

include hz in
lemma dslow (j) (hy : Ev (y ∈ outside e B p)) (hv : OffTip e B y) :
    AllSmall σ
      ((drep e p ζ i j).g - ((Album.guide e).grad p (.nil ζ i j)).band.u.uncurry) y := by
  obtain ⟨d, a, g⟩ := h.markD hp hz i
  simp only [guide_nil]
  intro k
  apply small_of_jet _ g.lt
  apply h.fixed_current hp
  have hx := h.entry hp hy
  have hv := h.vis hp hy hv
  have gap := h.gapD_jet hp hx hz i g j (k := k) (s := .field) (.inl hv)
  have t := fix_jet (h.shift hp (k := k) (fun z ez =>
    h.shaft_jet (hx.mono fun g => g.1) ez hv hz i j (k+1)))
  apply (gap.sub (relax_jet (t.const_smul (c := σ) .rfl) g.sq)).congr
  filter_upwards [hx, g.reads] with _ hx hr
  filter_upwards [h.axle.isOpen_E.eventually_mem hx] with z hz
  change dl(j).g (l(p).Y z) - σ • shaft ζ i j (l(p).Y z) =
    (dl(j).g _ - σ • (d j).g z) - σ • (shaft ζ i j _ - _)
  have hh : (d j).g z = shaft ζ i j z := (hr j).field hz
  rw [hh, smul_sub]
  abel

end

lemma slow_base_pulled (hx : Ev (x ∈ (B).E)) (hk : Reach e x (k+1)) :
    JetAt .base k σ (fun u => (l(u.1).g - (B).key.base) (jointY u)) (p, x) := by
  have t := h.shot_diff hp hx (h.scope (pred hk))
  have s := h.shift hp (fun _ hy => h.base_jet (hx.mono fun g => g.1) hy hk)
  refine (t.sub s).congr ?_
  filter_upwards [hx] with _ hx
  filter_upwards [continuousAt_snd.eventually (h.axle.isOpen_E.eventually_mem hx)] with u hu
  change _ = (l(u.1).g (jointY u) - (r₀).g u.2) - _
  rw [h.root_base hu, sub_sub_sub_cancel_right]
  rfl

lemma slow_base (hy : Ev (y ∈ outside e B p)) (hk : Reach e (back y) (k+1)) :
    JetAt .base k σ (fun u => l(u.1).g u.2 - (B).key.base u.2) (p, y) :=
  ((h.pleat.motion _).euler hp (f := fun p => l(p).g - (B).key.base)
    (h.slow_base_pulled hp (h.entry hp hy) hk)).congr_point (h.aft_p hp y)

omit hp in
lemma slow_grain :
    Grain .base U (fun p => (B).now l(p)) (fun _ => σ) (2+16)
      (fun p => l(p).g - (B).key.base) :=
  (h.pleat.motion _).current fun _ hp _ hx => h.slow_base_pulled hp hx
    (.inr (by upar at h.valid.tower))

omit h hp in
lemma steady_const {a : Hy ℝ} (ha : Ev (0 < a)) : Steady (fun _ => a) :=
  ⟨ha.mono fun g _ => g, .of_forall continuous_const, fun _ _ _ => .rfl⟩

lemma wide : ∃ f : Hy TenField, Ev (EqOn f (rep e p).g (outside e B p)) ∧
    ∀ t, ∀ᶠ x in 𝓝 ((B).X (tx t 0)), TendsCAt 2 uf @f (B).key.base x := by
  refine ⟨(B).cloth l(p) (l(p).g - (B).key.base) + (B).key.base, ?_,
    fun _ => .of_forall fun x => tends_of_small (k := 2)
      (h.base_low (by omega) x) fun y _ => ?_⟩
  · filter_upwards [h.fit hp] with _ hf
    rw [h.outside_eq]
    intro y hy
    change (B).Fitted l(p) at hf
    rw [Pi.add_apply, h.axle.cloth_front hf _ hy, Pi.sub_apply, sub_add_cancel]
    rfl
  · simp only [add_sub_cancel_right]
    have g := h.axle.grain_cloth (h.pleat.motion _) (steady_const pulse.σ_pos) h.slow_grain
    exact small_of_jet (fix_jet (g.everywhere hp y)) Loom.sigma_near

/-! ## Away -/

local notation "β" => Scale.poly pulse
local notation "η" => Scale.a pulse
local notation "μ" => Scale.slim pulse

omit h hp in section

lemma sa : σ ≲ η :=
  (show σ ≺[pulse.sub] η by ugrow [pulse.σ_sub, pulse.a_sub, pulse.a_pos]).strict.bound

lemma asqrt : η ≺[μ] Real.sqrt σ := by
  have sq : Ev (Real.sqrt σ ^ 2 = σ) := pulse.σ_pos.mono fun g => Real.sq_sqrt g.le
  ugrow [sq, pulse.σ_eq, pulse.L_slim, pulse.a_pos]

lemma slim_small {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {x : Hy E}
    (hf : AllJetAt μ η f x) : AllSmall (Real.sqrt σ) f x :=
  fun k =>
    let g := Frail.of_jet (hf k) asqrt
    ⟨g.1, g.2.strict⟩

def Bleach {z : Hy ℂ} (_hz : Ev (‖z‖ = 1)) (d : Hy (P → Defect)) :=
  ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[β] 1 ∧ (B).Pale z U a d

end

section

variable {z : Hy ℂ} {hz : Ev (‖z‖ = 1)} {d : Hy (Cue e → Defect)}
variable (hd : Bleach hz d) (hx : Ev (x ∈ (board e).E)) (hv : Visible e x)

include hd hx hv

lemma bleached_del (t : Hy ℝ) (k : ℕ) :
    Frail β k 1 (fun u => (d u.1).1 u.2) (p, x, t) := by
  obtain ⟨_, _, ha, g⟩ := hd
  exact Frail.of_jet ((h.axle.soundA_jet g.del hp hx t k (.inl hv)).mono (unfee hz _)) ha

lemma bleached_eik (hr : Ev (x ∈ (B).rays 9)) (k : ℕ) :
    Frail β k 1 (fun u => (d u.1).2 u.2) (p, x) := by
  obtain ⟨_, _, ha, g⟩ := hd
  obtain ⟨ℓ, he, hex⟩ := exists_lens hx
  have hl := h.axle.r_lower he
    (Bound.trans hv (.of_ev_eq (hex.mono fun e => by rw [e])))
  refine (Frail.of_jet ((h.axle.warp_cam β 1 p he).raw_base (g := fun q => (d q).2)
    (g.eik.uses hp he ((hex.and hr).mono fun ⟨e, g⟩ => e.symm ▸ g)) k)
      ?_).congr_point (hex.mono (congrArg _))
  have hf : Ev ((B).fee z ℓ.x = 1) := hz.mono fun g => fare_of_unit _ g _
  simp only [Real.rpow_neg_one]
  have hb : ℓ.r⁻¹ ≲ 1 := by ugrow [hl]
  have hb' : ℓ.r⁻¹ ^ k ≲ 1 := by simpa using hb.pow k
  ugrow [hf, hb, hb', ha]

end

local notation "fq" => (Scale.K pulse)⁻¹
local notation "quill" => fun q : P => Scroll.ink (Process.path e q) fq (m q)

omit hp in
lemma ink : Bleach (z := 1) (.of_forall norm_one) (quill) :=
  h.finale.press.pale

lemma del_eq :
    Ev ((defect e B p).1 = Exterior.del fq (m p) (rep e p)) :=
  (h.param_eq hp).mono fun he => by rw [defect, he]; rfl

lemma del_germ (t : Hy ℝ) :
    Ev ((fun u : P × Pad => (defect e B u.1).1 u.2) =ᶠ[𝓝 (p, y, t)]
      fun u => Exterior.del fq (m u.1) (rep e u.1) u.2) :=
  joint hp (f := fun q => (defect e B q).1) (g := fun q => Exterior.del fq (m q) (rep e q))
    (fun _ => h.del_eq) _

variable (hy : Ev (y ∈ outside e (board e) p)) (hv : Visible e (Z e p y))

include hy hv

lemma fades_del (t : Hy ℝ) (k : ℕ) :
    Frail β k 1 (fun u => (defect e B u.1).1 u.2) (p, y, t) :=
  (((h.pleat.motion _).frailA hp
    (f := fun q => Exterior.del fq (m q) (rep e q))
    (h.bleached_del hp h.ink (h.entry hp hy) hv t k)).congr_point (h.aft_pt hp y t)).congr
      (h.del_germ hp t)

lemma fades_eik (hr : Ev (back y ∈ (B).rays 9)) (k : ℕ) :
    Frail β k 1 (fun u => (defect e B u.1).2 u.2) (p, y) :=
  ((h.pleat.motion _).frail hp
    (f := fun q => (defect e B q).2)
    (h.bleached_eik hp h.ink (h.entry hp hy) hv hr k)).congr_point (h.aft_p hp y)

lemma amp (t : Hy ℝ) :
    AllJetAt μ η (fun u => (rep e u.1).amp u.2) (p, y, t) :=
  fun k => (h.pleat.jet_amp hp (h.entry hp hy) hv t k).congr_point (h.aft_pt hp y t)

lemma phase : AllJetAt μ η (fun u => (rep e u.1).φ u.2 - Φ u.2) (p, y) := by
  intro k
  have s := relax_jet (h.shift hp (fun z hz => h.phase_jet (h.daylight hp hy) hz hv (k+1))) sa
  refine ((h.pleat.motion _).euler hp (f := fun q => (rep e q).φ - Φ)
    (((h.pleat.phase_ref hp (h.entry hp hy) hv k).sub (s.mono_budget (Budget.base_le _))).congr
      (.of_forall (.of_forall fun z => (sub_sub_sub_cancel_right ..).symm)))).congr_point
      (h.aft_p hp y)

lemma fades_u (k : ℕ) :
    Frail β k 1 (fun u' => u e u'.1 u'.2 - (rep e u'.1).eval pulse.K u'.2) (p, y) := by
  apply ((h.pleat.wing hp (h.entry hp hy) k (.inl hv)).congr_point (h.aft_p hp y)).congr
  filter_upwards [h.u_joint hp hy, h.pleat.raw hp hv, h.aft_p hp y] with _ ha he ep
  erw [ep] at he
  exact (ha.trans he).mono fun _ g => sub_eq_iff_eq_add'.mpr g

lemma away : Wrap.Away e B Φ p y where
  slow _ := h.slow hp hy (.inl hv)
  amp t := slim_small (h.amp hp hy hv t)
  phase := slim_small (h.phase hp hy hv)
  del := h.fades_del hp hy hv
  eik := h.fades_eik hp hy hv
  eval := h.fades_u hp hy hv

omit hv

lemma del_joint (t : Hy ℝ) (k : ℕ) :
    Ev (ContDiffAt ℝ k (fun u => (defect e B u.1).1 u.2) (p, y, t)) := by
  obtain ⟨ℓ, he, hx⟩ := exists_lens (h.entry hp hy)
  obtain ⟨_, _, _, g⟩ := h.ink
  have j := ((h.axle.warp_cam β 1 p he).pad t).raw_base
    (g := fun q => (quill) q |>.1) (g.del.uses hp he t) k
  exact ((((h.pleat.motion _).eulerA hp
    (f := fun q => Exterior.del fq (m q) (rep e q))
    (j.congr_point (hx.mono (congrArg (fun x => (p, x, t)))))).congr_point
      (h.aft_pt hp y t)).congr (h.del_germ hp t)).cd

lemma eval_tiny (hk : (k:ℝ) ≤ (B).baseDrop) :
    Frail β k 1 (fun z => u e z.1 z.2 - (rep e z.1).eval pulse.K z.2) (p, y) :=
  ((h.pleat.eval_tiny hp (h.entry hp hy) hk).congr_point (h.aft_p hp y)).congr
    ((h.u_joint hp hy).mono fun g => g.sub .rfl)

omit hy in
lemma near_a (hc : ‖(B).tag.coord y‖ ≲ η) : ‖(B).tag.coord (back y)‖ ≲ η := by
  have g := (Budget.bound_base.mp (h.coord_diff hp y).val).trans sa
  exact Bound.trans (.of_abs_le ((h.coord_eq hp).mono fun e => by
    rw [e, abs_norm]
    exact (norm_le_norm_sub_add ..).trans (le_abs_self _))) (g.add hc)

lemma general : General e B Φ p y where
  away hv := h.away hp hy (h.vis hp hy hv)
  circular := h.circular hp hy
  support := h.support hp hy
  slow := h.slow hp hy (.inr (by omega))
  eval := h.eval_tiny hp hy (by unfold baseDrop; upar at h.valid.tower)
  fast_joint k := by
    filter_upwards [h.pleat.fast_cd hp (h.entry hp hy) k, h.aft_p hp y] with _ g e
    rw [← e]; exact g
  fast_zoom := by
    refine (h.pleat.fast_zoom hp (h.entry hp hy) (by unfold baseDrop; upar at h.valid.tower)).congr ?_
    filter_upwards [h.aft hp y] with _ e
    erw [e]
    exact .rfl
  fast_small hc :=
    (h.pleat.fast_tiny hp (h.entry hp hy) (by unfold baseDrop; upar at h.valid.tower)
      (h.near_a hp hc)).congr_point (h.aft_p hp y)
  del_joint := h.del_joint hp hy

/-! ## Nil -/

section

variable {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
local notation "rq" => Request.nil p ζ i
local notation "dr" => Finale.response rq
local notation "dl(" j ")" => Scroll.l (Process.response rq j)

local notation "quill₀" => Scroll.ink (Process.path e p) fq (m p)
local notation "dquill" j:max => Scroll.dink (Process.path e p) (Process.response rq j)
    fq (m p) (Finale.denv rq 0 j) (rhs rq j)

omit h hp hy in
lemma nil_zero (j) [UIdx] : rhs rq j = 0 := smul_zero _

include hz

omit hy in
lemma dink (j) : Bleach hz (fun _ : P => dquill j) :=
  (h.twist (Loom.nil hp hz i)).press.pale j

omit hy hz in
lemma frozen : Bleach (z := 1) (.of_forall norm_one) (fun _ : P => quill₀) :=
  (h.pleat.freeze hp).press.pale

omit hy in
lemma unit_dξ (j) (x : Hy Sp) :
    AllJetAt .base σ (fun u => dl(j).ξ u.2) (p, x) :=
  fun k => (h.dξ hp hz i j x k).comp_centered (f := Prod.snd)
    (center_id _ k).snd (.const k)

include hv

lemma fades_deik (j) (hr : Ev (back y ∈ (B).rays 9)) (k : ℕ) :
    Frail β k 1 (ddefect e B p ζ i j).2 y :=
  (fix_frail (((h.pleat.freeze hp).motion _).frail_d hp (dl := fun _ => dl(j))
    (f := fun _ => (defect e B p).2) (g := fun _ => (ddefect e B p ζ i j).2)
    (h.bleached_eik hp (h.frozen hp) (h.entry hp hy) hv hr (k+1))
    (h.bleached_eik hp (h.dink hp hz i j) (h.entry hp hy) hv hr k)
    ((h.unit_dξ hp hz i j _ k).mono_budget (Budget.base_le _))
    (by ugrow [pulse.σ_poly]))).congr_point (h.aft hp y)

lemma fades_ddel (j) (t : Hy ℝ) (k : ℕ) :
    Frail β k 1 (ddefect e B p ζ i j).1 (y, t) := by
  refine ((fix_frail (((h.pleat.freeze hp).motion _).frailA_d hp (dl := fun _ => dl(j))
    (f := fun _ => Exterior.del fq (m p) (rep e p))
    (g := fun _ =>
      dDel fq (m p) (Finale.denv rq 0 j) (rep e p) (drep e p ζ i j) - rhs rq j ∘ Prod.fst)
    (h.bleached_del hp (h.frozen hp) (h.entry hp hy) hv t (k+1))
    (h.bleached_del hp (h.dink hp hz i j) (h.entry hp hy) hv t k)
    ((h.unit_dξ hp hz i j _ k).mono_budget (Budget.base_le _))
    (by ugrow [pulse.σ_poly]))).congr_point (h.aft_t hp y t)).congr ?_
  filter_upwards [h.param_eq hp, h.dparam_eq hp hz i j] with _ he hd
  rw [ddefect, he, hd, nil_zero]
  exact .of_forall fun _ => (sub_zero _).symm

lemma damp (j) (t : Hy ℝ) :
    AllSmall (Real.sqrt σ) (drep e p ζ i j).amp (y, t) := by
  have hr := Loom.nil hp hz i
  exact slim_small fun k =>
    ((fix_jet ((h.freeze hr).jet_damp (h.twist hr) hp (h.entry hp hy) hv j t k)).mono
      (unfee hz _)).congr_point (h.aft_t hp y t)

lemma dphase (j) :
    AllSmall (Real.sqrt σ) (drep e p ζ i j).φ y := by
  have hr := Loom.nil hp hz i
  exact slim_small fun k =>
    (fix_jet ((h.freeze hr).sharp_dphase (h.twist hr) hp (h.entry hp hy) hv j hz
      (fun n => (relax_jet (h.unit_dξ hp hz i j _ n) sa).mono_budget (Budget.base_le _)) k)).congr_point
        (h.aft hp y)

lemma fades_du (j) (k : ℕ) :
    Frail β k 1 (du e p ζ i j - deval e p ζ i j) y := by
  have hr := Loom.nil hp hz i
  have hx := h.entry hp hy
  refine (((fix_frail ((h.freeze hr).dwing (h.twist hr) hp hx j k (.inl hv))).mono
    (.of_ev_eq (hz.mono fun g => fare_of_unit _ g _))).congr_point (h.aft hp y)).congr ?_
  filter_upwards [h.du_eq hp hz i j, (h.freeze hr).raw_d (h.twist hr) hp hx hv j,
    h.aft_p hp y, h.open_outside hp, hy] with _ he hd ep ho hy
  erw [ep] at hd
  filter_upwards [ho.eventually_mem hy,
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually hd] with z hz hh
  exact sub_eq_iff_eq_add'.mpr ((he hz).trans hh)

end

omit hy in
lemma nil_output (ζ : Hy ℂ) (hz : Ev (‖ζ‖ = 1)) (i : OKey e) : Nil e B p ζ i := by
  refine h.nil hp ζ hz i fun y hy hv j => ?_
  have hv' := h.vis hp hy hv
  exact {
    slow := h.dslow hp hz i j hy hv
    amp := h.damp hp hy hv' hz i j
    phase := h.dphase hp hy hv' hz i j
    del := h.fades_ddel hp hy hv' hz i j
    eik := h.fades_deik hp hy hv' hz i j
    eval := h.fades_du hp hy hv' hz i j }

omit hy

local notation "f₀" => Board.fleet B

lemma near_back {z : Sp} (hy : Near (𝓝 z) y) : Near (𝓝 z) (back y) := by
  have g : Near (𝓝 0) (y-back y) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (near_zero_iff.mpr (h.back_near hp y))
  simpa using hy.sub g

variable {z : Sp} (hz : z ∈ (board e).E)

include hz

omit hp in
lemma size_cont (hl : z ∈ (f₀).lanes) : ContinuousAt ((f₀).size ∘ (f₀).label) z :=
  ((f₀).cd_size («m» := ∞)).continuous.continuousAt.comp
    (h.axle.fleet_core.smoothD.label hl hz.1).continuousAt

omit hp in
lemma rays_near (hr : z ∈ Far.rays (B).key 9) : (B).rays 9 ∈ 𝓝 z :=
  (h.axle.isOpen_E.eventually_mem hz).and ((h.axle.fleet_core.lanes_open.eventually_mem hr.1).and
    ((h.size_cont hz hr.1).eventually (gt_mem_nhds hr.2)))

omit hp in
lemma no_rays (hs : z ∉ Far.spine (B).key) :
    ∃ δ > 0, ∀ᶠ z in 𝓝 z, z ∉ (B).rays δ := by
  have c := h.axle.fleet_core
  by_cases hl : z ∈ (f₀).lanes
  · have a : 0 < (f₀).size ((f₀).label z) := by
      refine div_pos ?_ (pow_pos c.width_pos _)
      by_cases h₁ : ((f₀).label z).1 = 0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos
          (rad_pos_iff.mpr fun h₂ => hs ⟨hl, Prod.ext h₁ h₂⟩) _)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
    obtain ⟨δ, hδ, hlt⟩ := exists_between a
    exact ⟨δ, hδ, ((h.size_cont hz hl).eventually (lt_mem_nhds hlt)).mono fun _ g r =>
      r.2.2.not_gt g⟩
  exact ⟨1, one_pos,
    (c.off_ext (c.subset (subset_closure hz.1)) (c.finite hz.1) hz.2 hl (c := 1)
      (by norm_num)).mono fun _ g r => r.2.2.not_gt (g r.2.1)⟩

lemma support_near (hy : Near (𝓝 z) y) (hs : z ∉ Far.spine (B).key) :
    Ev (∀ᶠ y' in 𝓝 y, ∀ t, (rep e p).amp (y', t) = 0) := by
  obtain ⟨δ, hδ, hno⟩ := h.no_rays hz hs
  have hh := ((h.axle.isOpen_E.eventually_mem hz).and hno).eventually_nhds
  filter_upwards [(h.near_back hp hy).mem hh, h.compliant.roll.shine hδ, hp, h.fit hp]
    with _ hn hs hp hf
  filter_upwards [(hf.Z_cd.continuous.continuousAt (x := y)).eventually hn] with y' hy
  rw [← hf.right y']
  exact hs p hp _ hy.1 hy.2

omit hz

lemma regular {z} (hz : z ∈ (B).D) (hc : z ∈ (B).fleet.clear) :
    Far.Regular (B).key Reduced.qform (param e B p) (u e p) (rep e p) z := by
  have he := And.intro hz (h.axle.fleet_core.clear_subset hc)
  intro y hy
  have hb := h.near_back hp hy
  have hv : Visible e (back y) :=
    (h.see («k» := 0) (by simpa using hb)).mpr (h.axle.coord_ne hz)
  have ho : Ev (y ∈ outside e B p) := by
    filter_upwards [h.aft hp y, (h.registration hp).domain (back y),
      hb.mem (h.axle.isOpen_D.mem_nhds hz), hy.mem (h.axle.fleet_core.clear_open.mem_nhds hc)]
      with _ eq hg hz hc
    change Y e p (back y) = y at eq
    rw [eq] at hg
    exact ⟨hg.mpr hz, hc⟩
  refine {
    slow := fun k =>
      ((fix_jet (h.slow_base hp ho (k := k) (.inl hv))).mono_budget
        (Budget.base_le _)).mono pulse.σ_sub.1
    phase := ?_
    amp := fun t k => (fix_jet (h.amp hp ho hv t k)).mono_budget pulse.slim_le
    circular := ?_
    support := h.support_near hp he hy
    del := fun t k => fix_frail (h.fades_del hp ho hv t k)
    eik := fun hr k => fix_frail (h.fades_eik hp ho hv (hb.mem (h.rays_near he hr)) k)
    eval := fun k => fix_frail (h.fades_u hp ho hv k) }
  · intro hr k
    refine ((fix_jet (h.phase hp ho hv k)).mono_budget pulse.slim_le).congr ?_
    filter_upwards [hy.mem (eventually_mem_nhds_iff.mpr (h.rays_near he hr))] with _ g
    filter_upwards [g] with y r
    exact congrArg (_ - ·) (h.wears.low r.2.1 (r.2.2.le.trans (by norm_num))).2.symm
  · filter_upwards [h.scroll hp, h.sub hp, h.open_outside hp, ho] with _ scroll sub op ho
    exact (op.eventually_mem ho).mono fun y hy => scroll.flash.circular y (sub hy)

end Canvas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
