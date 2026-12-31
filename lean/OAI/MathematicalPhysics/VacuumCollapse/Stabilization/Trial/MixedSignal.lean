module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.MixedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVMixedCommute
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Extensions.ContDiffAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Carrying the fourth signal to retracted readings

We have a successful chamber shot and trial, and a matched
physical trial with a controlled constraint extension. Compare
the following four receivers along the trial:

* chamber cell with fixed settings
* same, compensated for the gauge defect
* physically loaded cell
* physically loaded cell after retraction

The first transition costs the gauge defect error. The second is
exact, using locality. The last costs the retraction error.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Gauge.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Rig SmoothBranching.Rig.Zoom
open scoped ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix
/-!
## Threshold transfer

To prove the trial interface we let supply grow arbitrarily large,
**then** use much finer-scale probes. A challenge is the ordinary
data for a single test, fixed before probing. Passing challenges
with this separation of levels gives a finite threshold uniform
also in the test-tolerance.
-/

@[expose] public section
open SmoothBranching.Cyl Stabilization.East Stabilization.Branching.Cal SmoothBranching.Stab.Pigment

structure Challenge (d : ℕ) where
  φ : Farm
  a : Shell
  c : Spec
  t : Trim d
  o : Shop
  h : Chord
  R : Fabric → Fabric
  fake : Fabric × Fabric → Fabric
  mark : Fabric → ℝ
  tests : Fin d × Fin d → V d
  ε : ℝ

variable {d : ℕ}
namespace Challenge

variable (q : Challenge d)

abbrev base := q.c.cell q.a.P (geP q.a.g)
abbrev settings := q.c.setup q.a.P (geP q.a.g)

def modes (i : Fin d) :=
  q.t.Y q.c.γ q.a.P q.base (Pi.single i 1)

def dual (i : Fin d) :=
  q.t.Z q.c.γ q.a.P q.base q.o (Pi.single i 1)

def y := Ex.Y q.base.u q.modes q.h

def z := Ex.Z q.base.u q.dual q.h

structure Legal [SiteCore] (s : Stencil) (n supply : ℕ) : Prop where
  level : q.φ.θ.S = supply
  bed : Testbed q.φ q.a q.c q.t q.o
  solve : Surgery.Retraction q.a.p n q.R q.fake q.a.g
  mark : Mark n q.a q.mark
  aim : Ex.Eligible q.φ q.a q.base.u s q.h
  pos : 0 < q.ε

def Pass (m n : ℕ) (quad : Bool) : Prop :=
  ∃ probe : Space m → Fabric, ∃ scale,
    probe 0 = q.a.g ∧ (Cyc.gauge q.a.p (Surgery.input n)).CdAt 4 probe 0 ∧
    Measures (q.mark ∘ q.R)
      (fun g v => q.t.defect q.c q.a.P (q.R g) v)
      (fun g v => q.t.quadratic q.c q.a.P (q.R g) v v)
      (dotProduct q.y) q.z q.tests q.ε quad probe scale

end Challenge

structure Range [SiteCore] [Zoom] (s : Stencil) (n : ℕ) (q : Hy (Challenge d)) : Prop where
  low : minLevel ≤ n
  std : Std 2 q
  legal : Ev (q.Legal s n S)

variable [SiteCore]

private lemma passes {s : Stencil} {m n supply : ℕ}
    (h : ∀ q : Challenge d, q.Legal s n supply → ∀ quad, q.Pass m n quad) :
    AtLevel s d m n supply := by
  intro φ a c t o R f mark chord e hS bed solve hm aim tests ε pos quad
  exact h ⟨φ, a, c, t, o, chord, R, f, mark, tests, ε⟩ ⟨hS, bed, solve, hm, aim, pos⟩ quad

omit [SiteCore] in
private lemma via_supply (p : ℕ → Prop) (h : ∀ [Zoom] [Zoom.Early], Ev (p S)) :
    ∀ᶠ s in atTop, p s := by
  rw [eventually_atTop]
  by_contra! bad
  choose f ge fail using bad
  let : Zoom := ⟨f (fresh 0), (↑(fresh 2) : ℝ)⁻¹⟩
  let : Zoom.Early :=
    ⟨not_std_iff.mpr fun m hm =>
      (not_std_iff.mp not_std_fresh m hm).mono fun h => h.trans_le (ge _),
     (std_fresh (by decide)).map f,
     by change Huge 2 (↑(fresh 2) : ℝ)⁻¹⁻¹; simpa using huge_fresh (k := 2)⟩
  exact ev_not.mp (.of_forall (fail (fresh 0))) h

theorem threshold {s : Stencil} {m n : ℕ} (low : minLevel ≤ n)
    (win : ∀ [Zoom] [Zoom.Early] (q : Hy (Challenge d)), Range s n q →
      ∀ quad, Ev (q.Pass m n quad)) :
    ∀ᶠ supply in atTop, AtLevel s d m n supply := by
  apply via_supply
  intro _ _
  have std : Std 2 (fun q : Challenge d => q.Legal s n S → ∀ quad, q.Pass m n quad) :=
    (Sstd.mono (by decide)).map (fun l (q : Challenge d) => q.Legal s n l → ∀ quad, q.Pass m n quad)
  exact (std.ev_forall.mpr fun q sq => ev_imp.mpr fun h =>
    eventually_all.mpr fun quad => win q ⟨low, sq, h⟩ quad).mono fun h => passes h

end

/-!
## Scaling a successful shot

The Taylor coefficients furnished by a shot are measured in the fine
center coordinate (one unit is a probe wavelength of input). Hence,
for the ordinary center coordinate, the fourth variations of defects
should have sizes `b⁻²` and `b⁻³` (up to subpower losses). In particular,
errors of order `b⁻¹` from transfer or retraction will be negligible.
-/

section Scaling
open scoped SmoothBranching.Ultra.Grow

variable {m : ℕ} [Zoom]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Allowable error in the fourth coefficient of an output.
Also record that the initial output map is smooth, for passing
through scaling identities. -/
structure Tracks (j : Fin 4 → Fin m) (f g : Hy (Space m → X)) : Prop where
  cd : Ev (ContDiffAt ℝ 4 f 0)
  bound : ‖fourth j g - fourth j f‖ ≲[subp] b⁻¹

variable [Zoom.Early]

private lemma scaled_criterion {j : Fin 4 → Fin m}
    {f g : Hy (Space m → X)} {s ε : Hy ℝ} {w : Hy X}
    (ht : Tracks j f g)
    (hs : s ≲[subp] b^2)
    (h : ‖s • fourth j f - w‖ ≺₀[mac] 1)
    (hε : Std 2 ε) (hp : Ev (0 < ε)) :
    Ev (‖s • fourth j g - w‖ < ε) := by
  have e : Ev (‖s • fourth j g - w‖ ≤
      |s| * ‖fourth j g - fourth j f‖ + ‖s • fourth j f - w‖) :=
    .of_forall (by
      intro i
      rw [← Real.norm_eq_abs, ← norm_smul, smul_sub]
      exact norm_sub_le_norm_sub_add_norm_sub ..)
  tempoB [e, h, hs, ht.bound, hp, (hε.map Inv.inv).level_bound]

private def amp (quad : Bool) (r c : ℝ) :=
  if quad then r^3 * c else r^2 * c

private lemma amp_bound (quad : Bool) {c : Hy ℝ} (hc : c ≲[subp] 1) :
    amp quad b c ≲[subp] b^2 := by
  cases quad <;> simp only [amp, Bool.false_eq_true, ↓reduceIte] <;> tempoB [hc]

variable {d : ℕ} {Z : Hy (V d)} {Yv : Hy ℝ} {scale : Hy (Fin m → ℝ)} {z : Hy (Readout m d)}

private lemma Aim.leading {quad : Bool}
    (h : Aim quad Z Yv scale z) {j : Fin 4 → Fin m}
    (hs : scale (j 3) ≲[subp] 1)
    {x : Hy (V d)} (e : Ev (b • x = deriv (z j Finset.univ) 0)) :
    ‖amp quad b (scale (j 3)) • x -
      (if quad then 0 else (diag j * Yv) • Z)‖ ≺₀[mac] 1 := by
  cases quad
  · have he : Ev (‖amp false b (scale (j 3)) • x - (diag j * Yv) • Z‖ =
        ‖(b * scale (j 3)) • deriv (z j Finset.univ) 0 - (diag j * Yv) • Z‖) := by
      filter_upwards [e] with i hi
      rw [← hi, smul_smul, mul_right_comm]
      simp [amp, sq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ugrow [he, h.first j rfl]
  simp only [amp, ↓reduceIte, sub_zero, norm_smul, Real.norm_eq_abs]
  have he : Ev (‖deriv (z j Finset.univ) 0‖ = |b| * ‖x‖) :=
    e.mono fun hi => by rw [← hi, norm_smul, Real.norm_eq_abs]
  tempoB [he, h.first_bound j rfl, hs]

omit [Zoom.Early] in
private lemma Aim.leading₂
    (h : Aim true Z Yv scale z) {j : Fin 4 → Fin m} {x : Hy (V d)}
    (e : Ev (b^2 • x = (1/2:ℝ) • deriv (deriv (z j Finset.univ)) 0)) :
    ‖amp true b (scale (j 3)) • x - (diag j * Yv^2) • Z‖ ≺₀[mac] 1 := by
  have he : Ev (‖amp true b (scale (j 3)) • x - (diag j * Yv^2) • Z‖ =
      ‖(b * scale (j 3) / 2) • deriv (deriv (z j Finset.univ)) 0 - (diag j * Yv^2) • Z‖) := by
    filter_upwards [e] with i hi
    rw [div_eq_mul_one_div, ← smul_smul (b * _), ← hi, smul_smul,
      mul_right_comm, ← pow_succ']
    rfl
  ugrow [he, h.second j rfl]

local notation "U" => Ground (Ten ℝ)

/-- Receiver on a raw chamber trial. -/
def raw (h : Cell) (F : Space m → U) (a : Space m) : Cell :=
  { h with u := F a }

omit [Zoom] [Zoom.Early] in
private lemma fourth_eq {j : Fin 4 → Fin m} {f g : Space m → X}
    (r : ℝ) (cd : ContDiffAt ℝ 4 f 0)
    (e : ∀ᶠ a in 𝓝 0, r • f a = g a) :
    r • fourth j f = fourth j g :=
  (mixD_clm (s := Finset.univ) (v := dirs j) (f := f)
    (r • ContinuousLinearMap.id ℝ X) (by simpa using cd)).symm.trans (mixD_congr e)

variable [Taylor.API] [Trim.API] [Ground.RegAPI]

omit [Zoom] [Zoom.Early] in
private lemma commute_scaled {γ k : ℕ} {t : Trim d} {P : ℝ} {h : Cell} {v : V d}
    {G : Space m × ℝ → U} {z : Readout m d} {F : Space m → U} {r : ℝ}
    (turn : Turn γ P h (t.read P) t.emit (r • v)
      (r • t.Y γ P h v) (r^2 • t.Y₂ γ P h v v) (k+2) G z)
    (slice : ∀ᶠ a in 𝓝 0, G (a, 0) = F a)
    (p : t.Primed γ P h (k+2)) (s : Strong γ P h k) (lo : HubLevel (k-1))
    (cd : ContDiffAt ℝ 4 (fun a => t.D1 γ P (raw h F a) v) 0)
    (cd₂ : ContDiffAt ℝ 4 (fun a => t.D2 γ P (raw h F a) v v) 0)
    (j : Fin 4 → Fin m) :
    r • fourth j (fun a => t.D1 γ P (raw h F a) v) = deriv (z j Finset.univ) 0 ∧
    r^2 • fourth j (fun a => t.D2 γ P (raw h F a) v v) =
      (1/2:ℝ) • deriv (deriv (z j Finset.univ)) 0 := by
  rw [← map_smul, ← y_square_smul p] at turn
  obtain ⟨e₁, e₂⟩ := turn.commute p s lo j
  rw [← e₁, ← e₂]
  refine ⟨fourth_eq _ cd ?_, fourth_eq _ cd₂ ?_⟩
  · filter_upwards [slice] with a ha
    rw [ha, map_smul]; rfl
  · filter_upwards [slice] with a ha
    rw [ha, map_smul, map_smul, smul_apply, smul_smul, sq]; rfl

omit [Taylor.API] [Trim.API] [Ground.RegAPI] in
private lemma marker {j : Fin 4 → Fin m} {c : Hy X} {f : Hy (Space m → X)}
    (ht : Tracks j (fun _ => c) f) {s ε : Hy ℝ}
    (hs : s ≲[subp] b^2) (hε : Std 2 ε) (hp : Ev (0 < ε)) :
    Ev (‖s • fourth j f‖ < ε) := by
  have h := scaled_criterion (w := 0) ht hs
    (by simp only [fourth, mixD_const_of_nonempty Finset.univ_nonempty, smul_zero, sub_zero,
          norm_zero]
        ugrow []) hε hp
  simpa using h

/-- Given the transfer estimates, either kind of shot delivers
the corresponding fourth test. -/
theorem Shot.measures {A : Type*} {k : ℕ} {γ : Hy ℕ} {P : Hy ℝ} {h : Hy Cell}
    {t : Hy (Trim d)} {Y : Hy (V d → ℝ)} {tests : Hy (Fin d × Fin d → V d)}
    {quad : Bool} {inc : Hy (Fin 4 → Fin m → U)} {F : Hy (Space m → U)}
    {mark : Hy (A → ℝ)} {D₁ D₂ : Hy (A → V d → V d)}
    {probe : Hy (Space m → A)} {c ε : Hy ℝ}
    (shot : Shot γ P h inc F (t.read P) t.emit (t.Y γ P h)
      (fun v => t.Y₂ γ P h v v) Y Z tests quad)
    (p : Ev (t.Primed γ P h (k+2))) (s : Ev (Strong γ P h k)) (lo : HubLevel (k-1))
    (hm : ∀ j, Tracks j (fun _ => c) (fun a => mark (probe a)))
    (track : ∀ j i,
      Tracks j (fun a => t.D1 γ P (raw h F a) (tests i)) (fun a => D₁ (probe a) (tests i)) ∧
      Tracks j (fun a => t.D2 γ P (raw h F a) (tests i) (tests i))
        (fun a => D₂ (probe a) (tests i)))
    (hε : Std 2 ε) (hp : Ev (0 < ε)) :
    Ev (∃ scale, Measures mark D₁ D₂ Y Z tests ε quad probe scale) := by
  obtain ⟨c, hc, axis⟩ := shot.shot
  let w : Hy (Fin m → ℝ) := fun l => amp quad b (c l)
  have hw (l) : w l ≲[subp] b^2 := amp_bound quad (hc l)
  have small : Ev (∀ (j : Fin 4 → Fin m), ‖w (j 3) • fourth j (fun a => mark (probe a))‖ < ε) :=
    Filter.eventually_all.mpr fun j => marker (hm j) (hw _) hε hp
  suffices e : Ev (∀ (j : Fin 4 → Fin m) i,
      ‖w (j 3) • fourth j (fun a => D₁ (probe a) (tests i)) -
        (if quad then 0 else (diag j * Y (tests i)) • Z)‖ < ε ∧
      (quad = true → ‖w (j 3) • fourth j (fun a => D₂ (probe a) (tests i)) -
        (diag j * Y (tests i)^2) • Z‖ < ε)) by
    filter_upwards [small, e]
    exact fun _ a b => ⟨w, a, fun j i => (b j i).1, fun h j i => (b j i).2 h⟩
  refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun i => ?_
  obtain ⟨t₁, t₂⟩ := track j i
  obtain ⟨G, z, eq, turn, aim⟩ := axis i
  have e : Ev (b • fourth j (fun a => t.D1 γ P (raw h F a) (tests i)) =
      deriv (z j Finset.univ) 0 ∧
      b^2 • fourth j (fun a => t.D2 γ P (raw h F a) (tests i) (tests i)) =
        (1/2:ℝ) • deriv (deriv (z j Finset.univ)) 0) := by
    filter_upwards [turn (k+2), eq, p, s, t₁.cd, t₂.cd]
    exact fun _ q e p s a b => commute_scaled q e p s lo a b j
  exact ev_and.mpr
    ⟨scaled_criterion t₁ (hw _) (aim.leading (hc _) (ev_and.mp e).1) hε hp,
     Filter.eventually_all.mpr fun h => by
       subst quad
       exact scaled_criterion t₂ (hw _) (aim.leading₂ (ev_and.mp e).2) hε hp⟩

end Scaling

/-!
## Locality of periodic defects

We compare two reactor cells that coincide on an open spacetime
region containing the receivers and active chamber; off it they
may differ in local settings and base field. The supported equations
of variation are identical on the two cells, so the defects are identical.

Used to compare a chamber cell to the cell *loaded* from a physical trial
that extends the chamber metric by patching outside.
-/

section Locality
open Set

local notation "U" => Ground (Ten ℝ)

/-- Same setup except for local setting outside `R`. -/
private structure Agrees (R : Set (V 4)) (s s' : Scene) : Prop where
  open_ : IsOpen R
  sensors : s.sensors ⊆ R
  settings : EqOn s.setup.localS.uncurry s'.setup.localS.uncurry R
  fixed : { s with setup := {s.setup with localS := s'.setup.localS} } = s'

namespace Agrees

variable {R : Set (V 4)} {s s' : Scene} (h : Agrees R s s') (D : Doctrine) {u u' : U}

include h

private lemma probe {n : ℤ} : s.setup.probe n ⊆ R :=
  fun _ hx => h.sensors (.inl hx.2)

private lemma jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Ground E} (e : EqOn f.uncurry g.uncurry R) :
    EqOn f.j1.uncurry g.j1.uncurry R := by
  rw [uncurry_j1, uncurry_j1]
  exact fun _ hx => WJ.j1_congr (e.eventuallyEq_of_mem (h.open_.mem_nhds hx))

private lemma base : EqOn s.envBase.uncurry s'.envBase.uncurry R := by
  intro x hx
  rw [← h.fixed]
  exact Prod.ext (h.jet h.settings hx) rfl

private lemma feed {p q : Ground (Vec ℝ)}
    (e : EqOn p.uncurry q.uncurry R) :
    s.setup.readC p = s'.setup.readC q := by
  rw [← h.fixed]
  exact funext fun _ => s.setup.readC_congr (e.mono h.probe)

private lemma act : s.act = s'.act := by rw [← h.fixed]; rfl

variable (e : EqOn u.uncurry u'.uncurry R)
include e

private lemma env : EqOn (D.env s u).uncurry (D.env s' u').uncurry R := by
  have a : s.setup.readX u = s.setup.readX u' :=
    funext fun _ => s.setup.readX_congr (e.mono h.probe)
  have b : s.setup.readA u = s.setup.readA u' :=
    funext fun _ => s.setup.readA_congr (e.mono h.probe)
  have c : s.readScale u = s.readScale u' :=
    funext fun _ => s.readScale_congr (e.mono fun _ hx => h.sensors hx.2)
  have d : s.setup.readC (D.localC s u) = s'.setup.readC (D.localC s' u') :=
    h.feed (fun _ hx => congrArg D.C (Prod.ext (h.base hx) (h.jet e hx)))
  have sig : D.signals s u = D.signals s' u' := by
    unfold Doctrine.signals Scene.output
    rw [a, b, c, d, ← h.fixed]
    rfl
  unfold Doctrine.env
  rw [h.act, sig]
  exact fun _ hx => congrArg₂ (· + ·) (h.base hx) rfl

private lemma gauge : EqOn (s.C u).uncurry (s'.C u').uncurry R :=
  fun _ hx => congrArg orthodox.C (Prod.ext (h.env _ e hx) (h.jet e hx))

private lemma state : EqOn (D.state s u).uncurry (D.state s' u').uncurry R := by
  intro x hx
  have j : u.j2.uncurry x = u'.j2.uncurry x := by
    rw [uncurry_j2, uncurry_j2]
    exact WJ.j2_congr (e.eventuallyEq_of_mem (h.open_.mem_nhds hx))
  exact Prod.ext (h.env D e hx) j

private lemma denv (v) : D.denv s u v = D.denv s' u' v := by
  unfold Doctrine.denv Doctrine.denvξ Doctrine.dsignalsξ
  have c : EqOn (D.dlocalC s u v).uncurry (D.dlocalC s' u' v).uncurry R := by
    intro x hx
    have b := h.base hx
    have j := h.jet e hx
    unfold uncurry at b j
    rw [uncurry, uncurry, Doctrine.dlocalC, Doctrine.dlocalC, b, j]
  rw [h.feed c, ← h.fixed]
  rfl

private lemma d2env (v w) : D.d2env s u v w = D.d2env s' u' v w := by
  unfold Doctrine.d2env Doctrine.d2signals
  have c : EqOn (D.d2localC s u v w).uncurry (D.d2localC s' u' v w).uncurry R := by
    intro x hx
    have b := h.base hx
    have j := h.jet e hx
    unfold uncurry at b j
    rw [uncurry, uncurry, Doctrine.d2localC, Doctrine.d2localC, b, j]
  rw [h.feed c, h.act]

private lemma variation {t x} (hx : tx t x ∈ R) (v w) :
    D.deval s u v t x = D.deval s' u' v t x ∧
    D.d2eval s u v w t x = D.d2eval s' u' v w t x := by
  have a := h.state D e hx
  rw [uncurry_tx, uncurry_tx] at a
  constructor
  · rw [Doctrine.deval, Doctrine.deval, Doctrine.devalξ, Doctrine.devalξ, a,
      ← Doctrine.denv, h.denv D e]
  · rw [Doctrine.d2eval, Doctrine.d2eval, a, h.denv D e, h.denv D e, h.d2env D e]

end Agrees

variable {d γ k : ℕ} {P : ℝ} {b : Trim d}

private lemma transfer [Taylor.API] [Trim.API] {r r' : Cell} {R}
    (h : Agrees R r.scene r'.scene)
    (e : EqOn r.u.uncurry r'.u.uncurry R) (shop : r.shop = r'.shop)
    (full : ∀ t x, tx t x ∉ R → x ∈ r.shop.inner t)
    (p : b.Primed γ P r k) (q : b.Primed γ P r' k) (v) :
    b.D1 γ P r v = b.D1 γ P r' v ∧ b.D2 γ P r v v = b.D2 γ P r' v v := by
  have hi : 500100 ≤ k := p.firm.level
  have vary (u : U) (hu : ∀ t, r.shop.Safe t (u t)) :
      (clip γ).deval r.scene r.u u = (clip γ).deval r'.scene r'.u u ∧
      (clip γ).d2eval r.scene r.u u u = (clip γ).d2eval r'.scene r'.u u u := by
    have hu' := hu
    rw [shop] at hu'
    constructor
    · funext t x
      by_cases hx : tx t x ∈ R
      · exact (h.variation _ e hx u u).1
      · rw [p.firm.deval_safe _ hu _ _ (full _ _ hx),
            q.firm.deval_safe _ hu' _ _ (shop ▸ full _ _ hx)]
    · funext t x
      by_cases hx : tx t x ∈ R
      · exact (h.variation _ e hx u u).2
      · rw [p.firm.d2eval_safe _ hu _ _ _ (full _ _ hx),
            q.firm.d2eval_safe _ hu' _ _ _ (shop ▸ full _ _ hx)]
  have unique {j f w u u' z z'} (hj : 100 ≤ j)
      (a : b.Holds γ P r j f w u z)
      (a' : b.Holds γ P r' j f w u' z') : u = u' ∧ z = z' := by
    have a₂ : b.Holds γ P r' j f w u z :=
      ⟨shop ▸ a.tube, (vary u a.tube.safe).1.symm.trans a.eqn, a.read⟩
    exact Prod.mk.inj ((q.uses.solve_eq hj a₂).symm.trans (q.uses.solve_eq hj a'))
  obtain ⟨y, d⟩ := unique (by omega) (p.uses.one v) (q.uses.one v)
  have src : b.source γ P r v v = b.source γ P r' v v := by
    unfold Trim.source Cell.force2
    rw [(vary _ (p.uses.one v).tube.safe).2, y]
  exact ⟨d, (unique (by omega) (p.uses.two v v) (src.symm ▸ q.uses.two v v)).2⟩

open Stabilization.East

/-- Comparing a rebased receiver to a chamber trial. Replace the settings
of the chamber trial using its gauge defect in the chamber (outside, an
arbitrary extension), and suppose both cells are primed and the metrics
agree through the collar. Then we can read either of them. -/
lemma receiver [ClipAPI] [Taylor.API] [Trim.API] {s : Setup}
    (supp : s.locus ⊆ {z | radF (sp z) ∈ Ioo 0.138 0.184})
    {u w : U} {J : Ground (Vec ℝ)}
    (gauge : ∀ t x, 0.128 ≤ torRadF x → J t x = (s.expand 0).C w t x)
    (match_ : ∀ y, 0.128 ≤ radF (sp y) → Ha.met u y = Ha.met w y) :
    let r := cell (s.rebase u) u
    let r' := cell (s.retarget (-J)) w
    b.Primed γ P r k → b.Primed γ P r' k → ∀ v,
      b.D1 γ P r v = b.D1 γ P r' v ∧ b.D2 γ P r v v = b.D2 γ P r' v v := by
  intro r r' p q
  let R := {z : V 4 | 0.128 < torRadF (sp z)}
  have e : EqOn u.uncurry w.uncurry R := by
    intro z (hz : (0.128:ℝ) < _)
    obtain ⟨n, _, eq⟩ := torRadF_cube (sp z)
    have up : u.Per univ := p.firm.hub.per
    have wp : w.Per univ := q.firm.hub.per
    rw [uncurry, uncurry, ← up _ trivial _ n, ← wp _ trivial _ n]
    have h := match_ (tx (z 0) (sp z + Micro.grid n))
      (by rw [sp_tx, ← eq]; exact hz.le)
    rw [Ha.met, Ha.met, uncurry_tx, uncurry_tx] at h
    have h' := congrArg Reduced.encode h
    have a : Ready γ univ u := p.firm.ready
    have b : Ready γ univ w := q.firm.ready
    rwa [Reduced.encode_decode (ClipAPI.safe_good (a _ _ trivial)),
         Reduced.encode_decode (ClipAPI.safe_good (b _ _ trivial))] at h'
  have h : Agrees R (s.expand 0) (s.expand 0) := by
    refine ⟨isOpen_lt continuous_const (continuous_torRadF.comp ?_), ?_, fun _ _ => rfl, rfl⟩
    · unfold sp
      fun_prop
    · rw [Setup.expand_sensors]
      exact fun z hz => lt_of_lt_of_le
        (lt_trans (by norm_num) (supp (.inl hz)).1) (le_torRadF _)
  refine transfer (R := R) ⟨h.open_, h.sensors, ?_, rfl⟩ e rfl ?_ p q
  · change EqOn (s.rebase u).localS.uncurry (s.retarget (-J)).localS.uncurry R
    rw [s.rebase_def]
    intro z (hz : (0.128:ℝ) < _)
    have ok := (h.gauge e hz).trans (gauge (z 0) _ hz.le).symm
    exact congrArg (fun a => s.localS (z 0) (sp z) + PDE.Ein.target (-a)) ok
  · intro t x (hx : ¬ (0.128:ℝ) < _)
    rw [sp_tx, not_lt] at hx
    exact lt_of_le_of_lt hx (by norm_num)

end Locality

/-!
## Chaining trials with errors

We pass from chamber to physical trials in two steps with a change of
receiver in between. Here are combinators allowing such chaining:
we pass through smooth maps or identify the outputs where we change
receiver.
-/

section Pairings

variable [Zoom] {m : ℕ}
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

structure Pairing (j : Fin 4 → Fin m) (p : Hy (Gauge E)) (x : Hy E)
    (f g : Hy (Space m → E)) : Prop where
  at_left : Ev (f 0 = x)
  left : Grows (dirs j) p f
  error : Errs (dirs j) p (fun a => f a - g a)

variable {j : Fin 4 → Fin m}

namespace Pairing

variable {p : Hy (Gauge E)} {q : Hy (Gauge F)} {x : Hy E}
  {f g : Hy (Space m → E)} (h : Pairing j p x f g)
include h

lemma tends : Ev (Tendsto f (𝓝 0) (p.around x)) := by
  filter_upwards [h.at_left, h.left.cd]
  exact fun _ e hc => e ▸ hc.tendsto.around

lemma left_congr {f' : Hy (Space m → E)} (e : Ev (f =ᶠ[𝓝 0] f')) :
    Pairing j p x f' g where
  at_left := by
    filter_upwards [e, h.at_left]
    exact fun _ ee => ee.self_of_nhds.symm.trans
  left := h.left.congr e
  error := h.error.congr (e.mono fun ee => ee.sub (EventuallyEq.refl _ _))

lemma link {x' : Hy E} {f' g' : Hy (Space m → E)}
    (h' : Pairing j p x' f' g') (e : Ev (f' =ᶠ[𝓝 0] g)) :
    Pairing j p x f g' where
  at_left := h.at_left
  left := h.left
  error := by simpa using h.error.add (h'.left_congr e).error

variable [Zoom.Early]

lemma right : Grows (dirs j) p g := h.left.of_errs_sub h.error

lemma tends_right : Ev (Tendsto g (𝓝 0) (p.around x)) := by
  filter_upwards [h.at_left, h.error.zero, h.right.cd] with _ e e' hc
  rw [← e, sub_eq_zero.mp e']
  exact hc.tendsto.around

lemma map (qq : Ev q.Strong) (sq : Std 2 q)
    {F' : Hy (E → F)} (s : Std 2 F') (sm : Ev (p.SmoothNear q 5 F' x)) :
    Pairing j q (F' x) (fun a => F' (f a)) (fun a => F' (g a)) := by
  have sf : Ev (p.SmoothNear q 5 F' (f 0)) := by
    filter_upwards [h.at_left, sm]
    exact fun _ e s => e.symm ▸ s
  exact ⟨h.at_left.mono (fun e => congrArg F' e), h.left.through qq sq s sf,
         h.left.errs_through qq sq s sf h.error⟩

end Pairing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : Hy X} {f g : Hy (Space m → X)}

lemma Pairing.tracks [Zoom.Early] (h : Pairing j .ofNorm x f g) : Tracks j f g := by
  refine ⟨h.left.cd.mono (fun hc => hc.contDiffAt), ?_⟩
  have e := ((h.left.errs_sub_iff h.right).mp h.error).2 Finset.univ
  have bnd := e.neg h.left.valid
  simp only [neg_sub] at bnd
  refine gbound_ofNorm_iff.mp (bnd.bound.congr ?_)
  filter_upwards [h.left.cd, h.right.cd] with _ hf hg
  rw [hf.mixG_ofNorm (card_le_four _), hg.mixG_ofNorm (card_le_four _)]
  rfl

lemma Pairing.output [CompleteSpace X] [Zoom.Early]
    {p : Hy (Gauge E)} {x : Hy E} {f g : Hy (Space m → E)}
    (h : Pairing j p x f g)
    {F : Hy (E → X)} (s : Std 2 F) (sm : Ev (p.SmoothNear .ofNorm 5 F x)) :
    Pairing j .ofNorm (F x) (fun a => F (f a)) (fun a => F (g a)) :=
  h.map (.of_forall Gauge.ofNorm_strong) (.const _) s sm

end Pairings

/-! ## Physical test -/

open Stabilization.East SmoothBranching.Cyl

local notation "U" => Ground (Ten ℝ)
local notation "JSpace" => Ground (Vec ℝ)

variable {d k n m : ℕ}

@[expose] public section
namespace Challenge

variable (q : Challenge d)

/-- Station hypotheses for the transfer. -/
structure Listens (k n : ℕ) : Prop where
  primed : q.t.Primed q.c.γ q.a.P q.base (k+2)
  strong : Strong q.c.γ q.a.P q.base k
  dial : (Cyc.gauge q.a.p n).SmoothNear (dialGauge q.a.P k) 5
    (fun g => (q.c.cell q.a.P (geP g)).dial) q.a.g
  decode : ∀ᶠ g in (Cyc.gauge q.a.p n).around q.a.g,
    ∀ y, 0.123 ≤ radF (sp y) → Ha.met (q.c.u q.a.P (geP g)) y = geP g y

end Challenge

/-- Physical trial, matched to a chamber trial and nearly a fixed point of
retraction, also carrying a controlled extension of the gauge defect. -/
structure Patch [Zoom] (q : Hy (Challenge d)) (k n : ℕ)
    (F : Hy (Space m → U)) (f : Hy (Space m → Fabric))
    (J : Hy (Space m → JSpace)) : Prop where
  trial : Ev (f 0 = q.a.g ∧ (Cyc.gauge q.a.p (Surgery.input n)).CdAt 4 f 0)
  grows (j) : Grows (dirs j) (Cyc.gauge q.a.p n) f
  repair (j) : Errs (dirs j) (Cyc.gauge q.a.p n) (fun a => q.R (f a) - f a)
  inside : Ev (∀ a y, 0.128 ≤ radF (sp y) → geP (f a) y = Ha.met (F a) y)
  privateRead : Ev (∀ a z, q.a.sheet.gap z ≤ 0 → f a =ᶠ[𝓝 (ofI z)] q.a.g)
  gauge : Ev (∀ a t x, 0.128 ≤ torRadF x → J a t x = q.base.scene.C (F a) t x)
  errs (j) : Errs (dirs j) (Cyclic q.a.P k) J

abbrev Fired [Zoom] (q : Hy (Challenge d)) (quad : Bool)
    (inc : Hy (Fin 4 → Fin m → U)) (F : Hy (Space m → U)) :=
  Shot q.c.γ q.a.P q.base inc F
    (q.t.read q.a.P) q.t.emit (q.t.Y q.c.γ q.a.P q.base)
    (fun v => q.t.Y₂ q.c.γ q.a.P q.base v v)
    (dotProduct q.y) q.z q.tests quad

end
private lemma smooth_mark {a : Cal.Shell} {mark : Fabric → ℝ}
    (h : Mark n a mark) (hm : (Cyc.gauge a.p n).mem a.g) :
    (Cyc.gauge a.p n).SmoothNear .ofNorm 5 mark a.g := by
  have mem := (Cyc.valid ..).around_mem hm
  have lift : (Cyc.gauge a.p n).SmoothNear .ofNorm 5 (Cyc.lift a.p n) a.g := by
    refine (Gauge.SmoothNear.id (Cyc.valid ..) hm).lift Gauge.ofNorm_valid Cyc.valₗ
      (fun r => ⟨r, fun y _ hy => y.norm_le.mpr (by rw [Cyc.valₗ_apply] at hy; exact hy.2)⟩) ?_
    filter_upwards [mem] with _ ht
    exact ⟨⟨_, le_rfl⟩, by rw [Cyc.valₗ_apply, Cyc.val_lift_of_mem ht]⟩
  refine (h.smooth.smoothNear.comp lift (by decide)).congr ?_
  exact mem.mono fun _ ht => congrArg mark (Cyc.val_lift_of_mem ht)

private abbrev target : JSpace →ₗ[ℝ] Ground PDE.Ein.Settings where
  toFun u := fun t x => Scene.targetL (u t x)
  map_add' _ _ := funext fun _ => funext fun _ => map_add Scene.targetL _ _
  map_smul' a _ := funext fun _ => funext fun _ => map_smul Scene.targetL a _

private lemma smooth_target {P : ℝ} :
    (Cyclic P k).SmoothNear (Cyclic P k) 5 target 0 := by
  refine Gauge.SmoothNear.linear cyclic_valid cyclic_valid ⟨_, cyclic_valid.zero⟩ _
    ⟨_, norm_nonneg Scene.targetL, ?_⟩
  rintro u r ⟨⟨h, p⟩, i⟩
  refine ⟨⟨fun t ht => (h t ht).map Scene.targetL, ?_⟩, Iso_clm i Scene.targetL⟩
  exact fun t => funext fun x => congrArg Scene.targetL (congrFun (p t) x)

private lemma read {X E F : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Gauge X} {x : X} {f : X → E →L[ℝ] F} (h : p.SmoothNear .ofNorm 5 f x) (v : E) :
    p.SmoothNear .ofNorm 5 (fun y => f y v) x :=
  ((ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.smoothNear.comp h (by decide))

local notation "Dial" => U × Ground PDE.Ein.Settings

namespace Challenge

variable (q : Challenge d)

private abbrev fixed (u : U) : Dial :=
  (u, q.settings.localS)

private abbrev corrected (u : U) (J : JSpace) : Dial :=
  (u, (q.settings.retarget (-J)).localS)

private abbrev physical (g : Fabric) : Dial :=
  (q.c.cell q.a.P (geP g)).dial

private def one (v : V d) (r : Dial) := q.t.D1 q.c.γ q.a.P (q.base.edit r) v
private def two (v : V d) (r : Dial) := q.t.D2 q.c.γ q.a.P (q.base.edit r) v v

private lemma compare [ClipAPI] [Trim.API] [Taylor.API] (hs : q.c.Sound q.a.P)
    (g : Fabric) (u : U) (J : JSpace)
    (p : q.t.Primed q.c.γ q.a.P (q.base.edit (q.physical g)) k)
    (p' : q.t.Primed q.c.γ q.a.P (q.base.edit (q.corrected u J)) k)
    (gauge : ∀ t x, 0.128 ≤ torRadF x → J t x = q.base.scene.C u t x)
    (inside : ∀ y, 0.128 ≤ radF (sp y) → geP g y = Ha.met u y)
    (decode : ∀ y, 0.123 ≤ radF (sp y) → Ha.met (q.c.u q.a.P (geP g)) y = geP g y)
    (v : V d) :
    q.one v (q.physical g) = q.one v (q.corrected u J) ∧
    q.two v (q.physical g) = q.two v (q.corrected u J) := by
  have e : q.settings.rebase (q.c.u q.a.P (geP g)) = q.c.setup q.a.P (geP g) :=
    Setup.rebase_rebase ..
  have e' : q.base.edit (q.physical g) =
      cell (q.settings.rebase (q.c.u q.a.P (geP g))) (q.c.u q.a.P (geP g)) := by rw [e]; rfl
  unfold one two
  rw [e'] at p ⊢
  exact receiver (s := q.settings) hs.right.supp gauge
    (fun y hy => (decode y ((by norm_num : (0.123:ℝ) ≤ 0.128).trans hy)).trans (inside y hy)) p p' v

end Challenge

namespace Patch
open scoped SmoothBranching.FilterAll

variable [Zoom]
  {q : Hy (Challenge d)} {F : Hy (Space m → U)} {f : Hy (Space m → Fabric)}
  {J : Hy (Space m → JSpace)}
  (p : Patch q k n F f J)
  (l : Ev (q.Listens k n))
  (std : Std 2 q)

include p in
private lemma physical (j : Fin 4 → Fin m) :
    Pairing j (Cyc.gauge q.a.p n) q.a.g f (fun a => q.R (f a)) where
  at_left := p.trial.mono And.left
  left := p.grows j
  error := by simpa using (p.repair j).neg

variable [Zoom.Early]

include p l std

private lemma fixed {j : Fin 4 → Fin m}
    (grow : Grows (dirs j) (Cyclic q.a.P k) F)
    (eq : Ev (F 0 = q.base.u)) :
    Pairing j (dialGauge q.a.P k) q.base.dial
      (fun a => q.fixed (F a))
      (fun a => q.corrected (F a) (J a)) := by
  have stdg : Std 2 (Cyclic (E := PDE.Ein.Settings) q.a.P k) := by ustd [std]
  refine ⟨eq.mono fun e => Prod.ext e rfl,
    grow.prodMk (Grows.const (.of_forall cyclic_strong) stdg (by ustd [std]) ?_), ?_⟩
  · filter_upwards [l] with _ hl
    obtain ⟨r, h⟩ := hl.dial.apply_mem
    exact ⟨r, h.2⟩
  · have err := (p.errs j).through (.of_forall cyclic_strong) stdg
      (.const _) (.of_forall smooth_target) (.of_forall (map_zero target))
    refine ((Errs.zero_family grow.strong grow.space).prodMk err).congr ?_
    apply Ev.of_forall
    intro i
    apply Filter.Eventually.of_forall
    intro a
    refine Prod.ext (sub_self (F a)).symm ?_
    change target (J a) = _ - (q.settings.localS + target (-J a))
    rw [map_neg, ← sub_eq_add_neg, sub_sub_cancel]

private lemma mark (mks : Ev (Mark n q.a q.mark)) (j : Fin 4 → Fin m) :
    Tracks j (fun _ => q.mark q.a.g) (fun a => q.mark (q.R (f a))) := by
  have out := (p.physical j).output (std.map Challenge.mark)
    (filter_all i => smooth_mark ¡mks (¡l).dial.mem)
  apply Pairing.tracks
  refine out.left_congr ?_
  filter_upwards [mks, (p.physical j).tends, p.privateRead] with _ mk tends priv
  filter_upwards [tends.eventually mk.privateRead]
  exact fun a h => h (priv a)

variable [ClipAPI] [Taylor.API] [Trim.API]

private lemma both {j : Fin 4 → Fin m}
    (grow : Grows (dirs j) (Cyclic q.a.P k) F)
    (eq : Ev (F 0 = q.base.u)) (sound : Ev (q.c.Sound q.a.P))
    (lo : HubLevel (k-1))
    (i : Fin d × Fin d) :
    Tracks j (fun a => q.one (q.tests i) (q.fixed (F a)))
      (fun a => q.one (q.tests i) (q.physical (q.R (f a)))) ∧
    Tracks j (fun a => q.two (q.tests i) (q.fixed (F a)))
      (fun a => q.two (q.tests i) (q.physical (q.R (f a)))) := by
  have inner := p.fixed l std grow eq
  have outer : Pairing j (dialGauge q.a.P k) q.base.dial
      (fun a => q.physical (f a)) (fun a => q.physical (q.R (f a))) :=
    (p.physical j).map (.of_forall (cyclic_strong.prod cyclic_strong)) (by ustd [std])
      (std.map Challenge.physical) (l.mono fun h => h.dial)
  have turn : Ev (q.t.Turn q.c.γ q.a.P q.base k) := by
    filter_upwards [l] with _ h
    exact (h.primed.uses.of_le h.strong.level (by omega)).uses.turn lo h.strong

  have seam : Ev (∀ᶠ a in 𝓝 0,
      q.one (q.tests i) (q.physical (f a)) = q.one (q.tests i) (q.corrected (F a) (J a)) ∧
      q.two (q.tests i) (q.physical (f a)) = q.two (q.tests i) (q.corrected (F a) (J a))) := by
    filter_upwards [sound, l, turn, p.gauge, p.inside, inner.tends_right, outer.tends,
      (p.physical j).tends] with _ hs l t g e ht ht' ht₀
    filter_upwards [ht.eventually t.primed, ht'.eventually t.primed, ht₀.eventually l.decode]
    exact fun a hp hp' dec => q.compare hs _ _ _ hp' hp (g a) (e a) dec _

  constructor
  · have sm : Ev ((dialGauge q.a.P k).SmoothNear .ofNorm 5 (q.one (q.tests i)) q.base.dial) :=
      turn.mono fun h => read (h.D1.of_le (by decide)) _
    have st := std.map (fun q => q.one (q.tests i))
    exact ((inner.output st sm).link (outer.output st sm)
      (seam.mono fun h => h.mono fun _ => And.left)).tracks
  · have sm : Ev ((dialGauge q.a.P k).SmoothNear .ofNorm 5 (q.two (q.tests i)) q.base.dial) :=
      turn.mono fun h => read (read (h.D2.of_le (by decide)) _) _
    have st := std.map (fun q => q.two (q.tests i))
    exact ((inner.output st sm).link (outer.output st sm)
      (seam.mono fun h => h.mono fun _ => And.right)).tracks

omit std in
public theorem wins [Cal.SiteCore] [Ground.RegAPI]
    {quad : Bool} {s : Stencil} {inc : Hy (Fin 4 → Fin m → U)}
    (h : Range s n q) (shot : Fired q quad inc F)
    (lo : HubLevel (k-1)) :
    Ev (q.Pass m n quad) := by
  have tested : Ev (∃ scale, Measures (q.mark ∘ q.R)
      (fun g v => q.t.defect q.c q.a.P (q.R g) v)
      (fun g v => q.t.quadratic q.c q.a.P (q.R g) v v)
      (dotProduct q.y) q.z q.tests q.ε quad f scale) :=
    Shot.measures shot (l.mono fun h => h.primed) (l.mono fun h => h.strong) lo
      (p.mark l h.std (h.legal.mono fun h => h.mark))
      (fun j => p.both l h.std (shot.grows j k) shot.center
        (h.legal.mono fun h => h.bed.sound) lo)
      (h.std.map Challenge.ε) (h.legal.mono fun h => h.pos)
  filter_upwards [p.trial, tested]
  exact fun _ t ⟨w, hw⟩ => ⟨_, w, t.1, t.2, hw⟩

end Patch

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial
