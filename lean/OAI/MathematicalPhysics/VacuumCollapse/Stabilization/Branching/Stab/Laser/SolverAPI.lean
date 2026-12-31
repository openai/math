module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

open scoped Names

open_stabilization_methods

/-!
# Seam solution: interface

Transfer polynomial linear solvability across a negligible change of station.
The hypothesis at the initial station is a negative test: approximate dual
annihilators (also testing allowed controls) cannot appreciably detect high
data (`Duel`). This leads to a primal conclusion: actual solution at the new
station. See Hm3.1 and Hm4.1–2.

We give several versions for the uses in those arguments.

* `conquer`: ability to remove any fault with built pages;
  `pin`: variant without controls in an exterior region.
* `nil`: an approximate twisted variation becomes an actual twisted variation,
  up to negligible errors.
* `rank`, `loaded`: resolution after adding the detuning rows to the system,
  using approximate columns tested to span the detuning outputs (`Audition`).
  The quantitative loaded version also handles forced problems; see also
  `Loaded.powered` (more estimates cost no extra).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable [Tracks] {θ : Turf}

structure Matinee (P R : ℝ) (s t : Hy (Take θ)) : Prop where
  pos : 0 < R
  old : Take.Priced pulse.poly P s θ.roof
  new : Take.Priced pulse.poly P t θ.roof
  close : Take.Close pulse.poly s t θ.roof

/-- A twisted variation solved to within negligible errors (recorded as source).
Here the first station is used, prior to correction. -/
structure Spur (s : Hy (Take θ)) (R : ℝ) (z : Hy ℂ) (c : Hy (Cx (Band θ))) : Prop where
  wide : Wide R (Cx.map Band.page c)
  source : Cx.map Band.source c ≺₀g[pulse.poly, (DrumForce θ (θ.S + 600) univ).cx] 1
  plays : Ev (∀ w, s.Plays (Band.wind z c w))
  shift : Ev (Cx.map (Song.shift s.P 1) (Band.wind z c) = z • Band.wind z c)
  slice : Cx.map (s.slice 0) (Band.wind z c)
    ≲g[pulse.poly, (stGauge θ (θ.S + 600)).cx] 1

/-- Real version. -/
structure SpurR (s : Hy (Take θ)) (R : ℝ) (c : Hy (Band θ)) : Prop where
  box : Ev (Function.support c.page ⊆ Page.box R)
  page (n : ℕ) : c.page ≲g[pulse.poly, Page.gauge n] 1
  source : c.source ≺₀g[pulse.poly, DrumForce θ (θ.S + 600) univ] 1
  plays : Ev (s.Plays c.song)
  shift : Ev (Song.shift s.P 1 c.song = c.song)
  slice : s.slice 0 c.song ≲g[pulse.poly, stGauge θ (θ.S + 600)] 1

local notation "clarity" => Ground.Iso (E := Ten ℝ) (θ.S * 97 / 100) univ

structure Audition (s t : Hy (Take θ)) (R : ℝ) (r : Gear.Rack) : Prop where
  add : Ev (∀ u v, (clarity).mem u → (clarity).mem v →
    t.dtune r (u + v) = t.dtune r u + t.dtune r v)
  smul : Ev (∀ u, (clarity).mem u → ∀ c : ℝ, t.dtune r (c • u) = c • t.dtune r u)
  cost (u : Hy (Ground (Ten ℝ))) : u ≲g[pulse.poly, clarity] 1 →
    ‖t.dtune r u‖ ≲[pulse.poly] 1
  tiny (u : Hy (Ground (Ten ℝ))) : u ≺₀g[pulse.poly, clarity] 1 →
    ‖t.dtune r u‖ ≺₀[pulse.poly] 1
  spur (i : r.nodes) : ∃ c : Hy (Band θ), SpurR s R c ∧
    ‖t.dtune r c.u - Pi.single i 1‖ ≺₀ 1

/-- Loaded, with additional estimates used for nonlinear correction. -/
def Powered [Cusp.Engine] (t : Hy (Take θ)) (r : Gear.Rack) (k : Hy Cord) : Prop :=
  ∀ (f : Hy (Ground (Ten ℝ))) (a : Hy Frame.Rates),
  Ev (Function.Periodic f t.P) →
  f ≲g[pulse.poly, Ground.WS (θ.S + 499) 0 univ] 1 →
  f ≲g[pulse.poly, Ground.Iso (θ.S * 98 / 100) univ] 1 →
  ‖a‖ ≲[pulse.poly] 1 →
  ∃ (x : Hy Codec.X) (s : Hy (Song θ)),
    ‖x‖ ≲[pulse.poly] 1 ∧ t.slice 0 s ≲g[pulse.poly, stGauge θ (θ.S + 499)] 1 ∧
    Ev (t.Plays s ∧ Song.shift t.P 1 s = s ∧
      s.drive = Drive.mk f (fun _ => Page.long θ (k x)) a ∧
      t.dtune r s.body.u = 0) ∧
    s.u ≲g[pulse.poly, Ground.Iso (θ.S * 80 / 100) univ] 1 ∧
    ‖s.slots 0‖ ≲[pulse.poly] 1 ∧
    Ev ((Ground.Wave θ.mid univ).mem (t.drem s))

/-- Exact twisted variation with page budget. -/
structure CueWind (t : Hy (Take θ)) (R : ℝ) (z : Hy ℂ) (d : Hy (Cx (Band θ))) : Prop where
  wind : Ev (t.Wind z (Cx.map Band.tape d) (Band.wind z d))
  box : Ev (∀ w, Function.support (d w).page ⊆ Page.box (R+1))
  page : Cx.map Band.page d ≲g[pulse.poly, (Page.gauge (fret θ)).cx] 1
  slice : Cx.map (t.slice 0) (Band.wind z d)
    ≲g[pulse.poly, (stGauge θ (θ.S + 499)).cx] 1

/-- Conclusions for a matinee. -/
structure Solved (P R : ℝ) (s t : Hy (Take θ)) (k : Hy Cord) : Prop where
  conquer {z : Hy ℂ} (hz : Ev (‖z‖ = 1)) (hd : Duel s R z False) :
    Ev (t.Controls z (fun p => ∀ w, Page.Built θ (p w)))

  pin {z : Hy ℂ} {D : ℝ} (hD : θ.frost < D) (hl : Ev (Real.exp (D*P) ≤ ‖z‖))
      (hz : ‖z‖ ≲[pulse.poly] 1) (hd : Duel s R z True) :
    Ev (t.Controls z (· = 0))

  nil {z : Hy ℂ} {c : Hy (Cx (Band θ))} (hz : Ev (‖z‖ = 1)) (hd : Duel s R z False)
      (hc : Spur s R z c) :
    ∃ d : Hy (Cx (Band θ)), CueWind t R z d ∧ Cx.map Band.u d - Cx.map Band.u c
      ≺₀g[pulse.poly, (clarity).cx] 1

  rank {r : Gear.Rack} (hd : Duel s R 1 False) (ha : Audition s t R r) :
    Ev (∀ y, ∃ p b, Page.Built θ p ∧ t.Loop p b ∧ t.dtune r b.u = y)

  loaded {r : Gear.Rack} (hd : Duel s R 1 False) (ha : Audition s t R r) :
    Loaded t r k

class SolverAPI [Cusp.Engine] : Prop where
  solved {θ : Turf} {P R : ℝ} {s t : Hy (Take θ)} {k : Hy Cord}
    (hm : Matinee P R s t) (hk : Chord θ R k) : Solved P R s t k

  power {θ : Turf} {P R : ℝ} {t : Hy (Take θ)} {k : Hy Cord} {r : Gear.Rack}
    (hl : Loaded t r k) (hp : Take.Priced pulse.poly P t θ.roof)
    (hb : Ev t.Basic) (hR : 0 < R) (hk : Chord θ R k) : Powered t r k

variable {P R : ℝ} {s t : Hy (Take θ)} {k : Hy Cord} {r : Gear.Rack}

theorem Matinee.refl [StateAPI] (hR : 0 < R) (hp : Take.Priced pulse.poly P t θ.roof) :
    Matinee P R t t :=
  ⟨hR, hp, hp, {
    period := .of_forall rfl
    rub := by
      intro fb a z j r haz ha _ hj hr
      obtain ⟨_, _, hd⟩ := hp.desk haz ha hj hr
      refine ⟨0, fun h => ?_, hd.mono (fun h => h.rub_self)⟩
      exact ev_const.mp (h.nz (.of_forall one_ne_zero)) rfl
    }⟩

variable [Cusp.Engine] [SolverAPI]

theorem Matinee.solved (hm : Matinee P R s t) (hk : Chord θ R k) : Solved P R s t k :=
  SolverAPI.solved hm hk

theorem Loaded.powered (hl : Loaded t r k) (hp : Take.Priced pulse.poly P t θ.roof)
    (hb : Ev t.Basic) (hR : 0 < R) (hk : Chord θ R k) : Powered t r k :=
  SolverAPI.power hl hp hb hR hk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
