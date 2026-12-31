module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserDualSourceRing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.SourceTip
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.SteerAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source

open scoped Names

open_stabilization_methods

/-!
# Protecting the tip

Interface at the tip in Hm3 (cf. V.M6). Below the red band, on the
halo of the source line, we need a genuinely well-behaved equation.
We need an exact match to propagate price identities (even a small
error would have to beat polynomial losses). Equally, we need
ordinary smoothness and growth to drive a pulse from the limit
problem through to the actual price bounds. Our shelter lets these
requirements coexist.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual
open Set Filter Topology
open scoped ContDiff

open SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {N : Theater e}

@[expose] public section
open scoped SmoothBranching.Ultra.UPar
set_option genInjectivity false
set_option genSizeOf false

def bar (N : Theater e) := -2 * (e.θ.α ^ 9 * N.R.r.κ)

def Low (N : Theater e) (x : Hy (V 4)) : Hy Prop :=
  N.view.v x < N.view.ρ x * N.rim.lo

variable [Cusp.Engine]

structure Shelter (N : Theater e) where
  line : Foil.Line
  base : Take e.θ
  shadow : Foil.Sheet SymIx
  model : Hy (Foil.Sheet SymIx)
  src (t) : line.atTime t = N.src t
  ray (t) : base.tip.tip t = N.src t
  period : base.P = N.P
  rates : base.rates = N.R.r
  basic : base.Basic
  steers : Play.Ray.Steers base
  wrap : Play.Ray.Below base shadow (base.scene.lc base.u).uncurry
  lower (x : Hy (V 4)) : Halo N x → Ev (Low N x) → Ev (model x = N.real x)
  metal : Foil.Metal N.P shadow model
  cold : He.Cold N.P (Foil.sound shadow) (J e 3000) (He.inflate {line.loc 0}) (bar N)
  pile (t : ℝ) :
    TendsCAt ∞ uf (fun _ => Receipt.pile N.τ.tip) (Receipt.pile base.tip) t
  clears : Ev (Clears N.τ.rates N.rim.lo N.τ.tape)

class ShelterAPI [Booking] : Prop where
  safe {e : Cal.Env} {N : Theater e} : booked N → Nonempty (Shelter N)

omit [Cusp.Engine] in
lemma limited_limit {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {x : Hy E}
    (hx : ‖x‖ ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, e⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le (C := C) (by simpa using e)

namespace Shelter
open scoped SmoothBranching.Ultra.Grow

variable (S : Shelter N)

include S in
lemma watch : Receipt.Clear N.τ.tip := by
  intro t ht
  obtain ⟨a, h⟩ := limited_limit (x := t) (by ugrow [ht])
  refine ⟨⟨_, Receipt.good_of_fine S.basic.reg.toFine (mem_univ a), (S.pile a).near h⟩, fun k => ?_⟩
  have n := ((S.pile a).of_le (show (k : ℕ∞ω) ≤ ∞ by
    exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))).nearJet h
  exact ⟨n.cd, by ugrow [n.jnorm.norm.ev_lt (.const _) (lt_add_one _)]⟩

lemma nearly {t : Hy ℝ} (ht : t ≲ 1) :
    ‖Receipt.pile N.τ.tip t - Receipt.pile S.base.tip t‖ ≺ 1 := by
  obtain ⟨a, h⟩ := limited_limit (x := t) (by ugrow [ht])
  apply near_zero_iff.mp
  simpa using (((S.pile a).near h).sub
    (h.map_nhds (S.pile a).contDiffAt.continuousAt)).norm

end Shelter

theorem tipProvider [Booking] [ShelterAPI] : PileAPI :=
  ⟨fun h => let ⟨S⟩ := ShelterAPI.safe h; S.watch⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Dual.Source.tipProvider

variable [Tracks]

lemma z_ge (g : N.Stage) : Ev (Real.exp (bar N * N.P) ≤ ‖N.z‖) := by
  filter_upwards [g.z_lower, g.rates] with i h e
  rwa [Take.γ, e] at h

lemma Shelter.twist (S : Shelter N) (g : N.Stage) :
    ∃ z, Near (𝓝 z) N.z ∧ z ≠ 0 ∧ Play.Ray.Heavy S.base z := by
  obtain ⟨z, h⟩ := limited_limit g.z_upper
  have le : Real.exp (bar N * N.P) ≤ ‖z‖ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h.norm (z_ge g)
  refine ⟨z, h, norm_pos_iff.mp ((Real.exp_pos _).trans_le le), ?_⟩
  rw [Play.Ray.Heavy, S.period, S.rates]
  apply le_trans _ le
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ g.pos.le
  unfold bar
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ g.ok.aligned.valid.κ_pos.le
  upar at g.valid.tower

lemma Halo.wedge {x : Hy (V 4)} (hx : Halo N x) (g : N.Stage)
    (hl : Ev (Low N x)) : Ev (x ∈ N.wedge) := by
  have δ : 0 < N.rim.δ := g.built.core_valid.δ.1
  filter_upwards [hx.cap g, (hx.rho g).ev_lt (.const _) one_pos, g.rho_nn, hl] with
    i cap small pos lt
  refine (N.rim.mem_D ..).mpr ⟨cap, fun _ => lt.trans_le ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (pos x)
  linarith only [g.built.lo, g.built.hi, Real.rpow_le_one (pos x) small.le δ.le]

/-! ## Model echoes

Even evolutions of the shelter equation return the price at the end
with the twist. In fact the shelter equation is needed only on an
infinitesimal tube (some tube, since the conclusion also has
infinitesimal tolerance).
-/

abbrev Tone := Ground (Ten ℝ)

abbrev Chords (θ : Turf) := ℝ → Cusp.Slots θ

variable {θ : Turf}

def request (u : Tone) (q : Chords θ) : Cusp.Input θ := (0, 0, u, q)

def stamp (u : Tone) (q : Chords θ) (t : ℝ) : State θ := (u.pair t, q t)

structure Plays (τ : Take θ) (T : Set ℝ) (u : Tone) (q : Chords θ) : Prop where
  cd : u.Class (Cusp.buffer θ) T
  law : τ.tip.DLaw (request u q) T

def Echo (S : Shelter N) (L : Ledger N) (d : Hy ℝ) : Prop :=
  ∀ u : Hy Tone, ∀ q : Hy (Chords e.θ),
  Ev (Plays N.τ N.interval u q) →
  (∀ t : Hy ℝ, Ev (t ∈ N.interval) → stamp u q t ≲g[purse e 2400] 1) →
  Ev (∀ x : V 4, x 0 ∈ N.interval → ‖x - N.src (x 0)‖ ≤ d →
    wc S.model u.uncurry x = 0) →
  Parity Budget.base (L.pay 0 (stamp u q N.P)) (N.z * L.pay 0 (stamp u q 0))

class EchoAPI [Booking] : Prop where
  echo {e : Cal.Env} {N : Theater e} (h : booked N) (S : Shelter N) (L : Ledger N) :
    ∃ d : Hy ℝ, Ev (0 < d) ∧ d ≺ 1 ∧ Echo S L d

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Source
