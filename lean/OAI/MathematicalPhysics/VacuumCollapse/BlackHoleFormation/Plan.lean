module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Realize
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.LawSourceProduction
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Slice.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools

/-!
# Production plan

This sits between pulse realization and optical selection. We solve
the core / aiming / pulse part of the game and get the libraries any
optical solver needs. Moreover (for VI pulse strength), for each
segment in these libraries *before* optical selection we already
have full spacetimes and ADM witnesses. See `ProductionStrength`
for a projection of independent interest.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
section
open SmoothBranching

open Set Filter SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star Physical Optics Pulse
open Pulse.Realize
open scoped CoreOut

@[expose] public section

namespace Plan

def field : Set Param :=
  Ioo (-2) 1 ×ˢ Metric.ball 0 1

/-- Smooth universal retarded developments on the whole parameter region.

Includes the following witnesses:
* common hearth `a` (with core) and beacon `v`;
* ferry `B z` with the given edge function and address (pulse-entry angle,
  see details in `Physical.Route`);
* deck in restored scene (see `Setup.Ready`, `Scene.Restored`):
  the deck uses that edge function and its metric extends an initial part
  of the given slab metric, by agreement and `Backdrop.cyl_g_eq`;
* ADM four-vector (in existential slice chart, see `HasADM`).
-/
def Played (f : Param → News) (p : Param → V 4) (fine : Prop) (R : Optics.Run) :=
  ∃ a v d B, Route a d (-2) (Metric.ball 0 1) f R.toPatterns B ∧
    ∀ z ∈ field,
      (∀ x ∈ Kerr.Cylinder, x 0 < 0.001 → (d z).g x = R.g z x) ∧
      ∃ (s : Setup a v (B z)), ∃ r,
        s.Ready (f z) (d z).cyl.g ∧ s.scene.Restored r (f z) ∧
        (s.deck (d z).cyl.g).Proper r ∧ HasADM r.g univ (p z) fine

variable {N : ℕ}

def Covered (D : Set Backdrop) (k : ℕ) (P : Prototype N) (u : Tilt N)
    (row : Row) (aim : Old.Aim) :=
  ∀ {f p fine δ} {R : Optics.Run}, R.Near k P u δ →
    Supports D row aim f p fine R → Played f p fine R

def Rich (D : Set Backdrop) (k : ℕ) (P : Prototype N) (u : Tilt N)
    (Z : Set (V 3)) (j : ℕ) (c₀ : ℝ) :=
  ∃ cap > 0, ∃ (row : Row) (w : Law.Payoff) (n : ℕ),
    200 ≤ n ∧ row.Valid n ∧ w.Prize j c₀ ∧
    (∀ c, row.reply c → w.Success c ∧ CoreOut.Windowable c j) ∧
    Families D k P u row ⟨Z, cap, w.safe⟩ ∧ Covered D k P u row ⟨Z, cap, w.safe⟩

/-- The full production plan, usable also for the threshold and laws endgame.
On any tilt one can play against any finite set of targets (`Rich`).
-/
class API : Prop where
  plan : ∃ D ∈ Backdrop.spinning, ∃ k₀, ∀ k ≥ k₀,
    ∃ N, ∃ t : Template N, t.Valid ∧
      ∀ ε > 0, ∃ P : Prototype N, P.Approximates k t ε ∧
        ∀ u : Tilt N, u.Small →
          ∀ Z : Set (V 3), Z.Finite → (∀ z ∈ Z, rad z = 1) →
          ∃ c₀ > 0, ∀ᶠ j in atTop, Rich D k P u Z j c₀

end Plan
open Plan

/-- Strength in production, a projection of the plan.

Our edge templates and pulse construction are variants of VI's. Here is how
to read this for the strength result `cor:pulse-strength`. Arbitrary
accuracies in the two steps (`ε` template, `δ` realization); arbitrary
small affine map of three dimensions into the steering parameters
(may just hold them constant). For each, a book `C` of segments.
`Valid` gives affine news segments on the amplitude interval times
the 3-disk, plus **all** small common Schwartz perturbations, memory
independent of amplitude. `Powered` gives positive derivative for
energy at every angle, positive rest-mass derivative, and TT-parameter
matching for any prescribed boost at s = 0. Over each page (`s` fixed),
there's an `Optics.Run` realizing this near the prototype, with actual
developments as in `Played`.
-/
def ProductionStrength : Prop :=
  ∀ᶠ k in atTop,
  ∃ N, ∃ t : Template N, t.Valid ∧
  ∀ ε > 0, ∃ P : Prototype N, P.Approximates k t ε ∧
  ∀ u : Tilt N, u.Small →
  ∀ δ > 0, ∀ G, NP.Alt.Sphere.Frame G → ∀ {q} (T : SNews →L[ℝ] V q),
    ∃ (C : NewsBook), ∃ U p, IsOpen U ∧ 0 ∈ U ∧
      C.Valid .line T field U ∧ C.Powered .line p field U G ∧
      ∀ s ∈ U, ∃ R : Optics.Run,
        R.Near k P u δ ∧ Played (fun z => (C.f s z).val) (p s) (Mode.line.fine s) R

end

namespace Plan
open scoped VacuumCollapse.Extensions.Matrix

lemma field_box : field ⊆ params :=
  fun _ h => ⟨⟨h.1.1.le, h.1.2.le.trans (by norm_num)⟩, Metric.ball_subset_closedBall h.2⟩

public theorem productionStrength [Plan.API] : ProductionStrength := by
  obtain ⟨D, -, k₀, hp⟩ := Plan.API.plan
  filter_upwards [eventually_ge_atTop k₀] with k hk
  obtain ⟨N, t, ht, hp⟩ := hp k hk
  refine ⟨N, t, ht, fun ε hε => ?_⟩
  obtain ⟨P, hP, hp⟩ := hp ε hε
  refine ⟨P, hP, fun u hu δ hδ G hG {q} T => ?_⟩
  obtain ⟨_, -, richness⟩ := hp u hu ∅ finite_empty (by simp)
  obtain ⟨_, _, _, _, _, _, -, -, -, -, families, cover⟩ := richness.exists
  obtain ⟨C, U, p, ho, h0, hv, hw, varies⟩ := families δ hδ G hG .line T
  refine ⟨C, U, p, ho, h0, hv.mono field_box Subset.rfl, hw.mono field_box Subset.rfl,
    fun s hs => ?_⟩
  obtain ⟨R, hR, -⟩ := varies s ⟨hs, trivial⟩
  obtain ⟨hn, -, supports⟩ := hR s ⟨hs, trivial⟩
  exact ⟨R s, hn, cover hn supports⟩

/-! ## Proof of the plan -/

open Optics.Select Kerr
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

-- A common rotation can aim finitely many points of the round sphere into
-- a prescribed relatively open dense set, even through a sphere homeomorphism.
-- Pull the set back along orbit maps, which are open by transitivity.

section Rotation

open SmoothBranching.Sphere

local notation "S" => Set.ofPred (fun n : V 3 => rad n = 1)

lemma rotate {A : V 3 → V 3} (hA : BijOn A S S)
    (hc : ContinuousOn A S) {U : Set (V 3)}
    (ho : IsOpen ((↑) ⁻¹' U : Set S)) (hd : Dense ((↑) ⁻¹' U : Set S))
    {Z : Set (V 3)} (hfin : Z.Finite) (hZ : Z ⊆ S) :
    ∃ R : Mat 3 3, Rᵀ * R = 1 ∧ MapsTo (fun z => A (R *ᵥ z)) Z (S ∩ U) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_rad_eq 1)
  let : SMul SO S := ⟨fun g x => ⟨g.1 *ᵥ x.1, (SO.rad_mulVec g x).trans x.property⟩⟩
  let : MulAction SO S := {
    one_smul x := Subtype.ext (Matrix.one_mulVec x.1)
    mul_smul g h x := Subtype.ext (Matrix.mulVec_mulVec x.1 g.1 h.1).symm
  }
  have : ContinuousSMul SO S :=
    ⟨((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have : MulAction.IsPretransitive SO S := by
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := SO.exists_ang hx
    obtain ⟨h, rfl⟩ := SO.exists_ang hy
    exact ⟨h * g⁻¹, Subtype.ext ((SO.ang_mul _ g).symm.trans (by rw [inv_mul_cancel_right]))⟩
  let a := MapsTo.restrict _ _ _ hA.mapsTo
  have ha : IsHomeomorph a :=
    isHomeomorph_iff_continuous_bijective.mpr ⟨hc.mapsToRestrict _, hA.bijective⟩
  have := hfin.fintype
  let f (z : Z) : SO → S := a ∘ (· • (⟨z, hZ z.property⟩ : S))
  have : Dense (⋂ z, f z ⁻¹' ((↑) ⁻¹' U)) :=
    dense_iInter_of_isOpen
      (fun _ => ho.preimage (ha.continuous.comp (continuous_id.smul continuous_const)))
      (fun _ => hd.preimage (ha.isOpenMap.comp (isOpenMap_smul_of_sigmaCompact _)))
  obtain ⟨g, hg⟩ := this.nonempty
  exact ⟨g.1, SO.transpose_mul g,
    fun z hz => ⟨(f ⟨z, hz⟩ g).property, mem_iInter.mp hg ⟨z, hz⟩⟩⟩

end Rotation

lemma lower {n k : ℕ} {p g η} (hk : n ≤ k) (h : Input k p g η) : Input n p g η where
  smooth x hx := (h.smooth x hx).of_le (by gcongr)
  close x hx := (bnorm2_mono hk).trans (h.close x hx)
  approx r hr :=
    let ⟨g', vac, near⟩ := h.approx r hr
    ⟨g', vac, fun x hx => (bnorm2_mono hk).trans (near x hx)⟩

variable {N k : ℕ} {P : Prototype N}

lemma tune {good} (h : Solver good) {t : Template N} {ε}
    (hp : P.Approximates k t (min ε (min h.δ 1))) :
    P.Approximates k t ε ∧ h.Ready P.p P.η := by
  constructor
  · have le := min_le_left ε (min h.δ 1)
    exact { hp with
      τ_le := hp.τ_le.trans le
      tiny := hp.tiny.trans (mul_le_mul_of_nonneg_right le hp.τ_pos.le)
      aligned := hp.aligned.trans (mul_le_mul_of_nonneg_right le (rad_nonneg _))
      shape := ⟨fun x hx => (hp.shape.f_est x hx).trans le,
                fun x hx => (hp.shape.A_est x hx).trans le⟩ }
  · have le := (min_le_right ε _).trans (min_le_left h.δ (1 : ℝ))
    have tiny : ‖P.p‖ + P.η ≤ h.δ := hp.tiny.trans <|
      (mul_le_mul_of_nonneg_right le hp.τ_pos.le).trans
        (mul_le_of_le_one_right h.δ_pos.le (hp.τ_le.trans <|
          (min_le_right ..).trans (min_le_right ..)))
    exact ⟨(le_add_of_nonneg_right hp.η_pos.le).trans tiny, hp.η_pos,
      (le_add_of_nonneg_left (norm_nonneg _)).trans tiny,
      hp.aligned.trans (mul_le_mul_of_nonneg_right le (rad_nonneg _))⟩

def Access (d : Backdrop) :=
  ∀ {S} {b : Deck S}, b.Ok → b.m = d.cyl.g → b.Access

lemma cover [RestoreAPI] [ProperAPI] [Slice.API]
    {D : Set Backdrop} (h : Solver fun d => d ∈ D ∧ Access d)
    (hk : h.k ≤ k)
    (hp : h.Ready P.p P.η) {j} (hj : 200 ≤ j) {row : Row} (hr : row.Valid j)
    {w : Law.Payoff} (hw : ∀ c, row.reply c → w.Success c) {u aim} :
    Covered D k P u row aim := by
  rintro f p fine δ R hn ⟨a, ha, -, reply, -, via⟩
  -- Solve out to a backdrop for each case; obtain the route data from the pulse side.
  let d z := h.E P.p P.η (R.g z)
  have pre z (hz : z ∈ field) := h.deliver hp (lower hk (hn.input z (field_box hz)))
  have good' z (hz : z ∈ field) := (pre z hz).success
  obtain ⟨B, route, comes⟩ :=
    via field_box (fun z hz => (good' z hz).1) (fun z hz => (pre z hz).agree)
  have win := hw _ reply
  obtain ⟨b, hb⟩ := win.beacon
  refine ⟨a, b, d, B, route, fun z hz => ⟨(pre z hz).agree, ?_⟩⟩
  -- Restore and read ADM.
  have avail := route.available z hz
  have finale := route.finale z hz
  have edge : (d z).cyl.Edge 1 (B z).f := by
    obtain ⟨_, _, -, -, yes, -⟩ := avail
    refine ⟨finale.out, show (0 : ℝ) ≤ 0 from le_rfl, fun _ hm => yes.shape.edge_val hm, ?_⟩
    intro n hrad
    rw [route.edge z hz]
    have cd := hn.reg.f_cd (z, n) ⟨field_box hz, by norm_num [layer, hrad]⟩
    exact (cd.comp n (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)
  have prov : Provisions a b (B z) (f z) (d z).cyl.g :=
    ⟨ha, avail, route.matchAP z hz, route.reads z hz, ⟨_, by omega, hr.cert reply⟩,
      hb.toLive, win.steep, finale, edge⟩
  obtain ⟨s, r, ready, rest⟩ := RestoreAPI.build prov
  have proper := ProperAPI.proper rest ready.emission ready.deck ((good' z hz).2 ready.deck rfl)
  exact ⟨s, r, ready, rest, proper, Slice.read ready rest (comes z hz)⟩

public theorem api [Pulse.RealizeAPI] [CoreOut.Production] [Hearth.FuelAPI]
    [FlowAPI] [ReachAPI] [ProperAPI] [RestoreAPI] [Slice.API] : API where
  plan := by
    -- Prepare for solving out to backdrops usable in realization
    -- **and** restoration (in particular, ensuring 'access').
    obtain ⟨D, hD, k₀, templates⟩ := Pulse.RealizeAPI.templates
    have acc : ∀ᶠ d in Backdrop.spinning, Access d :=
      (ReachAPI.reach.filter_mono Backdrop.spinning_le).mono fun _ f _ _ h eq => (f h eq).1
    obtain ⟨h, hk₀⟩ := Solver.choose (fun d => d ∈ D ∧ Access d) k₀ (inter_mem hD acc)
    refine ⟨D, hD, h.k, fun k hk => ?_⟩
    obtain ⟨N, t, ht, mk⟩ := templates k (hk₀.trans hk)
    refine ⟨N, t, ht, fun ε hε => ?_⟩
    obtain ⟨P, hp, flex⟩ := mk _ (lt_min hε (lt_min h.δ_pos one_pos))
    obtain ⟨hp, ready⟩ := tune h hp
    refine ⟨P, hp, fun u hu Z hfin hZ => ?_⟩
    obtain ⟨n₀, game⟩ := flex u hu
    let n := max n₀ 200
    have hn : 200 ≤ n := le_max_right ..
    obtain ⟨c₀, hc₀, prod⟩ := CoreOut.Production.exists_row n (by omega)
    refine ⟨c₀, hc₀, ?_⟩
    filter_upwards [prod] with j hj

    -- Inspect both sides.
    obtain ⟨row, U, hr, ho, hd, cores⟩ := hj
    obtain ⟨A, hA, pulse⟩ := game n (le_max_left ..) hr

    -- Aim both kinds of labels (or any finite set), through a common rotation;
    -- take the resulting core row, same sample and mass as before.
    let S : Set (V 3) := {n | rad n = 1}
    have dense : Dense ((↑) ⁻¹' U : Set S) := by
      intro n
      rw [closure_subtype]
      apply closure_mono _ (hd n.property)
      exact fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    obtain ⟨R, hR, aim⟩ := rotate hA.bij hA.continuousOn
      (ho.preimage continuous_subtype_val) dense hfin (fun _ hz => hZ _ hz)
    obtain ⟨row', w, hr', hs, hm, open_safe, safe, prize, win⟩ :=
      cores _ (hfin.image _) aim.image_subset
    obtain ⟨cap, hcap, families⟩ :=
      pulse row' hr' hs hm
        (fun _ hl hc => Hearth.FuelAPI.of_cert (by omega) (hr'.cert hc) hl)
        R hR hfin.isClosed open_safe (mapsTo_iff_image_subset.mpr safe)
    exact ⟨cap, hcap, row', w, n, hn, hr', prize, win, families,
      cover h hk ready hn hr' (fun c hc => (win c hc).1)⟩

end Plan

end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Plan.api
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
