module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueOutline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReadyA
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Canopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec

/-!
# Layout of the completed workspace: interface

Once a middle solution and a matching far solution are constructed and
the compatible trims near the desired temporary side chosen, we assemble
the larger manifold. The interface `Layout.Ok` records how all the pieces
sit therein. Downstream they are accessible through patches; the choice of
smooth atlas and possibly non-smooth placement charts has already been made.

`LayoutAPI` supplies construction when data from the two sides agree
at the rounded fold. `Canopy.ok` checks the hypotheses about gate
geometry idiomatically from the middle region and its trims.
See Am, Za5 and the other `Glue` files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ## Using the far estimates -/

namespace Far

variable {k j : ℕ} {d : Bool} {href hgate h : V 4 → Mat 4 4} {G T T' ε C : ℝ}

lemma FarOutput.worldReady (hout : FarOutput k d href hgate h G T ε C)
    (hj : 30 ≤ j) (hjk : j ≤ k) (hT : T' < T) : WorldReady j h G T' where
  min := by exact_mod_cast hj
  max := WithTop.coe_le_coe.mpr le_top
  estimates := ⟨T, hT, C, hout.sky.mono (by omega) hout.sky.G_pos le_rfl le_rfl le_rfl⟩
  vacuum := by
    have cd {z : V 4} (hz : sp z ≠ 0) (hp : 0 < z 0)
        (hc : ContDiffAt ℝ ((k + 5 : ℕ) : ℕ∞ω) h z) :
        ContDiffAt ℝ j (phys h) z :=
      ((((contDiffAt_y hz).inv (y_pos.mpr hp).ne').pow 2).smul hc).of_le
        (by exact_mod_cast (show j ≤ k + 5 by omega))
    intro x hx
    have ht := hx.2.2.trans_lt hT
    rcases hx.2.1.1.eq_or_lt with hx0 | hx0
    · have hx' : x ∈ through G T := ⟨hx.1, hx0.symm.trans_lt hout.sky.G_pos, ht⟩
      filter_upwards [(isOpen_through G T).mem_nhds hx'] with z hz hp
      have vac := hout.vac z hz.1 ⟨hp, hz.2.1.le⟩ hz.2.2
      exact ⟨vac.dn.self_of_nhds, cd hz.1 hp vac.cd, vac.vacuum.self_of_nhds⟩
    · have vac := hout.vac x hx.1 ⟨hx0, hx.2.1.2⟩ ht
      filter_upwards [isOpen_domain.mem_nhds hx.1,
        vac.dn, vac.cd.eventually (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)).ne, vac.vacuum]
          with z hz dn hc hv hp
      exact ⟨dn, cd hz hp hc, hv⟩

lemma FarOutput.strongEst (hout : FarOutput k d href hgate h G T ε C)
    (hd : d = true) (hT : T' ≤ T) : StrongEst h T' := by
  intro b s a hs ha
  refine ⟨C, ?_⟩
  have hG : tx (0 : ℝ) (tx s a) 0 < G := hout.sky.G_pos
  have h1 : tx (0 : ℝ) (tx s a) 1 < T := hs.trans_le hT
  have h2 : ‖sp (sp (tx (0 : ℝ) (tx s a)))‖ < 2 := by simpa
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hG),
    (continuous_apply 1).continuousAt.eventually (gt_mem_nhds h1),
    (continuous_sp.comp continuous_sp).norm.continuousAt.eventually (gt_mem_nhds h2)]
      with z hz hz1 hz2 hp
  exact hout.strong hd b z ⟨hp, hz.le⟩ hz1 hz2

end Far

namespace Glue
open Middle World World.Panel

/-- Canopy criterion with middle cut, margins, gate marking and
matching. Uses margins: the spatial gate markings are defined
through the cut, and solution germs agree even at the side. -/
lemma Canopy.ok {c : Canopy} {B : Base} {s : Trim} {k : ℕ}
    (gate : c.G = B.G) (gap : B.last < B.hi) (pole : B.mid ≤ B.A 0)
    (cut : CutOK B c.m c.Z s c.side c.last)
    (len : 0 < c.len) (ready : Far.WorldReady k c.h c.G c.last)
    (vac : ∀ p ∈ B.box 1 B.mid, ∀ᶠ q in 𝓝 p, VacAt k c.m q)
    (speed : ∃ M : ℝ, 0 < M ∧ ∀ p ∈ B.box 1 B.mid, SpeedAt M (c.m p) p)
    (mark : Mark k c.Z (B.region B.mid) (outside B.mid))
    (joins : Joins B 1 (k + 1) B.low c.m c.Z c.bridge (c.len ^ 2 • Far.phys c.h)) :
    c.Ok k := by
  rw [Middle.Joins, ← gate] at joins
  have join z (hz : c.side (tx 1 z) ≤ c.last) :=
    let h := (cut.gate_le z).mp hz
    joins z h.1 (h.2.trans_lt cut.low)
  have hit z hz := (join z hz).2.gate.self_of_nhds
  have sub {p : V 4} (hp : p ∈ c.mid.W) : p ∈ B.box 1 B.mid :=
    ⟨hp.1, cut.sub p hp.1 hp.2⟩
  have exit {p : V 4} (hp : p ∈ c.mid.exit) : ∃ z, p = tx 1 z :=
    ⟨sp p, by rw [← hp.1, tx_sp]⟩
  refine ⟨cut.cont.continuousOn, fun p hp => vac p (sub hp), fun p hp => cut.out p hp.1,
    ?_, ?_, len, ready, ?_, ?_, ?_, fun z hz => (join z hz).2⟩
  · intro p hp e
    exact not_le.mpr (sub hp).2 (e.symm ▸ pole)
  · obtain ⟨M, hM, spd⟩ := speed
    exact ⟨M, hM, fun p hp => spd p (sub hp)⟩
  · intro p hp
    obtain ⟨z, rfl⟩ := exit hp
    exact (join z hp.2).1
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨z, rfl⟩ := exit hp
      obtain ⟨hz, hL⟩ := (cut.gate_le z).mp hp.2
      rw [hit z hp.2]
      refine ⟨?_, rfl, ?_⟩
      · rw [sp_tx]
        exact (mark.bij.mapsTo hz).1
      · rwa [t_eq_L, sp_tx]
    · intro p hp
      have low : B.low < B.mid :=
        add_div_two_lt_right.mpr (left_lt_add_div_two.mpr gap)
      have hout : sp (p : V 4) ∈ outside B.mid :=
        ⟨hp.1, hp.2.2.trans_lt (cut.low.trans low)⟩
      obtain ⟨z, hz, e⟩ := mark.bij.surjOn hout
      have le := (cut.gate_le z).mpr ⟨hz, e.symm ▸ (show L _ ≤ _ from hp.2.2)⟩
      exact ⟨tx 1 z, ⟨rfl, le⟩, by rw [hit z le, e, ← hp.2.1, tx_sp]⟩
  · intro p hp
    obtain ⟨z, rfl⟩ := exit hp
    rw [hit z hp.2]
    have hz := ((cut.gate_le z).mp hp.2).1
    have e : Far.t (tx c.G (c.Z z)) = L (c.Z z) := by rw [t_eq_L, sp_tx]
    refine ⟨fun hd => ⟨by rw [sp_tx]; exact (mark.bij.mapsTo hz).1,
      ⟨ready.G_pos.le, le_rfl⟩, e.trans_lt ((cut.gate_lt z).mp hd.2).2⟩, ?_⟩
    exact fun hd => ⟨(c.mid_exit hp).1, (cut.gate_lt z).mpr ⟨hz, e.symm.trans_lt hd.2.2⟩⟩

/-! ## Layout -/

structure Layout where
  u : Under
  Y : Tab
  base : BaseLayout u Y
  roof : Roof Y

namespace Layout
variable (L : Layout)

abbrev outline (c : Canopy) : Outline L.u L.Y :=
  ⟨L.base, L.roof.inner c, L.roof.outer c⟩

abbrev world (c : Canopy) (s : Trim) : Workspace :=
  (L.outline c).world s

def sky (c : Canopy) : Sky L.Y.N :=
  Far.sky c.h c.last c.len L.Y.Ω L.roof.far

/-- Successful placement, with the basic consequences used downstream.
The two membership labels are exact on each core all the way up to
(and including) temporary sides. -/
structure Ok (k : ℕ) (gi ge : Metric) (s : Trim) (c : Canopy) (d : Data) : Prop where
  high : 40 ≤ k
  canopy : c.Ok k
  bottom_le : ∀ z, c.side (tx 0 z) ≤ c.last ↔ z ∈ labels s.ann
  bottom_lt : ∀ z, c.side (tx 0 z) < c.last ↔ z ∈ labels s.phys
  placed : L.roof.Placed k c
  match_germ : ∀ z ∈ c.start, L.roof.mark =ᶠ[𝓝 z] L.base.mark
  inter : L.base.kernel s ∩ L.roof.core c = L.roof.mark '' c.start
  flat : (L.outline c).Flat k gi ge s d
  completed : Far.Completed k c.h c.G c.last c.len L.Y L.roof.far
    (L.world c s).P (L.world c s).D
  ready : (L.world c s).Ready k d gi (L.sky c)
  upper_eq : (L.world c s).Upper = L.base.bTile.W ∪ L.roof.core c
  mid_D : ∀ ⦃p : V 4⦄, p ∈ c.mid.W → (L.roof.mid p ∈ (L.world c s).D ↔ p ∈ c.mid.D)
  mid_P : ∀ ⦃p : V 4⦄, p ∈ c.mid.W → (L.roof.mid p ∈ (L.world c s).P ↔ p ∈ c.mid.P)
  far_D : ∀ ⦃p : V 4⦄, p ∈ c.far.W → (L.roof.far p ∈ (L.world c s).D ↔ p ∈ c.far.D)
  far_P : ∀ ⦃p : V 4⦄, p ∈ c.far.W → (L.roof.far p ∈ (L.world c s).P ↔ p ∈ c.far.P)
  ec_D : ∀ ⦃p : V 4⦄, p ∈ s.ann → ((L.world c s).ec.symm p ∈ (L.world c s).D ↔ p ∈ s.phys)
  ec_P : ∀ ⦃p : V 4⦄, p ∈ s.ann → ((L.world c s).ec.symm p ∈ (L.world c s).P ↔ p ∈ s.phys)

end Layout

class LayoutAPI : Prop where
  build {k : ℕ} {gi ge : Metric} {s : Trim} {c : Canopy} {d f : Data}
      (high : 40 ≤ k)
      (canopy : c.Ok k)
      (bottom_le : ∀ z, c.side (tx 0 z) ≤ c.last ↔ z ∈ labels s.ann)
      (bottom_lt : ∀ z, c.side (tx 0 z) < c.last ↔ z ∈ labels s.phys)
      (smooth : d.SmoothVac)
      (payload : Payload 0 k gi ge s d f)
      (data : ∀ z ∈ c.start, Coord.sliceData c.m 0 =ᶠ[𝓝 z] f) :
      ∃ L : Layout, L.Ok k gi ge s c d

namespace Layout.Ok
variable {k : ℕ} {gi ge : Metric} {s : Trim} {c : Canopy} {d : Data} {L : Layout}
variable (h : L.Ok k gi ge s c d)
include h

lemma base : L.base.Ok 0 k gi ge s :=
  h.flat.outline.base

lemma start : c.start = labels s.ann :=
  Set.ext h.bottom_le

lemma match_eq {z} (hz : z ∈ c.start) :
    L.roof.mark z = L.base.mark z :=
  (h.match_germ z hz).eq_of_nhds

lemma mid_upper {p : V 4} (hp : p ∈ c.mid.W) :
    L.roof.mid p ∈ (L.world c s).Upper :=
  h.upper_eq.symm ▸ Or.inr (Or.inl ⟨_, hp, rfl⟩)

lemma far_upper {p : V 4} (hp : p ∈ c.far.W) :
    L.roof.far p ∈ (L.world c s).Upper :=
  h.upper_eq.symm ▸ Or.inr (Or.inr ⟨_, hp, rfl⟩)

lemma leg {z} (hz : 1 / 4 < radClock z) : z ∈ c.start := by
  rw [h.start]
  exact mem_labels_of_leg ((by norm_num : (0 : ℝ) < 1/4).trans hz).le

lemma σ_eq : (L.world c s).σ = L.base.σ :=
  h.flat.σ_eq

lemma mark_σ {z} (hz : 1 / 4 < radClock z) :
    L.roof.mark =ᶠ[𝓝 z] (L.world c s).σ := by
  rw [h.σ_eq]
  exact (h.match_germ z (h.leg hz)).trans (L.base.eventually_mark_leg hz)

lemma mark_D {z} (hz : z ∈ c.start) :
    L.roof.mark z ∈ (L.world c s).D ↔ z ∈ labels s.phys :=
  (h.mid_D (c.start_maps hz)).trans
    ((and_iff_right (c.start_maps hz).1).trans (h.bottom_lt z))

lemma sky : (L.sky c).Ok (L.world c s).g (L.world c s).h
    (L.world c s).P (L.world c s).D :=
  h.ready.sky

lemma readyA {r : ℕ} {G : Graph.Horizon} {b : Strip L.Y.N}
    (hr : r + 1 ≤ k) (covers : s.Covers G.toRadGraph)
    (strip : (L.world c s).IsStrip G.toRadGraph (L.sky c) b) :
    (L.world c s).ReadyA r d gi ge G (L.sky c) b where
  toReady := { h.ready with vacuum := h.ready.vacuum.of_le (by exact_mod_cast hr) }
  strip := strip
  e_match := h.base.match_e
  e_full := by
    intro p hp hG
    have hphy := covers.subset hp hG
    exact ⟨s.phys_subset hphy, (h.ec_P (s.phys_subset hphy)).mpr hphy⟩
  e_smooth := by
    intro x hx hf
    have e := h.base.ebox
    exact e.left_inv hx ▸ h.base.smooth_e (e.mapsTo hx) hf

end Layout.Ok

/-! ## Run stages -/

/-- Choices for the final placement. Successful rows are specified
in `LayoutsOK`. -/
class Layouts where
  L : ℕ → Layout

def canopy [Deck] [Mids] [Labels] [Fars] [Trims] (n : ℕ) : Canopy where
  G := Deck.ref.G
  last := Trims.last n
  len := Mids.c n
  m := Mids.gm n
  side := Trims.side n
  Z := Labels.Z n
  bridge := Fars.bridge n
  h := Fars.h n

class LayoutsOK [Run] [Chambers] [Rear] [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts] :
    Prop where
  ok : ∀ᶠ n in atTop,
    (Layouts.L n).Ok (Run.r + 100) (Chambers.gi n) (Rear.g n)
      (Trims.trim n) (canopy n) (Run.d n)

/-- In the closed case the further strip placement will produce a strip
through this exterior. -/
class StripCorrect [Closed.Passage] [Worlds] [Skies] [Strips] : Prop where
  strip : ∀ᶠ n in atTop,
    (Worlds.w n).IsStrip (Closed.Passage.h n).toRadGraph (Skies.sky n) (Strips.s n)

variable [Deck] [Mids] [Labels] [Fars] [Trims] [Layouts]

@[instance_reducible]
def makeWorlds : Worlds where
  w n := (Layouts.L n).world (canopy n) (Trims.trim n)

@[instance_reducible]
def makeSkies : @Skies makeWorlds :=
  letI := makeWorlds
  ⟨fun n => (Layouts.L n).sky (canopy n)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Glue.makeWorlds SmoothBranching.Glue.makeSkies

end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
