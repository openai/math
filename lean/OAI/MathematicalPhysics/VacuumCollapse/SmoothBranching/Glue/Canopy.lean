module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarGlue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTile

/-!
# Upper part of the assembly: interface

The pieces above the rounded fold: from fold to gate in middle
coordinates, then gate to null infinity in far coordinates. A `Canopy`
describes this region and its markings before the gluing; in particular
the bridge, the gate transition map identifying the two solutions.
A `Roof` realizes these pieces as patches in a common manifold. The
exact intersection condition (`Roof.Placed`) concerns images of the
**cores** (including the artificial side); chart compatibility along
the gate itself is required even through that side.

See Ge and CLK W1 in the manuscript. As in the rest of `Glue`, we work
with *labels* for physical and completed membership (`P`, `D`) on the
cores, without yet checking openness in the final assembly; the labels
will match across all seams, and the barrier proofs do not require any
synchronization of off-core neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

structure Canopy where
  G : ℝ
  last : ℝ
  len : ℝ
  m : V 4 → Mat 4 4
  side : V 4 → ℝ
  Z : V 3 → V 3
  bridge : OpenPartialHomeomorph (V 4) (V 4)
  h : V 4 → Mat 4 4

namespace Canopy
variable (c : Canopy)

/-- Labels of the rounded fold (including the artificial side). -/
def start : Set (V 3) := {z | c.side (tx 0 z) ≤ c.last}

def midTab : Tab where
  N := flat 4
  h := Lor.ofSlice c.m
  Ω _ := 1

def farTab : Tab := Far.tab c.h c.G c.len

/-- Middle tile, `p = (λ,z)`. -/
def mid : Tile (flat 4) where
  W := {p : V 4 | p 0 ∈ Icc 0 1 ∧ c.side p ≤ c.last}
  D := {p : V 4 | p 0 ∈ Icc 0 1 ∧ c.side p < c.last}
  P := {p : V 4 | p 0 ∈ Icc 0 1 ∧ c.side p < c.last}
  entry := {p : V 4 | p 0 = 0 ∧ c.side p ≤ c.last}
  exit := {p : V 4 | p 0 = 1 ∧ c.side p ≤ c.last}

/-- Far tile, `p = (Y,ζ)`. -/
def far : Tile (flat 4) where
  W := Far.core c.G c.last
  D := {p : V 4 | sp p ≠ 0 ∧ p 0 ∈ Icc 0 c.G ∧ Far.t p < c.last}
  P := {p : V 4 | sp p ≠ 0 ∧ p 0 ∈ Ioc 0 c.G ∧ Far.t p < c.last}
  entry := {p : V 4 | sp p ≠ 0 ∧ p 0 = c.G ∧ Far.t p ≤ c.last}
  exit := ∅

/--
* The middle clocks `λ` are temporal. The side test is a barrier all
  along the closed active side. Speed controls escape in either time
  direction (log-radius is defined, and superlevels of `L` on the
  core are compact by closedness).
* The far estimates include margins as in `Far.WorldReady`.
* Exact incidence along the gate with matching germs (physical metric),
  at order `k+1` for the bridge chart. Length unit `len` accounts for
  scaling.
-/
structure Ok (k : ℕ) : Prop where
  cont : ContinuousOn c.side {p | p 0 ∈ Icc 0 1}
  vac : ∀ p : V 4, p ∈ c.mid.W → ∀ᶠ q in 𝓝 p, Middle.VacAt k c.m q
  barrier : ∀ p : V 4, p ∈ c.mid.W → c.side p = c.last →
    ∀ᶠ q in 𝓝 p, (Lor.ofSlice c.m).WTimeAt c.side q
  nonzero : ∀ p : V 4, p ∈ c.mid.W → sp p ≠ 0
  speed : ∃ M : ℝ, 0 < M ∧ ∀ p : V 4, p ∈ c.mid.W → Middle.SpeedAt M (c.m p) p
  len_pos : 0 < c.len
  ready : Far.WorldReady k c.h c.G c.last
  source : c.mid.exit ⊆ c.bridge.source
  seam : c.bridge '' c.mid.exit = c.far.entry
  regions : ∀ p : V 4, p ∈ c.mid.exit → (p ∈ c.mid.D ↔ c.bridge p ∈ c.far.D)
  joins : ∀ z, c.side (tx 1 z) ≤ c.last →
    Middle.BridgeAt (k+1) 1 c.G c.Z c.m (c.len ^ 2 • Far.phys c.h) c.bridge z

end Canopy

structure Roof (Y : Tab) where
  mid : OpenPartialHomeomorph (V 4) Y.N
  far : OpenPartialHomeomorph (V 4) Y.N

namespace Roof
variable {Y : Tab} (r : Roof Y)

def mark : V 3 → Y.N := r.mid ∘ tx 0

def inner (c : Canopy) : Tile Y.N := c.mid.image r.mid
def outer (c : Canopy) : Tile Y.N := c.far.image r.far

def core (c : Canopy) : Set Y.N := (r.inner c).W ∪ (r.outer c).W

structure Placed (k : ℕ) (c : Canopy) : Prop where
  mid : c.midTab.Patch Y k c.mid.W r.mid
  far : c.farTab.Patch Y k c.far.W r.far
  inter : r.mid '' c.mid.W ∩ r.far '' c.far.W = r.mid '' c.mid.exit
  match_germ : ∀ p : V 4, p ∈ c.mid.exit → r.mid =ᶠ[𝓝 p] r.far ∘ c.bridge

end Roof

/-! ## Subsets and seams -/

variable {k : ℕ}

namespace Canopy
variable (c : Canopy)

lemma midTab_g : c.midTab.g = Lor.ofSlice c.m := Tab.g_eq_of_one (fun _ => rfl)

lemma mid_DW : c.mid.D ⊆ c.mid.W :=
  fun _ h => ⟨h.1, h.2.le⟩

lemma mid_entry : c.mid.entry ⊆ c.mid.W :=
  fun _ h => ⟨h.1.symm ▸ left_mem_Icc.mpr zero_le_one, h.2⟩

lemma mid_exit : c.mid.exit ⊆ c.mid.W :=
  fun _ h => ⟨h.1.symm ▸ right_mem_Icc.mpr zero_le_one, h.2⟩

lemma entry_eq : c.mid.entry = tx 0 '' c.start := by
  refine Subset.antisymm ?_ ?_
  · intro p hp
    have e : tx 0 (sp (p : V 4)) = p := by rw [← hp.1, tx_sp]
    exact ⟨_, (show c.side _ ≤ _ from e.symm ▸ hp.2), e⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨rfl, hz⟩

lemma start_maps : MapsTo (tx 0) c.start c.mid.W :=
  fun _ hz => c.mid_entry ⟨rfl, hz⟩

lemma far_PD : c.far.P ⊆ c.far.D :=
  fun _ h => ⟨h.1, Ioc_subset_Icc_self h.2.1, h.2.2⟩

lemma far_DW : c.far.D ⊆ c.far.W :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

lemma closed_far : IsClosed c.far.W := Far.isClosed_core ..

namespace Ok
open SmoothBranching.Extensions
variable {c}

lemma G_pos (hc : c.Ok k) : 0 < c.G := hc.ready.G_pos

lemma far_entry (hc : c.Ok k) : c.far.entry ⊆ c.far.W :=
  fun _ h => ⟨h.1, ⟨hc.G_pos.le.trans h.2.1.ge, h.2.1.le⟩, h.2.2⟩

lemma closed_mid (hc : c.Ok k) : IsClosed c.mid.W :=
  hc.cont.preimage_isClosed_of_isClosed
    (isClosed_Icc.preimage (continuous_apply 0)) (isClosed_Iic (a := c.last))

lemma closed_start (hc : c.Ok k) : IsClosed c.start := by
  have e : c.start = (tx 0) ⁻¹' c.mid.W := Set.ext fun _ =>
    ⟨fun hz => c.start_maps hz, fun hz => hz.2⟩
  rw [e]
  exact hc.closed_mid.preimage (continuous_const.tx continuous_id)

lemma maps (hc : c.Ok k) : MapsTo c.bridge c.mid.exit c.far.entry :=
  fun _ hp => hc.seam.subset ⟨_, hp, rfl⟩

end Ok
end Canopy

namespace Roof

variable {c : Canopy} {Y : Tab} {r : Roof Y}

lemma entry_eq (r : Roof Y) (c : Canopy) :
    (r.inner c).entry = r.mark '' c.start := by
  change r.mid '' _ = _
  rw [c.entry_eq, image_image]
  rfl

lemma mark_mem {z} (hz : z ∈ c.start) :
    r.mark z ∈ (r.inner c).W :=
  ⟨tx 0 z, c.start_maps hz, rfl⟩

namespace Placed

lemma closed (hr : r.Placed k c) : IsClosed (r.core c) :=
  hr.mid.closed.union hr.far.closed

lemma match_eq (hr : r.Placed k c) {p : V 4} (hp : p ∈ c.mid.exit) :
    r.mid p = r.far (c.bridge p) :=
  (hr.match_germ p hp).eq_of_nhds

lemma exit (hr : r.Placed k c) {p : V 4} (hp : p ∈ c.mid.W)
    (hf : r.mid p ∈ (r.outer c).W) : p ∈ c.mid.exit :=
  (r.mid.injOn.mem_image_iff (c.mid_exit.trans hr.mid.source) (hr.mid.source hp)).mp
    (hr.inter.subset ⟨⟨_, hp, rfl⟩, hf⟩)

lemma overlap (hr : r.Placed k c) (hc : c.Ok k) {p q : V 4} (hp : p ∈ c.mid.W)
    (hq : q ∈ c.far.W) (e : r.mid p = r.far q) :
    p ∈ c.mid.exit ∧ c.bridge p = q := by
  have he := hr.exit hp ⟨_, hq, e.symm⟩
  exact ⟨he, r.far.injOn (hr.far.source (hc.far_entry (hc.maps he)))
    (hr.far.source hq) ((hr.match_eq he).symm.trans e)⟩

lemma mark_notMem (hr : r.Placed k c) {z} (hz : z ∈ c.start) :
    r.mark z ∉ (r.outer c).W :=
  fun hf => zero_ne_one (hr.exit (c.start_maps hz) hf).1

lemma seam (hr : r.Placed k c) (hc : c.Ok k) :
    (r.inner c).exit = (r.outer c).entry := by
  change r.mid '' _ = r.far '' _
  rw [← hc.seam, image_image]
  exact EqOn.image_eq (fun _ hp => hr.match_eq hp)

end Placed
end Roof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
