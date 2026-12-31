module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Retain

/-!
# Late region in scene coordinates

* Elementary conversions for membership, then causal order,
  with the inner wall in the cylinder and not in the scene.
* `Ok.iso`, `Ok.iso_phys`: chart isometry on a neighborhood
  in the unphysical, resp. physical metric.
* Retention criterion and global hyperbolicity in the late region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching

open Set Filter Topology Kerr Optics
variable {S : Scene} {D : Deck S} {z w : V 4} {p q : S.N}

lemma mem_half : z ∈ D.half ↔ 0 ≤ z 0 ∧ 0 ≤ x z ∧ x z < wallX :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
   fun h => ⟨⟨h.1, h.2.1, h.2.2.le⟩, h.2.2⟩⟩

namespace Late
variable (h : D.Late)
include h

lemma target_half : D.half ⊆ D.c.target := fun _ hz => h.target hz.1

lemma late (hz : z ∈ D.half) : D.c.symm z ∈ S.L :=
  h.late_eq.symm ▸ mem_image_of_mem _ hz

lemma right (hz : z ∈ D.half) : D.c (D.c.symm z) = z :=
  D.c.right_inv (h.target_half hz)

lemma source (hp : p ∈ S.L) : p ∈ D.c.source := by
  obtain ⟨_, hz, rfl⟩ := h.late_eq ▸ hp
  exact D.c.map_target (h.target_half hz)

lemma halfL (hp : p ∈ S.L) : D.c p ∈ D.half := by
  obtain ⟨_, hz, rfl⟩ := h.late_eq ▸ hp
  rwa [h.right hz]

lemma left (hp : p ∈ S.L) : D.c.symm (D.c p) = p :=
  D.c.left_inv (h.source hp)

lemma E_iff (hp : p ∈ S.L) : p ∈ S.E ↔ D.c p 0 = 0 := by
  constructor
  · intro he
    have hmem : p ∈ S.G := ⟨he, hp⟩
    obtain ⟨_, ⟨hz, ht⟩, rfl⟩ := h.seam_eq ▸ hmem
    rwa [h.right hz]
  · intro ht
    have hmem : p ∈ S.G := h.seam_eq.symm ▸ ⟨_, ⟨h.halfL hp, ht⟩, h.left hp⟩
    exact hmem.1

lemma G_symm (hz : z ∈ D.half) : D.c.symm z ∈ S.G ↔ z 0 = 0 := by
  rw [Scene.G, mem_inter_iff, h.E_iff (h.late hz), and_iff_left (h.late hz), h.right hz]

lemma cap_iff (hp : p ∈ S.L) : p ∈ S.cap ↔ D.c p ∈ D.cap := by
  constructor
  · intro he
    obtain ⟨_, ⟨hc, hz⟩, rfl⟩ := h.cap_eq ▸ he
    rwa [h.right hz]
  · exact fun hc => h.cap_eq.symm ▸ ⟨_, ⟨hc, h.halfL hp⟩, h.left hp⟩

lemma cap_symm (hz : z ∈ D.half) : D.c.symm z ∈ S.cap ↔ z ∈ D.cap := by
  rw [h.cap_iff (h.late hz), h.right hz]

lemma E0_iff (hp : p ∈ S.G) :
    p ∈ S.E0 ↔ x (D.c p) < D.f (ang (D.c p)) := by
  rw [← not_iff_not, not_lt]
  refine (and_iff_right hp).symm.trans ?_
  change p ∈ S.cap ↔ _
  rw [h.cap_iff hp.2]
  exact ⟨fun a => a.2.2, fun a => ⟨(h.halfL hp.2).1, (h.E_iff hp.2).mp hp.1, a⟩⟩

lemma omega_eq (hp : p ∈ S.L) : S.Ω p = x (D.c p) / D.R := by
  have := (h.omega _ (h.halfL hp).1).self_of_nhds
  rwa [Function.comp_apply, h.left hp] at this

lemma W_iff (hp : p ∈ S.L) : p ∈ S.W ↔ 0 < x (D.c p) := by
  change 0 < S.Ω p ↔ _
  rw [h.omega_eq hp, div_pos_iff_of_pos_right h.R_pos]

lemma W_symm (hz : z ∈ D.half) : D.c.symm z ∈ S.W ↔ 0 < x z := by
  rw [h.W_iff (h.late hz), h.right hz]

lemma scri_iff (hp : p ∈ S.L) : p ∈ S.scri ↔ x (D.c p) = 0 := by
  rw [Scene.scri, Set.mem_sdiff, and_iff_right (S.LA hp), h.W_iff hp, not_lt]
  exact ⟨fun a => le_antisymm a (h.halfL hp).1.2.1, fun a => a.le⟩

lemma scri_symm (hz : z ∈ D.half) : D.c.symm z ∈ S.scri ↔ x z = 0 := by
  rw [h.scri_iff (h.late hz), h.right hz]

end Late

/-- Point at the seam edge. -/
@[expose] def edgeAt (D : Deck S) (n : V 3) : S.N :=
  D.c.symm (edgePt D.f n)

/-- Contract for the less elementary facts used throughout physical assembly. -/
class API : Prop where
  /-- Global hyperbolicity including both seam and null infinity,
  before excising the future cap. -/
  gh_late {S : Scene} {D : Deck S} :
    D.Ok → S.h.GH S.L

  retain {S : Scene} {D : Deck S} :
    D.Ok → S.Retain

  /-- No causal effects from the missing wall. -/
  past_half {S : Scene} {D : Deck S} :
    D.Ok → D.cyl.lor.PastSet D.cyl.dom D.half

  /-- Includes seam and null infinity; causality with both endpoints late
  is computed entirely in the cylinder. -/
  causal_iff {S : Scene} {D : Deck S} :
    D.Ok → ∀ {p q}, p ∈ S.L → q ∈ S.L →
    (S.h.Causal S.A p q ↔ D.cyl.Causal (D.c p) (D.c q))
  chron_iff {S : Scene} {D : Deck S} :
    D.Ok → ∀ {p q}, p ∈ S.L → q ∈ S.L →
    (S.h.Chron S.A p q ↔ D.cyl.Chron (D.c p) (D.c q))

  temporal {S : Scene} {D : Deck S} :
    D.Ok → S.h.TemporalOn (fun p => D.c p 0) S.L

  /-- Unphysical chart isometry on a neighborhood. -/
  iso {S : Scene} {D : Deck S} :
    D.Ok → ∃ U, D.cyl.dom ⊆ U ∧ U ⊆ D.c.target ∧
      D.cyl.lor.IsoEmb S.h 40 U univ D.c.symm

  /-- Physical chart isometry (excluding wall) on a neighborhood. -/
  iso_phys {S : Scene} {D : Deck S} :
    D.Ok → ∃ U, {z ∈ D.half | 0 < x z} ⊆ U ∧ U ⊆ D.c.target ∧
      D.phys.IsoEmb S.g 40 U (S.A ∩ S.W) D.c.symm

  edge_closure {S : Scene} {D : Deck S} :
    D.Late → ∀ {n}, rad n = 1 → D.edgeAt n ∈ closure (S.G ∩ S.E0)

  closure_G {S : Scene} {D : Deck S} :
    D.Late → closure (S.G ∩ S.E0) =
      S.G ∩ S.E0 ∪ D.edgeAt '' {n | rad n = 1}
  compact_G {S : Scene} {D : Deck S} :
    D.Late → IsCompact (closure (S.G ∩ S.E0))

namespace Late
export API (edge_closure closure_G compact_G)

variable (h : D.Late) {n : V 3}
include h

lemma edge_half (hn : rad n = 1) : edgePt D.f n ∈ D.half := by
  have hv := h.edge.val _ hn
  rw [mem_half, edgePt, polar_zero, x_polar _ (hv.2.trans wallX_lt_two) hn]
  exact ⟨le_rfl, hv.1.le, hv.2⟩

lemma edge_chart (hn : rad n = 1) : D.c (D.edgeAt n) = edgePt D.f n :=
  h.right (h.edge_half hn)

lemma edge_cap (hn : rad n = 1) : D.edgeAt n ∈ S.cap := by
  have hlt := (h.edge.val _ hn).2.trans wallX_lt_two
  rw [edgeAt, h.cap_symm (h.edge_half hn)]
  refine ⟨(h.edge_half hn).1, rfl, ?_⟩
  rw [edgePt, ang_polar _ hlt hn, x_polar _ hlt hn]

lemma edge_W (hn : rad n = 1) : D.edgeAt n ∈ S.W := by
  have hv := h.edge.val _ hn
  rw [edgeAt, h.W_symm (h.edge_half hn), edgePt, x_polar _ (hv.2.trans wallX_lt_two) hn]
  exact hv.1

end Late

namespace Ok
export API (gh_late retain past_half causal_iff chron_iff temporal iso iso_phys)

variable [API] (h : D.Ok)
include h

lemma causal_symm (hz : z ∈ D.half) (hw : w ∈ D.half) :
    S.h.Causal S.A (D.c.symm z) (D.c.symm w) ↔ D.cyl.Causal z w := by
  rw [h.causal_iff (h.late hz) (h.late hw), h.right hz, h.right hw]

lemma chron_symm (hz : z ∈ D.half) (hw : w ∈ D.half) :
    S.h.Chron S.A (D.c.symm z) (D.c.symm w) ↔ D.cyl.Chron z w := by
  rw [h.chron_iff (h.late hz) (h.late hw), h.right hz, h.right hw]

variable [Lor.PathTheory]

lemma causalD_iff (hp : p ∈ S.L) (hq : q ∈ S.L) (hqD : q ∈ S.D) :
    S.h.Causal S.D p q ↔ D.cyl.Causal (D.c p) (D.c q) := by
  rw [← h.causal_iff hp hq]
  exact ⟨fun a => a.mono h.DA, fun a => h.pastD.causal a hqD⟩

lemma chronD_iff (hp : p ∈ S.L) (hq : q ∈ S.L) (hqD : q ∈ S.D) :
    S.h.Chron S.D p q ↔ D.cyl.Chron (D.c p) (D.c q) := by
  rw [← h.chron_iff hp hq]
  exact ⟨fun a => a.mono h.DA, fun a => h.pastD.chron h.goodOn a hqD⟩

lemma future_cap_iff (hp : p ∈ S.L) :
    p ∈ S.h.future S.L S.cap ↔ D.c p ∈ D.cyl.future D.cap := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact ⟨D.c q, (h.cap_iff hq.1.2).mp hq, (h.causal_iff hq.1.2 hp).mp (hqp.mono S.LA)⟩
  · rintro ⟨z, hz, hzp⟩
    have hzh := h.past_half hzp (h.halfL hp)
    refine ⟨D.c.symm z, (h.cap_symm hzh).mpr hz, h.causalL ?_ (h.late hzh)⟩
    rwa [h.causal_iff (h.late hzh) hp, h.right hzh]

lemma D_iff (hp : p ∈ S.L) :
    p ∈ S.D ↔ D.c p ∉ D.cyl.future D.cap := by
  rw [h.D_late hp, h.future_cap_iff hp]

lemma D_symm (hz : z ∈ D.half) :
    D.c.symm z ∈ S.D ↔ z ∉ D.cyl.future D.cap := by
  rw [h.D_iff (h.late hz), h.right hz]

lemma R_iff (hp : p ∈ S.L) :
    p ∈ S.R ↔ D.c p ∉ D.cyl.future D.cap ∧ 0 < x (D.c p) := by
  rw [Scene.R, mem_inter_iff, h.D_iff hp, h.W_iff hp]

lemma R_symm (hz : z ∈ D.half) :
    D.c.symm z ∈ S.R ↔ z ∉ D.cyl.future D.cap ∧ 0 < x z := by
  rw [h.R_iff (h.late hz), h.right hz]

end Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
