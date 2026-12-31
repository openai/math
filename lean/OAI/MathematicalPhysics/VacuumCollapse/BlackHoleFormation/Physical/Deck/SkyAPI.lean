module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.VIPhysicalArrivals

/-!
# Reading the sky

Key facts about the two labelings and the last Bondi time after
deletion. The latter is determined solely by the cut of the
cap in the optical cylinder. We give consequences when this cut
is nowhere finite or everywhere finite.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching

open Set Filter Topology Kerr

/-- Cylinder times as a function of Bondi coordinates.
Specified only at nonnegative times. -/
@[expose] def time {S : Scene} (D : Deck S) (p : ℝ × sph 2) : ℝ :=
  D.tau p.2 p.1

class SkyAPI : Prop where
  sound {S : Scene} {D : Deck S} :
    D.Ok → S.retained.Sound
  chart3 {S : Scene} {D : Deck S} :
    D.Ok → ∀ x ∈ S.D \ S.R, ∃ e, S.retained.Chart x e ∧ IsChart S.N 3 e
  full_sound {S : Scene} {D : Deck S} :
    D.Ok → S.full.Sound
  emb {S : Scene} {D : Deck S} :
    D.Ok → IsEmbedding D.e
  cut_frame {S : Scene} {D : Deck S} :
    D.Ok → D.cut.Frame S.retained
  mem_cut {S : Scene} {D : Deck S} :
    D.Ok → ∀ p, p ∈ D.cut.dom ↔ D.e p ∈ S.D
  zero_lt_last {S : Scene} {D : Deck S} :
    D.Ok → ∀ θ, (↑(0 : ℝ) : WithTop ℝ) < D.last θ
  beyond {S : Scene} {D : Deck S} :
    D.Ok → S.scri \ S.D ⊆ closure (S.scri \ closure S.D)
  continuous_time {S : Scene} {D : Deck S} :
    D.Ok → ContinuousOn D.time {p | 0 ≤ p.1}
  eventually_time {S : Scene} {D : Deck S} :
    D.Ok → ∀ T, ∀ᶠ u in atTop, ∀ θ, T ≤ D.tau θ u
  last_complete {S : Scene} {D : Deck S} :
    D.Ok → (∀ z ∈ D.cyl.dom, x z = 0 → z ∉ D.cyl.future D.cap) →
      D.cut.Complete ∧ S.scri ⊆ S.D
  last_finite {S : Scene} {D : Deck S} :
    D.Ok → (∀ n, rad n = 1 → ∃ t ≥ 0, D.pt t n ∈ D.cyl.future D.cap) →
      ∃ l : sph 2 → ℝ, Continuous l ∧ ∀ θ, D.last θ = l θ
  /-- Late physical isometry, including a neighborhood at seam points. -/
  mg_iso {S : Scene} {D : Deck S} {p : Place S.N} :
    D.Ok → S.g.IsoEmb p.g 40 S.R univ p.e →
    ∃ U, ({z ∈ D.half | 0 < x z} \ D.cyl.future D.cap) ⊆ U ∧ U ⊆ D.c.target ∧
      MapsTo D.c.symm U S.R ∧
      D.phys.IsoEmb p.g 40 U univ (p.e ∘ D.c.symm)

namespace Ok
export SkyAPI (sound chart3 full_sound emb cut_frame mem_cut zero_lt_last beyond
  continuous_time eventually_time last_complete last_finite mg_iso)

variable {S : Scene} {D : Deck S} (h : D.Ok)
include h

lemma range_e : range D.e = S.scri := by
  have hd : D.bondi.dom = univ :=
    eq_univ_of_forall fun _ => WithTop.coe_lt_top _
  have := h.frame.image
  rw [hd, image_univ] at this
  exact this.trans (show S.A \ (S.A ∩ S.W) = S.A \ S.W from sdiff_self_inter ..)

lemma e_scri (p) : D.e p ∈ S.scri :=
  h.range_e ▸ mem_range_self _

lemma e_late {p : ℝ × sph 2} (hp : 0 ≤ p.1) : D.e p ∈ S.L :=
  (h.late_iff _).mpr hp

lemma time_nonneg {p : ℝ × sph 2} (hp : 0 ≤ p.1) : 0 ≤ D.time p :=
  (h.zero _).ge.trans ((D.tau _).monotone hp)

lemma time_chart {p : ℝ × sph 2} (hp : 0 ≤ p.1) :
    D.c (D.e p) 0 = D.time p := by
  rw [h.coord _ hp]
  rfl

lemma chart_pt {t : ℝ} (ht : 0 ≤ t) (θ : sph 2) :
    D.c (D.e ((D.tau θ).symm t, θ)) = D.pt t (D.lab θ).val := by
  have h0 : 0 ≤ (D.tau θ).symm t :=
    (D.tau θ).le_symm_apply.mpr ((h.zero θ).trans_le ht)
  simpa only [OrderIso.apply_symm_apply] using h.coord ((D.tau θ).symm t, θ) h0

variable [API] [SkyAPI] [Lor.PathTheory]

lemma cut_iff {u : ℝ} (hu : 0 ≤ u) (θ : sph 2) :
    ↑u < D.last θ ↔ D.pt (D.tau θ u) (D.lab θ).val ∉ D.cyl.future D.cap := by
  rw [show ↑u < D.last θ ↔ (u, θ) ∈ D.cut.dom from Iff.rfl,
    h.mem_cut, h.D_iff (h.e_late hu), h.coord _ hu]

end Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
