module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak

/-!
# Room: main persistence lemmas

See `World.Room.Defs` for the room test in the E chamber. Here: persistence
with periodicity or a global tracking property. For more local forms see
`World.Room.Stability`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal

set_option autoImplicit false

open Set Filter Bichar Geometry
open scoped ContDiff Topology Matrix.Norms.Elementwise

public lemma Room.periodic {ι : Type} {l : Filter ι} {G : ι → Met} {C : ι → Corr}
    {g : Met} {U : Set (V 4)} {D P : ℝ} (h : Room g D) (hp : 0 < P)
    (per : ∀ᶠ i in l, shift P (G i) = G i)
    (lim : Weak l G C g U) (sub : narrow ⊆ U) :
    ∀ᶠ i in l, Room (G i) D := by
  have ev : ∀ᶠ i in l, ∀ t ∈ Icc 0 P, ∃ b ≤ D, RoomAt (G i) t b := by
    apply eventually_forall_compact isCompact_Icc
    intro t _
    obtain ⟨b, hb, hr⟩ := h t
    exact (hr.persists (lim.reindex tendsto_fst) (fun _ hp => sub hp.2) tendsto_snd).mono
      fun _ hi => ⟨b, hb, hi⟩
  filter_upwards [ev, per] with i hi hper
  intro t
  obtain ⟨n, hn⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
  obtain ⟨b, hb, hr⟩ := hi (t + n • P) (Ico_subset_Icc_self (by simpa using hn.1))
  have pp : Function.Periodic (fun t => RoomAt (G i) t b) P := by
    intro t
    dsimp only
    rw [← shift_roomAt_iff, hper]
  exact ⟨b, hb, (pp.zsmul n t) ▸ hr⟩

open Ultra

public lemma HasRoom.track {G : Hy Met}
    (track : ∀ t : Hy ℝ, ∃ g, HasRoom g ∧ ∃ C U,
      Weak uf (fun _ : UIdx => shift t G) C g U ∧ narrow ⊆ U) :
    ∃ D > 0, Ev (Room G D) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Ev (Room G (n+1)) := by
    apply uniformize (fun n t => ∃ b ≤ (n:ℝ) + 1, RoomAt G t b)
    · apply Ev.of_forall
      rintro _ _ _ _ h ⟨b, hb, r⟩
      exact ⟨b, hb.trans (by gcongr), r⟩
    intro t
    obtain ⟨g, ⟨D, -, h⟩, C, U, lim, sub⟩ := track t
    obtain ⟨b, -, hr⟩ := h 0
    obtain ⟨n, hn⟩ := exists_nat_gt b
    refine ⟨n, ?_⟩
    filter_upwards [hr.persists lim (fun _ hp => sub hp.2) tendsto_const_nhds] with i hi
    rw [shift_roomAt_iff, zero_add] at hi
    exact ⟨b, hn.le.trans (le_add_of_nonneg_right zero_le_one), hi⟩
  exact ⟨_, by positivity, hn⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal
