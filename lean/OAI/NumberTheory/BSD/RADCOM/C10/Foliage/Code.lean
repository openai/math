module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.ExitRank
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Passive
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C09 Weaver Filter Topology OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} [W.Core] {G : QGroup}

lemma CoreAction.Orbit.ten {Φ : CoreAction W G} [Φ.Basic] {ι : Type*}
    {A : ι → W.C.Ob} {x : ι → Z G → W.G.Cut} {s : Finset ι}
    (h : ∀ i ∈ s, Φ.Orbit (A i) (x i)) :
    Φ.Orbit (s.ten A) (fun z => s.ten fun i => x i z) := by
  have e : s.ten x = (fun z => s.ten fun i => x i z) := by
    funext z
    exact Finset.map_ten' (· z) rfl (fun _ _ => rfl) s x
  rw [← e]
  exact Finset.ten_induction₂ Φ.Orbit (fun _ _ _ _ => CoreAction.Orbit.mul)
    (W.clear_one.orbit Φ) h

lemma C09.Weaver.Cloth.orbit_kernels [C08.CoreTheory] {L : Weaver W G}
    {R : Rotor W G} [R.Law] {ι : Type} [Finite ι]
    (c : L.Cloth ι) (h : L.Normal R) (F : ι → Profile G) :
    R.action.Orbit c.obj (fun z => c.kernels fun i => (F i).rt z) := by
  refine CoreAction.Orbit.ten (x := fun i z => (c.slot i).ker ((F i).rt z)) fun i _ => ?_
  have t : (c.slot i).Input R := (h.normal ..).toInput
  simpa only [← t.tr_ker] using (t.core (F i)).orbit

namespace C10.Hut
variable {a : ℕ} (h : Hut W G a) {I : Type} [Fintype I]
variable (x : NW) (t : I ↪ ℕ) (A : Atom I) (p : I → Pulse)

omit [Fintype I] in
lemma fins_rt (z : Z G) :
    fins G (A.probe x fun i => (p i).rt z) =
      fun i => (fins G (A.probe x p) i).rt z := by
  funext i
  rcases i with (⟨(i|j),k⟩|k) <;>
    simp [fins, Atom.probe, NW.indPacket_rt, Packet.profile_rt]

lemma orbit [C08.CoreTheory] :
    h.R.action.Orbit ((h.kit x).board t A).widen
      (fun z => h.q x t A fun i => (p i).rt z) := by
  rw [← h.canopy]
  simp only [q, Cloth.qsec, fins_rt]
  exact (((h.c x t A).clear_sec _).orbit _ |>.inf
    ((h.c x t A).orbit_kernels h.link.toNormal _)).map
    ((h.c x t A).out_integral _) (W.neutral_widen _)

lemma reg_asked : W.Reg (h.c x t A).obj (h.asked x t A p) :=
  (h.c x t A).reg_field h.link _ (h.S.fins_regular _)

lemma reg_q : W.Reg ((h.kit x).board t A).widen (h.q x t A p) := by
  rw [← h.canopy]
  exact ((h.c x t A).out_integral _).reg_map (h.reg_asked ..)

lemma q_le : h.q x t A p ≤ W.νη.cut ((h.kit x).atom t A) := by
  rw [h.atom, h.q_map, h.q_map]
  exact Arr.map_mono _ (h.asked_le ..)

lemma queryLaw [C08.CoreTheory] : h.room.QueryLaw where
  law := h.atomLaw
  toll_nonneg := toll_nonneg
  toll_zero := toll_zero
  toll_rt := toll_rt
  indFee_eq _ _ := rfl
  query_le := h.q_le
  query_zero x t A := (h.atom x t A).symm
  query_code x t A p :=
    ⟨⟨_, h.orbit x t A p, by simp [Pulse.rt_one]; rfl⟩, h.reg_q ..⟩
  query_tr x t A p := (h.orbit x t A p).tr_eq (by simp [Pulse.rt_one]; rfl)
  query_emb x u p := h.q_emb x u _ p
  query_iso x t u p := h.q_iso x t u _ p
  query_split x u p := h.q_split x u _ _ p

variable [W.Scaled] [C08.StarTheory.{0}]

lemma deg_asked {c : ℝ}
    (hc : ∀ u, 0 ≤ u →
      h.S.probeLoss (A.leafEdges x) (A.leafWidths x p) (A.probe x p) u ≤ c) :
    -c ≤ W.deg (h.c x t A).obj (h.asked x t A p) + h.room.due x p * len (h.asked x t A p) := by
  rw [← sub_le_iff_le_add]
  apply ge_of_tendsto ((h.c x t A).neutral.bundle.tendsto_cap_sub (h.reg_asked ..))
  filter_upwards [eventually_ge_atTop (h.room.due x p)] with y hy
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ y = u + h.room.due x p :=
    ⟨_, sub_nonneg.mpr hy, (sub_add_cancel ..).symm⟩
  rw [h.cap_asked, h.len_asked]
  have := hc u hu
  unfold Sky.probeLoss at this
  linarith

lemma deg_q {c : ℝ}
    (hc : ∀ u, 0 ≤ u →
      h.S.probeLoss (A.leafEdges x) (A.leafWidths x p) (A.probe x p) u ≤ c) :
    -c ≤ W.deg ((h.kit x).board t A).widen (h.q x t A p) + h.room.due x p * len (h.q x t A p) := by
  rw [h.len_q, ← h.canopy]
  exact (h.deg_asked x t A p hc).trans (add_le_add_left
    ((h.c x t A).neutral.le_deg_map (h.reg_asked ..) ((h.c x t A).out_integral _)) _)

lemma rounded : h.room.Rounded where
  query_volume x t A p := (h.len_q ..).trans (h.len_asked x t A p)
  query_deg x t A p := h.deg_q x t A p
  ker_volume := h.ker_volume
  ker_sweep := h.ker_sweep

end C10.Hut
end OAI.NumberTheory.BSD.RADCOM
