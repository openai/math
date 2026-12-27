module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Models

/-!
# Solar crossing

Unnormalized phase coherence for raw restriction.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
namespace Roster
open Time P6.Phase

variable {k : Unit → Docking} {X Y : e.Roster hs .spark k} {x : ℝ}
variable {z z' : (hs.wx Trial.b.u).T} {w : (hs.wx Trial.b.u).Depth}

lemma Move.forced {b : Bgt I} {l : I → Docking} {X Y : e.Roster hs b l}
    (M : X.Move Y) (hx : x ∈ X.leaves) :
    Forced (X.ray hx) Y.w Y.ps := by
  have h := X.lay.spokes_restr Y.lay (fun i => (M.switch i).star) Y.blank.valid
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact h _ (X.ray_mem hx)


variable (M : X.Move Y)
variable {hx : x ∈ X.leaves} {F : Flavor Unit}

abbrev Move.castNote (h : X.Priced hx F w) : Y.Model (X.trial.arch w) :=
  h.on Y.trial.blank.valid ((M.pull Trial.change).forced hx)

lemma Move.central (h : X.Priced hx F w) :
    Central (note h) (M.castNote h) :=
  fun u => (Sat.relax_refl _).symm.trans (h.central h rfl rfl Y.trial.free _ _ _ _ u le_rfl _)


abbrev sun (X : e.Roster hs .spark k) (x : ℝ) : X.y ⟶ X.y :=
  e.phase hs (k ()) (X.q ()) (X.A ()) x

lemma sun_root (X : e.Roster hs .spark k) : X.sun X.root = 𝟙 _ := by
  rw [← X.vertex ()]
  exact phase_root ..

lemma sun_reprise (hx : x ∈ X.leaves) : X.Reprise hx (X.solar x) (X.sun x) :=
  phase_reprise_spark e hs (k ()) X hx


lemma lag_add (X Y : e.Roster hs .spark k) (x : ℝ) :
    X.trial.lag x + Y.trial.lag X.root = Y.trial.lag x := by
  ext n
  unfold lag
  rw [Pi.add_apply]
  exact sub_add_sub_cancel ..


namespace Move


include M in
lemma face : X.face ⊆ Y.face := by
  rw [← X.active (), ← Y.active ()]
  exact (M.le ()).1


lemma sun_cycle (hx : Y.root ∈ X.leaves) (hy : X.root ∈ Y.leaves) :
    X.sun Y.root ≫ M.raw ≫ Y.sun X.root = M.raw ≫ Y.sun Y.root := by
  obtain ⟨_,h⟩ := (solar_cost hx).price
  obtain ⟨_,i⟩ := (solar_cost hy).price
  rw [sun_root]
  exact Models.cross M (M.central h)
    (h.roundtrip i rfl rfl ((lag_add X Y Y.root).trans
      (lag_zero _ (fun _ => rfl))) Y.trial.free _ _ _)
    ((sun_reprise hx).models h) ((sun_reprise hy).models i) (Models.id _)


lemma sun_triangle (hx : x ∈ X.leaves) (hy : X.root ∈ Y.leaves) (hz : x ∈ Y.leaves) :
    X.sun x ≫ M.raw ≫ Y.sun X.root = M.raw ≫ Y.sun x := by
  obtain ⟨_,h⟩ := (solar_cost hx).price
  obtain ⟨_,i,j⟩ := ((solar_cost hy).often.and (solar_cost hz).often).exists
  exact Models.cross M (M.central h)
    ((Sat.relax_refl ((M.castNote h).comp (note i))).symm.trans
      (h.triangle i j rfl rfl rfl (lag_add X Y x) Y.trial.free _ _ _ _ le_rfl
        (le_add_of_nonneg_left h.charge_nonneg)))
    ((sun_reprise hx).models h) ((sun_reprise hy).models i) ((sun_reprise hz).models j)


lemma sun (h : x ∈ X.face) :
    X.sun x ≫ M.raw ≫ Y.sun X.root = M.raw ≫ Y.sun x := by
  by_cases a : x = X.root
  · rw [a,sun_root,Category.id_comp]
  have hx : x ∈ X.leaves := Finset.mem_erase.mpr ⟨a,h⟩
  by_cases b : X.root = Y.root
  · rw [b,sun_root,Category.comp_id]
    have hy : x ∈ Y.leaves := Finset.mem_erase.mpr ⟨by rwa [← b],M.face h⟩
    have eq : X.solar x = Y.solar x := by unfold solar lag; rw [b]
    exact Reprise.natural M b (solar_cost hx) (eq.symm ▸ solar_cost hy)
      (sun_reprise hx) (eq.symm ▸ sun_reprise hy)
  have hy : X.root ∈ Y.leaves := Finset.mem_erase.mpr ⟨b,M.face X.root_mem⟩
  by_cases c : x = Y.root
  · subst x
    exact M.sun_cycle hx hy
  exact M.sun_triangle hx hy (Finset.mem_erase.mpr ⟨c,M.face h⟩)

end Move

end Roster
open Roster

lemma solar_glint (e : Epoch) (hs : e.Zone s) : (e.phase hs).Glint where
  toBound := solar_bound e hs
  change k a q r A B h _ hx :=
    (show (single e hs k q A).Move (single e hs k r B) from ⟨a,fun _ => h⟩).sun hx

end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
