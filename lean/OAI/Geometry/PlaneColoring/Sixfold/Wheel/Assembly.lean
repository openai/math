module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.SingleSlotFan
public import OAI.Geometry.PlaneColoring.Fan.HexagonalReadings
import OAI.Geometry.PlaneColoring.Fan.Position
import OAI.Geometry.PlaneColoring.Fan.Directions

/-!
# Wheel interface from rules at every trial
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

lemma realizes {x : Atoms (stage l i)} (he : x.toData = T.data)
    {θ : J → ℝ} {w : J → Bool → Word}
    (frame : ∀ j, j < h l →
      (T.f.phase j).α = θ j ∧ ∀ t,
        T.world.project ((T.f.phase j).word t T.x) = w j t) :
    Realizes T.world θ w x := by
  have pick j (hj : j < h l) k t :
      T.atLetter (dir k j) t = w j t k.toNat := by
    rw [← (frame j hj).2, atLetter, Frame.sample_eq_word, dir_j, dir_k]
    rfl
  have may j (hj : j < h l) k t p :
      T.possible (dir k j) t p ↔ ∃ v ∈ T.world.plot.cl (θ j) t, v k.toNat = p := by
    simp only [possible, Frame.angle, dir_j, dir_k, (frame j hj).1, cluster_iff_nat,
      World.plot, Plot.cl_map]
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,he⟩
      exact ⟨_,⟨v,hv,rfl⟩,he⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,he⟩
      exact ⟨_,⟨v,hv,rfl⟩,he⟩
  constructor <;> rw [he]
  · exact fun _ => .rfl
  · exact fun _ => .rfl
  · intro j hj; rw [← (frame j hj).1]; exact .rfl
  · intro j hj; rw [← (frame j hj).1]; exact .rfl
  · intro j hj k t p; rw [← pick j hj]; exact .rfl
  · intro j hj k t c; rw [← pick j hj]; exact .rfl
  · exact fun hj k t p => may _ hj k t _
  · intro j hj k t c
    change (∀ p, T.possible (dir k j) t p → color c ∈ p) ↔ _
    constructor
    · intro h v hv
      exact h _ ((may j hj k t _).mpr ⟨v,hv,rfl⟩)
    · intro h p hp
      obtain ⟨v,hv,rfl⟩ := (may j hj k t _).mp hp
      exact h v hv

end Trial

private lemma phase (W : World) (θ : ℝ) (w : Bool → Word)
    (h : ∀ t, w t ∈ W.plot.cl θ t) :
    ∃ p : Phase W.H, p.α = θ ∧ ∀ t, W.project (p.word t W.x) = w t := by
  simp only [World.plot, Plot.cl_map] at h
  obtain ⟨u,hu,heu⟩ := h false
  obtain ⟨v,hv,hev⟩ := h true
  obtain ⟨p,hp,h0,h1⟩ := Phase.exists_word hu hv
  exact ⟨p,hp,Bool.forall_bool.mpr ⟨by rwa [h0],by rwa [h1]⟩⟩

lemma assemble (W : World)
    (rules : ∀ l i (T : Trial l i),
      ∃ x : Atoms (stage l i), Rules x ∧ x.toData = T.data) :
    W.Emits := by
  rintro l i ⟨h1,h5,hcap,hno⟩ θ w inc span hw
  have exists_phase j : ∃ p : Phase W.H, p.α = θ j ∧ (j < h l →
      ∀ t, W.project (p.word t W.x) = w j t) := by
    by_cases hj : j < h l
    · obtain ⟨p,hp,hp'⟩ := phase W _ _ (hw j hj)
      exact ⟨p,hp,fun _ => hp'⟩
    · obtain ⟨p,hp⟩ := Phase.exists_angle W.H (θ j)
      exact ⟨p,hp,fun h => (hj h).elim⟩
  choose ps hθ hp using exists_phase
  let f : Frame W.H l := {
    phase := ps
    lt := by intro j k h h'; rw [hθ,hθ]; exact inc _ _ h h'
    span := by intro j h; rw [hθ,hθ]; exact span j h
  }
  let m : Model W.H (stage l i) := {
    valid := show validLot l by
      exact ⟨h1,h5,by rw [hcap]; decide⟩
    base := W.x
    bound := by
      intro y
      change _ ≤ (cap l).toNat
      rw [hcap]
      exact Finset.card_le_univ _
    small := by
      intro (h : no3 l = true)
      rw [hno] at h; contradiction
    frame := fun _ => f
    agree := by intros; rfl
  }
  have e : m.point () rootV = W.x := m.point_root ()
  let T : Trial l i := {
    H := W.H
    m := m
    full := by rw [e]; exact W.full
    proj := W.proj
    law := by rw [e]; exact W.law
  }
  have ew : T.world = W := World.mk.injEq .. |>.mpr ⟨rfl,e,rfl⟩
  obtain ⟨x,hx,he⟩ := rules l i T
  refine ⟨x,hx,?_⟩
  rw [← ew]
  refine T.realizes he (fun j hj => ⟨hθ j,fun t => ?_⟩)
  change W.project ((ps j).word t (m.point () rootV)) = w j t
  rw [e]; exact hp j hj t
