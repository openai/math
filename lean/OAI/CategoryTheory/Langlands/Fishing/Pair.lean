module

public import OAI.CategoryTheory.Langlands.Fishing.Floatation
public import OAI.NumberTheory.Langlands.AmplificationAndReversal

/-!
# Joint stream
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

variable [S.Attained] {e : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X e) (B : Bays G)

theorem Stream.reverse {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {m : S.Label (X ⊗ₒ X) Ω} {g : Ω → G} {f f' : Ω → Signals}
    {h : S.IsCocycle X e} {B}
    (s : Stream h B m g f f') :
    Stream h B (m.iso (tBraid ..)) (fun w => (g w)⁻¹) f' f where
  edge := by
    have t : (m.iso (tBraid ..)).Read (e.iso (tBraid ..)) g := s.edge.push _
    rw [h.reversal] at t
    simpa using t.inv
  left := by
    rw [← iso_braid_lcyl]
    exact s.right.push _
  right := by
    rw [← iso_braid_cyl]
    exact s.left.push _
  cont := s.cont.inv
  cont_left := s.cont_right
  cont_right := s.cont_left

theorem lights_right : ((lights h B).lcyl X).Commute e := by
  have ht : (((lights h B).cyl X).iso (tBraid ..)).Commute (e.iso (tBraid ..)) :=
    (lights_left h B).push _
  rw [iso_braid_cyl, h.reversal] at ht
  simpa using ht.inv_right

abbrev screen := (lights h B).pair (lights h B)

def pool := e.prod (screen h B)

variable [S.Independent] [StandardBorelSpace G]

theorem pool_joint : e.Joint (screen h B) :=
  ((lights_left h B).symm.prod_right (lights_right h B).symm
    ((lights h B).joint_cyl_lcyl (lights h B))).joint

theorem pool_stream :
    Stream h B (pool h B) Prod.fst (fun w => w.2.1) (fun w => w.2.2) where
  edge := (pool_joint h B).left
  left := (pool_joint h B).right.trans ((lights h B).joint_cyl_lcyl _).left
  right := (pool_joint h B).right.trans ((lights h B).joint_cyl_lcyl _).right
  cont := continuous_fst
  cont_left := continuous_fst.comp continuous_snd
  cont_right := continuous_snd.comp continuous_snd

theorem pool_marginal :
    (pool h B).law.map Prod.snd = (lights h B).law.prod (lights h B).law :=
  (pool_joint h B).right.law_eq.symm.trans (law_pair ..)

/-- Transport to the left. -/
def Carries (g : G) (s t : Set G) : Prop := ∀ x, g * x ∈ s ↔ x ∈ t

theorem pool_carries {w} (hw : w ∈ (pool h B).law.support) :
    Carries w.1 (B.halo w.2.1) (B.halo w.2.2) := by
  intro x
  constructor
  · intro hx
    simpa only [inv_mul_cancel_left] using (pool_stream h B).carry hw hx
  · intro hx
    simpa only [inv_inv] using
      (pool_stream h B).reverse.carry (w := w) (by rwa [iso_law]) hx

end OAI.CategoryTheory.Langlands.Fishing
