module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Mirrors
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.LampWire
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
import OAI.NumberTheory.Langlands.LMS.Height.Flag
import OAI.NumberTheory.Langlands.PrismLayer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Assembling linearization
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Combinatorics.Langlands Geometry.Langlands

open Arith Elim LMS

variable [FlagLayerTheorem.{0}] [HaveGrid.{0,0}] [HaveHeight.{0,0}] [JTheory.{0}]

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [G.Cone] [G.Pure]
    [∀ A, LampOK (G A)] [∀ A, Recognized (G A)]

theorem prepared {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C}
    {R : ∀ i, G.Solar (L i)} (hn : ∀ i, 0 < n i)
    (H : G.Height n L R) (he : H.Exact) (hr : H.Regular)
    (hd : ∀ A, Dense {x : G A | H.d x ≠ ⊥}) :
    Prepared H := by
  have j (i) : JLamp (R i) := fun a _ _ hw => (R i).J_lamp a hw
  refine ⟨⟨hn, H.laws, fun A => ?_, fun z => ?_, HaveGrid.grid H he hr,
    fun i => JLamp.variation (j i)⟩, j, fun A => ?_⟩
  · have d : Dense {x | H.flag A x ≠ ⊥} := by
      intro x
      obtain ⟨y,rfl⟩ := (recognition (G A)).surjective x
      exact Set.MapsTo.closure (fun a ha => by simpa using ha)
        isometry_recognition.continuous (hd A y)
    simpa using FlagLayerTheorem.dense_ind _ d
  · exact ⟨(H.laws.adjFlag .univ z).degree, fun a => by
      rw [FlagLayerTheorem.degree_val, Height.Laws.adjFlag_ind]⟩
  · exact ⟨(H.flag A).degree, fun a => by rw [FlagLayerTheorem.degree_val, Height.flag_ind],
      fun x => by rw [FlagLayerTheorem.lovasz, Height.flag_recognition]⟩

variable [Arrows.Scene.IndicatorTheorem] [SceneTheory] [UpgradeAPI] [WrapAPI]

theorem produces [Rows.Regular C] [QLinear C] : Produces G := by
  obtain ⟨W, _, _, T, t⟩ := atlas_exists G
  intro ι _ n L R hn H he hr hd m
  have p := prepared hn H he hr hd
  obtain ⟨E,hf,ht,P⟩ := p.toReady.portrait t m
  obtain ⟨P⟩ := P
  exact ⟨p,E,hf,ht,P,P.clear hn p.lamp fun N M => by rw [Form.d_graph_eq, Form.le_iff]⟩


theorem linearizeAPI_of [HasWireRealizations.{0}] [Split.Law]
    [RecognitionAPI.{0}] : LinearizeAPI where
  neutral := by
    intro _ C _ _ _ _ ι _ G _ _ n L R hn H he hr hd hz
    let _ := Fintype.ofFinite ι
    exact Produces.neutral produces hn H he hr hd hz
  positive := by
    intro _ C _ _ _ _ ι _ G _ _ n L R hn H he hr hd k hb hdom htop
    let _ := Fintype.ofFinite ι
    obtain ⟨W, _, _, T, _⟩ := atlas_exists G
    obtain ⟨S,_,⟨e⟩,hm⟩ := T.mirror
    exact Produces.positive produces e hm hn H he hr hd k hb hdom htop
