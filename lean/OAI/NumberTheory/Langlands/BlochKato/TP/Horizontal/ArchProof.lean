module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.ArchAPI.Arch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch.Column
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Wise
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Braid
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Seal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Goalie.Stopper
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Arena

/-!
# Horizontal assembly modulo docket and palette
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Aura Scale CX REC MUL

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [PaletteAPI K] {R : Rates K}

namespace Arch

variable {d : Type} [Fintype d] [DecidableEq d] {A : Aura K} {χ : Chime K d}
variable {I : Batch} {s : A.Shines R} {a : A.Alloy} {q : QBatch I} {S : Finset (Place ℚ)}
variable {r : A.Rink R χ} (g : r.Goalie s a q S)
variable {l : LieQuotient K} {f : Fleet (A.dust I).X}
variable {J : Type} [Fintype J] [DecidableEq J] {p : ℕ} [Fact p.Prime]
variable {M : Rotor K p J} {C : Choir K d J}
variable {active : Set ℕ}

private lemma seat
    (D : DocketAPI R) (wide : ∀ x ∈ active, r.active x)
    (arch : Arc.archPin ∈ S) (tax : Pixel.Taxed l S) (lease : YLease s.toStageLights q l S f)
    (works : f.Works S l (a.coef I) (a.sky I).spin)
    (sound : M.Sound) (lesser : M.Lesser l) (rate : M.rate = 1/2)
    (hc : C.Sound χ M.U)
    (η : ℝ) (other : ∃ v ∈ S, v ≠ Arc.archPin) :
    ∃ map : ∀ b, Fin (C.copies b) → r.lamp.X →ₗ[A.Z.R]
          Volume S η active (f.roll M) (a.sky I).spin 0,
      Seated (V := Volume S η active (f.roll M) (a.sky I).spin 0)
        g C active (level other) view (coefSteady (a.coef I)) map := by
  have wise : CardWise S (A.dust I).X := cardWise (s.boarded q).X_use
  choose col read_col using fun b k => column g D wide arch tax lease works
    (hc.rotor_sound sound b) (hc.rotor_lesser lesser b) (pick_pass hc b k) η
  have st (b j i) :
      (((C.ins b).map (coefSteady (a.coef I))) j i).Stirs
        (a.sky I).spin (a.sky I).spin I.e :=
    (a.row I).coef_const_stirs (a.stir I) (C.ins b j i) I.e
  have bw (b) := works.intertwine sound lesser
    (hc.rotor_sound sound b) (hc.rotor_lesser lesser b)
    (hc.rotor_intertwine sound rate b)
  refine ⟨fun b k => braid wise (bw b) (st b) ∘ₗ col b k, ?_⟩
  intro b k u x hx δ
  rewrite [LinearMap.comp_apply, view_braid, read_col b k u x hx]
  dsimp +instances only [zone]

end Arch
open Arch

public lemma via_docket (D : DocketAPI R) : ArchAPI R := by
  intro A s a I q d _ χ fuse S l arch other tax f works lease
    p _ J _ _ M C sound lesser rate hc z active hz wide η
  classical
  obtain ⟨r, rfl⟩ := s.toStageLights.rink fuse hz
  obtain ⟨g⟩ := r.goalie s a q S
  obtain ⟨map, seated⟩ := seat g D wide arch tax lease works sound lesser rate hc η other
  exact ⟨r.lamp, combine map, full_rank hc seated g.strong wide⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
