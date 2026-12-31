module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JetAPI.JetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Gold
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.OnFlight
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Spin

/-! # Gnomon production -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Studio Cap ED

theorem jetAPI_of_gold [RadAPI] (hg : Desk.Gold)
    (vol : ∀ {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (A : Chart (Pole K)) (w : Widths), A.width = Pole.width →
      ∀ d, A.vol w (d,0) = boxVol w.b d) :
    JetAPI := by
  constructor
  intro K _ _ _ _ _ _ R _ _ _ _ _ A w B _ E _ _ _ _ he ha hl hi P hp
  let D : Desk := {
    P := Pole K
    pin := Pole.pin K
    pin_inf := Pole.pin_inf
    R := R
    B := B
    E := E
    A := A
    w := w
    exc := he
    T := fun i => (hi i).choose
    ink := fun i => (hi i).choose_spec
  }
  let := D.cursor
  let := D.wash
  let := D.mobile
  let := D.supply hl
  let := D.touch
  let := D.flight
  let g : (B.cadre E w).Gnomon (fun i => D.orb i) := {
    run := D.run
    pays := by
      intro i U s p h d v hv
      exact Desk.run_slot (D := D) (G := U) (i := i) (a := s) (v := v) h hv
    natural := fun i U V s f => D.run_map s f
    comm := fun i j h U s t => D.run_comm h s t
  }
  refine ⟨_,g,fun i => D.works i,⟨fun _ _ => rfl, ?_⟩⟩
  intro i m _ a L d H t hH ht e
  let : Algebra K0 D.R := inferInstanceAs (Algebra K0 R)
  let : D.B.Scalar := inferInstanceAs B.Scalar
  let : SMulCommClass K0 D.E.R D.R := inferInstanceAs (SMulCommClass K0 E.R R)
  have h := hg D m i a L (d,0) H t rfl hH ht
  have eq : (d,0) + D.fare i ((D.orb i).leverFee a L • Pin.H) = (e,0) :=
    Prod.ext rfl (zero_add _)
  dsimp only at h
  rw [eq, show D.size (e,0) = boxVol w.b e from vol A w ha e] at h
  rw [funext (hp m d), funext (hp m e)]
  exact h

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
