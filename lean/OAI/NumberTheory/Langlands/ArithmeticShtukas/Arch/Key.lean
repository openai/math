module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Clearing

import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Rectify

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac
/-! Pack and coil the unit shelf to spool-wire spectators. -/

open SSP Galley

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}}

section
variable {A : Ac.{0}} [Tensor A] (x : Case K A Ω)

theorem atUnit_move (m) (f : Shelf x.w) :
    x.atUnit (x.w.stored.move m f) = x.stock.stored.move m (x.atUnit f) := by
  unfold Case.atUnit
  erw [x.w.pull_move, x.w.stored.move_seq, x.w.stored.move_seq,
    x.w.stored.move_passive, x.w.stored.move_passive]

end

section
variable (s : Salt K Ω)
abbrev saltCase : Case s.N s.H Ω := ⟨s.t,s.W⟩

@[expose] def press (m : Ω.Move) (f : Shelf s.W) : Shelf s.Ws :=
  (saltCase s).atUnit (s.W.stored.move m f)

theorem press_move (m) (f : Shelf s.W) :
    press s m f = s.Ws.stored.move m ((saltCase s).atUnit f) :=
  atUnit_move (saltCase s) m f

theorem press_support (m) (f : Shelf s.W) :
    s.Ws.stored.Supports (Ω.act m ⊤) (press s m f) := by
  rw [press_move]
  exact s.Ws.stored.supports_move ..

theorem press_id (m) : press s m (aid _) = aid _ := by
  unfold press Case.atUnit
  simp
  rw [← s.W.F.map_seq]
  simp
  rfl

theorem press_add (m) (f g : Shelf s.W) : press s m (f+g) = press s m f + press s m g := by
  unfold press Case.atUnit
  rw [s.W.stored.move_add, Mor.add_seq, Mor.seq_add]

theorem press_seq (m) (f g : Shelf s.W) : press s m (f ≫ₐ g) = press s m f ≫ₐ press s m g := by
  unfold press Case.atUnit
  rw [s.W.stored.move_seq]
  simp only [Mor.seq_assoc]
  erw [← Mor.seq_assoc (s.W.F.map s.t.unit.hom), ← s.W.F.map_seq]
  simp

theorem press_onto [Ω.Pulls] (m) (f : Shelf s.Ws)
    (h : s.Ws.stored.Supports (Ω.act m ⊤) f) :
    ∃ g, press s m g = f := by
  obtain ⟨g,e⟩ := (saltCase s).atUnit_surj (free s.Ws.stored m f)
  exact ⟨g,by rw [press_move,e]; exact move_free _ _ _ h⟩

end

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  (x : Brine K Ω U) {L : Layout Ω} {m : Ω.Move}

abbrev spoolCase : Case x.Spool x.H (Brine.store Ω U) := ⟨x.t,x.W⟩

@[expose] def coil (f : Shelf x.W) : Shelf x.Ws := (spoolCase x).atUnit f

@[expose] def wrap (hm : Snug L m) (f : ∀ i, Shelf (x.salt i).W) :
    Parcel L (tUnit x.Spool) (tUnit x.Spool) where
  val i := press (x.salt i) m (f i)
  supports := .of_forall fun _ => (press_support ..).mono hm.symm.le

@[expose] def raw (f : ∀ i, Shelf (x.salt i).W) : Shelf x.W :=
  x.deck.map (x.W.F (tUnit _)) (x.W.F (tUnit _)) f

theorem coil_raw (f) :
    coil x (raw x f) =
      x.cast _ _ (fun i => (saltCase (x.salt i)).atUnit (f i)) := by
  have h : x.t.unit.inv = x.plan.map _ _ (fun i => (x.salt i).t.unit.inv) := rfl
  have g : x.t.unit.hom = x.plan.map _ _ (fun i => (x.salt i).t.unit.hom) := rfl
  unfold coil raw Case.atUnit
  erw [h,g,x.step.map,x.step.map,← ULPlan.map_seq,← ULPlan.map_seq]
  rfl

theorem arr_wrap (hm : Snug L m) (f) :
    (wrap x hm f).arr = x.Ws.stored.move (U.std m) (coil x (raw x f)) := by
  rw [coil_raw]
  unfold Parcel.arr wrap
  dsimp only
  simp_rw [press_move]
  exact x.cast_move _ _ (fun _ => m) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
