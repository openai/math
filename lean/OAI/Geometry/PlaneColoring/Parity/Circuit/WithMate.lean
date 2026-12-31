module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.AnchorObservations
public import OAI.Geometry.PlaneColoring.Parity.Records

import OAI.Geometry.PlaneColoring.Fan.OrdinaryReadings

/-!
# Realization: recurrence and the mate

Third layer of interpretation. Includes agreement of records on the rim,
and rules for ordinary phases.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Words Fan Fan.Schema

variable {H : Cover} {s : Stage} {m : Model H s}

section

variable {i : s.Slot} {v w : V} {p : Mask}

def seenRecord (m : Model H s) (i : s.Slot) (v : V) := record H (m.point i v)
-- (Infers the same product type as record.)

lemma monoM (h : seenRecord m i v ≤ seenRecord m i w) {c : C} :
    m.view.M i v c → m.view.M i w c :=
  fun hx => h.1 hx

lemma monoE (h : seenRecord m i v ≤ seenRecord m i w) :
    m.view.E i v p → m.view.E i w p := by
  rintro ⟨a,b,ne,e,he⟩
  exact ⟨a,b,ne,e,h.2.1 (show (a,b) ∈ _ from he)⟩

lemma persistG [H.Good] (h : seenRecord m i v ≤ seenRecord m i w) (hp : p.card = 2) :
    m.view.G i w p → Contains p (m.view.M i v) → m.view.G i v p :=
  fun hl hm => persists h (palette_two.mpr hp) hl (Contains.sub hm)

lemma agreeG [H.Good] (h : seenRecord m i v = seenRecord m i w) (hp : p.card = 2) :
    m.view.G i v p ↔ m.view.G i w p :=
  record_link h (palette_two.mpr hp)

lemma mateRecords (sc : Scene m) (hr : s.In 7 8) {k} (hk : k < 6)
    (hm : Mate H m.base (pic m i 0) (pic m i 1) false) :
    seenRecord m i (rim k 0) = seenRecord m i (rim k 1) := by
  rw [seenRecord,seenRecord,point_rim m i hk (first_lt m),
    point_rim m i hk (sc.perfect hr)]
  exact hm.tips _

end

variable [H.Good]

def withMate (m : Model H s) : WithMate s where
  toAtFlip := atFlip m
  mate i := Mate H m.base (pic m i 0) (pic m i 1) false
  recurring i j := Recurring H m.base (pic m i j).α

lemma withMateRules (sc : Scene m) : WithMateRules (withMate m) := by
  constructor
  case prev => exact atFlipRules sc
  all_goals simp only [withMate,atFlip,staticView,observeA,observeB,wordsAt]

  case mate_easy =>
    intro hr he i
    obtain ⟨j,hj⟩ := sc.hasMate hr
    have := s.simple (by simpa [extra] using he)
    rwa [Subsingleton.elim i j]
  case mate_extra =>
    intro hr _
    obtain ⟨i,hi⟩ := sc.hasMate hr
    exact ⟨i,fun _ => hi⟩
  case recurring_anchor => exact sc.recurring
  case recurring_mate => exact fun _ _ h => h.mate_rec
  case firm_mate => exact fun _ _ h => h.firm

  case mate_A =>
    intro _ _ _ _ _ _ h
    rw [h.swaps]
  case mate_B =>
    intro _ _ _ _ _ h
    rw [h.repeats]
  case mate_M =>
    intro _ _ hr hk _ hm
    have h := mateRecords sc hr hk hm
    exact ⟨monoM h.le,monoM h.ge⟩
  case mate_E =>
    intro _ _ hr hk _ hm
    have h := mateRecords sc hr hk hm
    exact ⟨monoE h.le,monoE h.ge⟩
  case mate_G =>
    intro _ _ hr hk hp _ hm
    exact agreeG (mateRecords sc hr hk hm) hp

  case recB =>
    rintro _ _ _ _ _ _ h ⟨w,hw,e⟩
    exact ⟨w,h.repeat_words hw,e⟩
  case rec_rim =>
    rintro j k _ _ ⟨hj,hk⟩ i h
    simp only [Model.view,Frame.inBin_even,point_rim m i hk hj,angle_dir m i k j hk]
    exact h.tangent _ _

  case ordProbe => exact fun _ _ _ hd _ h => m.ordinaryR hd h.ordinary _
  case ordY =>
    intro _ u _ _ hd _ h hy
    have := m.ordinaryY hd h.ordinary _ hy
    cases u
    · exact this.1
    · exact this.2
  case ordH =>
    intro _ u _ _ hd _ h hy
    have := m.ordinaryH hd h.ordinary _ hy
    cases u
    · exact this.1
    · exact this.2

end OAI.Geometry.PlaneColoring.Parity.Circuit
