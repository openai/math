module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Gust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Primitives
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

/-!
# Laws of steering
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits
open Packet

variable {C : Context} {D E G : Backdrop C} {Y Z W : Primary}
variable {p q r : Packet}

@[reassoc] theorem fly_fly (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q)
    (d : E ≤ G) (u : Contact Y.height q r) :
    fly b Y h ≫ fly d Y u = fly (b.trans d) Y (h.trans u) := by
  exact Air.fly_fly b Y h d u

@[reassoc] theorem send_fly (b : D ≤ E) (j : Y ⟶ Z)
    (h : Contact Y.height p q) (k : Contact Z.height p q) :
    D.send j p ≫ fly b Z k = fly b Y h ≫ E.send j q := by
  exact Air.send_fly b j h k

theorem rise_iso (b : D ≤ E) (Y : Primary) (p : Packet) (e : D.SameOff E p.face) :
    IsIso (rise b Y p) := by
  exact Air.rise_iso b Y p e

variable (D) in
theorem designated (p : Packet) {i : Y ⟶ Z} {j : Z ⟶ W} (h : Coeff.Designated i.hom j.hom) :
    Wide.Splits (D.send i p) (D.send j p) := by
  exact Air.designated D p h

variable (D Y)

theorem fly_id (p) : fly (le_refl D) Y (.refl p) = 𝟙 _ := by
  exact Air.fly_id D Y p

theorem send_id (p) : D.send (𝟙 Y) p = 𝟙 _ := by
  exact Air.send_id D Y p

theorem K_unit (p) : IsZero (D.K Primary.unit p) := by
  exact Air.K_unit D p

theorem cell_empty (A : Plate) (h : ¬ A.Live) : IsZero (D.cell Y A) := by
  exact Air.cell_empty D Y A h

theorem step_empty (s : Scene) (I : Slab) (h : I.hi ≤ I.lo) :
    IsZero (D.step Y s I) := by
  exact Air.step_empty D Y s I h

theorem step_dead (s : Scene) (I) (h : s.mask = ∅) : IsZero (D.step Y s I) := by
  exact Air.step_dead D Y s I h

theorem cell_split (A : Plate) (i) (hi : i ∈ A.face) (c) :
    Bisect (D.act Y (A.le_left i c)) (D.act Y (A.le_right i c)) := by
  exact Air.cell_split D Y A i hi c

theorem step_split (s) (I : Slab) (c) :
    Bisect (D.turn Y (.self s (I.le_left c))) (D.turn Y (.self s (I.le_right c))) := by
  exact Air.step_split D Y s I c

theorem show_splitEpi {s B} (b : Thick Y.height s B) : IsSplitEpi (D.showCell Y b) := by
  exact Air.show_splitEpi D Y b


theorem go_id (p) : D.go Y (.refl p) = 𝟙 _ := D.fly_id Y p

@[reassoc] theorem go_go (h : Contact Y.height p q) (u : Contact Y.height q r) :
    D.go Y h ≫ D.go Y u = D.go Y (h.trans u) := by
  unfold go
  rw [fly_fly]

theorem go_iso (h : Contact Y.height p q) (u : Contact Y.height q p) : IsIso (D.go Y h) :=
  ⟨D.go Y u, (D.go_go ..).trans (D.go_id ..), (D.go_go ..).trans (D.go_id ..)⟩

@[reassoc] theorem show_skim {s B} (t : Thick Y.height s B) (g : Gen s B) :
    D.showCell Y t ≫ D.skim Y g = 𝟙 _ :=
  (D.go_go ..).trans (D.go_id ..)

@[reassoc] theorem skim_show {s B} (g : Gen s B) (t : Thick Y.height s B) :
    D.skim Y g ≫ D.showCell Y t = 𝟙 _ :=
  (D.go_go ..).trans (D.go_id ..)

variable {Y}

theorem send_add (j k : Y ⟶ Z) (p) :
    D.send (j+k) p = D.send j p + D.send k p := by
  exact Air.send_add D j k p

@[reassoc] theorem send_go (j : Y ⟶ Z)
    (h : Contact Y.height p q) (k : Contact Z.height p q) :
    D.send j p ≫ D.go Z k = D.go Y h ≫ D.send j q :=
  send_fly ..

@[reassoc] theorem send_send (j : Y ⟶ Z) (k : Z ⟶ W) (p) :
    D.send j p ≫ D.send k p = D.send (j ≫ k) p := by
  exact Air.send_send D j k p


variable {D}

@[reassoc] theorem rise_go (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q) :
    rise b Y p ≫ E.go Y h = D.go Y h ≫ rise b Y q := by
  unfold rise go
  rw [fly_fly, fly_fly]

variable (D Y)

@[instance_reducible] def insetCfg : Cfg where
  height := Y.height
  T := 10
  bound := le_rfl
  V := Bool

/-- Physical interpretation of the reading quiver. -/
@[instance_reducible] def sight : Sight (insetCfg Y) (QA C) where
  obj
    | .cell A => D.cell Y A
    | .step s I => D.step Y s I
  map
    | Eye.Edge.act h => D.act Y h
    | Eye.Edge.turn h => D.turn Y h
    | Eye.Edge.showCell h => D.showCell Y h
    | Eye.Edge.skim h => D.skim Y h

theorem sight_law : SightLaw (D.sight Y) where
  act_id _ := D.go_id Y _
  act_act _ _ := D.go_go Y _ _
  cell_split := D.cell_split Y
  cell_empty := D.cell_empty Y
  turn_id _ _ := D.go_id Y _
  turn_turn _ _ _ := D.go_go Y _ _
  step_split s := D.step_split Y s
  step_empty s := D.step_empty Y s
  step_dead s := D.step_dead Y s
  skim_turn _ _ _ _ := (D.go_go Y _ _).trans (D.go_go Y _ _).symm
  showCell_skim _ _ _ := D.go_go Y _ _
  epi_showCell b := by
    change Epi (D.showCell Y b)
    have := D.show_splitEpi Y b
    infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
