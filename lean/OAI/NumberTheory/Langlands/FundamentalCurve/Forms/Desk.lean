module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Probe
import OAI.NumberTheory.Langlands.FundamentalCurve.CrossMap

/-!
# Physical board of a stage

Data for unary harmonic recovery. `Desk` holds a stage with a model selected
for measurement (usually the generic one at pose one), scores, and a decoration
on its chart. Assume `Valid` for naturality (row movements etc.). `Working`
adds the raw property, permitting use of Global's recovery interface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Shadow Global

/-- Stage with readings and decoration. -/
structure Desk (k : Type) [Field k] where
  W : Type
  pool : Pool W
  M : Type
  model : M → Model k pool
  B : Stage model
  a : M
  G : Ground
  A : Arena G
  s : Scores A (model a).R
  d : Deco (CommAlgCat.of k B.Chart)

namespace Desk

variable {k : Type} [Field k] (X : Desk k)

abbrev R := CommAlgCat.of k X.B.Chart
abbrev D := X.model X.a
abbrev meter := X.s.meter k
abbrev act : X.R →ₐ[k] X.D.R := X.B.read X.a

@[instance_reducible] def probe : Probe X.R where
  L := X.D.R
  act := X.act
  meter := X.meter

abbrev total := X.probe.total
abbrev inc := X.probe.inc
abbrev eval : X.total →ₐ[k] X.D.R := X.probe.eval
abbrev row (r : X.B.Rows) : X.R ⟶ X.R := CommAlgCat.ofHom (X.B.rowMap r)
abbrev fold (p : X.B.Fold) : X.R ⟶ X.R := CommAlgCat.ofHom p.map

class Valid : Prop where
  play : X.s.Play X.D
  regular : X.probe.meter.Regular
  carries : X.probe.meter.Carries X.probe.meter.height
  rat : X.probe.Rational
  row_ok (r) : X.d.Hom X.d (X.row r)

attribute [instance] Valid.play Valid.regular Valid.carries

export Valid (rat row_ok)

variable (Y : Desk k)

/-- Desk map respecting meters up to scale. -/
structure Maps (c : ℝ) (f : X.R ⟶ Y.R) : Prop where
  ok : X.d.Hom Y.d f
  word (s : Finset X.pool.I) :
    ∃ t, Set.MapsTo f (X.B.word s) (Y.B.word t)
  scale : ∃ h : X.D.R → Y.D.R, X.meter.Through Y.meter c h ∧
    ∀ x, Y.act (f x) = h (X.act x)

variable [Points k]

@[instance_reducible] def board : Board X.R where
  d := X.d
  words := Set.range fun s => (X.B.word s : Set X.B.Chart)
  total := X.total
  inc := X.inc
  q := X.probe.q

abbrev q : RatPSD (Phi X.total) := X.meter.q X.eval
abbrev P := X.q.H

class Working : Prop extends X.Valid where
  raw : X.board.HaveRaw

export Working (raw)

abbrev room [RatPSD.StepAction] [X.Working] : Room X.d := X.raw.room

namespace Maps

variable {X Y} {c : ℝ} {f : X.R ⟶ Y.R} [X.Valid]

omit [Points k] in
lemma extends_total (h : X.Maps Y c f) : X.probe.Extends Y.probe f := by
  obtain ⟨_, ht, hf⟩ := h.scale
  exact Probe.extends_of_through X.rat ht hf

abbrev total (h : X.Maps Y c f) : X.total ⟶ Y.total := h.extends_total.map

omit [Points k] in
@[simp] lemma total_inc (h : X.Maps Y c f) (x) :
    h.total (X.inc x) = Y.inc (f x) := h.extends_total.map_inc x

omit [Points k] in
lemma eval_total (h : X.Maps Y c f) {t : X.D.R → Y.D.R}
    (ht : X.meter.Through Y.meter c t) (hf : ∀ x, Y.act (f x) = t (X.act x)) (x) :
    Y.eval (h.total x) = t (X.eval x) := h.extends_total.eval X.rat ht hf x

abbrev travel (h : X.Maps Y c f) : X.P →L[ℂ] Y.P := X.q.send Y.q h.total

variable [Y.Valid] [Points.HeightAPI k]

lemma q (h : X.Maps Y c f) (p) :
    Y.q (Phi.map h.total p) = c * X.q p := by
  obtain ⟨_, ht, hf⟩ := h.scale
  exact h.extends_total.q X.rat Y.rat ht hf p

lemma travel_of (h : X.Maps Y c f) (p) :
    h.travel (X.q.of p) = Y.q.of (Phi.map h.total p) :=
  RatPSD.Sends.of ⟨_, fun _ => (h.q _).le⟩ _

lemma norm_travel_sq (h : X.Maps Y c f) (x) :
    ‖h.travel x‖^2 = c * ‖x‖^2 := RatPSD.send_eq h.q _

lemma norm_travel (h : X.Maps Y 1 f) (x) :
    ‖h.travel x‖ = ‖x‖ := RatPSD.norm_send (fun _ => by rw [h.q, one_mul]) _

@[implicit_reducible] def map (h : X.Maps Y c f) : X.board.Map Y.board where
  f := f
  ok := h.ok
  g := h.total
  comm := h.extends_total.comm
  travel := h.travel
  travel_of := h.travel_of
  word := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨t,ht⟩ := h.word s
    exact ⟨_, ⟨_,rfl⟩, ht⟩

end Maps

omit [Points k] in
lemma row_maps [X.Valid] (p) : X.Maps X 1 (X.row p) where
  ok := X.row_ok p
  word _ := ⟨_,fun _ hx => X.B.rowMap_mem hx p⟩
  scale := ⟨_, X.s.through_move (X.B.rowMove p), fun _ => rfl⟩

variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k] [X.Working] [Y.Working]

abbrev Maps.transfer {X Y : Desk k} [X.Working] [Y.Working] {c : ℝ} {f : X.R ⟶ Y.R}
    (h : X.Maps Y c f) : X.room.Transfer Y.room := h.map.transfer X.raw Y.raw

def Maps.move {X : Desk k} [X.Working] {f : X.R ⟶ X.R}
    (h : X.Maps X 1 f) : X.room.Move where
  toTransfer := h.transfer
  norm := h.norm_travel

abbrev move (p) := (X.row_maps p).move
