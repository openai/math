module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cube
public import OAI.NumberTheory.Langlands.BlochKato.Meter

/-!
# One negative model per bad site, cashed out at its centered point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

structure Cup (F : Fam B.D) (i : Bool) (p : B.Bad) where
  model : F.Model
  cube : ∃ t, Cube i p t model

namespace Cup

variable {i : Bool} {p : B.Bad} (x : Cup F i p)
local notation "R" => F.farScope i p

def weight := -x.model.charges i

def debt := x.weight / B.D.deg (B.far i p) i

def piece := x.debt • B.far i p

@[simp] theorem deg_self : B.D.deg x.piece i = x.weight := by
  rw [piece, debt, map_smul, Pi.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ (B.deg_far_pos ..).ne']

@[simp] theorem deg_other : B.D.deg x.piece (!i) = 0 := Cube.pure_far _

def raised := twist x.piece x.model

def note := (R).pt x.raised

theorem low : x.model ≤ F.free := x.cube.choose_spec.upper

variable [F.Sound] [BasicAPI] [AxisAPI]

theorem far (A : F.Affine) : x.raised.Far i p :=
  Cube.far_slide x.cube.choose_spec A _

omit [F.Sound] [BasicAPI] [AxisAPI] in
theorem twist_back : twist (-x.debt • B.far i p) x.raised = x.model := by
  simp [raised, piece]

omit [BasicAPI] in
theorem nonneg : 0 ≤ x.debt := by
  apply div_nonneg _ (B.deg_far_pos ..).le
  simpa [weight,F.ax.charges_free] using F.ax.charges_mono x.low i

variable [OrdinaryAPI] [Scope.RoomAPI]

theorem note_shift : x.note = shift ((R).pt x.model) x.debt :=
  (F.valid_axisScope (B.far_nonneg i p) F.free (B.deg_far_pos i p)).fm.pt_slide
    (Cube.sees x.cube.choose_spec) x.nonneg

theorem rk_model : rk ((R).pt x.model) = -x.debt := by
  rw [Cube.rank x.cube.choose_spec, debt, weight, neg_div, neg_neg]

@[simp] theorem rk_note : rk x.note = 0 := by
  rw [x.note_shift, rk_shift, x.rk_model]
  have h := (F.valid_axisScope (B.far_nonneg i p) F.free (B.deg_far_pos i p)).fm.mass
  change BT.mass (R).Room = 1 at h
  rw [h, one_mul, neg_add_cancel]
end Cup

abbrev Shelf (F : Fam B.D) (i : Bool) := (p : B.Bad) → (F.farScope i p).Room

abbrev Trayful (F : Fam B.D) (i : Bool) := (p : B.Bad) → Cup F i p

namespace Trayful

variable {i : Bool} (x : Trayful F i)

def notes : Shelf F i := fun p => (x p).note

def weight [Fintype B.Bad] := ∑ p, (x p).weight

end Trayful
end Descent
end OAI.NumberTheory.Langlands.BlochKato
