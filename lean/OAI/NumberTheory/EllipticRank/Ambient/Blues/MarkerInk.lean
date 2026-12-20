module
import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Playback
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Mortal
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.MapLight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma fits (h : z.cfg.Strip x) : z.Size x :=
  z.strip_fits h

abbrev V := z.sheets.V
abbrev X := z.sheets.X

/-- Underlying pin in our literal sections. -/
def note (p : (z.V x).El ⊤) : z.Note :=
  (z.sheets.v x).val p

lemma note_axis (p : (z.V x).El ⊤) (h : z.cfg.Strip x) :
    z.note p ∈ₕ z.axis x := by
  rw [←z.axis_strip h]; exact (z.sheets.v x).val_mem p

@[simp] lemma note_zero : z.note (0 : (z.V x).El ⊤) = 0 := rfl
@[simp] lemma note_add (p q : (z.V x).El ⊤) : z.note (p+q) = z.note p + z.note q :=
  Zone.val_add ..
lemma note_injective : Function.Injective (z.note (x := x)) :=
  fun _ _ h => (z.sheets.v x).val_inj.mp h
@[simp] lemma note_view (a : z.Note) (h : a ∈ₕ (z.V x).num) :
    z.note ((z.V x).view a h) = a := rfl

lemma pair_sub {R : (z.V x ×ₕ z.V y).Sub}
    {p : (z.V x).El ⊤} {q : (z.V y).El ⊤} :
    p.pair q ∈ₕ R ↔ (z.note p).pair (z.note q) ∈ₕ R.zone := by
  induction p using El.ind; induction q using El.ind
  exact Sub.view_mem

namespace Bench
variable {z} (b : z.Bench)

/-- Color echo marker of a section element. -/
abbrev mark (s) (p : (z.V x).El ⊤) :=
  b.echo s (z.note p)

@[simp] lemma mark_zero (s) : b.mark s (0 : (z.V x).El ⊤) = 0 := b.echo_zero s

end Bench

lemma mark_add (s) (p q : (z.V x).El ⊤) (h : z.cfg.Strip x) :
    ∀ᶠ b : z.Bench in atTop, b.mark s (p+q) = b.mark s p + b.mark s q := by
  unfold Bench.mark
  rw [z.note_add p q]
  exact z.axis_plus s (z.fits h) (z.note_axis p h) (z.note_axis q h)

lemma marked_ext [Spectrum.WAPI] (hs : z.Lamp s) {p q : (z.X s).El ⊤}
    (h : ∀ᶠ b : z.Bench in atTop, b.mark s p = b.mark s q) : p = q :=
  z.note_injective (z.detect_eq hs.1 (z.note_axis p hs.mu) (z.note_axis q hs.mu) h)

lemma sheet_dim [z.Starry] (h : z.cfg.Strip x) :
    (z.V x).dim = z.base.unit * z.G.res x := by
  change (z.sheets.v x).obj.dim = _
  rw [Zone.dim_obj,z.axis_strip h,z.dims (z.fits h)]
