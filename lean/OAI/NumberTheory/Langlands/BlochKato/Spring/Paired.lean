module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Relax
import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet.Cell

/-!
# Compatible polar prices on regular grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

/-- A price (relaxed price fitting the raw tablet and attained on regular cuts). -/
structure Price (M : F.Model) (p : Weight) (d : Degree F.Generic) : Prop where
  fits : (tablet M p).Fits d
  l2 : d.hn.L2
  stamp {x} : d.Regular x → (tablet M p).Seal d x

/-- A system of polar prices compatible on regular grids. -/
structure Paired (M : F.Model) (R : F.Generic → Prop)
    (B : Weight → Degree F.Generic) : Prop where
  stage : StageOK F
  price (p) : Price M p (B p)
  reg (p x) : (B p).Regular x ↔ R x
  axis (i) {x} : R x → (M.axis i).Regular x
  stamp (i) {x} : R x → (Raw.axis M i).Seal (M.axis i) x

instance : One Weight := ⟨⟨1,1,zero_lt_one,zero_lt_one⟩⟩

variable [Degree.EnergyAPI.{0}] {M : F.Model} {x y : F.Generic}

namespace Price

variable {p : Weight} {d : Degree F.Generic} (h : Price M p d)
include h

lemma bot : d.Regular ⊥ := d.ef.regular_bot.mpr h.l2
lemma top : d.Regular ⊤ := d.ef.regular_top.mpr h.l2

lemma energy (hx : d.Regular x) (hy : d.Regular y) (xy : x ≤ y) :
    (tablet M p).energy x y = d.sliceEnergy xy :=
  (h.fits.cell (h.stamp hx) (h.stamp hy) xy).energy

lemma finite (hx : d.Regular x) (hy : d.Regular y) (xy : x ≤ y) :
    (tablet M p).energy x y < ∞ :=
  (h.energy hx hy xy).trans_lt (hx.sliceEnergy_lt hy xy)

end Price

namespace Paired

variable {R : F.Generic → Prop} {B : Weight → Degree F.Generic}
  (h : Paired M R B)
include h

lemma bot : R ⊥ := (h.reg 1 _).mp (h.price 1).bot
lemma top : R ⊤ := (h.reg 1 _).mp (h.price 1).top

omit [Degree.EnergyAPI] in
lemma regular (p) (hx : R x) : (B p).Regular x := (h.reg p _).mpr hx

omit [Degree.EnergyAPI] in
lemma good (hx : R x) : F.Good x := (h.stamp false hx).good

-- Work on a page between regular cuts.
def page (hx : R x) (hy : R y) (xy : x ≤ y) : Page x y :=
  ⟨M, xy, h.good hx, h.good hy⟩

lemma mild (hx : R x) (hy : R y) (xy : x ≤ y) :
    (h.page hx hy xy).mild :=
  (h.price 1).finite (h.regular 1 hx) (h.regular 1 hy) xy

lemma axis_energy [F.Sound] [AxisAPI] (hx : R x) (hy : R y) (xy : x ≤ y) (i) :
    (Raw.axis M i).energy x y < ∞ := by
  rw [((fits_axis M i).cell (h.stamp i hx) (h.stamp i hy) xy).energy]
  exact (h.axis i hx).sliceEnergy_lt (h.axis i hy) xy

end Paired

end OAI.NumberTheory.Langlands.BlochKato.Spring
