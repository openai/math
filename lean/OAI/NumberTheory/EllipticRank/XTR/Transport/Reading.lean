module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Orbit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def window : v.Window where
  L := p.l
  H := p.h ⊔ p.l
  tight_L := p.tl
  tight_H := v.tight_sup p.th p.tl
  ord := le_sup_right
  large := by
    have r := v.mass_mono p.th (v.tight_sup p.th p.tl) le_sup_left
    have b : 1/2 ≤ v.mass (p.h ⊔ p.l) - v.mass p.l :=
      p.width.trans (sub_le_sub_right r _)
    rw [mass,mass,←sub_div,le_div_iff₀ (dim_pos p.live)] at b
    rtrop only [b,p.live,O.dim_nonneg]

def sector := p.l.through (p.h ⊔ p.l)
abbrev space := p.sector.obj

theorem peak : p.sector.hi = p.h.lo ⊔ p.l.hi := by
  change (p.h.lo ⊔ p.l.lo) ⊔ p.l.hi = _
  rw [sup_assoc,sup_eq_right.mpr p.l.le]

theorem room : p.space.dim = p.h.lo.leak p.l.hi := by
  change p.sector.obj.dim = _
  rw [Sector.dim_obj,p.peak,Sub.leak_eq]; rfl

/-- Interpret a token as a cut on the actual through-space. -/
def image (x : V.Sector) : p.space.Sub := p.sector.down (p.h ⊓ x).lo

@[legal] theorem legal_image : Legal p.image := by unfold image; legal

theorem image_mono : Monotone p.image := fun _ _ h =>
  p.sector.down_mono (inf_le_inf le_rfl h.1)

theorem read (x) : p.sector.up (p.image x) = (p.h ⊓ x).lo ⊔ p.l.hi := by
  have h : (p.h ⊓ x).lo ≤ p.sector.hi := by
    rw [p.peak]; exact inf_le_left.trans le_sup_left
  rw [image,Sector.up_down,inf_eq_left.mpr h]
  rfl

theorem image_live {x} (t : v.Tight x) : p.window.Live (p.image x) := by
  refine ⟨(p.h ⊓ x) ⊔ p.l,v.tight_sup (v.tight_inf p.th t) p.tl,
    le_sup_right,sup_le_sup inf_le_left le_rfl,?_⟩
  change ((p.h ⊓ x).lo ⊔ p.l.lo) ⊔ p.l.hi = p.sector.up _
  rw [p.read,sup_assoc,sup_eq_right.mpr p.l.le]

@[simp] theorem image_south : p.image v.south = ⊥ := by
  apply p.sector.up_injective
  rw [p.read,inf_eq_right.mpr p.th.1]
  exact sup_eq_right.mpr (p.tl.1.1.trans p.l.le)

@[simp] theorem image_north : p.image v.north = ⊤ := by
  apply p.sector.up_injective
  rw [p.read,inf_eq_left.mpr p.th.2.1]
  exact p.peak.symm

theorem leaf (x) : p.sector.up (p.image x) ≤ (p.l ⊔ x).hi := by
  rw [p.read,Sector.hi_sup]
  exact sup_le (inf_le_right.trans (x.le.trans le_sup_right)) le_sup_left

/-- A read piece paid off by enlarging the low endpoint. -/
theorem payLow (y : p.space.Sub) {k : V.Sector}
    (g : p.sector.up y ≤ k.hi) :
    y.dim + p.h.lo.leak k.hi ≤ p.space.dim := by
  have a : p.h.lo ≤ p.sector.hi := by rw [p.peak]; exact le_sup_left
  have b := (Sub.leak_anti_right p.h.lo g).trans (Sub.leak_mono_left a _)
  have e := p.sector.leak_up ⊤ y
  rw [Sector.up_top] at e
  rw [e,Sub.leak_eq ⊤,top_sup_eq,Sub.dim_top] at b
  exact (le_sub_iff_add_le'.mp b)

/-- If after shrinking high endpoint read pieces cover it in the projection,
then the capacity drop pays for their spanning gap. -/
theorem payHigh (y : p.space.Sub) {u : V.Sector}
    (g : u.lo ≤ p.sector.up y) :
    u.lo.leak p.l.hi ≤ y.dim := by
  apply (Sub.leak_mono_left g _).trans
  have e := p.sector.leak_up y ⊥
  rw [Sector.up_bot] at e
  change (p.sector.up y).leak p.l.hi = _ at e
  rw [e]
  exact sub_le_self _ (Sub.dim_nonneg _)

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
