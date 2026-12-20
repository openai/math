module

public import OAI.NumberTheory.BSD.C03.Tiles.Wall
import OAI.NumberTheory.BSD.C03.Form.Window
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Maps between flag lattices

`integral_flag`: an integral map taking the cut at each score into
the corresponding cut also gives an integral map between the lattices.

Also: validity for bounded flags under torsion completeness; compatibility
between full and bare places.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC

variable {A : AC} {B D : A.Bundle}
variable {x : F B.Cut} {y : F D.Cut} {f : B.fiber ⟶ₒ D.fiber}

private lemma flip (e : B.fiber ≅ₒ D.fiber)
    (h : ∀ s, e.hom.map (cut x s) = cut y s) (s : ℝ) :
    e.symm.hom.map (cut y s) = cut x s := by
  have eq : e.symm.hom.comp e.hom = B.fiber.id := Hom.ext e.symm_apply_apply
  rw [← h, ← Hom.comp_map, eq]
  simp

private lemma integral_aux (v : A.BarePlace)
    {S : B.Cut → ℝ → v.Lat B} {T : D.Cut → ℝ → v.Lat D}
    {P : B.Cut → Prop} {Q : D.Cut → Prop}
    (hx : ValidLaminate S P x) (hy : ValidLaminate T Q y)
    (step : ∀ s a, (tile S a s (cut x s)).Integral (tile T a s (cut y s)) f) :
    (laminate S x).Integral (laminate T y) f := by
  refine hx.induct (fun w => w.Integral (laminate T y) f)
    (fun h e => e.mono h le_rfl) (fun hx' hy' =>
      (BarePlace.Lat.sup_integral_iff ..).mpr ⟨hx', hy'⟩) ?_ ?_
  · intro h
    exact v.integral_of_shift_forall_pos h
  intro s
  obtain ⟨a, ha⟩ := hy.covers s
  exact ⟨a, (step s a).mono le_rfl ha⟩

namespace BarePlace

public section
variable (v : A.BarePlace)

theorem validRFlag [A.TorsionComplete] (hx : Capped x)
    (good : ∀ s, B.Good (HeckeWeil.AR.cut x s)) :
    v.ValidRFlag B x :=
  (v.isSpecOn B).validLaminate hx good

theorem integral_rflag (hx : v.ValidRFlag B x) (hy : v.ValidRFlag D y)
    (hf : B.Integral D f) (h : ∀ s, f.map (HeckeWeil.AR.cut x s) ≤ HeckeWeil.AR.cut y s) :
    (v.rflag B x).Integral (v.rflag D y) f :=
  integral_aux v hx hy (fun s a => v.integral_rtile hf (hx.good s) (hy.good s) (h s) a s)

theorem transport_rflag (hx : v.ValidRFlag B x) (hy : v.ValidRFlag D y)
    (e : B ≅ᵦ D) (h : ∀ s, e.fiber.hom.map (HeckeWeil.AR.cut x s) = HeckeWeil.AR.cut y s) :
    (v.rflag B x).form.transport e.fiber = (v.rflag D y).form :=
  Form.transport_eq_iff.mpr
    ⟨v.integral_rflag hx hy e.hom.integral (fun s => (h s).le),
     v.integral_rflag hy hx e.symm.hom.integral (fun s => (flip e.fiber h s).le)⟩

end
end BarePlace

namespace Place

public section

variable [A.Tensor] (v : A.Place)

theorem validFlag [A.TorsionComplete] (hx : Capped x) : v.ValidFlag B x :=
  (v.isSpec B).validLaminate hx

theorem integral_flag (hx : v.ValidFlag B x) (hy : v.ValidFlag D y)
    (hf : B.Integral D f) (h : ∀ s, f.map (cut x s) ≤ cut y s) :
    (v.flag B x).Integral (v.flag D y) f :=
  integral_aux v.toBarePlace hx hy (fun s a => v.integral_tile hf (h s) a s)

theorem transport_flag (hx : v.ValidFlag B x) (hy : v.ValidFlag D y)
    (e : B ≅ᵦ D) (h : ∀ s, e.fiber.hom.map (cut x s) = cut y s) :
    (v.flag B x).form.transport e.fiber = (v.flag D y).form :=
  Form.transport_eq_iff.mpr
    ⟨v.integral_flag hx hy e.hom.integral (fun s => (h s).le),
     v.integral_flag hy hx e.symm.hom.integral (fun s => (flip e.fiber h s).le)⟩

theorem wall_eq {U : B.Cut} (hu : B.Good U) :
    v.wall B U = v.rwall B U := by
  funext t
  rw [wall, BarePlace.rwall, v.spec_eq_sp t hu]

theorem tile_eq_rtile {U : B.Cut} (hu : B.Good U) (a b : ℝ) :
    v.tile B a b U = v.rtile B a b U := by
  rw [tile, HeckeWeil.AR.tile, v.wall_eq hu]
  rfl

theorem covers_iff (good : ∀ s, B.Good (cut x s)) (z : v.Lat B) :
    CoversTiles (v.wall B) x z ↔ CoversTiles (v.rwall B) x z := by
  refine forall_congr' fun s => exists_congr fun a => ?_
  change v.tile B a s _ ≤ z ↔ v.rtile B a s _ ≤ z
  rw [v.tile_eq_rtile (good s)]

theorem of_rflag (hx : v.ValidRFlag B x) :
    v.ValidFlag B x ∧ v.flag B x = v.rflag B x :=
  (v.isSpec B).on_all.validLaminate_of_le_iff hx.bounded (fun _ => trivial)
    fun z => hx.le_iff.trans (v.covers_iff hx.good z).symm

theorem flag_eq_rflag (hx : v.ValidRFlag B x) :
    v.flag B x = v.rflag B x :=
  (v.of_rflag hx).2

theorem validRFlag_iff :
    v.ValidRFlag B x ↔ v.ValidFlag B x ∧ ∀ s, B.Good (cut x s) := by
  refine ⟨fun h => ⟨(v.of_rflag h).1, h.good⟩, ?_⟩
  rintro ⟨h, good⟩
  exact ((v.isSpecOn B).validLaminate_of_le_iff h.bounded good
    fun z => h.le_iff.trans (v.covers_iff good z)).1

end
end Place
end OAI.NumberTheory.BSD.AC
