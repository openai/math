module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive

/-!
# Choice of presentation of a projective

A `Gauge X` is a choice of coordinates for `X`, usually subject to some support
condition. We separate data from validity: it counts as a genuine choice only
when the specified comparison is an isomorphism.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P4


open Log CategoryTheory

variable {R : Type*} [Ring R]

@[ext]
structure Gauge (X : Raw R) where
  raw : Raw R
  hom : X ⟶ raw
  inv : raw ⟶ X

namespace Gauge

variable {X : Raw R}

structure Valid (g : Gauge X) : Prop where
  hom_inv : g.hom ≫ g.inv = 𝟙 _
  inv_hom : g.inv ≫ g.hom = 𝟙 _

attribute [reassoc] Valid.hom_inv Valid.inv_hom

abbrev iso (g : Gauge X) (h : g.Valid) : X ≅ g.raw :=
  ⟨g.hom, g.inv, h.hom_inv, h.inv_hom⟩

abbrev ofIso (Y : Raw R) (e : X ≅ Y) : Gauge X := ⟨Y,e.hom,e.inv⟩

theorem valid_ofIso (Y : Raw R) (e : X ≅ Y) : (ofIso Y e).Valid :=
  ⟨e.hom_inv_id, e.inv_hom_id⟩

abbrev id (X : Raw R) : Gauge X := ⟨X, 𝟙 _, 𝟙 _⟩

theorem valid_id (X : Raw R) : (id X).Valid := valid_ofIso X (Iso.refl X)


@[instance_reducible] def symm (g : Gauge X) : Gauge g.raw := ⟨X, g.inv, g.hom⟩

@[instance_reducible] def trans (g : Gauge X) (f : Gauge g.raw) : Gauge X :=
  ⟨f.raw, g.hom ≫ f.hom, f.inv ≫ g.inv⟩

theorem Valid.symm {g : Gauge X} (hg : g.Valid) : g.symm.Valid :=
  ⟨hg.inv_hom, hg.hom_inv⟩

theorem Valid.trans {g : Gauge X} {f : Gauge g.raw} (hg : g.Valid) (hf : f.Valid) :
    (g.trans f).Valid :=
  valid_ofIso f.raw (g.iso hg ≪≫ f.iso hf)

structure Over (g : Gauge X) (S : Subring R) : Prop extends g.Valid where
  hom : g.hom.over S
  inv : g.inv.over S

variable {S : Subring R} {g : Gauge X}

theorem over_id (hx : X.over S) : (id X).Over S :=
  ⟨valid_id X, hx.id, hx.id⟩

theorem Over.mono (hg : g.Over S) {T : Subring R} (e : S ≤ T) :
    g.Over T :=
  ⟨hg.toValid, fun i j => e (hg.hom i j), fun i j => e (hg.inv i j)⟩

theorem Over.symm (hg : g.Over S) : g.symm.Over S :=
  ⟨hg.toValid.symm, hg.inv, hg.hom⟩

theorem Over.trans {f : Gauge g.raw} (hg : g.Over S) (hf : f.Over S) :
    (g.trans f).Over S :=
  ⟨hg.toValid.trans hf.toValid, hg.hom.comp hf.hom, hf.inv.comp hg.inv⟩


theorem Over.raw (hg : g.Over S) : g.raw.over S := by
  have a := hg.inv.comp hg.hom
  rw [hg.inv_hom] at a
  exact a

theorem Over.src (hg : g.Over S) : X.over S := hg.symm.raw

end Gauge
end BSD.P4
end
end

public section
noncomputable section
namespace BSD.P4.Gauge

open Log CategoryTheory

variable {R : Type*} [Ring R] {X : Raw R}

open Classical in
/-- Mask to invalid zero gauge on a junk branch of a construction. -/
def mask (g : Gauge X) (p : Prop) : Gauge X :=
  if p then g else ⟨Proj.null _, 0,0⟩

theorem mask_eq (g : Gauge X) {p : Prop} (hp : p) : g.mask p = g := by
  simp [mask,hp]

theorem mask_isZero (g : Gauge X) {p : Prop} (hp : ¬p) :
    Limits.IsZero (g.mask p).raw := by
  unfold mask
  rw [_root_.ite_eq_right hp]
  exact Proj.null_isZero _

end BSD.P4.Gauge

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
