module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.LineCoast
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Pack

/-!
# Full-series geometric compact cochains for the Laurent line
-/
@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel La

lemma LisseMod.pull {S T : Site} {A : AbSh S} {n : ℕ}
    (h : LisseMod n A) (f : Geom T S) : LisseMod n (f.pullAb A) :=
  ⟨h.lisse.pull f, fun _ => h.kill _⟩

namespace Sea
variable (p : ℕ) [Fact p.Prime]

abbrev SystemCoeff := AbSh.{1,0} (EtSite (Sp (G p)))
abbrev C := line (k p)
abbrev down := EtSite.map (Sp.map (cG p))

variable {p}

abbrev base (A : SystemCoeff p) := (down p).pullAb A
abbrev unit (A : SystemCoeff p) := (down p).pullAbArrow A
abbrev baseMap {A B : SystemCoeff p} (f : A.Hom B) := (down p).pullAbHom f

abbrev sea (A : SystemCoeff p) := (C p).pack (base A)
abbrev map {A B : SystemCoeff p} (f : A.Hom B) := (C p).packMap (baseMap f)

variable (σ : k p ≃+* k p)

lemma over_base : (sweep σ.toRingHom).main ≫ Sp.map (cG p) = Sp.map (cG p) := by
  change Sp.map _ ≫ _ = _
  rw [← Sp.map_comp]
  congr 1
  refine RingHom.ext fun x => ?_
  ext i
  exact DFunLike.congr_fun (Subsingleton.elim (σ.toRingHom.comp (ck p)) (ck p)) (x.coeff i)


@[implicit_reducible]
def actBase (A : SystemCoeff p) : (base A).Arrow (base A) :=
  ((down p).isPull_pullAbArrow A).factor (unit A)
    (EtSite.map (sweep σ.toRingHom).main)
    (by
      change down p = (down p).comp _
      rw [down, ← EtSite.map_comp, over_base])

@[implicit_reducible]
def act (A : SystemCoeff p) : (sea A).Arrow (sea A) :=
  packArrow (C p).rim (C p).rim (actBase σ A)
    (fun _ => EtSite.map (Shore.spin σ.toRingHom))
    (fun v => by
      change (EtSite.map (sweep σ.toRingHom).main).comp _ = _
      unfold Coast.rim C
      rw [← EtSite.map_comp, ← EtSite.map_comp, Coast.Motion.tip])

@[simp] lemma act_U (A : SystemCoeff p) : (act σ A).U = actBase σ A := rfl

@[simp] lemma act_base (A : SystemCoeff p) :
    (actBase σ A).base = EtSite.map (sweep σ.toRingHom).main := rfl

@[simp] lemma act_rim (A : SystemCoeff p) (v) :
    ((act σ A).L v).base = EtSite.map (Shore.spin σ.toRingHom) := rfl

@[simp] lemma act_unit (A : SystemCoeff p) :
    (actBase σ A).comp (unit A) = unit A :=
  AbSh.Arrow.IsPull.factor_comp ..


lemma nat {A B : SystemCoeff p} (f : A.Hom B) :
    (map f).arrow.comp (act σ A) = (act σ B).comp (map f).arrow := by
  refine (pack_pulling _ _).arrow_ext ?_ (fun _ =>
    (Geom.comp_id _).trans (Geom.id_comp _).symm)
  change (baseMap f).arrow.comp (actBase σ A) =
    (actBase σ B).comp (baseMap f).arrow
  have h : (baseMap f).arrow.comp (unit A) = (unit B).comp f.arrow :=
    ((down p).pullAbArrow_nat f).symm
  have : (unit A).IsPull := (down p).isPull_pullAbArrow A
  apply this.cancel ((Geom.comp_id _).trans (Geom.id_comp _).symm)
  rw [AbSh.Arrow.comp_assoc, AbSh.Arrow.comp_assoc, act_unit, h, ← AbSh.Arrow.comp_assoc,
    act_unit]

end Sea
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
