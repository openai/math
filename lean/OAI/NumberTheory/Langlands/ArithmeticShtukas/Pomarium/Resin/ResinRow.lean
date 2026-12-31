module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Drop
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-!
# Invariance principles for paying in row presentations

An assembled row jointly generates its target. It's important that it's
still jointly epic even after realizing in metal (inside the heart).

Also a square transport helper.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Resin

open _root_.CategoryTheory LatticeModifications Cache
open scoped Ac

variable {M : Type}

theorem bright_iso {D : Metal} {R S : Row M D.C.Obj}
    (e : R ≅ S) (h : Sap.Bright D S.cash) :
    Sap.Bright D R.cash where
  src := ⟨fun _ hp => D.price.high_iso (h.src.1 hp) (Row.srcIso e).symm,
    D.price.low_iso h.src.2 (Row.srcIso e).symm⟩
  tgt := ⟨fun _ hp => D.price.high_iso (h.tgt.1 hp) (Row.tgtIso e).symm,
    D.price.low_iso h.tgt.2 (Row.tgtIso e).symm⟩
  det hZ g hg := by
    rw [← cancel_epi e.inv.tgt, Limits.comp_zero]
    exact h.det hZ _ fun a => by rw [e.inv.comm_assoc, hg, Limits.comp_zero]

theorem bright_map {H : Heart} [LengthComplete H.C] [GeneralizedBooleanAlgebra M]
    {D : Mint H} {R : Row M H.C}
    {K : M → Sb R.src} {μ : M → ℝ} {Ω}
    (d : D.Good 1) (h : Assembly Ω K μ R.cash) :
    Sap.Bright D.metal (R.map D.up).cash where
  src := d.metal.integral.pure_iHeart _
  tgt := d.metal.integral.pure_iHeart _
  det {Z} hZ g hg := by
    let := d.metal.integral.iMeasured
    have hs : D.lift.Scales 1 :=
      ⟨d.exact, fun X => (d.metal.integral.iMeasured_length _).trans (d.mass X), zero_le_one⟩
    let Y : D.metal.heart :=
      ⟨Z, hZ.1 (by norm_num), D.metal.price.low_mono hZ.2 (by norm_num)⟩
    suffices (.heart g : Mor (D.lift R.tgt) Y) = 0 from congrArg Mor.unheart this
    refine (Pair.carry_assembly h hs).ext (fun a => ?_)
    rw [Mor.seq_zero]
    exact Mor.unheart_inj (hg a)

private theorem ride {C : Type} [Category.{0} C]
    {R S R' S' : Row M C}
    (e : R ≅ R') (i : S ≅ S')
    (a : R' ⟶ S')
    {s : R.src ⟶ S.src} (h : e.hom.src ≫ a.src = s ≫ i.hom.src) :
    ∃ g, ∀ n, R.cash n ≫ g = s ≫ S.cash n := by
  let b := (e.hom ≫ a) ≫ i.inv
  have hb : b.src = s := by
    change (e.hom.src ≫ a.src) ≫ (Row.srcIso i).inv = _
    rw [h, Category.assoc, show i.hom.src = (Row.srcIso i).hom from rfl,
      Iso.hom_inv_id, Category.comp_id]
  exact ⟨b.tgt, fun n => by rw [b.comm, hb]⟩

theorem carriage {B C : Type} [Category.{0} B] [Category.{0} C]
    (F : B ⥤ C) {R S : Row M C} {R' S' : Row M B}
    {x y : C} {u v : B}
    (a : R.src ≅ x) (b : S.src ≅ y)
    (e : R ≅ R'.map F) (i : S ≅ S'.map F)
    (k : R' ⟶ S')
    {A : x ≅ F.obj u} {D : y ≅ F.obj v} {f : u ⟶ R'.src} {g : v ⟶ S'.src}
    (he : e.hom.src = a.hom ≫ A.hom ≫ F.map f)
    (hi : i.hom.src = b.hom ≫ D.hom ≫ F.map g)
    {l : u ⟶ v} (h : f ≫ k.src = l ≫ g) :
    ∃ t, ∀ n, R.cash n ≫ t =
      (a.hom ≫ (A.hom ≫ F.map l ≫ D.inv) ≫ b.inv) ≫ S.cash n := by
  apply ride e i (Row.mapHom k F)
  change e.hom.src ≫ F.map k.src = _
  rw [he, hi]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← F.map_comp f, h, F.map_comp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Resin
