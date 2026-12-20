module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Bounds
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Coinv
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HS
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.SeaHS
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.HSFrame
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups
import OAI.NumberTheory.Transcendence.Geo.Cx.ModCone

/-!
# Coinvariants in top degree

Descend the geometric bounds via the sea frame. The Weil comparison
gives a quasi-isomorphism here since coefficients are torsion.
-/
noncomputable section
open Function OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame
variable {F G : Frame}

private def top (h : F.hs.Qiso) : F.geo.H 2 →+ F.ar.H 3 :=
  (AddEquiv.ofBijective _ (h 3)).symm.toAddMonoidHom.comp (fiber.δ _ rfl)

private lemma top_spec (h : F.hs.Qiso) (x) :
    F.hs.H 3 (top h x) = fiber.δ _ (show (2:ℤ) + 1 = 3 from rfl) x :=
  (AddEquiv.ofBijective _ (h 3)).apply_symm_apply _

private lemma top_exact (h : F.hs.Qiso) :
    Exact (AddMonoidHom.id (F.geo.H 2) - F.Φ.H 2) (top h) := by
  intro x
  rw [← Cx.Hom.id_H, ← Cx.Hom.sub_H, ← (h 3).1.eq_iff, top_spec, map_zero]
  exact (fiber.les _).right rfl x


private lemma top_surj (h : F.hs.Qiso) (h3 : Subsingleton (F.geo.H 3)) :
    Surjective (top h) := by
  intro y
  obtain ⟨x,hx⟩ := surj_of_exact_zero
    ((fiber.les _).left (show (2:ℤ) + 1 = 3 from rfl)) h3 (F.hs.H 3 y)
  exact ⟨x,(h 3).1 ((top_spec h x).trans hx)⟩

private lemma top_nat (h : F.hs.Qiso) (k : G.hs.Qiso) (f : F.Hom G) (x) :
    top k (f.geo.H 2 x) = f.ar.H 3 (top h x) := by
  apply (k 3).1
  rw [top_spec, ← AddMonoidHom.comp_apply (G.hs.H 3), ← Cx.Hom.comp_H, f.hs,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, top_spec]
  exact fiber.naturality _ _ f.diff rfl x

private lemma arithmetic_finite (h : F.hs.Qiso) (fin : ∀ i, Finite (F.geo.H i)) (i) :
    Finite (F.ar.H i) :=
  have : Finite (F.W.H i) := OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.fin_exact ((fiber.les _).left (sub_add_cancel i 1))
  Finite.of_injective _ (h i).1

private lemma arithmetic_zero (h : F.hs.Qiso) (z : ∀ i, 2 < i → Subsingleton (F.geo.H i))
    (i) (hi : 3 < i) : Subsingleton (F.ar.H i) :=
  have : Subsingleton (F.W.H i) :=
    zero_of_exact_zero ((fiber.les _).left (sub_add_cancel i 1)) (z _ (by omega)) (z _ (by omega))
  (h i).1.subsingleton

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Sel La Sea

private lemma torsion {S : Site} {T : Bool → Site}
    {ℓ : ℕ} [NeZero ℓ] {F : Pocket S T} {r} (h : F.Pulling r)
    (t : LisseMod ℓ F.U) (i) :
    IsAddTorsion (F.C.H i) := by
  have : ℓ • Pocket.Hom.id F = 0 := by
    apply h.injective_U
    ext x y
    exact t.kill x y
  have kill := congrArg (fun g => g.C.H i) this
  rw [Pocket.Hom.nsmul_C, Pocket.Hom.zero_C, Pocket.Hom.id_C,
    Cx.Hom.nsmul_H, Cx.Hom.id_H, Cx.Hom.zero_H] at kill
  exact fun x => isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨ℓ, NeZero.pos _, DFunLike.congr_fun kill x⟩


attribute [local irreducible] Pocket.bank Cx.fiber Cx.H

public instance [HS.{0}] [EtLocalBC.{1}] [BoundsTheory] : CoinvTheory where
  coinv {p ℓ} _ _ ne := by
    have b := BoundsTheory.bounds ne
    choose r hr using fun (F : Coeff p) (h : Pulls F) => route h
    have hs (F) (h : Pulls F) (t : LisseMod ℓ F.U) : (r F h).frame.hs.Qiso :=
      have tg : ∀ i, IsAddTorsion ((r F h).frame.geo.H i) :=
        torsion (pack_pulling _ _) (t.pull _)
      Cx.Hom.Qmod.qiso (hr F h) (torsion h t) (fiber.torsion_H _ tg tg)
    have tp (F : Coeff p) (t : LisseMod ℓ F.U) : LisseMod (ℓ^1) (base F.U) :=
      by rw [pow_one]; exact t.pull (down p)
    exact ⟨{
      q := fun h t => Frame.top (hs _ h t)
      exact := fun h t => Frame.top_exact (hs _ h t)
      surj := fun h t => Frame.top_surj (hs _ h t) (b.compact_zero 1 (tp _ t) 3 (by decide) (by decide))
      nat := fun f h t k u => Frame.top_nat (hs _ h t) (hs _ k u)
        ((r _ h).mapFrame (r _ k) h f)
      finite := fun h t => Frame.arithmetic_finite (hs _ h t) (b.compact_finite 1 (tp _ t))
      vanish := fun h t => Frame.arithmetic_zero (hs _ h t)
        (fun i hi => b.compact_zero 1 (tp _ t) i (by omega) (by omega))
    }⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
