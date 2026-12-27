module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Fringe.Trials
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Degree zero measured by the first arrow between pages

Global invariants as kernel of local-to-compact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat

namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Replay Cascade Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {D : Type 1} [LargeCategory D] [Abelian D]

variable {r : Ref K}
  {W : ModuleCat ℤ ⥤ D} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {pg : Side (eRes S r) D} (e : Route (art S r W) pg)

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject mappingFiber

namespace Fringe

variable (pg) in
/-- Kernel of the sum of the H¹ hooks. -/
def entry (x : EFin K S ℤ) : D :=
  kernel ((Parts.pi _).desc fun v ↦ homologyMap ((pg.hook v).app x) 1)

/-- Assemble a product of zones before transport of the kernel. -/
lemma pack {I : Type} [Finite I] {X Y : I → D} {A B B' Z : D} (p : Parts X A)
    {f : Z ⟶ A} {g : A ⟶ B} (s : ExactPair f g) (mf : Mono f)
    (j : ∀ i, X i ≅ Y i) (k : B ≅ B') {v : ∀ i, Y i ⟶ B'}
    (h : ∀ i, (j i).hom ≫ v i = (p.ι i ≫ g) ≫ k.hom) :
    Nonempty (Z ≅ kernel ((Parts.pi _).desc v)) := by
  let e := p.diagIso (Parts.pi Y) j
  have comm : e.hom ≫ (Parts.pi Y).desc v = g ≫ k.hom := p.ι_ext fun i ↦ by
    rw [← Category.assoc, show e.hom = p.diag _ (fun i ↦ (j i).hom) from rfl,
      Parts.ι_diag, Category.assoc, Parts.ι_desc, h, Category.assoc]
  exact ⟨(s.of_iso (Iso.refl Z) e k (Category.id_comp _) comm).isKernel
    |>.conePointUniqueUpToIso (limit.isLimit _)⟩

variable {e} {d : ℤ}

lemma center_iso (h : Focus e d) (x : EFin K S ℤ) {i : ℤ} (hi : i < d) :
    IsIso (βc e x i) := by
  have := h.center_low x i hi
  unfold βc
  infer_instance

lemma zone_iso (h : Focus e d) (v : SPlace K S) (x : localCat v) (i : ℤ)
    (hi : i+1 < d) : IsIso (βz e v x i) := by
  have := h.zone_low v x _ hi
  unfold βz
  infer_instance

lemma entry_iso (h : Focus e d) (hd : 1 < d) (x : EFin K S ℤ) :
    Nonempty (W.obj (x.obj.H 0) ≅ entry pg x) := by
  have mono := (ModuleCat.mono_iff_injective _).mpr (x.obj.injective_locH_zero r)
  refine pack ((localParts r x 0).map W) ((x.obj.loc_exact₃ r 0).map W) inferInstance
    (fun v ↦ @asIso _ _ _ _ _ (zone_iso h v ((eRes S r v).obj x) 0 hd))
    (@asIso _ _ _ _ _ (center_iso h x hd)) ?_
  intro i
  rw [Parts.map_ι, ← W.map_comp]
  exact hook_β e x i 0

end Fringe
end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
