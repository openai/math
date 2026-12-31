module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Compress
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Tint
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Putting a projected pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

open Ctx
variable {R : Ac.{0}} [Tensor R] (S : WireSys R) (W : Cartridge → R)
    {X Y A B : Ctx Cartridge} (f : Mor (A.eval W) (B.eval W))

lemma put_lcyl (e : X.Emb Y) (x) :
    put W S.ten (e.pair (.refl A)) (S.ten.lcyl (X.eval W) x) = S.ten.lcyl _ x := by
  rw [← put_right W S.ten X A, ← put_trans]
  exact put_right W S.ten Y A _

private lemma put_right_pair (x) :
    S.map (tAssoc (Y.eval W) (X.eval W) (A.eval W)).hom (put W S.ten ((Emb.inr Y X).pair (.refl A)) x) =
      S.ten.lcyl (Y.eval W) x := by
  have eq : ((Emb.inr Y X).pair (.refl A)).trans (Iso.assoc ..).emb = .inr .. :=
    Emb.ext (by rintro (_|_) <;> rfl)
  have q := put_trans W S.ten ((Emb.inr Y X).pair (.refl A)) (Iso.assoc ..).emb x
  rw [eq,put_right,put_iso,Iso.coh_assoc] at q
  exact q.symm

private lemma map_put_iso (i : X.Iso Y) (x) :
    S.map (Y.eval W ◁ₐ f) (put W S.ten (i.emb.pair (.refl A)) x) =
      put W S.ten (i.emb.pair (.refl B)) (S.map (X.eval W ◁ₐ f) x) := by
  change S.map _ (put W S.ten (i.pair (.refl A)).emb _) =
    put W S.ten (i.pair (.refl B)).emb _
  simp only [put_iso, Iso.coh_pair, Iso.coh_refl]
  apply Eq.symm
  apply S.map_hom_map
  change (_ ◁ₐ f) ≫ₐ ((i.coh W).hom ▷ₐ _) =
    ((i.coh W).hom ▷ₐ _) ≫ₐ (_ ◁ₐ f)
  simp [← tMap_seq]

private lemma map_put_inr (x) :
    S.map ((Y.pair X).eval W ◁ₐ f) (put W S.ten ((Emb.inr Y X).pair (.refl A)) x) =
      put W S.ten ((Emb.inr Y X).pair (.refl B)) (S.map (X.eval W ◁ₐ f) x) := by
  apply (S.iso (tAssoc (Y.eval W) (X.eval W) (B.eval W))).injective
  rw [PP.iso_apply, PP.iso_apply, put_right_pair]
  have e := tAssoc_nat (aid (Y.eval W)) (aid (X.eval W)) f
  rw [tMap_aid] at e
  erw [S.map_hom_map _ _ e,put_right_pair]
  exact S.ten.map_lcyl (.refl _) _ _

lemma map_put (e : X.Emb Y) (x) :
    S.map (Y.eval W ◁ₐ f) (put W S.ten (e.pair (.refl A)) x) =
      put W S.ten (e.pair (.refl B)) (S.map (X.eval W ◁ₐ f) x) := by
  obtain ⟨Z,j,h⟩ := e.split
  let i := (Iso.braid Z X).trans j
  have q : (Emb.inr Z X).trans i.emb = e := Emb.ext h
  have z (P) : ((Emb.inr Z X).pair (.refl P)).trans (i.emb.pair (.refl _)) =
      e.pair (.refl _) := by
    rw [← q]; exact Emb.ext (by rintro (_|_) <;> rfl)
  rw [← z, ← z, put_trans, put_trans, map_put_iso, map_put_inr]

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
