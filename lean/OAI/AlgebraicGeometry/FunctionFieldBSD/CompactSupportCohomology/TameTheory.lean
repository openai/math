module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Tame
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof

/-!
# Kummer theory on the Laurent line
-/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

private lemma gm_division {k R : Type} [Field k] [CommRing R] (u : Sp R ⟶ Sp k)
    {n : ℕ} (hn : (n : k) ≠ 0) :
    let f := (n : (AGp.GmGroup R).End).alg.hom
    IsFinite f ∧ Etale f ∧ Surjective f := by
  obtain ⟨hf,he,hs⟩ := (AGp.goodAffine_gm k).1.division hn
  let c := AGp.gmCart u

  have h : c.Comm c (n : (AGp.GmGroup R).End) (n : (AGp.GmGroup k).End) :=
    AGp.Cart.comm_of_pt (by simp)
  have sq := h.alg.pb
  exact ⟨MorphismProperty.of_isPullback sq hf,
    MorphismProperty.of_isPullback sq he, MorphismProperty.of_isPullback sq hs⟩

private lemma cast_ne {p n : ℕ} [Fact p.Prime] (h : p.Coprime n) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp h

instance : TameTheory where
  abVar {p n} _ {A} ha h := by
    let e : ZMod p →+* Γ(Sp (La.G p), ⊤) :=
      (Scheme.ΓSpecIso (.of (La.G p))).inv.hom.comp (algebraMap _ _)
    obtain ⟨hf,he,hs⟩ := ha.division (n := n) (by simpa using (cast_ne h).isUnit.map e)
    exact Tame.of_etale _ _
  gm {p n} _ h := by
    obtain ⟨hf,he,hs⟩ := gm_division (Sp.map (algebraMap _ (La.G p))) (cast_ne h)
    exact Tame.of_etale _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
