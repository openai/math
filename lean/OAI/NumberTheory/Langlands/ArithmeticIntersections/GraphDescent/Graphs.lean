module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Graph arguments for compatible maps in spectator descent

* For generic arrows, descent from commuting with doubled spectator swap,
  by the graph cut.
* Rationality reflection follows from rationality reflection on cuts.
* Integrality reflection then by degree, using the domain
  (projection monomorphic from the saturated graph, so same degree).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

namespace GraphDescent

/-! ### Arrow descent by cut descent -/

variable {C : Ac} [Abel C] (F : AF C C)

lemma of_cut
    (he : F.Exact) (hd : F.Faithful)
    (s : ∀ X, IsoA (F (F X)) (F (F X)))
    (hs : ∀ {X Y} (f : Mor X Y),
      F.map (F.map f) ≫ₐ (s Y).hom = (s X).hom ≫ₐ F.map (F.map f))
    {X Y : C}
    (cut : ∀ S : Sb (F (bip X Y)),
      (s _).hom.push (F.sub S) = F.sub S → ∃ T, F.sub T = S)
    (f : Mor (F X) (F Y))
    (hf : F.map f ≫ₐ (s Y).hom = (s X).hom ≫ₐ F.map f) :
    ∃ g : Mor X Y, F.map g = f := by
  let i : Mor (F X) (F (bip X Y)) := F.map bip.inl + f ≫ₐ F.map bip.inr
  have hi : F.map i ≫ₐ (s _).hom = (s _).hom ≫ₐ F.map i := by
    dsimp [i]
    rw [AF.map_add, AF.map_seq, Mor.add_seq, Mor.seq_add, hs, Mor.seq_assoc, hs,
        ← Mor.seq_assoc (F.map f), hf, Mor.seq_assoc]
  have hl : i ≫ₐ F.map bip.fst = aid _ := by
    rw [Mor.add_seq, ← AF.map_seq, bip.inl_fst, AF.map_aid, Mor.seq_assoc, ← AF.map_seq,
        bip.inr_fst, AF.map_zero, Mor.seq_zero, add_zero]
  have hr : i ≫ₐ F.map bip.snd = f := by
    rw [Mor.add_seq, ← AF.map_seq, bip.inl_snd, AF.map_zero, zero_add, Mor.seq_assoc,
        ← AF.map_seq, bip.inr_snd, AF.map_aid, Mor.seq_aid]
  obtain ⟨T, hT⟩ := cut i.range (by
    rw [he.sub_range, ← Mor.range_seq, hi]
    exact (s X).hom_isIso.epic.range_seq _)
  have him : i.Monic := Mor.Monic.of_seq (g := F.map bip.fst)
    (by rw [hl]; exact (IsoA.refl _).hom_isIso.monic)
  have him' := he.map_monic T.incl_monic
  let e := him'.iso him hT
  have eq : e.hom ≫ₐ i = F.map T.incl := him'.iso_hom him hT
  let u := T.incl ≫ₐ bip.fst
  let v := T.incl ≫ₐ bip.snd
  have hu : F.map u = e.hom := by
    rw [AF.map_seq, ← eq, Mor.seq_assoc, hl, Mor.seq_aid]
  have hv : F.map v = e.hom ≫ₐ f := by
    rw [AF.map_seq, ← eq, Mor.seq_assoc, hr]
  have hiso : u.IsIso := hd.of_map_isIso (by rw [hu]; exact e.hom_isIso)
  refine ⟨hiso.iso.inv ≫ₐ v, ?_⟩
  rw [F.map_seq, hv, ← hu, ← Mor.seq_assoc, ← AF.map_seq,
    show hiso.iso.inv ≫ₐ u = aid _ from hiso.iso.inv_hom, AF.map_aid, Mor.aid_seq]

/-! ### Reflecting rationality and integrality -/

open Arith
variable {R : Arith} (A B U : R.Bundle)

private lemma rational_push (i : Mor A.obj B.obj) (X : A.Cut) (hX : A.Rational X) :
    B.Rational ((A.map B i).push X) := by
  have h := hX.subbundle.rational_range B ((A.sat X).incl ≫ₐ i)
  rw [Bundle.map_seq (B := A), Mor.range_seq, hX.subbundle_map, Sb.range_incl] at h
  exact h

lemma generic_wr (g : Mor A.obj B.obj) :
    (A.tensor U).map (B.tensor U) (g ▷ₐ U.obj) = A.map B g ▷ₐ U.gen := by
  have h := A.map_tensor U B U g (aid _)
  rw [Bundle.map_aid] at h
  exact h

lemma reflect_rat
    (cut : ∀ X : (A.bip B).Cut,
      ((A.bip B).tensor U).Rational ((tRight U.gen).sub X) → (A.bip B).Rational X)
    (f : Mor A.gen B.gen)
    (hf : (A.tensor U).Rat (B.tensor U) (f ▷ₐ U.gen)) : A.Rat B f := by
  apply cut
  let i := bip.desc ((bip.inl : Mor A.obj (bip A.obj B.obj)) ▷ₐ U.obj)
    (bip.inr ▷ₐ U.obj)
  let e := (tRight U.gen).bipIso A.gen B.gen
  have hi :
      ((A.tensor U).bip (B.tensor U)).map ((A.bip B).tensor U) i = e.inv := by
    rw [Bundle.map_desc, generic_wr, generic_wr, Bundle.map_inl, Bundle.map_inr]
    rfl
  have hr := rational_push ((A.tensor U).bip (B.tensor U)) ((A.bip B).tensor U)
    i (e.hom.push ((tRight U.gen).sub f.graph)) (by rw [AF.sub_graph]; exact hf)
  rwa [hi, ← Mor.seq_push, e.hom_inv, Mor.aid_push] at hr

lemma reflect_integral (hU : 0 < U.rank)
    (f : Mor A.gen B.gen) (hr : A.Rat B f)
    (hf : (A.tensor U).Integral (B.tensor U) (f ▷ₐ U.gen)) :
    A.Integral B f := by
  let D := A.domain B f
  -- Saturated graph projects monomorphically onto its domain.
  -- Saturation commutes with tensor; after tensor, no degree deficit.
  have hi : (tRight U.obj).sub D = ⊤ :=
    (hr.domain_wr U).symm.trans hf.domain_eq_top
  have hin : ((tRight U.obj).map D.incl).IsIso :=
    ((R.exact_right U.obj).map_monic D.incl_monic).isIso (Mor.epic_iff_range.mpr hi)
  let e : IsoA (D.obj ⊗ₒ U.obj) (A.obj ⊗ₒ U.obj) := hin.iso
  have hrk := R.rk_iso e
  have hd := R.deg_iso e
  rw [U.rank_eq_rk] at hU
  rw [R.rk_tensor, R.rk_tensor, mul_left_inj' hU.ne'] at hrk
  rw [R.deg_tensor_right, R.deg_tensor_right, hrk, add_right_inj,
      mul_left_inj' hU.ne'] at hd
  have h := R.isIso_of_deg D.incl_monic hrk hd.ge
  exact hr.domain_eq_top.mp (D.range_incl.symm.trans (Mor.epic_iff_range.mp h.epic))


end GraphDescent
end OAI.NumberTheory.Langlands.ArithmeticIntersections
