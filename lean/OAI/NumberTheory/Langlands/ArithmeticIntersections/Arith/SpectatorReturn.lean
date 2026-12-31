module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Funded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.ArithmeticGeometry.Langlands.DenomCat.Division
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Helix.HelixProof

/-!
# Return of a spectator solution

First solve over a strong extension using the funding property
for the denominator category. Then return via EC. Using the helix
for the return means we need not give a cardinal bound on the extension.
We just need to transport into germs by a tensor functor and pick
one index.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpectatorReturn

open ArithmeticGeometry.Langlands.DenomCat Stalks Filter
open scoped Ac Swing

variable {R S : Arith} {m : Map R S}
  {I : Type} {l : Filter I}
  {A B : Ac.{0}} [Tensor A] [Tensor B]

def pack (t : ETFun l A B) : TFun A (Fixed l B) where
  obj X := t X
  map f := Stalks.mk (t.map f)
  map_aid X := G.eq.mpr (t.map_aid X)
  map_seq f g := G.eq.mpr (t.map_seq f g)
  map_add f g := G.eq.mpr (t.map_add f g)
  mul X Y := (isIso_mk.mpr (t.iso_mul X Y)).iso
  unit := (isIso_mk.mpr t.iso_unit).iso
  mul_nat f g := G.eq.mpr (t.mul_nat f g)
  assoc X Y Z := G.eq.mpr (t.assoc X Y Z)
  braid X Y := G.eq.mpr (t.braid X Y)
  lunit X := G.eq.mpr (t.lunit X)
  runit X := G.eq.mpr (t.runit X)

def back (r : ERet l m) : TI (m.cT ⋙ₜ pack r.c) (constant l R.C) where
  app X := (isIso_mk.mpr (r.isoC X)).iso
  natural f := G.eq.mpr (r.naturalC f)
  mul X Y := G.eq.mpr ((r.mulC X Y).mono fun _ h =>
    ((Mor.seq_assoc ..).trans h).trans (Mor.seq_aid _).symm)
  unit := G.eq.mpr (r.unitC.mono fun _ h => (Mor.seq_assoc ..).trans h)

variable {P u : R.B} {s : Mor (P ⊗ₒ u) (P ⊗ₒ u)}

lemma chooseIndex [l.NeBot] {d : Fixed l R.C}
    (hd : ∀ᶠ i in l, IsBundle (d i))
    (hs : Solves (R.objT ⋙ₜ constant l R.C) s d) :
    ∃ (D : R.B) (e : IsoA (D ⊗ₒ u) P), Realizes s e := by
  obtain ⟨e, he⟩ := hs
  let f := rep e.hom
  have hi : ∀ᶠ i in l, (f i).IsIso := (shows _).isIso e.hom_isIso
  rw [← mk_rep e.hom] at he
  let P' := R.obj P
  let u' := R.obj u
  let s' : Mor (P' ⊗ₒ u') (P' ⊗ₒ u') := R.obj.map s
  have h : ∀ᶠ i in l,
      f i ▷ₐ u' ≫ₐ (aid _ ≫ₐ aid _) ≫ₐ s' =
        sw .. ≫ₐ f i ▷ₐ u' ≫ₐ aid _ ≫ₐ aid _ := G.eq.mp he
  obtain ⟨i, hi, hb, h⟩ := (hi.and (hd.and h)).exists
  simp only [Mor.aid_seq, Mor.seq_aid] at h
  exact ⟨.of (d i), isoObj hi.iso, h⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- In an existentially closed arithmetic R, a spectator solution
in a strong extension implies a solution over R. -/
theorem of_extension [HullAPI] {κ : Cardinal} (h : R.EC κ)
    [Full S] [Trimmed S] (hm : m.Strong) {d : S.B} (hs : Solves m.bundleT s d) :
    ∃ (D : R.B) (e : IsoA (D ⊗ₒ u) P), Realizes s e := by
  obtain ⟨I, l, _, _, ⟨r⟩⟩ := Helix.hasRet h m hm
  have h' := ((hs.post S.objT).iso m.bundleObjTI).post (pack r.c)
  have h'' := (h'.iso (TFun.TIso.assoc ..)).iso ((back r).pre R.objT)
  exact chooseIndex (r.bundle d.obj) h''

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpectatorReturn

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ArithmeticGeometry.Langlands.DenomCat
open scoped Ac

/-- Using the arithmetic extension that realizes the denominator category,
solve braid-compatible involutions already over the original system. -/
public theorem Funded.swapLaw [HullAPI] {R : Arith} (h : R.Funded)
    (scope : R.DescentScope) : R.SwapLaw := by
  intro u nu ru P s hs
  obtain ⟨κ, hec⟩ := scope.1
  have := hec.full
  obtain ⟨v, nv, rv⟩ := scope.2.2 _ (inv_pos.mpr ru)
  obtain ⟨r, good, S, m, F, _, _, hm, ⟨t⟩⟩ := h
  have hv : r.good (u ⊗ₒ v.inB) := by
    refine good _ (nu.tensor nv) ?_
    calc
      _ = Bundle.rank u * v.rank := R.rank_tensor ..
      _ = 1 := by rw [rv, mul_inv_cancel₀ ru.ne']
  obtain ⟨D, hD⟩ := DC.division hs hv
  exact SpectatorReturn.of_extension hec hm
    ((hD.post F).iso (t.symm.trans (TFun.TIso.idSeq _)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
