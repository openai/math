module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.CategoryTheory.Langlands.TensorResolveAPI.ResolveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairingProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftBundle
import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.LiftFrames
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.Linarith

/-!
# Proof of the arithmetic map lifting theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable {R S : Arith} {a z : ℝ}

public theorem AddMap.affine_of_bundle (m : AddMap R S)
    (h : ∀ X : R.C, [IsBundle X] → S.deg (m.c X) = a * R.deg X + z * R.rk X) :
    m.Affine a z := by
  intro X
  obtain ⟨B,p,hp⟩ := R.resolves_obj.cover X
  obtain ⟨A,f,hs⟩ := R.resolves_obj.present hp
  have : IsBundle (R.obj A) := Bundle.isBundle A
  have : IsBundle (R.obj B) := Bundle.isBundle B
  have hB := h (R.obj B)
  rw [S.deg_exact (m.exactC hs), R.deg_exact hs, R.rk_exact hs, h (R.obj A)] at hB
  linarith

namespace Pairing

section

variable {g : AF R.G S.G} {P : Pairing R S g}
  (hg : g.Exact) (ha : P.Additive) (hd : P.Degree a z) (hs : P.Spans)


include hg ha hd hs

private def frames : (R.gen.seq g).LiftFrames S.gen where
  has X Y i := P.extend _ (R.genForm X) ((S.genForm Y).reframe i)
  exists_has X := by
    obtain ⟨L,h⟩ := hd.extend_all hg hs (R.genForm X)
    refine ⟨L.rep, .refl _, ?_⟩
    rw [Form.reframe_refl]
    change P.extend _ _ L.rep.form
    rwa [L.form_rep]
  carries := by
    intro X Y i X' Y' j hi hj f
    have h := (hd.extend hg).integral (ha.extend hg) hi hj (R.integral_gen_map f)
    erw [genForm, genForm, Bundle.reframe_form, Bundle.reframe_form,
      Bundle.integral_form] at h
    obtain ⟨p,h⟩ := h
    erw [Bundle.map_reframe] at h
    exact ⟨p,(S.gen.atMor_eq_iff _ _).mp h⟩

variable {b : AF R.B S.B}
  (e : AI (b.seq S.gen) (R.gen.seq g))
  (he : ∀ X, (frames hg ha hd hs).has X (b X) (e.app X))

include he

private theorem relExact : R.obj.RelExact (b.seq S.obj) := by
  let Y (X : R.B) := (S.asBundle (b X)).reframe (e.app X)
  have hy (X : R.B) : P.extend _ (R.genForm X) (Y X).form := by
    dsimp only [Y]
    rw [← Bundle.reframe_form]
    exact he X
  have hm {A B} (f : Mor A B) :
      (Y A).map (Y B) (b.map f) = g.map (R.gen.map f) := by
    erw [Bundle.map_reframe]
    exact (S.gen.atMor_eq_iff _ _).mpr (e.natural f)

  constructor
  · intro A B C i p h
    suffices ShortExactA (S.obj.map (b.map i)) (S.obj.map (b.map p)) from
      ⟨this.exact, this.epic⟩
    have h0 : Bundle.SES A B C (R.gen.map i) (R.gen.map p) := ⟨_,_,rfl,rfl,h⟩
    have hs := hg h0.short
    obtain ⟨hi,hp⟩ := (Bundle.ses_iff_segment _ _ _ h0.short).mp h0
    have hi' := (hd.extend hg).segment hg (ha.extend hg) (hy B) (hy A) hi
    have hp' := (hd.extend hg).segment hg (ha.extend hg) (hy B) (hy C) hp
    have hh : ShortExactA ((Y A).map (Y B) (b.map i)) ((Y B).map (Y C) (b.map p)) := by
      rw [hm, hm]; exact hs
    apply (Bundle.short_iff_segment _ _ _ _ _ hh).mpr
    constructor
    · rw [Sq.mono_eq _ hs.monic (hm i)]
      rwa [hg.sq_mono] at hi'
    · rw [Sq.epi_eq _ hs.epic (hm p)]
      rwa [hg.sq_epi] at hp'
  · intro A B i hi
    apply ((Y A).monic_map_iff (Y B) (b.map i)).mp
    rw [hm]
    exact hg.map_monic ((Bundle.monic_map_iff A B _).mpr hi)

private theorem done (m : AddOver R S g) (h : m.map.RealizesB b e) :
    m.map.Agrees P ∧ m.map.Affine a z := by
  have hh (A : R.Bundle) : P.extend _ A.form (m.map.form A.form) := by
    change P.extend _ _ (m.map.form (R.genForm A))
    erw [← h]
    exact he A

  constructor
  · intro X L L' hl
    have h := hh L.rep
    rw [L.form_rep] at h
    exact (hd.extend hg).unique (ha.extend hg) h (le_extend hg hl)
  · apply AddMap.affine_of_bundle
    intro X hX
    have h := (hd.extend hg).deg (hh (Bundle.of X))
    rw [m.map.form_bundle, Bundle.deg_form, Bundle.deg_form] at h
    exact h

end

public theorem exists_additive {g : AF R.G S.G} {P : Pairing R S g}
    (hg : g.Exact) (ha : P.Additive) (hd : P.Degree a z) (hs : P.Spans) :
    ∃ m : AddOver R S g, m.map.Agrees P ∧ m.map.Affine a z := by
  obtain ⟨_,e,he⟩ := (frames hg ha hd hs).additive S.faithful_gen
  obtain ⟨m,h⟩ := exists_add_over hg (relExact hg ha hd hs e he) e
  exact ⟨_,done hg ha hd hs e he m h⟩

section

variable {g : TFun R.G S.G} {P : Pairing R S g.toAF}
  (hg : g.Exact) (ha : P.Additive) (hd : P.Degree a z) (hs : P.Spans)
  (ht : P.Monoidal g.monoidal)

include hg ha hd hs ht

private theorem isMonoidal :
    (frames hg ha hd hs).IsMonoidal (g := R.genT.seq g) (s := S.genT) where
  unit := by
    have he : S.genT.unit.symm.trans (R.genT.seq g).unit = g.unit := IsoA.ext (by
      change aid _ ≫ₐ g.unit.hom ≫ₐ g.map (aid _) = _
      simp)
    rw [he]
    exact le_extend hg ht.unit

  mul := by
    intro X Y i X' Y' j hi hj
    have he : (S.genT.mulFrame i j).trans ((R.genT.seq g).mul X X') =
        (i.tensor j).trans (g.mul _ _) := IsoA.ext (by
      change (aid _ ≫ₐ _) ≫ₐ _ ≫ₐ g.map (aid _) = _
      simp)
    rw [he]
    change P.extend _ (R.genForm _) ((S.genForm _).reframe _)
    rw [S.genForm_tensor, R.genForm_tensor, Form.reframe_trans, ← Form.tensor_reframe]
    exact (ht.extend hg).tensor hi hj

public theorem exists_tensor [TensorResolveAPI] :
    ∃ m : TOver R S g, m.map.Agrees P ∧ m.map.Affine a z := by
  obtain ⟨_,e,he⟩ := (frames hg ha hd hs).tensor (g := R.genT.seq g) (s := S.genT)
    S.faithful_gen (isMonoidal hg ha hd hs ht)
  obtain ⟨m,h⟩ := exists_t_over hg (relExact hg ha hd hs e.toAI he) e
  exact ⟨m, done hg ha hd hs e.toAI he m.toAddOver h⟩

end
end Pairing

public theorem liftAPI [TensorResolveAPI] : LiftAPI where
  additive _ _ := Pairing.exists_additive
  tensor _ _ _ _ hg ha hd hs ht := Pairing.exists_tensor hg ha hd hs ht
  map g P hg hr ha hd hs ht := by
    obtain ⟨m,h,he⟩ := Pairing.exists_tensor hg ha (P.sameDegree_iff.mp hd) hs ht
    exact ⟨⟨m,hr,fun X => by simpa using! he X⟩,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
