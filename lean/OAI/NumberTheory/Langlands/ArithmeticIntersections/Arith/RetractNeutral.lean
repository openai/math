module

public import OAI.NumberTheory.Langlands.EMeasuredRetract
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Retract
import OAI.NumberTheory.Langlands.ETFun.Retracts.ERetractsStage
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Neutral component of a germ return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Filter

variable {I : Type} {l : Filter I} {R S : Arith} {m : Map R S}

theorem EMap.neutral_c (f : EMap l S R) {X : S.C} (h : NeutralObj X) :
    ∀ᶠ i in l, NeutralObj (f.c X i) := by
  let := h.isBundle
  have hn := (Bundle.neutral_iff_tilt (Bundle.of X)).mp (Bundle.neutral_iff.mpr h)
  filter_upwards [f.bundle X, f.tilt (Bundle.of X) 0, f.deg X] with i hi ht hd
  exact ((Bundle.neutral_iff_tilt (Bundle.of (f.c X i))).mpr
    ⟨hd.trans h.deg, ht.trans_le hn.2⟩).obj

private lemma sanitize (f : EMap l S R) (X : S.C) :
    ∃ o, ∃ _ : f.c.Frame X o, NeutralObj X → ∀ i, NeutralObj (o i) := by
  by_cases h : NeutralObj X
  · classical
    let o (i) := if NeutralObj (f.c X i) then f.c X i else 0
    refine ⟨o,⟨fun i => if h : o i = f.c X i then (IsoA.ofEq h).hom else 0, ?_⟩,fun _ i => ?_⟩
    · filter_upwards [f.neutral_c h] with i hi
      rw [dite_eq_left (show o i = _ from ite_eq_left hi)]
      exact IsoA.hom_isIso _
    · dsimp only [o]; split
      · assumption
      · exact NeutralObj.zero R
  · exact ⟨_,f.c.idFrame X,fun hx => (h hx).elim⟩

namespace ERet

private theorem straighten (r : ERet l m) :
    ∃ g : ETFun l S.C R.C,
      g.Exact ∧ Nonempty (g.Retracts m.cT) ∧
      (∀ X, ∀ᶠ i in l, R.rk (g X i) = S.rk X) ∧
      (∀ X, NeutralObj X → ∀ i, NeutralObj (g X i)) := by
  choose o x hn using sanitize r.toEMap
  let ret : r.c.Retracts m.cT :=
    ⟨r.backC,r.isoC,r.naturalC,r.mulC,r.unitC⟩
  refine ⟨ETFun.stage (TFun.id S.C) x,
    ETFun.stage_exact _ _ (fun _ _ _ _ _ h => h) r.exactC,
    ⟨ret.restage (F := TFun.id S.C) x ?_⟩, fun X => ?_, hn⟩
  · rw [TFun.seq_id]
    exact TI.refl _
  · filter_upwards [(x X).iso, r.iso_fiber X, r.rank (S.η X)] with i a b c
    exact (R.rk_iso a.iso).trans ((R.rank_iso b.iso).trans c)

variable [NeutralTensor R] [NeutralTensor S]

omit [NeutralTensor R] in
private theorem n_isIso {X Y : R.N} {f : Mor X Y} (h : (R.nObj.map f).IsIso) :
    f.IsIso := by
  obtain ⟨g,a,b⟩ := h
  exact ⟨g,a,b⟩

private def restricted (g : ETFun l S.C R.C)
    (h : ∀ X, NeutralObj X → ∀ i, NeutralObj (g X i)) :
    ETFun l S.N R.N where
  obj X i := (h _ (S.neutralObj_nObj X) i).inN
  map f i := g.map (S.nObj.map f) i
  map_aid X := g.map_aid (S.nObj X)
  map_seq f f' := g.map_seq (S.nObj.map f) (S.nObj.map f')
  map_add f f' := g.map_add (S.nObj.map f) (S.nObj.map f')
  mul X Y i := g.mul (S.nObj X) (S.nObj Y) i
  unit i := g.unit i
  iso_mul X Y := (g.iso_mul (S.nObj X) (S.nObj Y)).mono fun _ e => n_isIso e
  iso_unit := g.iso_unit.mono fun _ e => n_isIso e
  mul_nat f f' := g.mul_nat (S.nObj.map f) (S.nObj.map f')
  assoc X Y Z := g.assoc (S.nObj X) (S.nObj Y) (S.nObj Z)
  braid X Y := g.braid (S.nObj X) (S.nObj Y)
  lunit X := g.lunit (S.nObj X)
  runit X := g.runit (S.nObj X)

/-- A measured return on neutral categories, on the same filter as the germ return. -/
theorem neutral (r : ERet l m) (hm : m.Strong) :
    Nonempty (EMeasuredRetract l hm.neutral) := by
  obtain ⟨g,hg,⟨ret⟩,hL,hN⟩ := straighten r
  let G := restricted g hN
  refine ⟨G, ?_, fun X => ?_, {
    back := fun X i => ret.back (R.nObj X) i
    iso := fun X => (ret.iso (R.nObj X)).mono fun _ e => n_isIso e
    natural := fun f => ret.natural (R.nObj.map f)
    mul := fun X Y => ret.mul (R.nObj X) (R.nObj Y)
    unit := ret.unit }⟩
  · intro X Y Z f k h
    exact (hg (S.exact_nObj h)).mono fun _ e => ⟨e.monic,e.exact,e.epic⟩
  · exact (hL (S.nObj X)).mono fun i e =>
      (R.ofN (G X i)).rank_eq_rk.trans (e.trans (S.ofN X).rank_eq_rk.symm)

end ERet

theorem Map.HasRet.neutral [NeutralTensor R] [NeutralTensor S] (h : m.HasRet)
    (hm : m.Strong) : hm.neutral.HasEMeasuredRetract := by
  obtain ⟨I,l,a,b,⟨r⟩⟩ := h
  exact ⟨I,l,a,b,r.neutral hm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
