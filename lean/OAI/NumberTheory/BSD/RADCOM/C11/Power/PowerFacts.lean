module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeService
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Power
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import Mathlib.Algebra.DualNumber

/-!
# Degrees of power cells

Package length and degree as dual numbers. Lexicographic as well as literal
rectangle slices obey the product rule, by the strips identity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset TrivSqZeroExt

private theorem snd_prod {I : Type} [DecidableEq I] (s : Finset I) (f : I → DualNumber ℝ) :
    snd (∏ i ∈ s, f i) = ∑ i ∈ s, snd (f i) * ∏ j ∈ s.erase i, fst (f j) := by
  have fst_prod (t : Finset I) : fst (∏ i ∈ t, f i) = ∏ i ∈ t, fst (f i) := by
    induction t using Finset.induction with
    | empty => simp
    | insert _ _ h ih => rw [prod_insert h, fst_mul, ih, prod_insert h]
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih =>
      rw [prod_insert h, DualNumber.snd_mul, add_comm, sum_insert h, erase_insert h, fst_prod]
      congr 1
      rw [ih, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (by aesop), prod_insert (fun hi => h (mem_of_mem_erase hi)), mul_left_comm]

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
    [C.Ab] [C.Biexact] [C.ProductLength]

namespace Chart


variable {S T U : Shell C}

private structure CellVal (c : Chart S ℝ) (A : S.F) (s : C.Slice)
    (r : DualNumber ℝ) : Prop extends c.SliceOK A s where
  rank : s.obj.rk = fst r
  deg : c.deg A s.hi - c.deg A s.lo = snd r

variable {c : Chart S ℝ} {d : Chart T ℝ} {b : Chart U ℝ}
    {P : S.Box T U} {A : S.F} {B : T.F}
    {s t : C.Slice} {r q : DualNumber ℝ}

omit [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.ProductLength] in
private theorem CellVal.same (hc : c.CellVal A s r) (ht : T.η B = S.η A)
    (h : (c.D A).Same (d.D B)) : d.CellVal B s r :=
  ⟨⟨hc.valid, ht.symm ▸ hc.host, (h.iff _).mp hc.lo, (h.iff _).mp hc.hi⟩, hc.rank,
    (congrArg₂ (· - ·) (h.eq hc.hi).symm (h.eq hc.lo).symm).trans hc.deg⟩

private theorem CellVal.mul (hs : c.CellVal A s r) (ht : d.CellVal B t q)
    (hb : b.Law) (h : c.Boxed d b P) :
    b.CellVal (P.box A B) (s * t) (r * q) := by
  refine ⟨h.sliceOK hb hs.toSliceOK ht.toSliceOK,
    by simp [Ob.rk_mul, hs.rank, ht.rank], ?_⟩
  rw [hs.valid.lo_mul ht.valid, Slice.hi_mul,
    h.cell hs.lo hs.hi s.lo_le_hi ht.lo ht.hi t.lo_le_hi,
    hs.deg, ht.deg, ← hs.valid.rk_obj, ← ht.valid.rk_obj,
    hs.rank, ht.rank, DualNumber.snd_mul, add_comm]


private theorem CellVal.lex (hs : c.CellVal A s r) (ht : d.CellVal B t q)
    (hd : d.Law) (hb : b.Law) (h : c.Boxed d b P) :
    b.CellVal (P.box A B) (s.lex t) (r * q) := by
  have top : d.Reg B t.host.full := ht.host.symm ▸ hd.full (hd.ok ht.lo)
  have lo := hs.valid.lo_lex ht.valid
  have hi := hs.valid.hi_lex ht.valid
  refine ⟨⟨hs.valid.lex ht.valid, by simp [hs.host, ht.host], ?_, ?_⟩,
    by simp [Ob.rk_mul, hs.rank, ht.rank], ?_⟩
  · rw [lo]
    exact hb.sup (h.reg_mul hs.lo top) (h.reg_mul hs.hi ht.lo)
  · rw [hi]
    exact hb.sup (h.reg_mul hs.lo top) (h.reg_mul hs.hi ht.hi)
  · rw [lo, hi, DualNumber.snd_mul, ← hs.rank, ← ht.rank,
      hs.valid.rk_obj, ht.valid.rk_obj, ← hs.deg, ← ht.deg]
    linear_combination
      h.cell hs.lo hs.hi s.lo_le_hi ht.lo top ht.valid.lo_le -
      h.cell hs.lo hs.hi s.lo_le_hi ht.hi top ht.valid.hi_le

end Chart

public theorem GoodSplit.splitTen_id {C : Sheet} [C.Tensor]
    {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {e : J ⊕ K ≃ I} (h : GoodSplit e) (x : I → C.Ob) :
    Ob.splitTen x e = (univ.ten x).id := by
  have r := Ob.route_splitTen x e
  rw [← h.list] at r
  exact r.unique (.id _) (nodup_toList _)


namespace C11.Words

variable {U γ : Type} [Finite γ] {X : C.Ob} {w : Words X U} {f : C.Fil γ}

private def value (w : Words X U) (f : C.Fil γ) (u : U) (x : γ) : DualNumber ℝ :=
  ⟨len (f.hi x) - len (f.lo x),
   (w.letter u).row.deg (f.hi x) - (w.letter u).row.deg (f.lo x)⟩

private theorem cellVals (h : w.Law) (hf : w.Filters f) :
    ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (p : I → U) (x : I → γ),
      (w.chart p).CellVal (X.word I).oneCol ((f.power I).cell x)
        (∏ i, value w f (p i) (x i)) ∧
      (w.chart p).CellVal (X.word I).oneCol ((f.thin I).cell x)
        (∏ i, value w f (p i) (x i)) := by
  refine GoodSplit.induction_dec _ ?_ ?_
  · intro I _ _ _ p x
    rw [Fil.power_unique, Fil.thin_unique, and_self, univ_unique, prod_singleton]
    have k : (w.letter (p default)).CellVal X.oneCol (f.cell (x default))
        (value w f (p default) (x default)) :=
      ⟨⟨hf.valid.cell _, (hf.valid.host _).trans hf.base,
       (hf.filters _).lo _, (hf.filters _).hi _⟩, (hf.valid.cell _).rk_obj, rfl⟩
    apply k.same (X.word_unique I)
    change (w.letter (p default)).row.Same _
    rw [← Chart.row_rebase _ (X.word_unique I).symm]
    exact (h.unique p default _).symm
  · intro I J K _ _ _ _ _ _ _ _ _ ihj ihk e he p x
    have id : X.wordSplit e = (X.word I).id := he.splitTen_id _
    have ib := (h.columns p).isom_columnBox (h.law p)
      (X.wordSplit_on e) (X.wordSplit_iso e)
    have ih : (w.chart p).Isom (X.word I).oneCol
        ((X.wordBox e).box (X.word J).oneCol (X.word K).oneCol) (X.word I).id := by
      rw [← id]; exact ib
    have same := (ih.same (h.law p)).symm
    have j := ihj (p ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inl)
    have k := ihk (p ∘ e ∘ Sum.inr) (x ∘ e ∘ Sum.inr)
    rw [Fil.power_good _ he, Fil.thin_good _ he,
      ← Equiv.prod_comp e, Fintype.prod_sum_type]
    exact ⟨(j.1.lex k.1 (h.law _) (h.law _) (h.boxed e p)).same (he.ten (fun _ => X)) same,
      (j.2.mul k.2 (h.law _) (h.boxed e p)).same (he.ten (fun _ => X)) same⟩


public theorem Law.powerFacts (h : w.Law) (hf : w.Filters f) : w.PowerFacts f where
  filters p :=
    ⟨hf.valid.power _, fun x => (cellVals h hf _ p x).1.lo,
     fun x => (cellVals h hf _ p x).1.hi⟩
  degree p x := (cellVals h hf _ p x).1.deg.trans (snd_prod _ _)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

public theorem Law.filters_thin (h : w.Law) (hf : w.Filters f) (p : I → U) :
    (w.chart p).row.Filters (f.thin I) :=
  ⟨hf.valid.thin _, fun x => (cellVals h hf _ p x).2.lo,
   fun x => (cellVals h hf _ p x).2.hi⟩

public theorem Law.degree_thin (h : w.Law) (hf : w.Filters f) (p : I → U) (x : I → γ) :
    (w.chart p).row.deg ((f.thin I).hi x) - (w.chart p).row.deg ((f.thin I).lo x) =
    (w.chart p).row.deg ((f.power I).hi x) - (w.chart p).row.deg ((f.power I).lo x) :=
  (cellVals h hf _ p x).2.deg.trans (cellVals h hf _ p x).1.deg.symm

end C11.Words
end OAI.NumberTheory.BSD.RADCOM
