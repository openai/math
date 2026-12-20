module
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Wt
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Grid
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Laws
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlag
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Transport

/-!
# Realizing a record display by a grid after splitting

Assume given core cuts splitting the record intervals and stable under
sector projections. Then the host decomposes as a direct sum of the
actual grade objects via these cores. Grading on level sets becomes
grading along this direct sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP
open Arr

private theorem exists_section [C.Length] [C.Ranked] [C.Reg] {S : C.Slice} (h : S.Valid)
    {U : C.Cut} (hs : U ⊔ S.lo = S.hi) (hl : len U = S.obj.rk) :
    ∃ f, (f :ₒ S.obj ⟶ S.host) ∧ f.im = U ∧
      ∀ y ∈ S.obj.full, S.Rel (f y) y := by
  have hu : U ≤ S.host.full := le_sup_left.trans (hs.le.trans h.hi_le)
  have e : (S.host.incl U).map (S.host.sub U).whole.hi = U := by
    rw [Ob.hi_whole, map_full (by wt), Ob.im_incl hu]
  have p : (S.host.sub U).whole.Span S (S.host.incl U) :=
    ⟨Ob.valid_whole _, h, by wt, by simp, by rw [e, ← hs]; exact le_sup_left⟩
  obtain ⟨g,hg⟩ := p.exists_over
  have epi : g.Epi := hg.epi_iff.mpr (by rw [e, hs])
  have iso : g.Iso := epi.iso_of_le (by rw [hg.obj.src, Ob.obj_whole, hg.obj.tgt, Ob.rk_sub hu, hl])
  refine ⟨S.host.incl U ⊚ g.inv, by wt, ?_, ?_⟩
  · rw [iso.inv.epi.im_comp (by wt), Ob.im_incl hu]
  · intro y hy
    have r := hg.rel (Ob.rel_whole_iff.mpr ⟨rfl, show g.inv y ∈ _ by wt⟩)
    rw [iso.apply_inv_apply (by wt)] at r
    exact r

private theorem section_square {S : C.Slice} {f a b : C.Arr} (over : S.Over S a b)
    (hf : f :ₒ S.obj ⟶ S.host) (rel : ∀ y ∈ S.obj.full, S.Rel (f y) y)
    (stable : a.map f.im ≤ f.im) : a ⊚ f = f ⊚ b := by
  refine Arr.On.ext (over.arr.comp hf) (hf.comp over.obj) ?_
  intro y hy
  obtain ⟨z,hz,e⟩ := mem_im.mp (map_le_iff.mp stable _ (f.apply_mem_im y))
  have r := rel z (by wt)
  rw [e] at r
  rw [over.tgt.unique r (over.rel (rel y hy))] at e
  exact e.symm

namespace Display
variable [C.Tensor] [C.Rectangle] [Fintype J] {Λ : Type} [Fintype Λ]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π}
variable [C.Length]

/-- Sector-compatible core splitting each record interval. -/
structure Cores (d : Display t X π) (U : Record J → C.Cut) : Prop where
  span (r) : U r ⊔ t.recLo X π r = t.recHi X π r
  length (r) : len (U r) = (d.Y r).total.rk
  stable (r s) :
    ((X.tensorLeft t.Z).inc s ⊚ (X.tensorLeft t.Z).pr s).map (U r) ≤ U r

namespace Cores
variable (hd : d.Valid) {U : Record J → C.Cut} (hc : d.Cores U)
include hd hc

private theorem span_prefix (D : Finset (Record J))
    (hD : ∀ {r q}, r ∈ D → q < r → q ∈ D) :
    D.sup U = D.sup (t.recHi X π) := by
  refine le_antisymm (Finset.sup_le fun r hr => Finset.le_sup_of_le hr
    (le_sup_left.trans (hc.span r).le)) (Finset.sup_le ?_)
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro hr
    rw [← hc.span]
    exact sup_le (Finset.le_sup hr) ((hd.test.recLo_le_prev ..).trans
      (Finset.sup_le fun q h => let lt := (mem_filter.mp h).2; ih q lt (hD hr lt)))

private theorem mask {g : Grid (X.tensorLeft t.Z) d.Y}
    (hg : ∀ r, (g.rows.inc r).im = U r) (r) :
    g.rows.mask (Set.Iio r) = t.prev X π r := by
  simp_rw [Stack.mask_eq_sup, hg, Test.prev]
  exact hc.span_prefix hd _ (by simp; exact fun a b => b.trans a)

private theorem gradeCut {g : Grid (X.tensorLeft t.Z) d.Y}
    (hg : ∀ r, (g.rows.inc r).im = U r)
    (hrel : ∀ r, ∀ y ∈ (d.Y r).total.full, (d.slice r).Rel (g.rows.inc r y) y)
    (r V) :
    d.gradeCut r V = g.rows.gradeCut (t.Z.full * V) r := by
  have s := hd.shows_at r
  rw [Stack.gradeCut_eq, hc.mask hd hg]
  ext y
  rw [mem_comap, Stack.src_inc]
  have h : y ∈ d.gradeCut r V → y ∈ (g.rows.part r).full := fun hy => hd.gradeCut_le r V hy
  exact (and_iff_right_of_imp h).symm.trans (and_congr_right fun hy =>
    s.valid.mem_push_iff (hrel r _ hy) (s.lo.le.trans ((hd.test.recLo_le_prev ..).trans le_sup_left)))

theorem grid [C.Reg] [C.ProductLength] [C.Complete] [C.PureRects] :
    ∃ g : Grid (X.tensorLeft t.Z) d.Y, (∀ r, (g.rows.inc r).im = U r) ∧
      ∀ F r, d.grade r F = g.rows.gradeFlag (t.Z.rFlag X.total F) r := by
  have h (r) := hd.shows_at r
  choose f hf0 him hrel using fun r =>
    exists_section (U := U r) (h r).valid
      (by rw [(h r).lo, (h r).hi, hc.span])
      (by rw [(h r).obj, hc.length])
  let p r := (d.Y r).total
  let Z := (X.tensorLeft t.Z).total
  have hf (r) : f r :ₒ p r ⟶ Z := by
    have := hf0 r
    rw [(h r).obj, (h r).host] at this
    exact this
  have epi : ((stack p).desc Z f).Epi := by
    simp_rw [Epi, (stack p).im_desc hf, him, hc.span_prefix hd univ (by simp),
      hd.test.sup_recHi, Stack.tgt_desc]; rfl
  have iso := epi.iso_of_le (by
    rw [Stack.src_desc, Stack.tgt_desc, Stack.rk_total]
    change ∑ r, (d.Y r).total.rk ≤ (t.Z * X.total).rk
    rw [Ob.rk_mul, hd.sum_rank])
  let g : Grid (X.tensorLeft t.Z) d.Y :=
    { base := Stack.ofInc p Z f iso
      part := rfl
      total := rfl
      square := fun r s => by
        rw [Stack.ofInc_inc _ _ _ iso hf]
        exact section_square (hd.over_sector r s) (hf0 r) (hrel r)
          (by rw [him]; exact hc.stable ..) }
  have e : g.rows.inc = f := Stack.ofInc_inc _ _ _ iso hf
  have hg (r) : (g.rows.inc r).im = U r := by rw [e, him]
  refine ⟨g, hg, fun F r => atCut_ext fun a => ?_⟩
  have hrel' (q) : ∀ y ∈ (d.Y q).total.full, (d.slice q).Rel (g.rows.inc q y) y := by
    rw [e, ← (h q).obj]
    exact hrel q
  exact (hd.atCut_grade r F a).trans <| (hc.gradeCut hd hg hrel' _ _).trans <|
    ((g.rows.atCut_gradeFlag _ r a).trans
      (congrArg (fun V => g.rows.gradeCut V r) (t.Z.atCut_rFlag X.total F a))).symm

end Cores
end Display
end MRP
end OAI.NumberTheory.BSD.RADCOM
