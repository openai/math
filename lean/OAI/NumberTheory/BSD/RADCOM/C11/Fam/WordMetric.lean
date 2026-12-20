module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Fine
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordMake
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import OAI.NumberTheory.BSD.RADCOM.C11.World.IntegralTen
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Box
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Naturality
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit

/-!
# Integrality and gauges on words

* `diag_integral`: integrality of tensor endomorphisms, on column charts.
* `WordOps.Extends.valid`: given robustness on all words, fine gauges on
  letters imply fine gauges on words.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet WordEnd

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Length]
variable {W : C.Ob} {U : Type} {w : Words W U}

section
omit [C.Ab]

theorem Words.Law.diag_integral (h : w.Law) :
    ∀ {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      {p : I → U} {a : I → W.End},
      (∀ i, (w.letter (p i)).Integral W.oneCol W.oneCol (a i).arr) →
      (w.chart p).Integral (W.word I).oneCol (W.word I).oneCol (diag a).arr := by
  intro _ _ _ _ p a h'
  rw [arr_diag]
  exact h.integral_ten h'

theorem Words.Law.slot_integral (h : w.Law)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (p : I → U) (i : I) {a : W.End}
    (ha : (w.letter (p i)).Integral W.oneCol W.oneCol a.arr) :
    (w.chart p).Integral (W.word I).oneCol (W.word I).oneCol (slot i a).arr := by
  rw [slot_eq]
  apply h.diag_integral
  intro j
  rw [Pi.mulSingle_apply]
  split
  · subst j; exact ha
  · exact (h.law_letter _).integral_id (A := W.oneCol) trivial

end

variable [C.Linear KB]
namespace GaugeOp
open C11EC

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {X Y Z : C.Ob}
variable [Chart.FreeTheory]

omit [C.Tensor] [C.Rectangle] [C.Length] in
theorem Reindex.fine {P : GaugeOp X I} {Q : GaugeOp Y J}
    {c : Chart X.columnShell ℝ} {d : Chart Y.columnShell ℝ} {e : I ≃ J}
    (r : P.Reindex Q e X.id)
    (h : P.Fine c) (e' : X = Y) (t : (c.rebase e').FamTransfer d)
    (hq : Q.Robust d.free d.famShapes Y.familyBase) :
    Q.Fine d := by
  subst Y
  have p := h.transfer t
  refine ⟨hq.good, hq.rational, fun a => ?_⟩
  let b := a ∘ e
  have u := r.isom_line p.good hq.good
    (p.good.law.isom_id p.good.ok) (P.base_spec b)
  rw [torLine_reindex e, r.base]
  have i := r.gauge a
  rw [Arr.id_comp (P.gauge _).val.on.tgt, Arr.comp_id (Q.gauge _).val.on.src] at i
  rw [show Q.arrow a = P.arrow b from i.symm]
  exact (p.gauged b).change_src p.good.law u

variable [C.Biexact] [C.ProductLength] [C.Ranked]

theorem Product.fine {P : GaugeOp X I} {Q : GaugeOp Y J} {R : GaugeOp Z K}
    {c : Chart X.columnShell ℝ} {d : Chart Y.columnShell ℝ} {g : Chart Z.columnShell ℝ}
    {f : C.Arr} {e : I ⊕ J ≃ K}
    (r : P.Product Q R e f.inv)
    (hc : c.Law) (hd : d.Law) (hg : g.Law) (col : g.Columns)
    {hf : f :ₒ Z ⟶ X * Y} {fi : f.Iso}
    (bx : c.Boxed d g (columnBox hf fi))
    (hp : P.Fine c) (hq : Q.Fine d)
    (hr : R.Robust g.free g.famShapes Z.familyBase) :
    R.Fine g := by
  refine ⟨hr.good, hr.rational, fun a => ?_⟩
  have b := Chart.FreeTheory.boxed hc hd hg bx (Chart.FreeTheory.freeOK hc hd hg bx)
  have hf' := (col.free_isom_columnBox hg hf fi).inv hr.good.law
  let l := a ∘ e ∘ Sum.inl
  let u := a ∘ e ∘ Sum.inr
  have t := r.isom_prod b hp.good hq.good hr hf' (P.base_spec l) (Q.base_spec u)
  have i := hf'.comp hr.good.law
    (b.isom hp.good.law hq.good.law hr.good.law (hp.gauged l) (hq.gauged u))
  rw [r.gauge a] at i
  have j := i.comp hr.good.law (t.inv hr.good.law)
  have ha : R.arrow a :ₒ Z ⟶ Z := (R.gauge a).val.on
  rwₒ [Arr.comp_assoc, fi.inv.comp_inv, Arr.comp_id] at j
  rw [torLine_blocks e, r.base]
  exact j

end GaugeOp

theorem WordOps.Extends.valid [Chart.FreeTheory] [C.Biexact] [C.ProductLength] [C.Ranked]
    {P : GaugeOp W (Fin 2)} {Q : WordOps W}
    (h : Q.Extends P) (hw : w.Law) (hp : ∀ p, P.Fine (w.letter p))
    (hq : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (p : I → U),
      (Q.point I).Robust (w.chart p).free (w.chart p).famShapes (W.word I).familyBase) :
    Q.Valid w := by
  suffices ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (p : I → U),
      (Q.point I).Fine (w.chart p) from
    valid_of_fine fun p => this _ p
  apply GoodSplit.induction_dec
  · intro I _ _ _ p
    obtain ⟨r⟩ := h I
    exact r.fine (hp (p default)) (W.word_unique I).symm
      (Chart.Same.famTransfer (fun A => (hw.unique p default A).symm)
        ((hw.law_letter _).rebase _) (hw.law p)) (hq p)
  · intro I J K _ _ _ _ _ _ _ _ _ ih ik e _ p
    exact (Q.product e).fine (hw.law _) (hw.law _) (hw.law p) (hw.columns p)
      (hw.boxed e p) (ih _) (ik _) (hq p)

end OAI.NumberTheory.BSD.RADCOM.C11
