module

public import OAI.NumberTheory.Langlands.ED.PencilPath
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Shuttle

Pencil SES paths let us descend generic natural transformations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

variable {C D E : Ac} [Abel D] [Abel E] {j : AF C D} {k : AF C E}

/-- If an arrow becomes right-divisible generically by an SES inclusion,
it is right-divisible already. -/
lemma drop (hj : j.Faithful) (hk : k.Faithful) (full : k.Full)
    {W X Y Z : C} {i : Mor X Y} {p : Mor Y Z}
    (a : ShortExactA (j.map i) (j.map p)) (b : ShortExactA (k.map i) (k.map p))
    {u : Mor (j W) (j X)} {h : Mor W Y} (e : u ≫ₐ j.map i = j.map h) :
    ∃ f, j.map f = u := by
  have hz : h ≫ₐ p = 0 := hj (by rw [j.map_seq, ← e, Mor.seq_assoc, a.exact.seq_eq_zero]; simp)
  obtain ⟨f, hf⟩ := full (b.exact.lift b.monic (k.map h)
    (by rw [← k.map_seq, hz, k.map_zero]))
  have r : f ≫ₐ i = h := hk (by rw [k.map_seq, hf]; simp)
  exact ⟨f, a.monic.cancel.mp (by rw [← j.map_seq, r, e])⟩

lemma climb (hj : j.Faithful) (hk : k.Faithful) (full : k.Full)
    {W X Y Z : C} {i : Mor X Y} {p : Mor Y Z}
    (a : ShortExactA (j.map i) (j.map p)) (b : ShortExactA (k.map i) (k.map p))
    {u : Mor (j Z) (j W)} {h : Mor Y W} (e : j.map p ≫ₐ u = j.map h) :
    ∃ f, j.map f = u := by
  have hz : i ≫ₐ h = 0 := hj (by rw [j.map_seq, ← e, ← Mor.seq_assoc, a.exact.seq_eq_zero]; simp)
  obtain ⟨f, hf⟩ := full (b.exact.desc b.epic (k.map h)
    (by rw [← k.map_seq, hz, k.map_zero]))
  have r : p ≫ₐ f = h := hk (by rw [k.map_seq, hf]; simp)
  exact ⟨f, a.epic.cancel.mp (by rw [← j.map_seq, r, e])⟩

variable {d : Type} [Fintype d]

lemma paths (P : Width d → Prop)
    (step : ∀ W x, P (W + twice x) → P W ∧ P (W + twice x + twice x))
    (start : P 0) (V) : P V := by
  classical
  have h := Width.positive_one (d := d)
  obtain ⟨q, h0, hV⟩ := ((h.eventually_smul_sub 0).and (h.eventually_smul_sub V)).exists
  refine Upper.univ.path_down trivial hV.nonneg P (fun W _ x _ _ e => (step W x e).1)
    (Upper.univ.path_induction trivial h0.nonneg P ?_ start)
  intro W _ x _ _ e
  specialize step (W - twice x) x
  rw [sub_add_cancel] at step
  exact (step e).2

variable [Division]
open Division (sqS sqT)

/-- Exactness of the pencil sequence after realization. -/
def Runs (A : Diagram d C) (j : AF C D) : Prop :=
  ∀ W x, ShortExactA
    (j.map (bip.lift (A.map (sqS W x)) (A.map (sqT W x))))
    (j.map (bip.desc (-A.map (sqT (W + twice x) x)) (A.map (sqS (W + twice x) x))))

/-- A generic natural transformation between pencils descends precisely
when the arrow at 0 descends. -/
lemma descend (hj : j.Faithful) (hk : k.Faithful) (full : k.Full)
    {A B : Diagram d C}
    (ja : Runs A j) (jb : Runs B j)
    (ka : Runs A k) (kb : Runs B k)
    {u : ∀ W, Mor (j (A W)) (j (B W))}
    (hu : (A.post j).Natural (B.post j) Set.univ u)
    {f} (hf : j.map f = u 0) :
    ∃ v, A.Natural B Set.univ v ∧ v 0 = f ∧ ∀ W, j.map (v W) = u W := by
  suffices ∀ W, ∃ g, j.map g = u W by
    choose v hv using this
    refine ⟨v, ?_, hj ((hv 0).trans hf.symm), hv⟩
    intro W V _ _ a
    apply hj
    rw [j.map_seq, j.map_seq, hv, hv]
    exact hu trivial trivial a
  refine paths _ ?_ ⟨f, hf⟩
  rintro W x ⟨g, hg⟩
  have e {W V} (a : Division.Arrow W V) :
      j.map (A.map a) ≫ₐ u V = u W ≫ₐ j.map (B.map a) := hu trivial trivial a
  constructor
  · refine drop hj hk full (jb W x) (kb W x) (h :=
      bip.lift (A.map (sqS W x) ≫ₐ g) (A.map (sqT W x) ≫ₐ g)) ?_
    apply (j.bipIso _ _).hom_monic.cancel.mp
    rw [Mor.seq_assoc, j.bipIso_lift, j.bipIso_lift, bip.seq_lift, j.map_seq, j.map_seq,
      hg, e, e]
  · let V := W + twice x
    refine climb hj hk full (ja W x) (ka W x) (h :=
      bip.desc (-(g ≫ₐ B.map (sqT V x))) (g ≫ₐ B.map (sqS V x))) ?_
    apply (j.bipIso _ _).inv_epic.cancel.mp
    rw [← Mor.seq_assoc, j.bipIso_desc, j.bipIso_desc, bip.desc_seq,
      j.map_neg, j.map_neg, Mor.neg_seq, j.map_seq, j.map_seq, hg, e, e]

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
