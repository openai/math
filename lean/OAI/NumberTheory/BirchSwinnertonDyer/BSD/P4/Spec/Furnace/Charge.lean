module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Glaze.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame

/-!
# Price of arch heating on interval coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace
open _root_.CategoryTheory CategoryTheory P2 P3.Raw Pin Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Blush
open BSDSpec Ports Thermo

variable {I : Type} {C : Context} {u : I → ℝ}

lemma indexed {J : Type} [Finite J] {X Y : I → Log.Raw C.R.A}
    {f : ∀ i, J → (X i ⟶ Y i)}
    (j : I → J) (h : ∀ a, C.tame.GoodMap u (fun i => f i a)) :
    C.tame.GoodMap u (fun i => f i (j i)) := by
  apply TameSys.GoodMap.locally
  refine ⟨_,inferInstance,j,fun r a e => ?_⟩
  exact ((h a).reindex r).congr (fun i => by rw [e])

section Raw
variable (D : Sheet C) (a : Wheel C (.laur arch)) (A : Primary)
  {E : I → Sheet C} {k l : I → ℤ} {r : I → ℝ}
  (hr : Lin u r) (mk : Moderate u (fun i => k i)) (ml : Moderate u (fun i => l i))

include hr mk ml

lemma rake_cost {g : ∀ i, (source D a).B (k i) (l i) ⟶ (E i).lamp}
    (hg : C.tame.GoodMap u g) (j : I → A.obj.ι) :
    C.tame.GoodMap u (fun i => rake D (E i) a A (r i) (k i) (l i) (g i) (j i)) := by
  apply indexed j
  intro q
  have hx := Ribbon.Ctrl.const u (D.valid a.valid)
  exact ((hx.betaRow_tame A hr q).here.app mk ml mk ml _ _).comp hg

lemma start_cost {f : ∀ i, (E i).lamp ⟶ (source D a).B (k i) (l i)}
    (hf : C.tame.GoodMap u f)
    (len : Poly u (fun i => max ((l i : ℝ) - k i) 0 / Real.exp (r i))) (j : I → A.obj.ι) :
    C.tame.GoodMap u (fun i => start D (E i) a A (r i) (k i) (l i) (f i) (j i)) := by
  apply indexed j
  intro q
  have hx := Ribbon.Ctrl.const u (D.valid a.valid)
  exact hf.comp (hx.betaCol_short A hr q mk ml len)

structure Ticket (A : Primary) (k l : I → ℤ) where
  i : I
  j : A.obj.ι
  t : ℤ
  ok : t ∈ Set.Ico (k i) (l i)

omit hr in
lemma ticket : Moderate (fun w : Ticket A k l => u w.i) (fun w => w.t) := by
  refine ((mk.neg.max ml).comp Ticket.i).of_le' (fun w => ?_)
  exact abs_le'.mpr ⟨(Int.cast_le.mpr w.ok.2.le).trans le_sup_right,
    (neg_le_neg (Int.cast_le.mpr w.ok.1)).trans le_sup_left⟩

variable [∀ a b : Log.Raw C.R.A, TopologicalSpace (a ⟶ b)] [IsTopCat (Log.Raw C.R.A)]

variable {c : ∀ i, (target D a A (r i)).Coords}
  (hc : Band.Coords.Tame C.tame u c)
  (fast : Box.Fast (.basic u) (fun i => (E i).rect))

include hc fast

lemma row {g : ∀ i, (source D a).B (k i) (l i) ⟶ (E i).lamp}
    (hg : C.tame.GoodMap u g) :
    ∃ q, ∀ i j t, t ∈ Set.Ico (k i) (l i) →
      Soft q (u i) (Glaze.row (E i) (c i) (k i) (l i)
        (rake D (E i) a A (r i) (k i) (l i) (g i)) j t) := by
  let s := fun w : Ticket A k l => w.i
  have r := rake_cost D a A (hr.comp s) (mk.comp s) (ml.comp s)
    (hg.reindex s) Ticket.j
  have m := ticket A mk ml
  have p := ((hc.reindex s).proj (mk.comp s) (ml.comp s)).get
    (fun _ => ()) Ticket.t (.const _ (0:ℤ)) m
  obtain ⟨q,h⟩ := back_price (fast.comp s) (p.comp r)
  exact ⟨q,fun i j t ht => h ⟨i,j,t,ht⟩⟩

lemma column {f : ∀ i, (E i).lamp ⟶ (source D a).B (k i) (l i)}
    (hf : C.tame.GoodMap u f)
    (len : Poly u (fun i => max ((l i : ℝ) - k i) 0 / Real.exp (r i))) :
    ∃ q, ∀ i j t, t ∈ Set.Ico (k i) (l i) →
      Soft q (u i) (Glaze.column (E i) (c i) (k i) (l i)
        (start D (E i) a A (r i) (k i) (l i) (f i)) j t) := by
  let s := fun w : Ticket A k l => w.i
  have r := start_cost D a A (hr.comp s) (mk.comp s) (ml.comp s)
    (hf.reindex s) (len.comp s) Ticket.j
  have m := ticket A mk ml
  have p := ((hc.reindex s).incl (mk.comp s) (ml.comp s)).get
    Ticket.t (fun _ => ()) m (.const _ (0:ℤ))
  obtain ⟨q,h⟩ := stroke_price (fast.comp s) (r.comp p)
  exact ⟨q,fun i j t ht => h ⟨i,j,t,ht⟩⟩

end Raw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace
