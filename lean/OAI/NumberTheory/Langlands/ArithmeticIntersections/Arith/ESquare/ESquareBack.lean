module

public import OAI.NumberTheory.Langlands.ESquare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
public import OAI.NumberTheory.Langlands.Stalks.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimIsometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.FactorDenseIso

/-!
# A germ return needs only coherent comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Stalks Filter

variable {I : Type} {l : Filter I} {R S T : Arith}


namespace ESquare

variable [CountableInterFilter l] [IsDense R] [Trimmed R]

theorem liftTI {g k : TFun R.G (Fixed l S.G)}
    (hg : Isometric g.toAF) (hk : Isometric k.toAF)
    (j : TI (R.ηT.seq g) (R.ηT.seq k)) :
    ∃ d : TI g k, ∀ X, d.app (R.η X) = j.app X := by
  apply (Trimmed.subquotDense R).exists_tensor_iso hg.exact hk.exact j
  intro X p
  induction p using (R.dense_range_sub X).induction_on with
  | hp => exact hg.closed_eq hk _
  | ih p =>
    rw [← R.exact.seq_sub, ← R.exact.seq_sub]
    exact j.push_sub p

theorem backTI {m : Map R S} (e : ESquare l S R)
    (j : TI (m.cT.seq e.c) (constant l R.C)) :
    ∃ k : TI (m.gT.seq e.g) (constant l R.G), ∀ X,
      (e.fiber.app _).hom ≫ₐ e.g.map (m.fiber.app X).hom ≫ₐ (k.app _).hom =
        (eFiber l R).map (j.app X).hom := by
  have hg : Isometric (m.gT.seq e.g).toAF := {
    exact := by intro _ _ _ _ _ h; exact e.exactG (m.exactG h)
    length P := (e.rank _).mono fun _ a => a.trans (m.rank_eq P)
  }
  have hk : Isometric (constant l R.G).toAF := {
    exact := exact_point fun _ => by intro _ _ _ _ _ h; exact h
    length _ := .of_forall fun _ => rfl
  }

  obtain ⟨k,h⟩ := liftTI hg hk <|
    (e.cell m).symm.trans <| (j.post (eFiber l R)).trans (constTI l R.ηT)
  refine ⟨k,fun X => ?_⟩
  rw [h, ← Mor.seq_assoc, ← cell_app]
  simp [constTI]

theorem returned {m : Map R S} (e : ESquare l S R)
    (j : TI (m.cT.seq e.c) (constant l R.C)) : Nonempty (ERet l m) :=
  let ⟨k,h⟩ := e.backTI j
  ⟨e.ret j k h⟩

abbrev wide (l : Filter I) (s : Map S T) : TFun (Fixed l S.G) (Fixed l T.G) :=
  Stalks.map fun _ => s.gT

omit [CountableInterFilter l] in
theorem exact_wide (s : Map S T) : (wide l s).Exact :=
  exact_map fun _ => s.exactG

theorem narrow [TensorFactorAPI.{0}] [Coherent S] {s : Map S T}
    {g : TFun R.G (Fixed l T.G)} (hg : Isometric g.toAF)
    {H : TFun R.C (Fixed l S.G)} (hH : H.Exact)
    (j : TI (H.seq (wide l s)) (R.ηT.seq g)) :
    ∃ k : TFun R.G (Fixed l S.G), Isometric k.toAF ∧ Nonempty (TI H (R.ηT.seq k)) := by
  have lift {X} (p : Sb (R.η X)) :
      ∃ u, (j.app X).hom.push ((wide l s).sub u) = g.sub p := by
    have h : (j.app X).inv.push (g.sub p) ∈ Set.range (wide l s).sub := by
      induction p using (R.dense_range_sub X).induction_on with
      | hp =>
        exact hg.closed_lift (fun _ => s.exactG)
          (fun _ X => (Trim.sub_isometry s X).isClosedEmbedding.isClosed_range) _
      | ih p =>
        refine ⟨H.sub p, ?_⟩
        rw [← hH.seq_sub, ← R.exact.seq_sub]
        exact (j.symm.push_sub p).symm
    obtain ⟨u, hu⟩ := h
    exact ⟨u, by rw [hu, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]⟩

  obtain ⟨k,a,b,hk,_⟩ := TensorFactorAPI.factor
    (Trimmed.subquotDense R) hg.exact (exact_wide s)
    (Stalks.faithful fun _ => s.faithfulG) j lift
  refine ⟨k,⟨hk,fun P => ?_⟩,⟨a⟩⟩
  filter_upwards [hg.length P, iso_ae (b.app P)] with i h ⟨e⟩
  exact (s.rank_eq _).symm.trans (((len T.G).iso e).trans h)

end ESquare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
