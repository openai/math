module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalCentral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCoreInst
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
public import OAI.NumberTheory.Langlands.Nocturne

/-! # Reversal on local torsion as a reflection for window tensors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)

/-- Local anti-equivalence at corresponding places. -/
@[instance_reducible] def flipT : AF v.Tors w.Tors.op where
  obj X := Ac.Obj.op ⟨r.tor (v.forget X),(h.local_tor _).mpr (v.forget_local X)⟩
  map f := by exact r.tmap (v.forget.map f)
  map_aid X := r.tmap_aid (X := v.forget X)
  map_seq f g := r.tmap_seq (v.forget.map f) (v.forget.map g)
  map_add f g := r.tmap_add (v.forget.map f) (v.forget.map g)


theorem flipT_equiv : h.flipT.IsEquiv where
  full {X Y} := r.tmap_surjective (X := v.forget X) (Y := v.forget Y)
  faithful {X Y} := r.tmap_injective (X := v.forget X) (Y := v.forget Y)
  essSurj Y := by
    let X := (h.symm.flipT Y.unop).unop
    have e : IsoA Y.unop (h.flipT X).unop := w.torsSub.liftIso (r.symm.torBounce (w.forget Y.unop))
    exact ⟨X,⟨e.op⟩⟩


section
variable [v.Central] [w.Central]

/-- Respect of depth parameters by reversal. -/
def Agrees : Prop :=
  ∀ (X : R.C) [IsTorsion X] (hx : v.IsLocal X) (a : ℝ) (_ : 0 ≤ a),
    r.tmap (v.param a hx) = w.param a ((h.local_tor _).mpr hx)

theorem Agrees.symm {h : r.Reflects v w} (p : h.Agrees) : h.symm.Agrees := by
  intro Y _ hy a ha
  apply r.tmap_injective
  rw [p _ _ _ ha]
  apply (r.symm.torBounce Y).hom_epic.cancel.mp
  exact (r.symm.torBounce_nat (w.param a hy)).symm.trans (w.param_nat _ _ _ _)

end

section
variable [w.Central]

theorem agrees_pull : letI := h.pullCentral; h.Agrees := by
  let := h.pullCentral
  intro X _ hx a ha
  have k {t u} (e : t + u = 0) :
      (w.triv u ((h.local_tor _).mpr hx)).hom ≫ₐ r.tmap (v.triv t hx).hom =
        (h.torShiftIso e X).hom := h.pullTriv_hom hx e
  -- v.triv0 ; param = v.trans ; v.triv a.
  -- Goal precomp w.triv (-a), post r.tmap v.triv0
  apply (r.monic_tmap.mpr (v.triv 0 hx).hom_epic).cancel.mp
  apply (w.triv (-a) ((h.local_tor _).mpr hx)).hom_epic.cancel.mp
  rw [← tmap_seq, v.triv_param (zero_add a) ha, tmap_seq, raₐ% (k (add_neg_cancel a)),
    raₐ% (w.triv_param (neg_add_cancel a) ha), k (zero_add _),
    h.torShiftIso_trans X _ (add_neg_cancel a) ha]

end

theorem exists_agrees [v.Central] : ∃ _ : w.Central, h.Agrees :=
  letI := h.symm.pullCentral
  ⟨this, h.symm.agrees_pull.symm⟩

theorem reflection [v.Central] [w.Central] [EvalSimplex] (p : h.Agrees) :
    Nightfall.Reflection h.flipT where
  toIsEquiv := h.flipT_equiv
  tau_rel X t := p (v.forget X) (v.forget_local X) _ (le_max_right t 0)
  mates e := ⟨(h.eval e).asLocal, fun X => (h.eval_len e (v.forget X)).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
