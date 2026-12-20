module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Euler
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Index
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec

/-! # Deep volume calculation -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Family

open Depth

attribute [local instance] depth_sep

variable {p : ℕ} [Fact p.Prime] {d j : ℕ}
    (f : Family (Line.win p)) (b : f.A.TanBasis (Fin d))

lemma base_cost (v) :
    Cost ((Line.B p).localVolume f.N.G (Line.endpt p v))
      (level f.N.G (ar p v).s 1) (mulLevel 1) := by
  let w := Line.endpt p v
  let e := Line.completeEquiv p v
  let φ := w.cres.comp e.symm.toRingHom
  refine cost_base φ (w.cres_surjective.comp e.symm.surjective) (t := w.pt) ?_
  change (Line.seriesPt p v).map _ = _
  rw [← Line.completeEquiv_pt,Scheme.pt.map_map]
  have : φ.comp e.toRingHom = w.cres :=
    RingHom.ext fun x => congrArg w.cres (e.symm_apply_apply x)
  rw [← RingHom.comp_assoc,this,w.cres_completion]
  rfl

variable [Neron]

lemma along_ar (v) : Bijective (f.along (ar p v)) := by
  refine (f.aU.pt (ar p v).comm).symm.bijective.comp ?_
  exact Neron.dvr _ f.isDual.left f.N (Line.endpt p v) _
    (by
      rw [← Ideal.map_map, ← Base.V.completion_maximal]
      exact IsLocalRing.map_maximalIdeal_of_surjective _ (Line.completeEquiv p v).surjective)
    (Line.completeEquiv_pt p v) rfl

lemma ar_volume (v) (hj : 3*f.slack b v < j) :
    ((f.deep b j).ar v).index ≠ 0 ∧
    Finite (Both.Q f b v j) ∧
    (((f.deep b j).ar v).index : ℚ) =
      (Line.B p).localVolume f.N.G (Line.endpt p v) * Nat.card (Both.Q f b v j) := by
  obtain ⟨c,hn⟩ := Cost.cell (f.slack_spec b v).1 hj (f.base_cost v)
  have e : ((f.deep b j).ar v).index = _ :=
    AddSubgroup.index_map_of_bijective (f.along_ar v) _
  rw [e]
  refine ⟨hn,?_,c⟩
  have nz := mul_ne_zero_iff.mp ((ne_of_eq_of_ne c.symm) (Nat.cast_ne_zero.mpr hn))
  exact Nat.finite_of_card_ne_zero (Nat.cast_ne_zero.mp nz.2)

lemma deep_volume :
    ∀ᶠ j in atTop, Finite (f.deep b j).Q ∧
      (Nat.card (f.deep b j).Q : ℚ) =
        (Line.B p).volume f.N.G (Line.ends p) * (p : ℚ) ^ ((2*j - 1) * d) := by
  filter_upwards [eventually_all.mpr (fun v => eventually_gt_atTop (3*f.slack b v))] with j hj
  have loc v := f.ar_volume b v (hj v)
  rw [Sel.Condition.Q, Nat.card_pi]
  constructor
  · have (v : Bool) : Finite (f.A.pt (Sel.tip p v) ⧸ (f.deep b j).ar v) := Nat.finite_of_card_ne_zero (loc v).1
    infer_instance
  · rw [Base.volume, mul_right_comm, Both.lie_euler f b (by have := hj false; omega)
      (fun v => by have := hj v; omega) (fun v => (loc v).2.1)]
    change (↑(∏ v, ((f.deep b j).ar v).index) : ℚ) = _
    simp only [Line.ends,Finset.prod_map,Embedding.coeFn_mk,Fintype.prod_bool,Nat.cast_mul,
      (loc true).2.2,(loc false).2.2]
    ac_rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
