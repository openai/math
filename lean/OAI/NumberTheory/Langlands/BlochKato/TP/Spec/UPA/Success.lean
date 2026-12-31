module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Trial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Profiles
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Experiment.Pay
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Measured
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Calibration
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# Success of finite trials by price comparison
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

private theorem funds (E : Point) {X σ : Type} [Fintype σ] [AddCommGroup X] [Module E.R X]
    (H L : σ → AddSubgroup X)
    (hs : ∀ i, E.Stable (H i : Set X)) (ls : ∀ i, E.Stable (L i : Set X)) :
    (∑ i, E.size (H i)) + (∑ i, E.size (L i)) ≤
      E.h {y : σ → X × X | ∀ i, (y i).1 ∈ H i ∧ (y i).2 ∈ L i} {0} := by
  let A (i) := (hs i).submodule (H i).zero_mem (fun _ hx _ hy => (H i).sub_mem hx hy)
  let B (i) := (ls i).submodule (L i).zero_mem (fun _ hx _ hy => (L i).sub_mem hx hy)
  refine le_trans (b := E.length (∀ i, A i × B i)) ?_ ?_
  · rw [E.length_pi]
    simp only [E.length_prod,E.length_submodule,Finset.sum_add_distrib]
    exact le_rfl
  let f (y : ∀ i, A i × B i) (i : σ) : X × X := ((y i).1, (y i).2)
  have eq : E.Equivar f := fun _ _ => rfl
  refine le_trans ?_ (eq.h_preimage_le _ _)
  apply E.h_mono
  · exact fun y _ i => ⟨(y i).1.prop,(y i).2.prop⟩
  · intro y hy
    change f y = 0 at hy
    exact funext fun i => Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun hy i)))
      (Subtype.ext (congrArg Prod.snd (congrFun hy i)))

open Experiment

variable {ι T : Type} [Fintype ι] {b : T → Plain ι} {eqs : Set (Word T)}

private theorem packet_price (O : Pre b eqs) (P : Rect ι) :
    O.E.size (packet O P) = ENNReal.ofReal P.mass :=
  (O.price_plain P.band P.pos P.box).trans (congrArg _ (mul_comm _ _))

variable [Nonempty ι]

private theorem low_price (O : Pre b eqs) (hc : O.M.B.Closed) (w : Window) (k : Kind ι True) :
    O.E.Stable (auxiliary O.M.B w k : Set O.X) ∧
    O.E.size (auxiliary O.M.B w k) ≠ ⊤ ∧
    O.E.size (target O.M.B w k) ≤ O.E.size (auxiliary O.M.B w k) := by
  cases k with
  | rect =>
    have sub := O.E.stable_submodule (⊥ : Submodule O.E.R O.X)
    exact ⟨sub,(sub.h_subset (fun _ h => h)).trans_ne ENNReal.zero_ne_top,le_rfl⟩
  | bit _ v =>
    have := O.finiteLength_plain
    have := O.resonates
    have pos : w.low.Pos := w.apos
    have t := O.M.B.ribbon_tidy O.E pos v.q w.slack
    refine ⟨t.compact.stable,t.finite,?_⟩
    have h := (O.radial_plain hc).calibrated.size_ribbon (O.M.B.measured O.E)
      hc pos (show 0 < 1+1 by decide) v.q w.slack
    rw [Band.stretch_add _ _ _ one_pos one_pos,Band.stretch_one,add_smul,one_smul] at h
    exact h.le

private theorem high_price (O : Pre b eqs) (hc : O.M.B.Closed)
    {P : Rect ι} (r : Root P) :
    O.E.size (O.M.B.wire r.I r.p) = ENNReal.ofReal P.mass := by
  rw [← packet_price O,packet,← r.band,← r.box]
  exact ((O.radial_plain hc).calibrated r.pos r.p r.n r.hn).symm

private theorem gains {O : Pre b eqs} {D : Test ι T True}
    {J : Finset (Request T D.s.index)} (p : Experiment O D J) :
    ∃ t : Trial O.M D J, t.u = p.u := by
  have := O.finiteLength_plain
  have ls := low_price O p.closed p.toWindow
  have hs (i) : O.E.Stable (p.high i : Set O.X) :=
    (O.M.B.wire_compact O.E _ _).stable
  apply p.play
  · intro m y h i
    exact ⟨hs i m (h i).1,(ls _).1 m (h i).2⟩
  refine lt_of_lt_of_le ?_ (funds O.E p.high p.lowAux hs (fun i => (ls _).1))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have fin : (∑ i, O.E.size (p.lowAux i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => (ls _).2.1
  refine lt_of_le_of_lt (add_le_add le_rfl (show _ ≤ ∑ i, O.E.size (p.lowAux i) from
    Finset.sum_le_sum fun _ _ => (ls _).2.2)) ?_
  refine (ENNReal.add_lt_add_iff_right fin).mpr ?_
  change (∑ r, O.E.size (packet O (p.gapRect r))) +
    (∑ j, O.E.size (packet O (p.goalRect j))) < _
  simp only [packet_price,high,high_price O p.closed,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Rect.mass_nonneg _),
    ← ENNReal.ofReal_add (Finset.sum_nonneg (fun _ _ => Rect.mass_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Rect.mass_nonneg _))]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (add_nonneg (Finset.sum_nonneg (fun _ _ => Rect.mass_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Rect.mass_nonneg _)))).mpr p.lt

/-- Finite trial requirements can all be met. -/
public theorem success (O : Output (Frame.plain ι) b eqs False)
    (closed : O.M.B.Closed) (D : Test ι T True) : Success O.M D := by
  intro J u₀ pos
  obtain ⟨p,hp⟩ := plan b D J pos
  obtain ⟨t,e⟩ := gains (O := O) ⟨p,closed⟩
  exact ⟨t,e.le.trans hp⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
