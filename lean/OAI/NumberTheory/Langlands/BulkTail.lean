module

import OAI.NumberTheory.Langlands.DG.Control
import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.UFPanel
public import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.UltraStable
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Tail criterion for panel bulk -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open DG _root_.CategoryTheory Limits Filter

variable [RoofLaw] [SubLine.PatchAPI.{0}]
variable {σ : Type} [Finite σ] {d : σ → ℕ}

/-- The line probes on a tail generate modulo the marked complexes.
Indeed quotient by a thick subcategory containing both. This quotient
itself gives an object of the probe with pointwise zero on the tail;
by patch detection even its identity must vanish. -/
theorem tail_thick {S : (cpx (Line ℚ d)).Obj → Prop}
    (h : (cpx (Line ℚ d)).triCat.Thick S)
    (k : ∀ X, (spec ℚ d).rel X → S X)
    (e : ∀ᶠ v in atTop, S (corner d v)) :
    ∀ X, S X := by
  let C := cpx (Line ℚ d)
  let F := C.quotient S
  let x := (spec ℚ d).lift F (fun X r => C.quotient_kills S X (k X r))
  obtain ⟨a,b⟩ := eventually_atTop.mp e
  have z (v) (hv : v ∈ Set.Ici a) : IsZero (x.ob (corner d v)) :=
    C.quotient_kills S _ (b _ hv)
  have m : 𝟙 x = 0 := by
    apply (SubLine.Patch.tail a .rfl).ext (X := x) (Y := x)
    · intro i hi j hj
      rw [DGCat.noNeg_shift]
      intro n _
      exact ⟨fun _ _ => (z i hi).eq_of_src _ _⟩
    · exact fun i hi => (z i hi).eq_of_src _ _
  intro X
  apply ((C.quotient_verdier S h).isZero_iff (X:=X)).mp
  exact (vert (C.quot S) X).h.map_isZero ((IsZero.iff_id_eq_zero x).mpr m)

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.BUP

open DG _root_.CategoryTheory Limits Probe Filter

theorem thick_bulk_series
    {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
    [∀ i, Stable (C i)] (s : Series U C) {T : TriCat}
    {F : ∀ i, T ⥤ (C i).triCat} (e : ∀ i, TriCat.Exact (F i)) :
    T.Thick (fun x => s.Bulk (fun i => (F i).obj x)) where
  toStable := stable_bulk_series s e
  retract := by
    rintro X Y r ⟨⟨a,b,h⟩, c,j⟩
    refine ⟨⟨a,b,h.mono fun i p => ?_⟩, c,
      j.mono fun i q => ((s.d i).mass_le_of_retract (r.map (F i))).trans q⟩
    let P := (s.d i).base
    let t := r.map (F i)
    refine ⟨P.high_of_orth fun _ l f => ?_,P.low_of_orth fun _ k f => ?_⟩
    · exact (cancel_epi t.r).mp (by rw [P.orth p.1 l (t.r ≫ f),comp_zero])
    · exact (cancel_mono t.i).mp (by rw [P.orth k p.2 (f ≫ t.i),zero_comp])



variable [RoofLaw] [SubLine.PatchAPI.{0}]

theorem Matches.tail_bulk {I σ : Type} [Finite σ] {U : UFrame I}
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {s : Series U C} {K : BUP U C} (m : K.Matches s)
    {d : σ → ℕ} (x : ∀ i, (Probe.cat ℚ d (C i)).Obj)
    (h : ∀ᶠ v in atTop, K.Bulk (fun i => (x i).ob (corner d v))) :
    (K.panel ℚ d).Bulk x := by
  intro v
  refine m.bulk.mpr ?_
  exact tail_thick
    (thick_bulk_series s (fun i => ((spec ℚ d).under (x i)).exact))
    (fun X r => s.bulk_isZero <| .of_forall fun i => (spec ℚ d).killed (x i) _ r)
    (h.mono fun _ t => m.bulk.mp t)
    (corner d v)

end OAI.NumberTheory.Langlands.BUP
