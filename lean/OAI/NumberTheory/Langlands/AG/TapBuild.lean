module

public import OAI.NumberTheory.Langlands.AG.TapLiftAPI
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.TapPiece
import OAI.NumberTheory.Langlands.AG.HeightGlue
import OAI.NumberTheory.Langlands.AG.ListNorm
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Tap proofs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open VHeight

variable {k : Type} [Field k] [ChartDimAPI k] [ChartedExtra k]

lemma tapLiftAPI : TapLiftAPI k where
  lift hf hx hn hz A _ x h := by
    obtain ⟨U, j, u, w, rfl⟩ := hf.witness hx hz
    obtain ⟨R, S, a, b, φ, -, -, -, ea, z, eq, hinj, hi⟩ := w.piece hn
    obtain ⟨r, e⟩ := Specializes.mem_open h ea.etOpenMap.isOpen_range z
    obtain ⟨y, rfl, -⟩ := A.etale_lift ea x r e
    obtain ⟨s, rfl⟩ := ValEnv.liftIntegralInj hi hinj y
    exact ⟨j.app (b.app s), congrArg (fun f => f.app s) eq⟩

variable {X : Space k} {G : GD X} {t : Parameter G}

omit [ChartedExtra k] in
private lemma special (hx : Charted X) {x : X.Pt} (hs : x ∈ t.sec.zeroSet) :
    ∃ z, x ⤳ z ∧ z ∈ t.sec.zeroSet ∧ IsClosed {z} := by
  obtain ⟨z, hz, hc⟩ := hx.existsClosedLC isClosed_closure.isLocallyClosed
    (Set.singleton_nonempty x).closure
  exact ⟨z, specializes_iff_mem_closure.mpr hz,
    closure_minimal (Set.singleton_subset_iff.mpr hs)
      (t.sec.isClosed_zeroSet (unit_isLine _).isBundle) hz, hc⟩

lemma tapAPI : TapAPI k where
  verdant {X G t h} hx hn hr H := by
    refine ⟨hr, fun x => ?_⟩
    by_cases hs : x ∈ t.sec.zeroSet
    · obtain ⟨z, e, hz, hc⟩ := special hx hs
      obtain ⟨Y, f, hf, hv⟩ := H z hz hc
      obtain ⟨U, j, u, w, rfl⟩ := hf.witness hx hc
      obtain ⟨B, c, hec, ⟨v, rfl⟩, l⟩ := (hv.over j).piece w.domain u
      let g := c ≫ j ≫ f
      have w' : TapWitness g v := w.refine hx hec.charted (ChartedAPI.etale_isIso (𝟙 X))
        hec.etale (Category.comp_id _).symm rfl
      obtain ⟨R, S, a, b, φ, _, _, _, ea, r, eq, hinj, hi⟩ := w'.piece hn
      rw [← ptMap_comp] at e
      refine ⟨_, _, ea, e.mem_open ea.etOpenMap.isOpen_range r, listed_norm hi hinj (hr.pull _) ?_⟩
      change Listed (h.over (Spec.map φ ≫ a))
      rw [← eq]
      exact l.over b
    · let s := t.sec.zeroSetᶜ
      let a := (X.onSet s).ι
      have ho := (t.sec.isClosed_zeroSet (unit_isLine _).isBundle).isOpen_compl
      refine ⟨_, a, (openImm_onSet ho).etale, (range_ptMap_onSet s).symm.subset hs, ?_⟩
      have eq : h.over a = 0 := by
        funext A ⟨u, hu⟩
        refine hr.unit _ hu ?_
        by_contra nu
        have hsp := (t.point_zeroSet (a.app u) (IsLocalRing.closedPoint _)).mpr nu
        rw [← ptMap_point] at hsp
        exact (range_ptMap_onSet s).subset ⟨_, rfl⟩ hsp
      rw [eq]; exact byList_zero.listed
  glue {X G t _ _ _} hx hn hf g hr hc := by
    let := tapLiftAPI (k := k)
    refine regularGlue ?_ g hr hc
    intro A x hu
    obtain ⟨z, s, hz, hc⟩ := special hx
      ((t.point_zeroSet x (IsLocalRing.closedPoint _)).mpr hu)
    obtain ⟨i, hi⟩ := hf z hz hc
    obtain ⟨B, ⟨e⟩, _⟩ := A.extend_algClosed
    refine ⟨B, e, i, hi.lift hx hn hc B _ ?_⟩
    exact le_trans (e.closed x).le s

end OAI.NumberTheory.Langlands.AG
