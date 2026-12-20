module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.PairExact
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Spool
import OAI.NumberTheory.BSD.RADCOM.C05.Post.Matrix
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Site

/-!
# Combining one-lane matrices into the tape

This finishes our presentation of record grading using PP matrices.
-/

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical


namespace Layout

open Finset

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

variable {L : Layout R} [C.Tensor] [C.Length] [C.Linear KB] [W.Good]
  [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Ranked] [C.PureRects] [C.Compatible KB] [T.BasicLaws] [HMat.RegionTheory]

/-- One kept lane: pair-products give slices with the required endpoints. -/
private theorem one (h : L.Ready W) {r : Record (Pos R)}
    {σ} (hs : keeps r σ) {A B : C.Ob} {c : C.Arr} (hc : c :ₒ A ⟶ B) :
    ∃ u v,
      Mat W L.axes ((L.plot W).midst r σ A).single (plain B).single u ∧
      Mat W L.axes ((L.plot W).midst r σ A).single ((L.plot W).lane r σ A).single v ∧
      ∀ w, 2 < w → ∃ s : C.Slice,
        s.Valid ∧ s.host = (L.test W w).Z ∧
        s.hi = (L.test W w).siteHi (matchOf σ) r ∧
        s.lo = (L.test W w).siteLo (matchOf σ) r ∧
        (L.plot W).sample w (((L.plot W).midst r σ A).X W) = A * s.mid ∧
        (L.plot W).sample w (((L.plot W).lane r σ A).X W) = A * s.obj ∧
        (L.plot W).sample w u = c * s.i ∧
        (L.plot W).sample w v = A.id * s.p := by
  obtain ⟨u, hu, vu⟩ := h.inward (σ := σ) hc (minus r)
  obtain ⟨v, hv, vv⟩ := h.outward σ (minus r) (plus r) A
  refine ⟨u, v, hu, hv, fun w hw => ?_⟩
  obtain ⟨f, hf, fl, fu⟩ := vu w
  obtain ⟨g, hg, gl, gv⟩ := vv w
  have hf' : (L.weave W σ w (minus r) noneHere).Hom
      ((L.test W w).V.paired (matchOf σ)) f := by
    rw [paired]; exact hf
  obtain ⟨mono, epi, hi, lo⟩ := (h.test w).assemble_wing (l := r.l)
    (h.cells ..).good (h.cells ..).good hf' hg (fun i => by
      rw [fl, gl]
      have ok := (h.matched σ i).slice_valid hw (minus r i)
      have e := h.slice_endpoints (i := i) (j := matchOf σ i) rfl w (hs.2 i)
      exact ⟨ok.mono, ok.epi, e.2, e.1⟩)
  refine ⟨⟨_, _, _, f univ, g univ⟩, ⟨hf.typed univ, hg.typed univ, mono, epi⟩,
    L.weave_start W σ w, ?_, ?_, L.sample_lane .., L.sample_lane .., fu, gv⟩
  · rw [Test.siteHi, ite_eq_left hs.1]; exact hi
  · rw [Test.siteLo, ite_eq_left hs.1]; exact lo

/-- Choose one-lane matrices and assemble by columns. -/
public theorem Ready.taped (h : L.Ready W) {Λ : Type} [Fintype Λ]
    (X : C.Stack Λ) (π : Λ → Equiv.Perm (Fin R)) :
    ∃ a : Tape (L.plot W) W X π, a.Valid := by
  let M := L.plot W
  let mid := M.intermediate X π
  let goal := M.carrier X π
  let host := (plain X.total).single
  have hh : host.Valid W L.axes :=
    Carrier.valid_single.mpr (Lane.valid_iff.mpr (.zero h.has))
  have mm (r) : (mid r).Valid W L.axes :=
    ⟨fun s => (h.lane ..).support, h.has⟩
  choose u v hu hv e using fun r (s : {s // lanes π r s}) =>
    one h (show keeps r (π s) from s.property) (X.inc_on s)
  let a : Tape M W X π :=
    { u := fun r t F A => ((mid r).stack W t F A).desc (host.X W t F A)
        (fun s => u r s t F A)
      v := fun r t F A => ((mid r).stack W t F A).diag ((goal r).stack W t F A)
        (fun s => v r s t F A) }
  have mu (r) : Mat W L.axes (mid r) host (a.u r) :=
    Mat.desc (mm r) hh (hu r)
  have mv (r) : Mat W L.axes (mid r) (goal r) (a.v r) :=
    Mat.diag h.has (hv r)
  refine ⟨a, mu, mv, ?_⟩
  intro w hw
  have pt : W.Test L.axes L.axes ∅ (M.center w) :=
    .empty ⟨h.has, le_rfl⟩ (Kinds.Valid.diagId.real_smul _)
  have t := h.test w
  have host_eq : X.total * ((L.plot W).test w).Z = M.sample w (host.X W) := by
    change _ * (L.test W w).Z = M.sample w ((plain X.total).X W)
    rw [L.host, Plot.sample, Plot.sample, Lane.X_eq, union_empty]
    dsimp only [plain]
    rw [zero_add]
  have off (r s) (hs : ¬lanes π r s) :
      (L.test W w).siteHi (matchOf (π s)) r = ⊥ := by
    by_cases hf : r.Fits (matchOf (π s))
    · have hz : ¬∀ i, r.l i ≠ 0 := fun nz => hs ⟨hf, nz⟩
      push Not at hz
      exact t.siteHi_dummy (fun _ => rfl) (.inl hz)
    rw [Test.siteHi, ite_eq_right hf]
  refine ⟨t, fun r => ?_, fun r => (mv r).on pt, fun r s => ?_, off, fun r s hs =>
    bot_unique ((t.siteLo_le _ r).trans_eq (off r s hs))⟩
  · rw [host_eq]; exact (mu r).on pt
  · obtain ⟨p, valid, host_p, hi, lo, mid_p, obj_p, up, vp⟩ := e r s w hw
    refine ⟨p, valid, host_p, hi, lo, mid_p, obj_p, ?_, ?_⟩
    · rw [← up]
      exact Stack.desc_inc _ (fun i => (hu r i).on pt) s
    · rw [← vp]
      exact Stack.diag_inc _ _ (fun i => (hv r i).on pt) s

end Layout
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
