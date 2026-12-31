module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StageAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SignedGuard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.RegularityTheorem.Regularity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.InvoiceTheorem

/-!
# Stage synthesis
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale
open Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Fixed

/-- External inputs to stage assembly (other than Mirror and Regularity). -/
structure Resources (S : Fixed K) : Prop where
  air {s κ} (T : Point.Transfer (fun _ => S.E) uf.ultra s κ) (U : ℕ → Coef) {I} :
    QBatch I → (S.raw T U).Air I
  test : TestAPI K
  pad : S.P.SplitsPads
  passes (F : Fabric S.E.R (Paint K)) :
    F.BasicWeft → S.bed.OK → F.Covered → F.Passes S.bed (shortRoad K)
  dew (T : Dew S.E) (U : Raw S.P S.b T) :
    U.OK → U.Air DewBatch →
    (∀ n, (U.base n).Alit S.bed) → (∀ n, (U.base n).BasicWeft) →
    (U.F DewBatch).Loom (S.P.hbed DewBatch S.b) (hRoad DewBatch K) ∧
    (U.F DewBatch).Boost (S.P.hbed DewBatch S.b) (hRoad DewBatch K)
  invoice : InvoiceTheorem
  triangles (F : Fabric S.E.R (Paint K)) {k} :
    F.Loupe → F.Polished → F.Loom S.bed (shortRoad K) → F.Boost S.bed (shortRoad K) →
    F.Invoice S.bed (shortRoad K) k →
    (∀ {i j} {p : Seam K} {x y}, i ≠ j → 0 ≤ p → p.Grip x y →
      F.Guard {mark i x, mark j y} (seam i j p)) → F.Triangles

variable {R : Rates K} {S : Fixed K} (g : S.Decorated R) (h : S.Resources)

namespace Decorated

include g

lemma warm_length (U) {d} (n : S.P.Null d) (w : ∀ i, 0 < S.bed.w d i) {I} (ax : d.axes ⊆ I) :
    (S.E.length ((S.stage.F U).W d)).toReal = S.stage.k U I * ∏ i ∈ I, S.bed.w d i := by
  let e := (g.draws U (d := fun _ : Unit => d) (fun _ => n)).equiv ()
  rw [← S.E.length_equiv e]
  change (S.E.length ((S.signed U).W d)).toReal = _
  have z : 0 ≤ ((S.signed U).weight d).vol := RR.Weight.coeff_nn ..
  rw [(g.signed U).length n, ENNReal.toReal_ofReal z, S.weighted_vol]
  have v : Raw.vol S.P S.b d = ∏ i ∈ I, S.bed.w d i / S.b i := by
    unfold Raw.vol
    simp_rw [max_eq_left (w _).le]
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro i hi
    by_contra hx
    apply hi
    change S.bed.w d i / _ = _
    rw [Bed.w, S.bed.shift_of_notMem (mt (@ax i) hx), add_zero]
    exact div_self (S.pos i).ne'
  rw [v, Finset.prod_div_distrib]
  unfold Stage.k
  rw [div_mul_eq_mul_div, ← mul_div_assoc]; rfl

include h

lemma basin (U) : S.P.Basin S.b (S.X U) (Real.log (Nat.card U)) where
  pos := S.pos
  nonneg := (S.weight U).nn
  source := g.source U
  length d nd := by
    have e := (g.signed U).length nd.1
    rw [S.weighted_vol] at e
    exact e
  stone _ nd := (g.signed U).stone nd.1
  air T := h.air T (fun _ => U) dew_qBatch

variable [Mirror K]

lemma stage_vertical : S.stage.spools.Vertical := by
  intro U V W f q inj ex surj
  exact Mirror.vertical (g.basin h U) (g.basin h V) (g.basin h W) (fun d hd =>
    ⟨fun _ hx => S.goes f d hd.1 hx, fun _ hx => S.goes q d hd.1 hx,
      g.vertical f q inj ex surj d hd.1⟩)

variable [RegularityTheorem]

lemma stage_at (U) :
    let F := S.stage.F U
    S.P.Deck S.b F ∧ F.Elite ∧ F.Polished ∧
    F.Invoice S.bed (shortRoad K) (S.stage.k U) ∧ F.Triangles := by
  intro F
  have basin := g.basin h U
  have glint := Mirror.glint basin
  have pol : F.Polished := glint.polished
  have align : F.Aligned S.bed := glint.aligned
  have loupe : F.Loupe := (g.reveals U).loupe
  obtain ⟨elite,basic,grip⟩ :=
    (g.signed U).guards (fun i => (S.pos i).le) h.test h.pad glint
  have loom := RegularityTheorem.loom loupe align (h.passes F basic align.ok align.covered)
  have boost := glint.boost loom fun T =>
    h.dew T _ (basin.dew_ok T) (basin.air T) (fun _ => align.alit) (fun _ => basic)
  have bill : F.Invoice S.bed (shortRoad K) (S.stage.k U) :=
    h.invoice S.pos loom boost
      (fun _ l d => (pol.slot l.finite (loom.reg l) d).toEulerFinite)
      (fun _ n w _ ax => g.warm_length U n w ax)
  have tri := h.triangles F loupe pol loom boost bill grip
  have weft : F.Weft :=
    ⟨basic, fun xy xz yz hp hq hr kp kq _ => tri xy xz yz hp hq hr kp kq,
      fun ne hp _ _ _ => grip ne hp⟩
  exact ⟨⟨weft,loom,boost⟩,elite,pol,bill,tri⟩

theorem bright : S.Bright :=
  let facts := g.stage_at h
  { air := h.air
    ready := {
      pos := S.pos
      rendered := g.rendered
      vertical := g.stage_vertical h
      loom := fun U => (facts U).1.loom
      boost := fun U => (facts U).1.boost
      polished := fun U => (facts U).2.2.1
      invoice := fun U => (facts U).2.2.2.1
      triangles := fun U => (facts U).2.2.2.2
      fast := g.fast
      compensates := g.compensates
      weft := fun U => (facts U).1.toWeft
      elite := fun U => (facts U).2.1
    } }

end Decorated
end Fixed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
