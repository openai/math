module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Letter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Single-letter evaluation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory

open Sing
open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

namespace Bar.Reader
variable {M : Type} [AddCommGroup M]
variable {A B X : TopCat.{0}} {x : X}
variable {S : Reader A X} (s : S.Ends x x)
variable (T : Reader B X)



lemma Ends.beacon_seed (u : Betti A M) :
    S.beacon.B M u = S.seed 1 M (bAtPt s.dot.pt u) := by
  have := s.dot.uniq
  rw [beacon, postB, seed_step, seed_zero]
  congr 1
  exact (congrArg _ (bCnst_bAtPt s.dot.pt u).symm).trans
    (bPull_bCnst (S.p Ar.empty).hom.continuous _)

section Primitive
variable (c : Co X M) (hc : (Co X M).Cycle c)
variable (v : Co B M)
variable (hv : (Co B M).d v = (Sing M).pull T.z c - (Sing M).pull T.a c)

/-- If v is a primitive of the endpoint difference, correct
the letter to a cocycle. -/
def corrected (hc : (Co X M).Cycle c)
    (hv : (Co B M).d v = (Sing M).pull T.z c - (Sing M).pull T.a c) :
    (T.W 1).B M :=
  ((T.W 1).eval (Sing M)).cl
    (T.fillLetter (Sing M) c - T.beacon.eval (Sing M) v) (by
      unfold DG.Cycle
      erw [map_sub, d_fillLetter _ _ _ hc, DG.Hom.d_apply, hv]
      simp)

variable {T}

include s hv in
lemma Link.pull_primitive (L : S.Link T) :
    (Co A M).Cycle ((Sing M).pull L.b v) := by
  unfold DG.Cycle
  erw [DG.Hom.d_apply, hv, map_sub, ← Theory.pull_comp, ← Theory.pull_comp,
    ← L.a, ← L.z, s.eq, sub_self, tw_zero]

lemma Link.corrected (L : S.Link T) (h : L.x = 𝟙 X) :
    (L.w 1).B M (T.corrected c v hc hv) =
      (S.chord s.eq).B M ((Co X M).cl c hc) - S.seed 1 M (atPt (L.b s.dot.pt) v) := by
  have e : S.beacon.B M ((Co A M).cl _ (L.pull_primitive s c v hv)) =
      S.seed 1 M (atPt (L.b s.dot.pt) v) := by
    erw [s.beacon_seed, bAtPt_cl, atPt_pull _ L.b.hom.continuous]
  rw [← e, Reader.corrected]
  erw [Dia.Hom.ev_cl, Dia.Hom.ev_cl, Dia.Hom.ev_cl, ← DG.cl_sub]
  congr 1
  erw [map_sub, L.fillLetter, L.beacon, h, Theory.pull_id]
  rfl

end Primitive

open scoped unitInterval

def string (p : Path x x) : Reader (TopCat.of I) X :=
  std (TopCat.ofHom <| ContinuousMap.const _ x) (TopCat.ofHom p.toContinuousMap)

variable (p : Path x x)

def Ends.tie (t : I) (ht : p t = x) : S.Link (string p) :=
  ⟨TopCat.ofHom (ContinuousMap.const _ t), 𝟙 X, TopCat.ext s.a,
    TopCat.ext (fun a => (s.z a).trans ht.symm)⟩

lemma string_eval (c : Co X M) (hc : (Co X M).Cycle c)
    (v : Co I M)
    (hv : (Co I M).d v = (Sing M).pull (string p).z c - (Sing M).pull (string p).a c) :
    atPt 1 v - atPt 0 v = evalPath (.mk p) c hc := by
  let q := PathQ.mk Path.id
  let f := (string p).z.hom.continuous
  let g := (string p).a.hom.continuous
  calc
    _ = evalPath q _ ((Co I M).cycle_d v) := (evalPath_d q v).symm
    _ = evalPath q _ (((Sing.pull f M).cycle hc).sub ((Sing.pull g M).cycle hc)) :=
      evalPath_congr _ hv
    _ = _ := by
      erw [evalPath_sub q ((Sing.pull f M).cycle hc) ((Sing.pull g M).cycle hc), evalPath_pull q f hc, evalPath_pull q g hc,
        ← evalPath_cast (q.push f) hc p.source.symm p.target.symm]
      change evalPath (.mk p) c hc - evalPath (.refl x) c hc = _
      simp

lemma string_primitive (c : Co X M) (hc : (Co X M).Cycle c) :
    ∃ v : Co I M, (Co I M).d v = (Sing M).pull (string p).z c - (Sing M).pull (string p).a c := by
  have := contractible_I
  let f := (string p).z.hom.continuous
  let g := (string p).a.hom.continuous
  apply (DG.cl_eq_zero (A := Co I M) (((Sing.pull f M).cycle hc).sub
      ((Sing.pull g M).cycle hc))).mp
  apply (bAtPt_bijective (M := M) I (0 : I)).1
  erw [map_zero, bAtPt_cl, map_sub, atPt_pull _ f, atPt_pull _ g]
  exact sub_eq_zero.mpr (congrArg (fun y => atPt y c) p.source)

lemma Ends.evArc_chord (q : PathQ x x) (u : Betti X M) :
    s.evArc 1 M q ((S.chord s.eq).B M u)
      - s.mark 1 M ((S.chord s.eq).B M u) = evalLoop q u := by
  induction q using Path.Homotopic.Quotient.ind with | _ p =>
  obtain ⟨c, hc, rfl⟩ := DG.exists_cl _ u
  obtain ⟨v,hv⟩ := string_primitive p c hc
  rw [evalLoop_cl, ← string_eval p c hc v hv, sub_eq_sub_iff_sub_eq_sub]
  have h := Ends.evArc_plot (string p) (fun _ => rfl)
    (b := (0 : I)) (c := (1 : I)) p.source p.target s s
    (s.tie p _ p.source) (fun _ => rfl) rfl
    (s.tie p _ p.target) (fun _ => rfl) rfl
    (.refl x) (.mk Path.id) ((string p).corrected c v hc hv)
  rw [Link.corrected s c hc v hv (s.tie p _ p.target) rfl,
    Link.corrected s c hc v hv (s.tie p _ p.source) rfl,
    map_sub, map_sub, evArc_seed, evArc_seed, evArc_refl, refl_trans] at h
  exact h

end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
