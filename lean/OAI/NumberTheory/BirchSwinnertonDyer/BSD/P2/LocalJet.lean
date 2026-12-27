module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CountRun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Asymptotic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Run.RunAPI

/-!
# Literal Laurent jets

Taylor matrices are here localized using `localize` on coefficients
lying in the chosen number field. Given widths represent the number
of coefficients on scale k. The kernel subspaces give exact jets in
Laurent space. The images of those Laurent subobjects in any duration
are given exactly by readings of arrays taking values in the literal
kernels. No assertion is being made that arbitrary intersections of these
images are obtained by taking literal intersections.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P3.Jets
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Module

namespace Count
variable (F : Level) (z : Place F)
variable {I J : Type} [Fintype I] (M : Matrix J I Qbar)

theorem mulVec_localize (hm : ∀ i j, M i j ∈ F.toIntermediateField) (x : I → Qbar) :
    (M.map (localize F z)).mulVec (fun i => localize F z (x i)) =
      fun j => localize F z (M.mulVec x j) := by
  ext; simp [Matrix.mulVec, dotProduct, localize_mul F z (hm _ _)]

theorem rank_localize [Fintype J] (hm : ∀ i j, M i j ∈ F.toIntermediateField) :
    (M.map (localize F z)).rank = M.rank := by
  let A : Matrix J I F := .of fun i j => ⟨_,hm i j⟩
  have e : M.map (localize F z) = A.map (algebraMap F z.Completion) := by
    ext i j; exact localize_coe F z (A i j)
  rw [e, BSD.Linear.rank_map]
  exact (BSD.Linear.rank_map A (algebraMap F Qbar)).symm

end Count

namespace Canvas

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (P : ι → Pencil) (a : ι → ℚ)

section Matrix
variable (F : Level) (z : Place F) (i : ι) (b : (P i).Point)

omit [Fintype ι] in
theorem matrix_mem (hb : (P i).GoodPoint b F) (n u m j k) :
    matrix P a i b n u m j k ∈ F.toIntermediateField := by
  rcases matrix_entry P a i b n u m j k with e|e
  · rw [e]; exact zero_mem _
  · rw [e]; exact hb.term _ _

/-- Kernel of the local Taylor matrix. -/
@[expose]
def localKer (n m : ℕ) : Submodule z.Completion (Box P a n → z.Completion) :=
  ((matrix P a i b n 0 m).map (localize F z)).mulVecLin.ker

theorem mem_localKer (n m x) :
    x ∈ localKer P a F z i b n m ↔
      ((matrix P a i b n 0 m).map (localize F z)).mulVec x = 0 := Iff.rfl

theorem localKer_anti (n) : Antitone (localKer P a F z i b n) := by
  intro m m' le x hx
  rw [mem_localKer] at hx ⊢
  funext ⟨j,k⟩
  exact congrFun hx (j.castLE le, k)

theorem localize_mem_localKer (hb : (P i).GoodPoint b F)
    {n m x} (hx : Vanish P (degrees P a n) i b m x) :
    (fun j => localize F z (x j)) ∈ localKer P a F z i b n m := by
  rw [mem_localKer, mulVec_localize F z _ (matrix_mem P a F i b hb n 0 m),
    (vanish_matrix ..).mp hx]
  ext; simp

end Matrix

-- Put C first to dot.
end Canvas
namespace Canvas
variable (C : Canvas)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Pencil) (a : ι → ℚ)
variable (z : Place C.F) (i : ι) (b : (P i).Point)

/-- Localized spaces of jet vanishing for given row counts. -/
@[expose]
def localKers (m : ℕ → ℕ) : Spaces (C.coords P a) z.Completion :=
  fun n => localKer P a C.F z i b n (m n)

variable (ha : ∀ i, 0 < a i) (hb : (P i).GoodPoint b C.F)
include ha hb

theorem dimVol_localKers {m s} (hm : C.Rows m s) :
    dimVol (C.scale ι) (fun n => finrank z.Completion (C.localKers P a z i b m n)) =
      max 0 (1 - s / a i) * (C.coords P a).volume := by
  let M : Mat (C.coords P a) (C.window P a i hm) z.Completion :=
    localMat C.F z (fun n => matrix P a i b n 0 (m n))
  refine (dimVol_finrank_ker M).trans ?_
  have hr (n) : (M n).rank = (matrix P a i b n 0 (m n)).rank :=
    rank_localize C.F z _ (matrix_mem P a C.F i b hb _ _ _)
  rw [funext hr, C.dimVol_rank_matrix P i ha b hm, volume_coords,
    posPart_of_nonneg (show 0 ≤ a from fun i => (ha i).le)]
  have hp : (0 : ℝ) < a i := Rat.cast_pos.mpr (ha i)
  rcases le_total s (a i) with hs|hs
  · rw [min_eq_right hs, max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr hs))]
    ring
  · rw [min_eq_left hs, max_eq_left (sub_nonpos.mpr ((one_le_div hp).mpr hs)), div_self hp.ne']
    ring

theorem size_span_localKers {m s} (hm : C.Rows m s) (h d) :
    size (((C.coords P a).run C.F z).image d
      ((C.coords P a).span C.F z h (C.localKers P a z i b m))) =
        max 0 (1 - s / a i) * len (slot (C.coords P a) C.F z h d) := by
  rw [Coords.image_span, size_slotSpan, C.dimVol_localKers P a z i b ha hb hm, len_slot]
  ring

theorem span_localKers_eq {m s} (hm : C.Rows m s) {m'} (hm' : C.Rows m' s) (h) :
    (C.coords P a).span C.F z h (C.localKers P a z i b m) =
      (C.coords P a).span C.F z h (C.localKers P a z i b m') := by
  wlog he : ∀ᶠ n in C.u.f, m' n ≤ m n generalizing m m'
  · refine (this hm' hm ?_).symm
    exact (Ultrafilter.eventually_not.mpr he).mono fun _ h => (not_le.mp h).le
  refine Run.eq_of_size _ ((C.coords P a).span_mono ?_) fun d => ?_
  · exact he.mono fun n h => localKer_anti P a C.F z i b n h
  · rw [C.size_span_localKers P a z i b ha hb hm, C.size_span_localKers P a z i b ha hb hm']

/-- Jet at a place. -/
@[expose]
def localJet (ha : ∀ i, 0 < a i) (hb : (P i).GoodPoint b C.F) :
    ((C.coords P a).run C.F z).Jet where
  width := a i
  width_pos := Rat.cast_pos.mpr (ha i)
  van h s := (C.coords P a).span C.F z h (C.localKers P a z i b (rows s))
  van_anti _ _ _ le := (C.coords P a).span_mono
    (.of_forall fun n => localKer_anti P a C.F z i b n (rows_mono le n))
  pull_van hh _ := Coords.pull_span _ hh
  size_van h s d := C.size_span_localKers P a z i b ha hb (.rows C s) h d

theorem width_localJet : (C.localJet P a z i b ha hb).width = a i := rfl

theorem van_localJet {s m} (hm : C.Rows m s⁺) (h) :
    (C.localJet P a z i b ha hb).van h s =
      (C.coords P a).span C.F z h (C.localKers P a z i b m) :=
  C.span_localKers_eq P a z i b ha hb (.rows C s) hm h

theorem image_localJet {s m} (hm : C.Rows m s⁺) (h d) :
    ((C.coords P a).run C.F z).image d ((C.localJet P a z i b ha hb).van h s) =
      slotSpan (C.coords P a) C.F z h d (C.localKers P a z i b m) := by
  rw [C.van_localJet P a z i b ha hb hm, Coords.image_span]

variable [(P i).IsArith] {p : Pole} {h : ℝ}

/-- Global vanishing implies local vanishing. -/
theorem eval_localJet (hp : p.Valid C.F) (hle : p.down C.F z ≤ h) (s) :
    (((C.jetScore P a p i b).level s).fmap _).push ((C.coords P a).eval C.F p z h) ≤
      (C.localJet P a z i b ha hb).van h s := by
  refine (Run.le_iff_image _).mpr fun d => ?_
  rw [(C.coords P a).eval_image hp hle, C.image_localJet P a z i b ha hb (.rows C s)]
  refine le_of_in fun I y hy => ?_
  obtain ⟨x,hJ,rfl⟩ := in_push.mp hy
  obtain ⟨x,hx,rfl⟩ := roomRead_surj hp x
  obtain ⟨g,hg,hv⟩ := pairs_center ((in_jetScore hp hb hx s).mp hJ)
  have hx' : BB (C.scale ι) C.F p (center g x) := hx.sub (hx.reindex g)
  rw [(roomRead_eq hp hx hx').mpr (cost_sub_center hg x), evalSlot_read hp hle hx']
  exact slotRead_in_span ((hx'.loc z).mono hle)
    (hv.mono fun _ hv k => localize_mem_localKer P a C.F z i b hb (hv k))

end Canvas
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
