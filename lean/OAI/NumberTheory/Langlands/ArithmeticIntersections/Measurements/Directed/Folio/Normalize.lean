module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.API
public import OAI.CategoryTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Jacket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Toll
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Flags in price units and palette normalization

Colors merely abbreviate the operation of scaling the flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open CategoryTheory.Langlands

open Arith Filter
open scoped Ac _root_.Topology NNReal

open Tensor (Format)

variable {R : Arith} [Compatible R] {W : Set R.Place} {N : Type} {r : ℝ}
  {q : Price (R.boundCat W) (RayStar N)} {p : Price (library W) (RayStar N)}

theorem Librarian.size_le [SingAPI R.G]
    (h : Librarian r q p) (hr : 0 ≤ r)
    {x y : library W} (hx : Good x) (hy : Good y)
    {f : Mor x y} {c d} {t : ℝ}
    (cheap : ((R.bound W).gen.map ((album W).strip f)).ScoreCost (accent x c) (accent y d) t) :
    p.size c d f ≤ ↑(r*t) :=
  (h.heat hx hy _ _ _).warm hr ((singLaw_ceiling_iff ..).mpr cheap)

theorem accent_one (x : library W) : accent x 1 = flag x := Score.scale_one _

/-- Write out the flags explicitly, so using color 1. -/
abbrev black (A : Ports (library W)) : Ports (library W) :=
  ⟨A.shape,fun i => ⟨(A.wire i).1, accent (A.wire i) (A.color i)⟩, A.time, fun _ => 1⟩

variable {A B : Ports (library W)}

/-- Same flat arrow, after normalization. -/
def writeBlack (A B : Ports (library W)) (f : Mor A.obj B.obj) :
    Mor (black A).obj (black B).obj :=
  ((album W).unmask (black A) (black B)).symm ((album W).unmask A B f)

theorem black_good (ha : A.Good Good) : (black A).Good Good :=
  fun i => ⟨(ha i).1, (ha i).scale (A.color i)⟩

variable {L : Type} {F : Format (Book N) L} {s : L → ℝ} {f : L → Mor A.obj B.obj}

theorem black_allowed (hf : Allowed Good A B F s f) :
    Allowed Good (black A) (black B) F s (fun l => writeBlack A B (f l)) := by
  refine ⟨black_good hf.source, black_good hf.target, hf.scores, fun l => ?_⟩
  erw [Skin.runs_iff, writeBlack,Equiv.apply_symm_apply]
  exact (((album W).runs_iff ..).mp (hf.runs l)).recolor _ _

private abbrev pen (A : Ports (library W)) (i : A.pos) :
    IsoA ((black A).wire i) (A.wire i) :=
  (album W).wrapIso (.refl _)

private theorem key (f : Mor A.obj B.obj) :
    writeBlack A B f = (A.shape.iso (pen A)).hom ≫ₐ f ≫ₐ (B.shape.iso (pen B)).inv := by
  erw [writeBlack,Equiv.symm_apply_eq]
  rw [Skin.unmask_seq _ _ A, Skin.unmask_seq _ _ B]
  have a : (album W).unmask (black A) A (A.shape.iso (pen A)).hom =
      aid ((album W).skinless A).obj :=
    ((album W).unmask_map ..).trans (A.shape.map_aid ((album W).skinless A).wire)
  have b : (album W).unmask B (black B) (B.shape.iso (pen B)).inv =
      aid ((album W).skinless B).obj :=
    ((album W).unmask_map ..).trans (B.shape.map_aid ((album W).skinless B).wire)
  erw [a,b,Mor.seq_aid,Mor.aid_seq]

theorem Librarian.black_eq [SingAPI R.G] [Finite L]
    (h : Librarian r q p) (hr : 0 ≤ r) (hf : Allowed Good A B F s f) :
    p.val (black A) (black B) F s (fun l => writeBlack A B (f l)) =
      p.val A B F s f := by
  have cost {A : Ports (library W)} (ha : A.Good Good) (i : A.pos) :
      p.size 1 (A.color i) (pen A i).hom ≤ ↑(0:ℝ) ∧
      p.size (A.color i) 1 (pen A i).inv ≤ ↑(0:ℝ) := by
    have k := Mor.aid_scoreCost (accent (A.wire i) (A.color i))
    rw [← mul_zero r]
    constructor
    · apply h.size_le hr (black_good ha i) (ha i)
      rw [accent_one]
      exact k
    · apply h.size_le hr (ha i) (black_good ha i)
      rw [accent_one]
      exact k
  simp only [key]
  have e := h.book.refit_near hf (black_good hf.source) (black_good hf.target)
    (fun _ => 1) (fun _ => 1) (pen A) (pen B)
    (cost hf.source) (cost hf.target)
  simp only [Finset.sum_const_zero, add_zero, WithBot.coe_zero] at e
  exact le_antisymm e.1 e.2

variable [Finite L]

theorem Librarian.black_homog [SingAPI R.G]
    (h : Librarian r q p) (hr : 0 ≤ r) (hf : Allowed Good A B F s f)
    (c : ℝ≥0) (hc : 0 < c) :
    p.val (black (A.scale c)) (black (B.scale c)) (F.map (Book.dilate c))
      (fun i => c * s i) (fun i => writeBlack (A.scale c) (B.scale c) (f i)) =
        (↑(c : ℝ) : WithBot ℝ) * p.val A B F s f :=
  (h.black_eq hr (A := A.scale c) (B := B.scale c) (f := f)
    ⟨hf.source,hf.target,(hf.scores.mul _).map _,
    fun i => (hf.runs i).scale c⟩).trans (h.homogeneous.eq hf c hc)

/-- Agreement in particular on tensors with no ports, such as tensors
of integral bundle scalars. -/
theorem Librarian.small (h : Librarian r q p) (hs : F.LocalSum s)
    (g : L → Mor (tUnit (library W)) (tUnit (library W))) :
    p.val .one .one F s g = q.val .one .one F s (fun i => (album W).strip (g i)) := by
  have c : SameHues (W := W) .one Empty.elim := by rintro ⟨⟩
  rw [h.agree c c ⟨.one,.one,hs,fun _ => .forward (by rintro ⟨⟩)⟩]
  simp only [Skin.unmask_one]
  let fee (x : Empty → R.boundCat W) :=
    q.val ⟨.one,x,Empty.elim,Empty.elim⟩ ⟨.one,x,Empty.elim,Empty.elim⟩
      F s (fun i => (album W).strip (g i))
  exact congrArg fee (show ((album W).skinless .one).wire = Empty.elim
    from funext (by rintro ⟨⟩))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
