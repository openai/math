module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Lattice

/-!
# Real kernel, definition

For an entire column with source a complexified Banach object,
compose with projection to the cokernel of an entire pivot on
germs. Under the hypotheses of the curvature theorem and for
finite source, we will realize the kernel (on real *constants*)
by a unique ordinary closed subspace, independent of precision
ultrafilter.

We define that ordinary kernel here via a supremum for a default
ultrafilter. This is just for the interface: in the proof the kernel
will actually be constructed from ordinary Banach spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Limits Vol Precision

variable {S : Probe} [S.Saturated] {X : Entire (Ban ℂ S)} {W : Ban ℝ S}

/-- Include real inputs at precision. -/
def asOfRe (i : Index) (W : Ban ℝ S) :
    (asFunctor i).obj W ⟶ (asFunctor i).obj W.complex :=
  ((asFunctor i).map W.ofRe : _)

lemma asOfRe_def (i : Index) (W : Ban ℝ S) :
    asOfRe i W = (asFunctor i).map W.ofRe := rfl

@[reassoc]
lemma asOfRe_nat (i : Index) {U V : Ban ℝ S} (f : U ⟶ V) :
    asOfRe i U ≫ (asFunctor i).map f.complex =
      (asFunctor i).map f ≫ asOfRe i V := by
  change (asFunctor i).map U.ofRe ≫ (asFunctor i).map f.complex.real =
    (asFunctor i).map f ≫ (asFunctor i).map V.ofRe
  rw [← Functor.map_comp, ← Functor.map_comp, Ban.ofRe_complex]

/-- Map on real constants. -/
def realCol (i : Index) (B : Disk) (f : X ⟶ X)
    (h : Entire.of W.complex ⟶ X) :
    (asFunctor i).obj W ⟶ cokernel ((O i B).map f) :=
  asOfRe i W ≫ const i B (Entire.of W.complex) ≫
    (O i B).map h ≫ cokernel.π _

variable (f : X ⟶ X) (h : Entire.of W.complex ⟶ X)

/-- Real kernel of the column, an ordinary closed subspace. -/
def colKer (B : Disk) : W.Space :=
  sSup {T | asSub default T ≤ kernelSubobject (realCol default B f h)}

variable {f h} {B D : Disk} (i : Index)

lemma eq_colKer {T : W.Space}
    (e : asSub default T = kernelSubobject (realCol default B f h)) :
    T = colKer f h B := by
  rw [colKer]
  refine le_antisymm (le_sSup e.le) ?_
  refine sSup_le (fun U hU => ?_)
  exact (asSub_le_asSub _).mp (le_trans hU e.ge)

variable (f h) in
def cokerRes (r : B ≤ D) :
    cokernel ((O i D).map f) ⟶ cokernel ((O i B).map f) :=
  cokernel.map _ _ _ _ ((res i r).naturality f)

@[reassoc]
lemma π_cokerRes (r : B ≤ D) :
    cokernel.π _ ≫ cokerRes f i r = (res i r).app X ≫ cokernel.π _ :=
  by simp [cokerRes]

variable (f h)

@[reassoc]
lemma realCol_res (r : B ≤ D) : realCol i D f h ≫ cokerRes f i r = realCol i B f h := by
  simp [realCol, π_cokerRes, NatTrans.naturality_assoc, const_res_assoc]

theorem colKer_antitone : Antitone (colKer f h) := by
  intro B D r
  have le : kernelSubobject (realCol default D f h) ≤
      kernelSubobject (realCol default B f h) := by
    rw [← realCol_res _ _ _ r]
    exact kernelSubobject_comp_le ..
  exact sSup_le_sSup (fun T h => show asSub default T ≤ _ from le_trans h le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
