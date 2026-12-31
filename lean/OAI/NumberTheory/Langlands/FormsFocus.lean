module

public import OAI.NumberTheory.Langlands.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Three-pencil focus

Two initial stations X,Y and a common target Z. Paths u,w and v,w
from X,Y to Z via a common pencil w at charge m. If the composites
reach, the backward lattice for w contains a copy of each starting lattice.
The positive deviation of X is bounded by the negative deviation of Y
plus residual degree `d Z - m`.
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace FundamentalCurve.Edifice

lemma focus
    {k A L : Type} [Field k] [CommRing A] [Algebra k A] [Lattice L]
    {E : Edifice k A L} (wide : Wide k A)
    {X Y Z : L} {u v w : Bool → A} {m : ℝ}
    (hu : IsCoprime (u false) (u true)) (hv : IsCoprime (v false) (v true))
    (hw : E.Pair w m)
    (hx : ∀ i j, u i * w j ∈ E.reach X Z)
    (hy : ∀ i j, v i * w j ∈ E.reach Y Z) :
    ∃ (M : L) (a b : Aˣ), (a : A) ∈ E.reach X M ∧ (b : A) ∈ E.reach Y M ∧
      E.d M ≤ E.d Z - m := by
  obtain ⟨F,G,h⟩ := hw.pushes wide
  have hits (X : L) (u : Bool → A) (hu : IsCoprime (u false) (u true))
      (hx : ∀ i j, u i * w j ∈ E.reach X Z) :
      ∃ a : Aˣ, (a : A) ∈ E.reach X (G Z) := by
    obtain ⟨l, _, -, hl, -⟩ := wide (fun _ => u false) (fun _ => u true) (fun _ => hu)
    refine ⟨(hl 0).unit, E.unit.mpr (h.down.mpr (fun j => (E.from_move _).mpr ?_))⟩
    rw [IsUnit.unit_spec, add_mul, smul_mul_assoc]
    exact add_mem (hx _ _) ((E.reach _ _).smul_mem _ (hx _ _))
  obtain ⟨a,ha⟩ := hits X u hu hx
  obtain ⟨b,hb⟩ := hits Y v hv hy
  exact ⟨G Z,a,b,ha,hb, le_sub_iff_add_le.mpr (h.gain (h.down.mp le_rfl))⟩

end FundamentalCurve.Edifice

namespace ArithmeticIntersections.Arith

variable {R : Arith} [R.Coherent]

lemma Bundle.trades {B C : R.Bundle} (i : IsoA B.gen C.gen) (h : B.Integral C i.hom) :
    B.dPlus 0 ≤ C.dPlus 0 ∧ C.dNeg 0 ≤ B.dNeg 0 := by
  obtain ⟨f,hf⟩ := h
  have hm : f.Monic := (B.monic_map_iff C f).mp (by rw [hf]; exact i.hom_monic)
  have e : R.η.map f = B.iso.hom ≫ₐ i.hom ≫ₐ C.iso.inv := by
    rw [←hf]
    simp [Bundle.map]
  exact ⟨Bundle.dPlus_monic B C hm _, Bundle.dNeg_eta_epic B C f
    (by rw [e]; exact B.iso.hom_epic.seq (i.hom_epic.seq C.iso.inv_epic)) _⟩

namespace Signal.Station

open FundamentalCurve Edifice

variable {k : Type} [Field k] {s : k →+* R.k} {A : CommAlgCat.{0} k}
  {x : Signal s A} (hx : x.Good)

lemma trades (S T : Station x) (a : Aˣ) (h : (a : A) ∈ hx.dais.reach S.chart T.chart) :
    S.B.dPlus 0 ≤ T.B.dPlus 0 ∧ T.B.dNeg 0 ≤ S.B.dNeg 0 :=
  Bundle.trades (S.e.trans ((x.unitIso a).trans T.e.symm)) ((S.reach T hx _).mp h)

public lemma focus (rank : x.rank = 1) (wide : Wide k A)
    (X Y Z : Station x) {u v w : Bool → A} {m : ℝ}
    (hu : IsCoprime (u false) (u true)) (hv : IsCoprime (v false) (v true))
    (hw : hx.dais.Pair w m)
    (he : ∀ i j, u i * w j ∈ hx.dais.reach X.chart Z.chart)
    (hf : ∀ i j, v i * w j ∈ hx.dais.reach Y.chart Z.chart) :
    X.B.dPlus 0 ≤ Y.B.dNeg 0 + (Z.B.deg - m) := by
  obtain ⟨M,a,b,ha,hb,e⟩ := Edifice.focus wide hu hv hw he hf
  let S : Station x := ⟨M.val.rep, .refl _, chart_rat M⟩
  have g : S.chart = M := pin_chart M
  rw [← g] at ha hb e
  rw [chart, hx.d_pin, chart, hx.d_pin, rank, div_one, div_one] at e
  calc
    _ ≤ S.B.dPlus 0 := (trades hx X S a ha).1
    _ = S.B.dNeg 0 + S.B.deg := by simp [Bundle.dNeg]
    _ ≤ _ := add_le_add (trades hx Y S b hb).2 e
