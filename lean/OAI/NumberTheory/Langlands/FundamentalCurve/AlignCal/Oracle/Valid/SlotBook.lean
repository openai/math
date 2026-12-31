module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Tuning
public import OAI.NumberTheory.Langlands.Recording.FlexExtension
public import OAI.NumberTheory.Langlands.Recording.Record.RecordWeight
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Cylinder
import OAI.NumberTheory.Langlands.Recording.Record.RecordValid
import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.AllLength

/-!
Oracle stage booking for A: pairs eligible for `MatchRecord` Test,
record lengths on active noises evolve with common log rate,
and grade cut rank continuous on the whole cube.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Pivot Var Recording

namespace Oracle.Valid
variable {N C : Ac.{0}} [Abel N] [Tensor N] [Measured N]
variable [Abel C] [Tensor C] [Measured C]
variable {M : ModeAlg} {S : Stage M N C} {O : Oracle S}

variable (h : O.Valid) {I : Type} (x : I ⊕ I → Noise)
include h

lemma pos : (O.room x).Pos := by
  simp [Room.Pos, room, h.len_slot]

variable [TensorMeasured N]

lemma battery : SmallBattery N :=
  ⟨(O.pair center center).obj, h.interior⟩

lemma fraction (i j : I) (b) :
    Record.fraction (O.pairs x) i j b = O.rate (x (.inl i)) (x (.inr j)) b := by
  simp only [Record.fraction, pairs, Room.pair, room, h.rate, h.total, div_one]

lemma test {δ : ℝ} (hd : 0 < δ) :
    ∃ n, ∀ (I : Type) (x : I ⊕ I → Noise),
      (O.room x).Test (fun i j => ((O.pairs x i j).inc false).range) δ n := by
  obtain ⟨J,_,L,R,ha⟩ := h.approx δ hd
  refine ⟨_, fun I x => test_of_cylinders (A := O.room x)
    (fun k i => L k (x (.inl i))) (fun k j => R k (x (.inr j))) ?_⟩
  intro i j
  change (len N).sbDist ((O.pair _ _).incl.range) _ ≤ δ * len N (O.slot _ ⊗ₒ O.slot _)
  erw [Sb.range_incl, h.total, mul_one]
  exact ha ..

variable [Fintype I]

lemma mass_slot : len N (O.room x).slot = 1 := by
  simp [Room.slot, room, len_tAll, h.len_slot]

variable {σ R : Type} (X : σ → N) (p : σ → Equiv.Perm I) (l : Record.Label σ I Bool R)

lemma out_len (z : R) (a : Record.Fiber l z) :
    len N (Record.out X p (O.pairs x) l z a) =
      len N (X a.1.1) * ∏ i, O.rate (x (.inl i)) (x (.inr (p a.1.1 i))) (a.1.2 i) := by
  simp only [Record.out, Record.target, len_tObj, len_tAll, pairs, h.rate]

lemma out_breath {D : Drive} {ε} (ht : O.Tune D ε) (z : R) (a : Record.Fiber l z)
    {W} (hw : Hall.Suits W (p a.1.1) a.1.2) :
    Breath (wind W) (D.loc M W)
      (fun y => len N (Record.out X p (O.pairs (D.echo y)) l z a)) := by
  simp_rw [h.out_len]
  exact (hw.breath h ht).const_mul ((len N).nonneg _)

lemma weight [Finite σ] (z) :
    Record.weight X p (O.pairs x) l z =
      len N (bipro (Record.out X p (O.pairs x) l z)) / len N (bipro X) := by
  rw [Record.weight, len_tObj, h.mass_slot, mul_one]

variable [Finite σ] [Finite R] [LinearOrder R] [TensorRightExact C]

/-- Continuity of rank at the cut induced in any grade. -/
lemma continuous_cut (hl : Record.Ordered l) (z : R) (U : Sb (bipro X)) :
    Continuous fun x => (len N).sb ((Record.layers X p (O.pairs x) l).cut z (U.tensor ⊤)) := by
  let g (s : Set R) (x : I ⊕ I → Noise) :=
    (len N).sb (U.tensor ⊤ ⊓ (Record.layers X p (O.pairs x) l).span s)

  have hg (s) : Continuous (g s) := by
    let H := Hall.full I
    have mono := (H.honest h.toPlaybook (bipro X)).1
    have hi := Ink.Can.inf h.toPlaybook mono
      (H.propagate h.toPlaybook U) (H.span h.toPlaybook X p l s)
    exact hi.continuous h mono

  refine ((hg (Set.Iic z)).sub (hg (Set.Iio z))).congr (fun x => ?_)
  obtain ⟨_,he⟩ := (Record.valid_layers X p (O.pairs x) l hl
    (fun _ _ => O.layer_valid ..)).short_cut z (U.tensor ⊤)
  exact (sub_eq_iff_eq_add'.mpr ((len N).add he))

end Oracle.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
