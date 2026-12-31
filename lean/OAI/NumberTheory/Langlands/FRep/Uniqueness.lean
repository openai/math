module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Uniqueness from Frobenius density

Trace-testing and independence. Uses only absolute degree-one places.
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter PNT

variable {F : Type} [Field F] [NumberField F] [FrobeniusDensity]

lemma eq_of_eq_aFrob {T : Type*} [TopologicalSpace T] [T2Space T] {f g : AbsGal F → T}
    (hf : Continuous f) (hg : Continuous g)
    (cf : ∀ a b, f (a * b * a⁻¹) = f b) (cg : ∀ a b, g (a * b * a⁻¹) = g b)
    (h : ∀ᶠ v in degreeOne F, f v.aFrob = g v.aFrob) : f = g := by
  funext x
  refine closure_minimal ?_ (isClosed_eq hf hg) (FrobeniusDensity.dense_arithmetic h x)
  rintro _ ⟨v, hv, a, rfl⟩
  simp only [Set.mem_ofPred_eq, cf, cg]
  exact hv

section

variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
variable {X Y : FRep k (AbsGal F)}

lemma char_eq_of_aFrobTrace_eq (cx : X.IsContinuous) (cy : Y.IsContinuous)
    (h : ∀ᶠ v in degreeOne F, X.aFrobTrace v = Y.aFrobTrace v) : X.char = Y.char :=
  eq_of_eq_aFrob cx.continuous_char cy.continuous_char X.char_conj Y.char_conj h

variable [CharZero k]

lemma iso_of_aFrobTrace_eq (cx : X.IsContinuous) (sx : X.Semisimple)
    (cy : Y.IsContinuous) (sy : Y.Semisimple)
    (h : ∀ᶠ v in degreeOne F, X.aFrobTrace v = Y.aFrobTrace v) : X.Iso Y :=
  (sx.iso_iff_char_eq sy).mpr (char_eq_of_aFrobTrace_eq cx cy h)

variable {I : Type*} (A : I → FRep k (AbsGal F))

lemma linearIndependent_aFrobTrace
    (hc : ∀ i, (A i).IsContinuous) (hs : ∀ i, (A i).Simple)
    (hn : Pairwise fun i j => ¬ (A i).Iso (A j))
    {S : Set (FinPlace F)} (hS : S ∈ degreeOne F) :
    LinearIndependent k (fun i (v : S) => (A i).aFrobTrace v) := by
  rw [linearIndependent_iff']
  intro s c hz
  apply linearIndependent_iff'.mp (linearIndependent_char A hs hn) s c
  apply eq_of_eq_aFrob (g := 0) _ continuous_const _ (fun _ _ => rfl)
  · filter_upwards [hS] with v hv
    simpa [aFrobTrace] using congrFun hz ⟨v, hv⟩
  · change Continuous (fun g => (∑ i ∈ s, c i • (A i).char) g)
    simp only [Finset.sum_apply, Pi.smul_apply]
    exact continuous_finsetSum _ (fun i _ => (hc i).continuous_char.const_smul (c i))
  · intros; simp [char_conj]

lemma coeff_zero_of_aFrobTrace [Fintype I]
    (hc : ∀ i, (A i).IsContinuous) (hs : ∀ i, (A i).Simple)
    (hn : Pairwise fun i j => ¬ (A i).Iso (A j)) (c : I → k)
    (h : ∀ᶠ v in degreeOne F, ∑ i, c i * (A i).aFrobTrace v = 0) : ∀ i, c i = 0 := by
  apply Fintype.linearIndependent_iff.mp (linearIndependent_aFrobTrace A hc hs hn h)
  ext v
  simp; exact v.property

end

variable {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}

lemma SameTrace.iso (h : X.SameTrace ι Y ι) (hx : X.TraceOK) (hy : Y.TraceOK) :
    X.Iso Y := by
  apply iso_of_aFrobTrace_eq hx.isContinuous hx.semisimple hy.isContinuous hy.semisimple
  filter_upwards [h] with _ hv
  obtain ⟨_, hx, hy⟩ := hv
  exact hx.trans hy.symm

end OAI.NumberTheory.Langlands.FRep
