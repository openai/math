module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.BigJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter

/-!
# Real coordinates for jets of complexified series
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol

open Ban

variable {P : Probe} [P.Saturated] {X Y : Ban ℝ P}

def reι (X : Ban ℝ P) : Bool → (X ⟶ X.complex.real)
  | false => X.ofRe
  | true => X.ofIm

def reπ (X : Ban ℝ P) : Bool → (X.complex.real ⟶ X)
  | false => X.re
  | true => X.im

omit [P.Saturated] in
lemma re_entry (a : X ⟶ Y) (c : ℂ) (i j : Bool) :
    reι X j ≫ (c • a.complex).real ≫ reπ Y i = digitPart i j c • a := by
  cases i <;> cases j <;> simp [reι, reπ, real_csmul, complex_action_re, complex_action_im,
    digitPart]

variable {n : ℕ} {f : Series X Y} {g : Series X.complex Y.complex}

/-- Real and imaginary components of a recentered complex series. -/
lemma re_toe (hg : IsEntire g) (h : ∀ k, (f k).complex = g k)
    (c r : ℂ) (i j : Fin n × Bool) :
    reι X j.2 ≫ (toe (Formal.center g c r) i.1 j.1).real ≫ reπ Y i.2 =
      bigCoeff f c r i j := by
  have hs : HasSum (fun k ↦ toe (Formal.bin c r k) i.1 j.1 • g k)
      (toe (Formal.center g c r) i.1 j.1) := by
    unfold toe
    split
    · exact hg.hasSum_center c r _
    · simp
  have hr := hs.map (forgetReal ℂ P).mapAddHom continuous_real
  unfold bigCoeff
  symm
  apply HasSum.tsum_eq
  simp_rw [digit, ← re_entry, h, HasSum, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  exact tendsto_cost_comp tendsto_const_nhds
    (tendsto_cost_comp hr tendsto_const_nhds)

/-- Individual real entry of the jet. -/
lemma re_jet (hg : IsEntire g) (h : ∀ k, (f k).complex = g k)
    (c r : ℂ) (i j : Fin n × Bool) :
    reι X j.2 ≫ (ι (fun _ ↦ X.complex) j.1).real ≫
      ((jet n).map (Formal.center g c r)).real ≫
      (π (fun _ ↦ Y.complex) i.1).real ≫ reπ Y i.2 = bigCoeff f c r i j := by
  rw [← re_toe hg h, ← ι_jet_π]
  simp

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
