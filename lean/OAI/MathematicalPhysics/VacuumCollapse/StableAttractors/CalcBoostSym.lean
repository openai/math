module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras

-- internal

/-!
# Moderate jets and symbols

A useful application of the boost criterion: recognizing a moderate
jet (`Micro.WF`, `Sob.Fourier.RegT`) via unit symbol bounds at bigger
scales. This gives its calculus directly from symbol calculus.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {K : Scale} {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
  {f : ℋ (E → F)} {x : ℋ E}

/-- A jet has moderate derivatives (possibly different exponents)
iff viewed at every strictly bigger scale it is a unit symbol. -/
theorem Scale.sym_bigger_iff :
    (∀ L : Scale, L.Bd 0 K.val → L.g.Sym ⊤ f x (fun _ => 1) 1) ↔
    UCAt ⊤ f x ∧ ∀ w : List ι, K.Modt (pds w f x) := /-impl-/ by
  constructor
  · intro h
    obtain ⟨L, hL, -⟩ := K.exists_bigger (fun _ => True) (Sat.const _) (fun _ _ => trivial)
    exact ⟨(h L hL).uc, fun w => modt_iff.mpr fun M hM =>
      Bd.zero_iff.mpr ((h M hM).bound_one w le_top)⟩
  · exact fun ⟨hc, h⟩ _ hL =>
      .of_one_cost hc fun w _ _ => Bd.zero_iff.mp ((h w).boost hL)

theorem Gauge.Sym.pds_modt {k : ℕ∞} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}
    (hf : K.g.Sym k f x c s) (hc : ∀ i, K.Modt (c i)) (hs : K.Modt s)
    (w : List ι) (hw : w.length ≤ k) : K.Modt (pds w f x) := /-impl-/ by
  have h (w : List ι) : K.Modt (w.map c).prod := by
    induction w with
    | nil => exact (K.const_bd (1 : ℝ)).modt
    | cons i _ ih => exact (hc i).mul ih
  obtain ⟨a, ha⟩ := hs.mul (h w)
  exact ⟨a, Scale.bd_iff_dom.mpr ((hf.bound w hw).trans ha.dom)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
