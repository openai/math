module

public import OAI.NumberTheory.Langlands.Bose.Roots.Segment
public import OAI.NumberTheory.Langlands.Bose.FanSheet
public import OAI.NumberTheory.Langlands.Bose.HitFormula

/-! # Rank-one formula via common segments -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


open MvPolynomial Panel _root_.MeasureTheory Filter Topology

namespace Single

section
variable {E : Type}

def root (q : ℕ) (o : AffineEnd E) : Roots E Unit := ⟨q, fun _ => o⟩
def panel (f : Fan E) : Panel E Unit := f.panel (coord ())

theorem panel_sheet {A} [CommRing A] (f : Fan E) (b) (y : Unit → A) :
    (panel f).sheet b y = f.sheet b (y ()) := by
  rw [panel, Fan.panel_sheet, dot_coord]

theorem root_le (q) {f : Fan E} {o} (h : o ∈ f) :
    (root q o).panel ≤ panel f :=
  le_iff.mpr fun | () => Fan.panel_has h _

end

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K]

theorem avail {A : Type} [CommRing A] [Algebra K A] {f : Fan E} {σ : Stage E K}
    {s : Back E K A} {x} {y : Unit → A} :
    (panel f).Available σ s x y ↔ Covers σ s x (y ()) f := by
  rw [panel, Covers.panel_iff, dot_coord]

variable (σ : Stage E K) (q : ℕ) (o : AffineEnd E)

def price (f : Fan E) := (root q o).price σ (panel f)

theorem price_eq (f : Fan E) :
    price σ q o f = bill σ.p ((root q o).base K σ.b) (f.sheet σ.b (X ())) := by
  rw [price, Roots.price, panel_sheet]

@[simp] theorem price_single : price σ q o (.single o) = 0 := by
  have eq : panel (.single o) = (root q o).panel := by
    unfold panel Fan.single Fan.panel Roots.panel Roots.coords root
    congr 1
  rw [price, eq, Roots.price_panel]

theorem price_lt_top (hok : CutOK K q) {f : Fan E} (h : f.Peak o) :
    price σ q o f < ⊤ :=
  (root q o).price_lt_top σ hok _ fun _ _ _ => h.lt _ (f.mem _)

variable [FiniteDimensional ℝ E]

theorem price_mono {f g : Fan E} (le : f.prof ≤ g.prof) :
    price σ q o f ≤ price σ q o g :=
  (root q o).price_le σ
    (avail.mpr ((avail.mp Available.self).mono le))

@[simp] theorem price_max (f : Fan E) :
    price σ q o (f ⊔ Fan.single o) = price σ q o f := by
  refine le_antisymm ((root q o).price_le σ (avail.mpr
    ((avail.mp Available.self).max (.single ((root q o).base_taps σ _ ()))))) ?_
  exact price_mono σ q o fun z => by rw [Fan.prof_max]; exact le_max_left _ _

def appraisal (hok : CutOK K q) (d : E → ℝ) (hd : σ.dist = d) :
    Appraisal d σ.b q where
  quoted h a := ∃ f : Fan E, o ∈ f ∧ f.prof - aff o = h ∧ price σ q o f = a
  zero := ⟨.single o, by simp⟩
  compare := by
    rintro _ _ _ _ ⟨f, _, rfl, eq⟩ ⟨g, _, rfl, eq'⟩ le
    rw [← EReal.coe_le_coe_iff, ← eq, ← eq']
    exact price_mono _ _ _ (by simpa using le)
  gain := by
    rintro _ _ ⟨f, ho, rfl, h⟩ v c hc
    let w := ((v, -c) : AffineEnd E)
    have hw : w.2 < 0 := neg_neg_of_pos hc
    refine ⟨f ⊔ f.move w, Fan.mem_max.mpr (.inl ho), ?_, ?_⟩
    · ext z
      simp only [Pi.sub_apply, Pi.add_apply, Fan.prof_max, Fan.prof_move, w, aff, hinge]
      grind
    have seg := (root q o).segment σ hok (panel f) (root_le q ho) hw
    rw [price, show panel (f ⊔ f.move w) = panel f + (panel f).move w by simp [panel],
      seg, ← price, h, Roots.gain]
    simp [root, w, Stage.toll, hd]

theorem formula [MeasurableSpace E] [BorelSpace E]
    (hok : CutOK K q) (hd : σ.dist = fun v => ‖v‖)
    {f : Fan E} (h : f.Peak o) :
    price σ q o f = ↑(∫ z, f.prof z - aff o z ∂cutNu E σ.b q) := by
  have eq := (root q o).price_cast σ (price_lt_top σ q o hok h)
  rw [price, ← eq]
  congr 1
  refine ((appraisal σ q o hok _ hd).integral σ.pos (f := f.prof-aff o)
    ⟨f, h.mem, rfl, eq.symm⟩ (sub_nonneg.mpr (Fan.le_prof h.mem))
    (f.pl.sub (.aff o)) ?_).symm
  filter_upwards [h.near] with z hz using sub_eq_zero.mpr hz

end Single
end OAI.NumberTheory.Langlands.Bose
