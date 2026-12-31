module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Profile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
# Reading criterion for the profile

Also at zero and without a strictness condition, for our notion of
reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}
variable {q : Plane}

section

open scoped RealInnerProductSpace
variable [Law d] [Good M]

lemma field_bound (hq : q ∈ C) {f : Plane → ℝ} (hf : ContinuousAt f q)
    (h : ∀ᶠ z in field, z ∈ C → ↑(f z) ≤ level a x z) : ↑(f q) ≤ level a x q := by
  refine firm fun b hb => ?_
  obtain ⟨D,hd,k⟩ :=
    Cell.exists_mem_subset (hf (Ioi_mem_nhds (WithTop.coe_lt_coe.mp hb)))
  refine level_ge (C := C ⊓ D) ⟨hq,hd⟩ (grade_proj_iff.mpr (h.mono ?_))
  intro z hz hz'
  exact (WithTop.coe_le_coe.mpr (show b < f z from k hz'.2).le).trans (hz hz'.1)

theorem read_iff_level {X} (hx : d.Compact w X) (s : ℝ) (a : Apt N) (v : Plane) (b : ℝ) :
    d.Read w (a.atTime s v) X b ↔ ∀ q, (↑(⟪v,q⟫ + b) : WithTop ℝ) ≤ level a (M.val w s X) q := by
  rw [Good.read_iff (M := M) hx]
  constructor
  · intro h q
    refine firm fun r hr => ?_
    have c : ContinuousAt (fun z => ⟪v,z⟫ + b) q := by fun_prop
    obtain ⟨D,hd,k⟩ :=
      Cell.exists_mem_subset (c (Ioi_mem_nhds (WithTop.coe_lt_coe.mp hr)))
    exact level_ge hd (h D r fun _ hz => le_of_lt (k hz))
  · intro h C r k
    exact grade_proj_iff.mpr (.of_forall fun z hz => (WithTop.coe_le_coe.mpr (k _ hz)).trans (h z))

theorem read_of_ae {X} (hx : d.Compact w X) (v : Plane)
    (h : ∀ᵐ q ∂volume, ↑(⟪v,q⟫ + b) ≤ level a (M.val w s X) q)
    (hz : Grade (M.val w s X) b ∨
      ∃ C : Cell Plane, ¬C.IsCentral ∧ (M.cuts w s a).On C (M.val w s X)) :
    d.Read w (a.atTime s v) X b := by
  refine (read_iff_level (M := M) hx s a v b).mpr fun q =>
    field_bound (f := fun z => ⟪v,z⟫ + b) (Cell.mem_top q) (by fun_prop) ?_
  refine field_iff.mpr ⟨h.mono fun _ k _ => k, fun _ => ?_⟩
  rw [inner_zero_right, zero_add]
  rcases hz with g|⟨C,hC,ho⟩
  · exact level_base g ..
  · rw [(field_iff.mp (on_iff.mp ho)).2 hC]; exact le_top

end

/-!
# Target profile on a cell, a.e. convention
-/

section

def Stock (a : Apt N) (x : M.A w s) (C : Cell Plane) (F : Plane → ℝ) : Prop :=
  ∀ᵐ q ∂volume, q ∈ C → ↑(F q) ≤ level a x q

namespace Stock

variable {F G : Plane → ℝ}

lemma mono (h : Stock a x C F) (le : ∀ q ∈ C, G q ≤ F q) : Stock a x C G :=
  Eventually.mono h fun _ h hq => (WithTop.coe_le_coe.mpr (le _ hq)).trans (h hq)

lemma eq_iff (e : Set.EqOn F G C) : Stock a x C F ↔ Stock a x C G :=
  ⟨fun h => h.mono fun _ hq => (e hq).ge,fun h => h.mono fun _ hq => (e hq).le⟩

lemma subset (h : Stock a x C F) (k : D ≤ C) : Stock a x D F :=
  Eventually.mono h fun _ h hq => h (k hq)

lemma subdiv {ι : Type} {S : Finset ι} {f : ι → Cell Plane} (k : Cell.Subdivision S f C)
    (h : ∀ i ∈ S, Stock a x (f i) F) : Stock a x C F := by
  unfold Stock at *
  filter_upwards [S.eventually_all.mpr h,k.cover] with q h k hq
  obtain ⟨_,hi,hq'⟩ := k hq
  exact h _ hi hq'

section
variable [SpectrumLaw M]

lemma const (hc : ¬C.IsCentral) :
    Stock a x C (fun _ => b) ↔ Grade ((M.cuts w s a).proj C x) b :=
  (ess_inf hc).symm

lemma proj_iff : Stock a ((M.cuts w s a).proj C x) C F ↔ Stock a x C F := by
  unfold Stock
  exact eventually_congr (.of_forall fun _ => imp_congr_right fun hq => by rw [level_proj hq])
end

variable [Law d] [Good M]

lemma map (h : Stock a x C F) (e : w ≤ v) : Stock a (M.map e x) C F :=
  Eventually.mono h fun _ h hq => (h hq).trans (level_map ..)

lemma free_iff (h : d.Free w v) :
    Stock a (M.map (BaseLaw.cost_le h) x) C F ↔ Stock a x C F := by
  simp_rw [Stock,level_free h]

end Stock

end

/-!
# Away-from-zero profile targets on a cell
-/

section

lemma secured_at (a : Apt N) (X : d.Z) (f : Price) :
    d.Secured w a X (vert s 0 + f) ↔ d.Read w (a.atTime s f.1) X f.2 := by
  simp [Data.Secured,Apt.atTime,Apt.site,vert]

variable [Law d] [Good M] {X : d.Z}

lemma read_iff_stock (hx : d.Compact w X) (hc : ¬C.IsCentral)
    (ho : (M.cuts w s a).On C (M.val w s X)) (f : Price) :
    d.Read w (a.atTime s f.1) X f.2 ↔ Stock a (M.val w s X) C (eval f) := by
  refine ⟨fun h => .of_forall fun q _ => (read_iff_level hx s ..).mp h q,fun h => ?_⟩
  apply read_of_ae (M := M) hx _ _ (.inr ⟨C,hc,ho⟩)
  filter_upwards [h,(field_iff.mp (on_iff.mp ho)).1] with q h k
  by_cases hq : q ∈ C
  · exact h hq
  · rw [k hq]; exact le_top

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
