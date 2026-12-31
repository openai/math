module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arioso.Aria
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Root.Uniform
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Cyc.StudyRoots
import OAI.NumberTheory.Langlands.Fr.Travel
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-!
If paths extend to analytic Gauss families on every bounded subdisk,
then they supply Arioso.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open Cyc LatticeModifications FieldSetup Scope Filter BLine

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma inset {b : Box (K p)} (hb : b.set ⊆ punct p) :
    ∃ U, IsOpen U ∧ U ⊆ punct p ∧ b.set ⊆ U ∧
      ∃ (x : K p → Pt p) (r d : ℝ), r < 1 ∧ 0 < d ∧
        (∀ z, ‖(x z).val‖ ≤ r) ∧ (∀ z, d ≤ v (x z).val) ∧
        ∀ z, pt z ∈ U → (x z).val = z := by
  classical
  let o : Pt p := default
  obtain ⟨y,hy,h⟩ := b.isCompact.exists_isMaxOn b.isConnected.nonempty
    (continuous_eval 0).continuousOn
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (hb hy).2 o.property.disk.norm_lt)
  let U := punct p ∩ {z | z 0 < r}
  have hu : IsOpen U := (isOpen_punct _).inter (isOpen_lt (continuous_eval _) continuous_const)
  let x z := if pt z ∈ U then Pt.at z else o
  have xe z (hz : pt z ∈ U) : (x z).val = z := by
    simp [x,hz, Pt.val_at (pt_mem_punct.mp hz.1)]
  obtain ⟨hyr,hor⟩ := max_lt_iff.mp hr
  have rpos := o.property.norm_pos.trans hor
  have xr z : ‖(x z).val‖ ≤ r := by
    by_cases hz : pt z ∈ U
    · rw [xe z hz]
      simpa [pt_apply] using (show pt z 0 ≤ r from le_of_lt hz.2)
    · simpa [x,hz] using hor.le
  refine ⟨U,hu,Set.inter_subset_left,
    fun _ hz => ⟨hb hz, lt_of_le_of_lt (h hz) hyr⟩, x,r,
    ((p.val:ℝ)-1) * (-Real.log r), hr',
    mul_pos (psub _) (neg_pos.mpr (Real.log_neg rpos hr')), xr, fun z => ?_,xe⟩
  exact mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log (x z).property.norm_pos (xr z))) (psub _).le

lemma arioso_of_wood [Fr.API p] [Digit.ShellAPI] (t : Pt p → Traj p ι)
    (h : ∀ (x : K p → Pt p) (r : Subring (K p → FrameC p)) (d : ℝ),
      0 < d → (∀ z, d ≤ v (x z).val) → UniformRing r →
      (fun z => algebraMap _ (FrameC p) (B (x z).val)) ∈ r →
      let T := t ∘ x
      (∀ z z', (T z).Λ = (T z').Λ) ∧
        StepOn (fun u z => (T z).M u) (Digit.slit p) ∧
        ∀ u ∈ Digit.slit p, Regular r (fun z => (T z).M u)) :
    Arioso t := by
  intro b hb
  obtain ⟨U,ho,hu,hb',x,r,d,hr,hd,hx,hv,xe⟩ := inset hb

  refine ⟨U,ho,hu,hb', fun s hU hid H hH => ?_⟩
  let y := fun z => (x z).val
  have rot : Gauss.Root (roots y) := roots_spec (fun z => (x z).property.disk)
  have reg := roots_wRegOn hU ho hu hid (x := y) xe
  let T := t ∘ x
  obtain ⟨lat,step,mat⟩ := h x rot.ring d hd hv rot.uniformRing
    (regular_B hr (x := y) hx)
  have ar : Fr.Analytic s U (fun z => (T z).M) :=
    ⟨step,
     fun u hu i j => Fr.approximates_of_regular (σ := id) reg ((mat u hu).val i j),
     fun u hu i j => Fr.approximates_of_regular (σ := id) reg ((mat u hu).inv i j),
     fun _ _ => Fr.height_eq_of_red (fun u hu => (mat u hu).red _ _)⟩
  obtain ⟨n,b₀,b₁⟩ := ((ar.charts (le_refl 0)).and (ar.charts hH)).exists
  let g := Period.uniform p ι ^ n
  refine ⟨⟨(T 0).Λ, g⁻¹, g⟩, T, fun z hz => ?_, fun z => ⟨lat 0 z,b₁.bounds z⟩,
    ar.ht,b₀.movesOn le_rfl,b₁.movesOn hH⟩
  exact congrArg t (Subtype.ext (xe _ hz))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
