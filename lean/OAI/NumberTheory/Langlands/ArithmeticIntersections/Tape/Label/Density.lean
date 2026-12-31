module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Regular profiles are dense, and all kernels are visible
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Filter Multiplicative
open scoped Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}
variable [T2Space G] [SecondCountableTopology G]

omit [T2Space G] in
/-- Approximate by continuous profiles. -/
lemma approx_continuous (f : Profile G) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Profile G, Continuous g.toFun ∧ dist g f < ε := by
  obtain ⟨a,-,-,-,-,h⟩ := Profile.exists_approx_identity (G := G)
  obtain ⟨n,hn⟩ := ((h.1 f).eventually (Metric.ball_mem_nhds _ he)).exists
  exact ⟨(a n).convolve f,Profile.continuous_convolve ..,hn⟩

variable [LengthComplete R.G]

namespace Separation

include hl ht
variable (sep : l.Separation)
include sep

/-- Upper target lsc; sandwich uniformly on all translations. -/
lemma approx_tariff_lsc (hw : 0 < w)
    (hf : LowerSemicontinuous f.toFun) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℝ, ∃ h : Profile G,
      LowerSemicontinuous h.toFun ∧ l.Tariff w h (C * Real.exp s) ∧
      h ≤ f.right (ofAdd s,1) ∧ dist h (f.right (ofAdd s,1)) < ε := by
  obtain ⟨g,cg,le,gap,near⟩ := Profile.exists_continuous_minorant (.of_forall hf) he
  obtain ⟨C,H⟩ := sep.sandwich_tariff hl ht hw cg.upperSemicontinuous hf gap
  refine ⟨C,fun s => ?_⟩
  obtain ⟨h,c,t,a,b⟩ := H s
  refine ⟨h,c,t,b,lt_of_le_of_lt ?_ near⟩
  rw [Profile.dist_of_le b, Profile.dist_of_le le, mass_right]
  exact sub_le_sub_left (by simpa using mass_le_mass a) _

lemma approx_tariff (hw : 0 < w)
    (f : Profile G) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ s : ℝ, ∃ h : Profile G,
      LowerSemicontinuous h.toFun ∧ l.Tariff w h (C * Real.exp s) ∧
      dist h (f.right (ofAdd s,1)) < ε := by
  obtain ⟨g,cg,near⟩ := approx_continuous f (half_pos he)
  obtain ⟨C,H⟩ := sep.approx_tariff_lsc hl ht hw cg.lowerSemicontinuous (half_pos he)
  refine ⟨C,fun s => ?_⟩
  obtain ⟨h,c,t,-,n⟩ := H s
  refine ⟨h,c,t,lt_of_le_of_lt (dist_triangle _ (g.right (ofAdd s,1)) _) ?_⟩
  rw [dist_right]
  exact (add_lt_add n near).trans_eq (add_halves _)

lemma dense : Dense {f : Profile G | l.Regular f ∧ LowerSemicontinuous f.toFun} := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨_,H⟩ := sep.approx_tariff hl ht zero_lt_one f he
  obtain ⟨h,c,t,n⟩ := H 0
  rw [show ((ofAdd 0,1) : TimeGroup G) = 1 from rfl, right_one, dist_comm] at n
  exact ⟨h,⟨t.regular hl ht,c⟩,n⟩

lemma approx_inc (hf : LowerSemicontinuous f.toFun) :
    ∃ g : ℕ → Profile G, Monotone g ∧ Tendsto g atTop (𝓝 f) ∧
      ∀ n, l.Regular (g n) ∧ LowerSemicontinuous (g n).toFun ∧ g n ≤ f := by
  obtain ⟨u,-,pos,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ex (n) : ∃ h : Profile G, l.Regular h ∧ LowerSemicontinuous h.toFun ∧
      h ≤ f ∧ dist h f < u n := by
    obtain ⟨_,H⟩ := sep.approx_tariff_lsc hl ht zero_lt_one hf (pos n)
    obtain ⟨h,c,g,k⟩ := H 0
    rw [show ((ofAdd 0,1) : TimeGroup G) = 1 from rfl, right_one] at k
    exact ⟨h,g.regular hl ht,c,k⟩
  choose h r c le d using ex
  let g : ℕ → Profile G := Nat.rec (h 0) (fun n q => q ⊔ h (n+1))
  have step (n) : g (n+1) = g n ⊔ h (n+1) := rfl
  have ok (n) : l.Regular (g n) ∧ LowerSemicontinuous (g n).toFun ∧ g n ≤ f := by
    induction n with
    | zero => exact ⟨r 0,c 0,le 0⟩
    | succ n ih =>
      rw [step]
      exact ⟨ih.1.sup hl ht (r _), ih.2.1.sup (c _), sup_le ih.2.2 (le _)⟩
  refine ⟨g,monotone_nat_of_le_succ (fun n => by rw [step]; exact le_sup_left),?_,ok⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => le_trans ?_ (d n).le) t
  have hs : h n ≤ g n := by
    cases n with
    | zero => exact le_refl _
    | succ n => rw [step]; exact le_sup_right
  rw [Profile.dist_of_le (ok n).2.2, Profile.dist_of_le (le n)]
  exact sub_le_sub_left (mass_le_mass hs) _

lemma visible_slot (B w f) : (t.S B w).Visible (l.slotK B w f) := by
  refine closure_mono ?_ (mem_closure_image
    (hl.slot_laws ht B w).toIsKernel.continuous.continuousAt (sep.dense hl ht f))
  rintro _ ⟨g,⟨r,_⟩,rfl⟩
  exact r B w

lemma visible_kernel (hw : 0 ≤ w) (f) : (t.T w).Visible (l.kernel w f) := by
  refine closure_mono ?_ (mem_closure_image
    (hl.kernel_laws ht hw).continuous.continuousAt (sep.dense hl ht f))
  rintro _ ⟨g,⟨r,_⟩,rfl⟩
  exact r.kernel_rat hl ht hw

lemma visible_cell (B w) {s} (hs : MeasurableSet s) :
    (t.S B w).Visible (l.cell B w s) := by
  rw [← compl_compl s, ← hl.slot_bar_self ht _ _ hs.compl]
  exact sep.visible_slot hl ht _ _ _

end Separation
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
