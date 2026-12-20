module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Slot

/-!

# Covariance

Apply the real rigidity lemma to limiting studies (arbitrary weights).
First use a spare slot to move a null argument entirely into the spare
slot. Then do it again for the general case, using null vanishing of
the corrected kernel. This second move leaves an unknown "trace"
coefficient. Two tests on the east (x) axis, with same or independent
inputs, and the axisGram result of pure trace refinement, identify it.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {A : ℕ → Arena κ} [∀ n, (A n).Valid] {u : Line}
  {m : ℕ → ℕ} {p : Plans A m} {l : ℕ}

def targetCov (κ : Bool → ℝ) (α : ℝ) (i j : Bool) (s t : Param l) :=
  α * (J s t ^ 2 + kij κ i j / 2 * J s s * J t t)

/-- Masks. -/
abbrev Masks (m : ℕ → ℕ) (l : ℕ) := ∀ n, Mask (m n) l

def Line.limit (u : Line) (f : ℕ → ℝ) := u.st (u.g f)

theorem Line.toLimit {f : ℕ → ℝ} (h : u.g f ≼ 1) :
    Tendsto f u.l (𝓝 (u.limit f)) :=
  u.limit_iff.mp (u.st_spec h)

namespace Masks

variable (r : Masks m l)

abbrev next : Masks m (l+1) := fun n => (r n).next
abbrev rest : Masks m l := fun n => (r n).rest

def mass (u : Line) := u.limit (fun n => (r n).mass)

theorem tendsto (u : Line) :
    Tendsto (fun n => (r n).mass) u.l (𝓝 (r.mass u)) :=
  Line.toLimit (by gtrop u [fun n => (r n).mass_nn, fun n => (r n).mass_le])

theorem next_mass (u : Line) : r.next.mass u = r.mass u := by
  simp [mass, next, Mask.next_mass]

theorem one_mass (u : Line) : (1 : Masks m l).mass u = 1 := by
  refine tendsto_nhds_unique (tendsto ..) ?_
  simp only [Pi.one_apply, Mask.mass_one]
  exact tendsto_const_nhds

end Masks

namespace Plans
variable (p) (u : Line)

def ker (r : Masks m l) (i j : Bool) (s t : Param l) :=
  u.limit (fun n => (p n).study (r n) i j s t)

def alpha := u.limit (fun n => (p n).B) / 4

def east (i j : Bool) := u.limit (fun n => (p n).eastDiag i j)

def traceCoeff (i j) := p.east u i j - p.alpha u

end Plans

namespace Ready
variable (h : Ready u p)
include h

theorem sizeGG (s : Param l) (i) :
    u.g (fun n => ((p n).sizeAt s).GG i) ≼ 1 :=
  h.resize_GG (rad_nn _) (rad_nn _) i

theorem sizegg (s : Param l) (i) :
    u.g (fun n => ((p n).sizeAt s).gg i) ≼ 1 :=
  u.bdd_of_le (fun _ => Plan.gg_nn ..) (fun _ => Plan.gg_le ..) (h.sizeGG s i)

omit [∀ n, (A n).Valid] in
theorem sizeS (s : Param l) :
    u.g (fun n => ((p n).sizeAt s).S) ≼ 1 := by
  gtrop u [h.S, fun n => (p n).resize_S (rad s.1) (rad s.2)] with [Plan.sizeAt]

theorem nullCost (s : Param l) (i) :
    u.g (fun n => (p n).nullCost i s) ≺ 1 := by
  gtrop u [h.comparison i] with [Plan.nullCost]

theorem meanG (s : Param l) (i) :
    u.g (fun n => ‖(p n).meanG i s‖) ≼ 1 := by
  gtrop u [fun n => (p n).meanG_le i s, h.sizegg s i]

theorem meanG_null {s : Param l} (hs : J s s = 0) (i) :
    u.g (fun n => ‖(p n).meanG i s‖) ≺ 1 := by
  gtrop u [h.g_T i] with [Plan.meanG_null _ _ hs, norm_smul]

variable (r : Masks m l) (i j : Bool)

theorem studyBound (s t) :
    u.g (fun n => (p n).study (r n) i j s t) ≼ 1 := by
  gtrop u [h.sizegg s i, h.sizegg t j, h.sizeS s, h.sizeS t,
    fun n => (p n).study_le (r n) i j s t]

theorem toKer (s t) :
    Tendsto (fun n => (p n).study (r n) i j s t) u.l (𝓝 (p.ker u r i j s t)) :=
  Line.toLimit (h.studyBound r i j s t)

theorem ker_nn (s) {t} (ht : J t t = 0) :
    0 ≤ p.ker u r i j s t := by
  apply u.c_ale.mp
  gtrop u [u.limit_iff.mpr (h.toKer r i j s t),
    fun n => (p n).study_lower (r n) i j s ht, h.sizeGG s i, h.nullCost t j]

omit h [∀ n, (A n).Valid] in
theorem ker_symm (s t) :
    p.ker u r i j s t = p.ker u r j i t s := by
  unfold Plans.ker
  simp_rw [Plan.study_symm _ _ i j]

theorem rigid : Rigid (p.ker u r i j) where
  left t := IsQuad.limit (fun n => (p n).study_quad (r n) i j t)
    (fun s => h.toKer r i j s t)
  right s := by
    rw [show (p.ker u r i j s) = (fun t => p.ker u r j i t s)
        from funext (ker_symm r i j s)]
    exact IsQuad.limit (fun n => (p n).study_quad (r n) j i s)
      (fun t => h.toKer r j i t s)
  nn s := h.ker_nn r i j s
  diag {t} ht := by
    refine tendsto_nhds_unique (h.toKer ..) (u.much_iff.mp ?_)
    gtrop u [fun n => (p n).study_diag (r n) i j ht,
      h.nullCost t i, h.nullCost t j, h.sizegg t j, h.sizeS t]
  orth {s t} ht ho := by
    have he : p.ker u r i j s t + p.ker u r.rest i j s t = 0 := by
      refine tendsto_nhds_unique ((h.toKer ..).add (h.toKer ..)) (u.much_iff.mp ?_)
      gtrop u [h.meanG s i, h.meanG_null ht j,
        fun n => abs_real_inner_le_norm ((p n).meanG i s) ((p n).meanG j t)]
        with [Masks.rest, Plan.study_add, Plan.study_orth _ _ _ ho]
    linarith only [he, h.ker_nn r i j s ht, h.ker_nn r.rest i j s ht]

theorem alpha_pos : 0 < p.alpha u := by
  apply u.c_pos.mp
  gtrop u [h.gap, u.limit_iff.mpr (Line.toLimit h.B), fun n => (p n).B_nn]
    with [Plans.alpha]

open Slot

omit h [∀ n, (A n).Valid] in
theorem ker_lift (s t) :
    p.ker u r.next i j (lift s) (lift t) = p.ker u r i j s t := by
  simp [Plans.ker, Masks.next, Plan.study_lift]

theorem toAlt :
    Tendsto (fun n => (p n).alt i j) u.l (𝓝 (4 * p.alpha u)) := by
  apply u.limit_iff.mp
  gtrop u [u.limit_iff.mpr (Line.toLimit h.B), fun n => (p n).alt_diff i j,
    h.gg j, h.S, h.comparison i, h.comparison j] with [Plans.alpha]

theorem ker_alt :
    p.ker u r.next i j (plus l) (minus l) = r.mass u * (4 * p.alpha u) := by
  apply tendsto_nhds_unique (h.toKer ..)
  simp only [Masks.next, Plan.study_alt]
  exact (r.tendsto u).mul (h.toAlt ..)

theorem ker_right (s) {t} (ht : J t t = 0) :
    p.ker u r i j s t = r.mass u * p.alpha u * J s t ^ 2 := by
  rw [← ker_lift]
  rw [(h.rigid r.next i j).transfer (by rwa [J_lift]) (spare l).null_r
    (spare l).cross (jm _) (jm _) (by rw [J_symm, jp])]
  rw [J_lift, h.ker_alt]
  ring

theorem ker_null (s t) (hn : J s s = 0 ∨ J t t = 0) :
    p.ker u r i j s t = r.mass u * p.alpha u * J s t ^ 2 := by
  rcases hn with hs | ht
  · rw [ker_symm, h.ker_right r j i t hs, J_symm]
  · exact h.ker_right r i j s ht

theorem toEast :
    Tendsto (fun n => (p n).eastDiag i j) u.l (𝓝 (p.east u i j)) :=
  Line.toLimit (by
    simpa only [Masks.next, Pi.one_apply, Plan.study_east, Mask.mass_one, one_mul]
      using h.studyBound (1 : Masks m 0).next i j (east 0) (east 0))

theorem ker_east :
    p.ker u r.next i j (east l) (east l) = r.mass u * p.east u i j := by
  apply tendsto_nhds_unique (h.toKer ..)
  simp only [Masks.next, Plan.study_east]
  exact (r.tendsto u).mul (h.toEast ..)

theorem ker_split (s t) :
    p.ker u r i j s t = r.mass u *
      (p.alpha u * J s t ^ 2 + p.traceCoeff u i j * J s s * J t t) := by
  rw [← ker_lift,
    (spare l).transfer (h.rigid ..) (h.ker_null r.next i j)
      (jp _) (jm _) (jp _) (jm _),
    h.ker_east, Masks.next_mass, J_lift, J_lift, J_lift, Plans.traceCoeff]
  ring

theorem toRow :
    Tendsto (fun n => (p n).eastRow i j) u.l (𝓝 (p.traceCoeff u i j)) := by
  obtain ⟨s,t,ho,hx,hy,hx',hy',hs,ht⟩ := east_pair
  have hk := h.toKer 1 i j s t
  rw [h.ker_split, Masks.one_mass, ho.zero, hs, ht] at hk
  simpa [Plan.study_east_pair _ _ _ ho hx hy hx' hy'] using hk

theorem coeff : p.traceCoeff u i j = kij κ i j * (p.alpha u / 2) := by
  have he : p.traceCoeff u i j -
      kij κ i j * ((p.east u i j - p.traceCoeff u i j)/2) = 0 := by
    apply tendsto_nhds_unique ((h.toRow ..).sub
      ((((h.toEast ..).sub (h.toRow ..)).div_const _).const_mul _))
    apply u.much_iff.mp
    gtrop u [h.axisGram (i,false) (j,false), h.e_pure i j false]
      with [Plan.east_gap]
  unfold Plans.traceCoeff at *
  linear_combination he

theorem ker_target (s t) :
    p.ker u r i j s t = r.mass u * targetCov κ (p.alpha u) i j s t := by
  rw [h.ker_split, h.coeff, targetCov]
  ring

theorem study_diff (s t) :
    u.g (fun n => avg (gauss _) (fun w =>
      (r n).f w * ((p n).H i j (eval w s) (eval w t) - targetCov κ (p.alpha u) i j s t))) ≺ 1 := by
  apply u.much_iff.mpr
  simp only [mul_sub, avg_sub, avg_mul_const]
  have hk := h.toKer r i j s t
  rw [h.ker_target] at hk
  rw [← sub_self (r.mass u * targetCov κ (p.alpha u) i j s t)]
  exact hk.sub ((r.tendsto u).mul_const _)

end Ready

private def switch (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

private theorem ple_switch : Pleasant switch := by
  refine (Pleasant.const (1 : ℝ)).mono ?_ ?_
  · unfold switch
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).stronglyMeasurable
  · intro x
    dsimp [switch]
    split <;> norm_num

private def switchMask {k : ℕ} {f : Col k l → ℝ} (hf : Pleasant f) : Mask k l where
  f w := switch (f w)
  nn w := by unfold switch; split <;> norm_num
  le w := by unfold switch; split <;> norm_num
  ple := ple_switch.comp hf

theorem Masks.abs_much {f : ∀ n, Col (m n) l → ℝ}
    (hf : ∀ n, Pleasant (f n))
    (h : ∀ r : Masks m l,
      u.g (fun n => avg (gauss _) (fun w => (r n).f w * f n w)) ≺ 1) :
    u.g (fun n => avg (gauss _) (fun w => |f n w|)) ≺ 1 := by
  let r : Masks m l := fun n => switchMask (hf n)
  have he (n w) : |f n w| = (r n).f w * f n w - (r.rest n).f w * f n w := by
    dsimp [r, Masks.rest, Mask.rest, switchMask, switch]
    split
    · rename_i hp; simp [abs_of_nonneg hp]
    · rename_i hp; simp [abs_of_neg (lt_of_not_ge hp)]
  gtrop u [h r, h r.rest] with [he, avg_sub]

/-- Covariance, in L¹. -/
theorem Ready.cov (h : Ready u p) (i j) (s t : Param l) :
    u.g (fun n => avg (gauss _) (fun w =>
      |(p n).H i j (eval w s) (eval w t) - targetCov κ (p.alpha u) i j s t|)) ≺ 1 :=
  Masks.abs_much (fun _ => by fun_prop) fun r => h.study_diff r i j s t

end OAI.NumberTheory.BSD.RADCOM.Frames
