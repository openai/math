module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Correspondence
public import OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory.RCF
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth
import all OAI.AlgebraicGeometry.ZilberPink.Nonstandard.RealSection

/-!
# Polynomial scale

The passage from scales to panels uses `Nonstandard.RealSection` and
`PeriodLemmas.RealTheory`.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

open OAI.NumberTheory.Transcendence.PeriodLemmas.RealTheory
open ComplexAPI

variable [M : World] [Arith M]

/-- Residue field at polynomial scale. -/
structure HeightScale where
  σ : Scale (★ ℝ)
  L : Subfield (★ ℝ)
  panel : σ.Panel ⊤ L

lemma at_scale {k : ★ ℝ} (h : Huge k) :
    ∃ f : HeightScale, ∀ x, f.σ.Bnd x ↔ Poly k |x| := by
  let s : Scale (★ ℝ) := {
    ring := {
      carrier := {x | Poly k |x|}
      zero_mem' := (Poly.zero h).of_le abs_zero.le
      one_mem' := (Poly.one h).of_le abs_one.le
      add_mem' := fun {_ _} a b => (Poly.add a b h).of_le (abs_add_le ..)
      neg_mem' := fun {x} a => Poly.of_le a (abs_neg x).le
      mul_mem' := fun {_ _} a b => (Poly.mul a b (abs_nonneg _) h).of_le (abs_mul ..).le }
    mono := fun h' a => Poly.of_le a h' }
  have : IsRealClosed (⊤ : Subfield (★ ℝ)) := rcf_top
  obtain ⟨L,-,p⟩ := s.panel s.small_bot le_top
  exact ⟨⟨s,L,p⟩,fun _ => Iff.rfl⟩

namespace HeightScale

variable (f : HeightScale)

structure Snap (x y : ★ ℝ) : Prop where
  mem : y ∈ f.L
  near : f.σ.Near x y

variable {f} {a b c d : ★ ℝ}

lemma Snap.add (h : f.Snap a b) (g : f.Snap c d) : f.Snap (a+c) (b+d) :=
  ⟨f.L.add_mem h.mem g.mem,h.near.add g.near⟩

lemma Snap.sub (h : f.Snap a b) (g : f.Snap c d) : f.Snap (a-c) (b-d) :=
  ⟨f.L.sub_mem h.mem g.mem,h.near.sub g.near⟩

lemma Snap.neg (h : f.Snap a b) : f.Snap (-a) (-b) :=
  ⟨f.L.neg_mem h.mem,h.near.neg⟩

lemma Snap.mul (h : f.Snap a b) (g : f.Snap c d) : f.Snap (a*c) (b*d) :=
  ⟨f.L.mul_mem h.mem g.mem,h.near.mul g.near
    (f.panel.small h.mem) (f.panel.small g.mem)⟩

lemma Snap.unique (h : f.Snap a b) (g : f.Snap a c) : b = c :=
  f.panel.small.eq h.mem g.mem (h.near.symm.trans g.near)

variable (f)

lemma snap_refl (h : a ∈ f.L) : f.Snap a a := ⟨h,by rfl⟩

lemma snap_exists (h : f.σ.Bnd a) : ∃ b, f.Snap a b :=
  let ⟨b,p,n⟩ := f.panel.snap trivial h
  ⟨b,p,n⟩

@[expose] def red : Link :=
  fun z w => f.Snap (cre z) (cre w) ∧ f.Snap (cim z) (cim w)
lemma real (h : f.Snap a b) : f.red a b := by
  rw [red,re_real,re_real,im_real,im_real]
  exact ⟨h,f.snap_refl f.L.zero_mem⟩

lemma real_refl (h : a ∈ f.L) : f.red a a := f.real (f.snap_refl h)

lemma i_refl : f.red cI cI := by
  rw [red,re_cI,im_cI]
  exact ⟨f.snap_refl f.L.zero_mem, f.snap_refl f.L.one_mem⟩

theorem cable : EntryCorrespondence f.red where
  zero := by
    rw [red,re_zero,im_zero]
    exact ⟨f.snap_refl f.L.zero_mem,f.snap_refl f.L.zero_mem⟩
  rat q := by simpa [coeRC] using f.real_refl (SubfieldClass.ratCast_mem f.L q)
  func p q := eq_of_re_im (p.1.unique q.1) (p.2.unique q.2)
  add p q := by
    rw [red,re_add,re_add,im_add,im_add]
    exact ⟨p.1.add q.1,p.2.add q.2⟩
  conj p := by
    rw [red,re_star,re_star,im_star,im_star]
    exact ⟨p.1,p.2.neg⟩
  ties := by
    intro _ _ _ _ p q
    rw [red,re_mul,re_mul,im_mul,im_mul]
    exact ⟨(p.1.mul q.1).sub (p.2.mul q.2), (p.1.mul q.2).add (p.2.mul q.1)⟩

private lemma re_abs (z : ★ ℂ) : |cre z| ≤ cnorm z := by
  rw [abs_le, neg_le]
  exact ⟨by simpa using re_le (-z), re_le z⟩

private lemma im_abs (z : ★ ℂ) : |cim z| ≤ cnorm z := by
  rw [abs_le, neg_le]
  exact ⟨by simpa using im_le (-z), im_le z⟩

private lemma norm_le (z : ★ ℂ) : |cnorm z| ≤ |cre z| + |cim z| := by
  rw [abs_of_nonneg (cnorm_nonneg z)]
  apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [cnorm_sq, add_sq, sq_abs, sq_abs]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

variable {z w : ★ ℂ}

lemma reduce (h : f.σ.Bnd (cnorm z)) : ∃ w, f.red z w := by
  obtain ⟨a,p⟩ := f.snap_exists (h.of_le (re_abs z))
  obtain ⟨b,q⟩ := f.snap_exists (h.of_le (im_abs z))
  have t := f.cable.add (f.real p) (f.cable.ties (f.real q) f.i_refl)
  rw [re_add_im] at t
  exact ⟨_,t⟩

lemma bnd (h : f.red z w) : f.σ.Bnd (cnorm z) :=
  ((h.1.near.bnd (f.panel.small h.1.mem)).abs.add
    (h.2.near.bnd (f.panel.small h.2.mem)).abs).of_le (norm_le z)

lemma red_zero : f.red z 0 ↔ f.σ.Tiny (cnorm z) := by
  rw [red,re_zero,im_zero]
  constructor
  · rintro ⟨⟨-,p⟩,⟨-,q⟩⟩
    exact ((p.of_tiny f.σ.tiny_zero).abs.add (q.of_tiny f.σ.tiny_zero).abs).of_le (norm_le z)
  · intro h
    refine ⟨⟨f.L.zero_mem,?_⟩,⟨f.L.zero_mem,?_⟩⟩
    · rw [Scale.Near, sub_zero]; exact h.of_le (re_abs z)
    · rw [Scale.Near, sub_zero]; exact h.of_le (im_abs z)

lemma congr {x : ★ ℂ} (h : f.red z w) (t : f.σ.Tiny (cnorm (x-z))) : f.red x w := by
  simpa using f.cable.add (f.red_zero.mpr t) h

end HeightScale
end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
