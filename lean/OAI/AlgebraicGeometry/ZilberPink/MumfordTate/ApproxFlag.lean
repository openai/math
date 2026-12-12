module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightLog
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Width

/-!
# Approximate flag at a column
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid
variable [M : World] [Arith M]
variable {I : Type} [DecidableEq I] [Fintype I]
variable {k : ★ℝ}

lemma mist_cost (hk : Huge k) (a : ℝ) : BoundLE (Mist (Poly k)) (Cost k a) := by
  intro x _ h q _
  have z := ((Limited.ratCast q).neg.cost_rpow hk).poly
  have l := h (RealAPI.rpow_nonneg hk.nonneg _) z
  rw [RealAPI.rpow_neg hk.nonneg,mul_inv_lt_iff₀
    (RealAPI.rpow_pos_of_pos hk.pos _),one_mul] at l
  exact l.le

abbrev Surf (k : ★ℝ) := Mist (Poly (sExp k))

def ApproxFlag (k : ★ℝ) (F : Tape (★ℂ) I) (z : Matrix I Unit (★ℂ)) :=
  ∃ A, MaxEntry (Surf k) (A - (1 : Matrix I I _)) ∧ (A * z).col () ∈ F 0

variable {F : Tape (★ℂ) I} {z : Matrix I Unit (★ℂ)}

variable [Giant k]
local instance : Giant (sExp k) := ⟨Giant.huge.exp⟩

lemma leans (h : z.col () ∈ F 0) : ApproxFlag k F z :=
  ⟨1,by rw [sub_self]; exact .zero, by rwa [Matrix.one_mul]⟩

lemma leans_of_near {y : Matrix I Unit (★ℂ)} (h : y.col () ∈ F 0)
    (near : MaxEntry (Surf k) (y-z))
    (unit : ∀ i, z i () ≠ 0 → 1 ≤ abv (★ℝ) (z i ())) :
    ApproxFlag k F z := by
  by_cases e : z.col () = 0
  · exact leans (e ▸ zero_mem _)
  obtain ⟨i,n⟩ : ∃ i, z i () ≠ 0 := Function.ne_iff.mp e
  let r : Matrix Unit I (★ℂ) := (z i ())⁻¹ • eye _ i
  have rr : r * z = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [r,mul_apply,eye_apply,n]
  have c : MaxEntry (Poly (sExp k)) r := by
    have u : Holds (Poly (sExp k)) (z i ())⁻¹ :=
      (Poly.one Giant.huge).of_le (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (unit i n))
    exact (max_basisMap (p := Poly (sExp k)) _).transpose.smul u
  refine ⟨(y-z)*r+1,by rw [add_sub_cancel_right];exact near.mul c,?_⟩
  rwa [Matrix.add_mul,Matrix.mul_assoc,rr,Matrix.mul_one,Matrix.one_mul,sub_add_cancel]

omit [Giant k] [DecidableEq I] [Fintype I] in
lemma jump_map {n} (f : Fits n F) (h : z.col () ∈ F 0) : Maps (ModuleFlag.jump 0) F z := by
  intro p x hx
  by_cases a : 0 < p
  · rw [ModuleFlag.mem_jump.mp hx a,mulVec_zero]; exact zero_mem _
  apply f.anti (le_of_not_gt a)
  rw [show z *ᵥ x = x () • z.col () by ext; simp [mulVec,dotProduct,mul_comm]]
  exact (F _).smul_mem _ h

lemma ApproxFlag.map {n} (l : ApproxFlag k F z) (f : Fits n F) :
    ∃ G, NearFlags (Surf k) F G ∧ Fits n G ∧ Maps (ModuleFlag.jump 0) G z := by
  obtain ⟨A,d,h⟩ := l
  obtain ⟨g,rfl⟩ := d.mist_unit
  have pert : Pert (Surf k) g := .of_both d d.mist_both
  refine ⟨_,⟨_,pert.inv,rfl⟩,f.push (Units.isUnit _),jump_map (f.push (Units.isUnit _))
    ⟨_,h,?_⟩⟩
  change g⁻¹.val *ᵥ g.val *ᵥ z.col () = _
  rw [mulVec_mulVec,Units.inv_mul,one_mulVec]

open ValuedLattice
variable [BandRules M] [FrameIx I]
variable {β : ★ℝ} {b : ValuedLattice (sLog k)} {v : ℕ} {N : ℕ → ℕ}

abbrev sea (z : Matrix I Unit (★ℤ)) := (z.map zReal).map cxMap

lemma ApproxFlag.arrow {D} {z : Matrix I Unit (★ℤ)}
    (l : ApproxFlag k F (sea z)) (g : ComparisonGauge (Subpower k) 1 D (z.map zReal))
    (h : Case.Good k ⟨F,F,D⟩) {J} (j : Valid k J) (d : BandSelector k β v N b) :
    Arr (J.zMap z) (d.run J (Case.marker Unit)) (d.run J ⟨F,F,D⟩) := by
  obtain ⟨n,c⟩ := h
  obtain ⟨G,e,f,m⟩ := l.map c.active
  have good : Case.Good k ⟨G,G,D⟩ := ⟨n,f,f,c.gauge⟩
  rw [d.stable j c.good good
    ⟨e.relax (mist_cost d.huge.exp _),
      ⟨1,zero_lt_one,e.relax (d.gap_end.poly.mist.trans (mist_cost d.gap_end.lower _))⟩,
      GaugeClose.refl _⟩]
  exact d.arr j Case.good_marker good ⟨m,m,g⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
