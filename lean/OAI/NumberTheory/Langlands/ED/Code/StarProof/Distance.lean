module

public import OAI.NumberTheory.Langlands.ED.Code.StarAction
public import OAI.NumberTheory.Langlands.ED.Code.Masks

/-!
# Denominators at fractional steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac
namespace StarProof

variable {n : Type} [Fintype n] {C : Ac}

private lemma both {X Y Z W : C}
    {g : Mor W X} {f : Mor X Y} {h : Mor Y Z}
    (hl : (g ≫ₐ f).IsIso) (hr : (f ≫ₐ h).IsIso) :
    f.IsIso := by
  obtain ⟨a,_,ha⟩ := hl
  obtain ⟨b,hb,_⟩ := hr
  rw [← Mor.seq_assoc] at ha
  rw [Mor.seq_assoc] at hb
  have e : a ≫ₐ g = h ≫ₐ b := by
    calc
      _ = (a ≫ₐ g) ≫ₐ f ≫ₐ h ≫ₐ b := by rw [hb, Mor.seq_aid]
      _ = _ := by rw [← Mor.seq_assoc, ha, Mor.aid_seq]
  exact ⟨_,by rw [e,hb],ha⟩

variable [Division]

def steps (A : Diagram n C) : AddSubgroup (Width n) where
  carrier := {S | ∀ W V, V-W = S → Nonempty (IsoA (A W) (A V))}
  zero_mem' W V h := by rw [sub_eq_zero.mp h]; exact ⟨.refl _⟩
  add_mem' {S R} hs hr W V h := by
    obtain ⟨i⟩ := hs W (W+S) (by abel)
    obtain ⟨j⟩ := hr (W+S) V (by rw [← sub_sub, h]; abel)
    exact ⟨i.trans j⟩
  neg_mem' {S} hs W V h := by
    obtain ⟨i⟩ := hs V W (by rw [← neg_sub V W,h,neg_neg])
    exact ⟨i.symm⟩

variable [TorsionData] [TorsionLaws] [Phases] [PhaseLaws] [UnaryLaws]

private lemma factor (m : ℤ) (q : n → P) :
    ∃ g ∈ gamma (Width.sq ((m : ℚ) • q) - Width.sq q),
      thetaAlong ((m : ℚ) • q) 0 = g * thetaAlong q 0 := by
  have h := TorsionLaws.scale TorsionLaws.theta_mem m
  rw [mul_one, ← code_no_twist] at h
  obtain ⟨f,⟨hf,e⟩,_⟩ := code_div (t := fun _ : Unit => 0) h
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => by simp [TorsionLaws.zero_iff])
  simp [code_no_twist] at hf
  have hg := gamma_of_unary (TorsionLaws.tower _ hf) q
  rw [Width.sq_smul]
  push_cast at hg
  rw [sub_smul,one_smul] at hg
  refine ⟨_,hg,?_⟩
  funext y
  simpa [thetaAlong,thetaBar,smul_dotProduct,Rat.smul_def] using e (q ⬝ᵥ y)

variable {A : Diagram n C} {T : Target C} (ha : IsPencil T Set.univ A) [InfiniteLaws]

include ha

lemma shorter (q : n → P) (m : ℤ) (h : Denominators A ((m : ℚ) • q)) :
    Width.sq q ∈ steps A := by
  intro W V hv
  let p := (m : ℚ) • q
  let U := V - Width.sq p
  let Z := W + Width.sq p
  obtain ⟨g,hg,e⟩ := factor m q
  have fq : thetaAlong q 0 ∈ gamma (V-W) := by rw [hv]; exact thetaAlong_mem ..
  change g ∈ gamma (Width.sq p - _) at hg
  have l : g ∈ gamma (W-U) := by
    rwa [show W-U = Width.sq p - Width.sq q by unfold U; rw [← hv]; abel]
  have r : g ∈ gamma (Z-V) := by
    rwa [show Z-V = Width.sq p - Width.sq q by unfold Z; rw [← hv]; abel]
  have h₁ := h.iso (show V-U = Width.sq p by unfold U; abel)
  have h₂ := h.iso (show Z-W = Width.sq p by unfold Z; abel)
  rw [e,ha.act_mul l fq] at h₁
  rw [e,mul_comm,ha.act_mul fq r] at h₂
  exact ⟨(both h₁ h₂).iso⟩

lemma shift {p : n → P} (hd : Denominators A p) (r : ℚ) :
    r • Width.sq p ∈ steps A := by
  have ne : (r.den : ℚ) ≠ 0 := by positivity
  let q := (r.den : ℚ)⁻¹ • p
  have eq : (r.den : ℚ) • q = p := by simp [q,smul_smul,ne]
  have h := shorter ha q (r.den : ℤ) (by simpa only [Int.cast_natCast,eq])
  rw [← eq,Width.sq_smul,smul_smul,mul_comm,sq,mul_assoc,r.den_mul_eq_num,
      ← Int.cast_natCast r.den, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
  exact (steps A).zsmul_mem h _

lemma middle {B : Mat} (hs : B.IsSymm) {L : Rows n}
    (h : ∀ p : Dir, vp p ᵥ* L ≠ 0 → Denominators A (vp p ᵥ* L)) :
    middleWidth B L ∈ steps A := by
  let d := (B.det : ℚ)⁻¹
  have det : (mp B).det = (B.det : P) := by simp [det_fin_two]
  have e : centerWidth B =
      (-(B 1 1 + (B 0 1 : ℚ))*d) • Width.sq (vp ![1,0]) +
      (-(B 0 0 + (B 0 1 : ℚ))*d) • Width.sq (vp ![0,1]) +
      (B 0 1*d) • Width.sq (vp ![1,1]) := by
    apply Width.ext
    rw [centerWidth_val hs, Matrix.inv_def, det, adjugate_fin_two]
    intro i j
    simp [Width.sq_val, vecMulVec, Rat.smul_def, d]
    fin_cases i <;> fin_cases j <;> simp [hs.apply 0 1] <;> ring
  have pay (p : Dir) (r : ℚ) : r • Width.sq (vp p ᵥ* L) ∈ steps A := by
    by_cases hp : vp p ᵥ* L = 0
    · simp [hp]
    · exact shift ha (h _ hp) r
  simp only [middleWidth,e,Width.add_pull,Width.smul_pull,Width.sq_pull]
  exact add_mem (add_mem (pay _ _) (pay _ _)) (pay _ _)

end StarProof

end OAI.NumberTheory.Langlands.ED.Code
