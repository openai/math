module

public import OAI.NumberTheory.Langlands.ED.Code.StarProof.Vest
public import OAI.NumberTheory.Langlands.ED.Code.Masks

/-!
# Lifting theta columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

namespace StarProof

variable {n I J K : Type} [Fintype n]

variable {C : Ac.{0}} {T : Target C}

lemma through (hT : T.Effective) {X Y Z U : C} {i : Mor X Y} {g : Mor Y Z}
    (h : T.short i g) {v : Mor U Y} (eq : v ≫ₐ g = 0) : ∃ f, f ≫ₐ i = v := by
  obtain ⟨r⟩ := hT.realization
  rw [r.short_iff] at h
  obtain ⟨f,e⟩ := (r.bijective _ _).2 (h.exact.lift h.monic (r.j.map v)
    (by rw [← r.j.map_seq, eq, r.j.map_zero]))
  exact ⟨f,(r.bijective _ _).1 (by rw [r.j.map_seq, e, h.exact.lift_seq])⟩

variable [Division] [TorsionData] [Phases] [PhaseLaws] [TorsionLaws] [Division.Laws]
    [UnaryLaws] [InfiniteLaws] [PencilExtension.{0}]
variable {A : Diagram n C} (h : IsPencil T Set.univ A)
variable [Fintype I] [Fintype J] {S : Panel J} {s : Stripe I n}
include h

lemma up (hT : T.Effective) (ok : S.OK) (hs : s.Good S)
    (hd : Denominators A s.row) (b : I → P) {g : I → P → K0}
    (hg : ∀ i, g i ∈ code (s.d-1) (s.u i - b i)) :
    ∃ f : Mor (A 0) (s.inObj A), ∀ i j,
      f ≫ₐ s.inc S A ≫ₐ bipro.proj _ (i,j) =
        T.scalar (g i (S.pt j)) (A 0) ≫ₐ ratio A s.row (S.pt j + b i) 0 := by
  let u (a : I × J) := g a.1 (S.pt a.2)
  let z (a : I × J) := S.pt a.2 + b a.1
  let v (a : I × J) := u a • thetaAlong s.row (z a)
  let W := -Width.sq s.row
  have hw : 0 - W = Width.sq s.row := by simp [W]
  have hv (a) : v a ∈ gamma (0-W) := by
    rw [hw]
    exact (gamma _).smul_mem _ (thetaAlong_mem ..)
  have e (a) : A.act W 0 (thetaAlong s.row 0) ≫ₐ
      T.scalar (u a) (A 0) ≫ₐ ratio A s.row (z a) 0 = A.act W 0 (v a) := by
    have k := ratio_natural h hd (z a) (Set.mem_univ W) (Set.mem_univ 0)
      (arrowOf _ _ (thetaAlong s.row 0))
    change A.act _ _ _ ≫ₐ _ = _ ≫ₐ A.act _ _ _ at k
    rw [hT.natural, ← Mor.seq_assoc, k, ratio_comp hd _ hw, ← h.act_smul_right]
  let r := s.comp S
  have eq :
      bipro.lift (fun a => T.scalar (u a) (A 0) ≫ₐ ratio A s.row (z a) 0) ≫ₐ
        r.test S A = 0 := by
    apply (hd.iso hw).cancel_left.mp
    rw [← Mor.seq_assoc, bipro.seq_lift, funext e, Mor.seq_zero]
    change _ ≫ₐ run A _ _ (testGrid r S) = 0
    apply bipro.ext_in
    intro k
    rw [run, Mor.seq_assoc, bipro.matrix_proj, bipro.lift_desc, Mor.zero_seq]
    have rt := (testRE ok ((s.good_comp S).mpr hs)).reg
    rw [Finset.sum_congr rfl (fun a _ => (h.act_mul (hv a) (rt k a)).symm), ← h.act_sum]
    convert h.act_zero W r.width using 2
    funext x
    rw [Finset.sum_apply]
    let y := s.row ⬝ᵥ x
    refine orthogonal ok hs x (fun i t => g i t * thetaBar (t + b i) y) ?_ k
    intro i
    change (fun t => phase t y * _) ∈ code _ (_ + y)
    have p := code_add_mul (hg i) (theta_shift (b i + y))
    rw [sub_add_cancel, ← add_assoc, sub_add_cancel] at p
    convert (code _ _).smul_mem (phase (b i) y)⁻¹ p using 1
    funext t
    simp only [thetaBar, phase_add_left, add_comm y, add_assoc,
      Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    field_simp [phase_ne]
  obtain ⟨f,hf⟩ := through hT (short h hT ok hs) eq
  exact ⟨f, fun i j => by rw [← Mor.seq_assoc, hf, bipro.lift_proj]⟩

end StarProof

end OAI.NumberTheory.Langlands.ED.Code
