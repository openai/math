module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Points
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Avoid

/-!
Divisor classes for torsion twists, boosting and the dual torsion
parameterization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable {L : Line M} {d : ℤ}

lemma hasDiv_iff (a : Γ) :
    L.HasDiv d a.val ↔
      L.pic = d • theta.pic + (P (tor (-a)) (𝟙 M)).pic := by
  rw [Line.HasDiv.iff_poincare, P_comm, tor_neg]
  rfl

lemma hasDiv_P (a : Γ) : (P (tor a) (𝟙 M)).HasDiv 0 (-a).val := by
  rw [hasDiv_iff, zero_smul, zero_add, neg_neg]

lemma stepM_minusProj (a : Γ) :
    stepM (-a) 1 = Curve.aux.minusProj (torpt a) := by
  rw [stepM_one, tor_neg]
  rfl

lemma pointL_eq (a : Γ) : pointL a = Curve.aux.thetaAt (torpt a) := by
  rw [pointL, stepM_minusProj]; rfl

lemma pointS_eq (a : Γ) : pointS a = Curve.aux.zAt (torpt a) := by
  rw [pointS, stepM_minusProj]; rfl

lemma hasDiv_pointL (a : Γ) : (pointL a).HasDiv 1 a.val := by
  rw [pointL_eq]; exact .thetaAt a.val

variable [CubeLaw]

lemma IsTwist.hasDiv (h : IsTwist L d) : ∃ a : Γ, L.HasDiv d a.val := by
  obtain ⟨b,hb⟩ := h.exists_pic
  exact ⟨-b,(hasDiv_iff (-b)).mpr (by rw [neg_neg, hb])⟩

lemma hasDiv_divL (D : Finset Γ) : (divL D).HasDiv D.card (∑ a ∈ D, a).val := by
  simpa [divL] using Line.HasDiv.sum (S := D) (fun a _ => hasDiv_pointL a)

/-- A divisor in the given class, reduced and supported on torsion
outside the forbidden set. -/
lemma IsTwist.exists_divL (h : IsTwist L d) (hd : 2 ≤ d) (S : Finset Γ) :
    ∃ D : Finset Γ, (D.card : ℤ) = d ∧ Disjoint D S ∧ (divL D).pic = L.pic := by
  obtain ⟨a,ha⟩ := h.hasDiv
  have h2 (c : Γ) : Set.Finite {x : Γ | (2 : ℤ) • x = c} :=
    (Γ.zfiber 2 c).finite_toSet.subset fun _ hx =>
      (Γ.mem_zfiber (by decide : (2 : ℤ) ≠ 0)).mpr hx
  obtain ⟨D,hD,dis,hs⟩ := exists_finset_sum_disjoint h2 a d.toNat (by omega) S
  have hd' : (D.card : ℤ) = d := by omega
  have hdiv := hasDiv_divL D
  rw [hd', hs] at hdiv
  exact ⟨D,hd',dis,hdiv.pic_eq ha⟩

lemma IsTwist.boost (h : IsTwist L d) (hd : 2 ≤ d) (S : Finset Γ) :
    ∃ D : Finset Γ, (D.card : ℤ) = d ∧ Disjoint D S ∧
      ∃ s ∈ L.sects, ∀ x, evalT s x = 0 ↔ x ∈ D := by
  obtain ⟨D,hd',dis,hpic⟩ := h.exists_divL hd S
  obtain ⟨u,hu,hu'⟩ := Line.pic_eq.mp hpic
  refine ⟨D,hd',dis,_,Line.mul_mem_sub hu (divS_mem D),fun x => ?_⟩
  have : IsUnit (evalT u x) := hu'.map (Fn.eval (torpt x))
  rw [map_mul, Pi.mul_apply, this.mul_right_eq_zero, evalT_divS_zero]

variable [Unary]

omit [CubeLaw] in
lemma pic_P_injective :
    Function.Injective (fun a => (P (tor a) (𝟙 M)).pic) := by
  intro a b h
  exact neg_injective (Subtype.ext (((hasDiv_P a).pic_eq_iff (hasDiv_P b)).mp h).2)

lemma pic_torLine_injective [Fintype I] :
    Function.Injective (fun a : I → Γ => (torLine a).pic) := by
  classical
  intro a b h
  funext i
  let w : I → ℤ := Pi.single i 1
  have hp : ((torLine a).pull (path 0 w)).pic = ((torLine b).pull (path 0 w)).pic := by
    rw [Line.pic_pull, Line.pic_pull]; exact congrArg _ h
  rw [pic_pull_torLine_path, pic_pull_torLine_path] at hp
  simpa [rowT, w, Pi.single_apply, ite_smul] using pic_P_injective hp

namespace IsTwist

lemma finite (h : IsTwist L d) : Module.Finite KB L.sects :=
  h.hasDiv.choose_spec.finite

lemma finrank_sects (h : IsTwist L d) (hd : 0 < d) :
    Module.finrank KB L.sects = d.toNat :=
  h.hasDiv.choose_spec.finrank_pos hd

lemma subsingleton_neg (h : IsTwist L d) (hd : d < 0) :
    Subsingleton L.sects :=
  h.hasDiv.choose_spec.subsingleton_neg hd

lemma unique (h : IsTwist L d) {e : ℤ} (g : IsTwist L e) : d = e :=
  (Unary.unique h.hasDiv.choose_spec g.hasDiv.choose_spec).1

lemma isUnit (h : IsTwist L 0) {s : M.Fn} (hs : s ∈ L.sects) (hne : s ≠ 0) :
    IsUnit s := by
  obtain ⟨a,ha⟩ := h.hasDiv
  have ha0 : a.val = 0 := by
    by_contra hne'
    have := ha.subsingleton_ne rfl hne'
    exact hne (congrArg Subtype.val (Subsingleton.elim (⟨s,hs⟩ : L.sects) 0))
  rw [ha0] at ha
  have he : (0 : Line M).pic = L.pic := Line.HasDiv.zero.pic_eq ha
  obtain ⟨u,hu,hu'⟩ := Line.pic_eq.mp he
  rw [sub_zero] at hu
  have h1 : Module.finrank KB L.sects = 1 := by
    simp [ha.finrank_sects, Line.HasDiv.h0]
  have hs' : (⟨s,hs⟩ : L.sects) ≠ 0 := fun h => hne (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hs').mp h1 ⟨u,hu⟩
  have he : c • s = u := congrArg Subtype.val hc
  rw [← he, Algebra.smul_def] at hu'
  exact isUnit_of_mul_isUnit_right hu'

end IsTwist

end OAI.NumberTheory.BSD.RADCOM.C11EC
