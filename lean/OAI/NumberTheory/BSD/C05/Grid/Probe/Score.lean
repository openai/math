module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.BSD.C04.Herm.Det
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Interpolation on 2×2 widths

For a continuous rank-one convex function, to prove nonpositivity on
`0 < A < I`, suffices check the rational projection corners.

We split A along its first diagonal entry, until A or (I−A) becomes singular.
Each endpoint itself interpolates along a rank-one line between projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe


abbrev Mat := Herm (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

open Herm

def Box (A : Mat) : Prop := 0 ≤ A ∧ A ≤ 1
def OpenBox (A : Mat) : Prop := A.PD ∧ (1 - A).PD

def LineConvex (F : Mat → ℝ) : Prop :=
  ∀ A (v : Vec), ConvexOn ℝ Set.univ (fun t : ℝ => F (A + t • outer v))

/-- The rank-one corners: a recorded rational direction to move to I. -/
structure Thin (A : Mat) : Prop where
  box : Box A
  det : A.det = 0
  trace : A 0 0 + A 1 1 = 1
  opp : ∃ c : ℝ, ∃ v : Fin 2 → ℚ, 0 < c ∧
    1 - A = c • outer (fun i => (v i : ℝ))

def Corner (A : Mat) : Prop := A = 0 ∨ A = 1 ∨ Thin A

variable {A B : Mat} {F : Mat → ℝ}

theorem OpenBox.box (h : OpenBox A) : Box A :=
  ⟨h.1.nonneg, sub_nonneg.mp h.2.nonneg⟩

theorem Box.flip (h : Box A) : Box (1 - A) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem Corner.box (h : Corner A) : Box A := by
  have hp := (pd_one (ι := Fin 2) (R := ℝ)).nonneg
  rcases h with rfl|rfl|h
  · exact ⟨le_rfl,hp⟩
  · exact ⟨hp,le_rfl⟩
  exact h.box

theorem Box.entry0 (h : Box A) (i) : 0 ≤ A i i := diag_nonneg h.1 _
theorem Box.entry1 (h : Box A) (i) : A i i ≤ 1 := by
  simpa [one_apply] using h.flip.entry0 i

theorem symmetric (A : Mat) (i j) : A i j = A j i := by simpa using A.swap i j

theorem det_formula (A : Mat) : A.det = A 0 0 * A 1 1 - (A 0 1)^2 := by
  rw [det_eq, Matrix.det_fin_two, symmetric A 1 0, pow_two]

theorem det_flip (A : Mat) : (1-A).det = 1 - (A 0 0 + A 1 1) + A.det := by
  simp [det_formula]; cash

theorem det_plus (A : Mat) (v : Vec) (t : ℝ) :
    (A + t • outer v).det = A.det + t * ((A + outer v).det - A.det) := by
  simp [det_formula, Matrix.vecMulVec_apply]; cash

private def p (t : ℝ) : Mat := (1+t^2)⁻¹ • outer ![t,1]

private theorem p_flip (t : ℝ) :
    1 - p t = (1+t^2)⁻¹ • outer ![1,-t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p] <;> cash

private theorem p_det (t : ℝ) : (p t).det = 0 := by
  simp [p, det_formula]; cash

private theorem p_trace (t : ℝ) : p t 0 0 + p t 1 1 = 1 := by
  simp [p]; cash

private theorem p_box (t : ℝ) : Box (p t) := by
  have hc : 0 ≤ (1+t^2)⁻¹ := by cash
  refine ⟨smul_nonneg hc (outer_nonneg _), sub_nonneg.mp ?_⟩
  rw [p_flip]
  exact smul_nonneg hc (outer_nonneg _)

private theorem thin_p (q : ℚ) : Thin (p q) := by
  refine ⟨p_box _, p_det _, p_trace _, (1+(q : ℝ)^2)⁻¹, ![1,-q], ?_, ?_⟩
  · cash
  · rw [p_flip]; congr
    funext i; fin_cases i <;> simp

private theorem thin_p_flip (q : ℚ) : Thin (1 - p q) := by
  refine ⟨(p_box _).flip, ?_, ?_, (1+(q : ℝ)^2)⁻¹, ![q,1], by cash, ?_⟩
  · simp [det_flip, p_trace, p_det]
  · simp; cash [p_trace q]
  · rw [sub_sub_cancel, p]; congr
    funext i; fin_cases i <;> simp

private theorem p_cont : Continuous p := by
  have hv : Continuous (fun t : ℝ => ![t,1]) := continuous_pi fun i => by
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  exact ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by change 1+t^2 ≠ 0; cash)).smul
    (continuous_outer.comp hv)

theorem LineConvex.segment (h : LineConvex F) (U : Mat) (v : Vec)
    {s t x : ℝ} (hs : F (U + s • outer v) ≤ 0)
    (ht : F (U + t • outer v) ≤ 0) (hsx : s ≤ x) (hxt : x ≤ t) :
    F (U + x • outer v) ≤ 0 :=
  ((h U v).le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) ⟨hsx,hxt⟩).trans
    (max_le hs ht)

private theorem singular_repr (hd : A.det = 0) (hb : 0 < A 1 1)
    (ht : A 0 0 + A 1 1 ≤ 1) :
    ∃ t : ℝ, ∃ c : ℝ, 0 ≤ c ∧ c ≤ (1+t^2)⁻¹ ∧ A = c • outer ![t,1] := by
  rw [det_formula] at hd
  refine ⟨A 0 1 / A 1 1, A 1 1, hb.le, ?_, ?_⟩
  · have hs : A 1 1 * (A 0 1 / A 1 1) ^ 2 = A 0 0 := by field_simp; cash
    cash
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> cash [symmetric A 1 0]

private theorem singular (h : LineConvex F) (hf : Continuous F)
    (hcorner : ∀ B : Mat, Corner B → F B ≤ 0)
    (hd : A.det = 0) (hb : 0 < A 1 1) (hA : A ≤ 1) :
    F A ≤ 0 ∧ F (1-A) ≤ 0 := by
  have ht := det_nonneg (sub_nonneg.mpr hA)
  rw [det_flip, hd] at ht
  obtain ⟨t,c,hc,hct,rfl⟩ := singular_repr hd hb (by cash only [ht])
  have hp : F (p t) ≤ 0 := by
    refine Rat.denseRange_cast.induction_on (p := fun t => F (p t) ≤ 0) t
      (isClosed_le (hf.comp p_cont) continuous_const) fun q => ?_
    exact hcorner _ (.inr (.inr (thin_p q)))
  have hq : F (1 - p t) ≤ 0 := by
    refine Rat.denseRange_cast.induction_on (p := fun t => F (1 - p t) ≤ 0) t
      (isClosed_le (hf.comp (continuous_const.sub p_cont)) continuous_const) fun q => ?_
    exact hcorner _ (.inr (.inr (thin_p_flip q)))
  constructor
  · rw [← zero_add (c • _)]
    refine h.segment _ _ ?_ ?_ hc hct
    · simpa using hcorner 0 (.inl rfl)
    · rw [zero_add]; exact hp
  · rw [sub_eq_add_neg, ← neg_smul]
    refine h.segment _ _ ?_ ?_ (neg_le_neg hct) (neg_nonpos.mpr hc)
    · rw [neg_smul, ← sub_eq_add_neg]
      exact hq
    · simpa using hcorner 1 (.inr (.inl rfl))

/-- Sufficient to check corners. -/
theorem LineConvex.nonpos (h : LineConvex F) (hf : Continuous F)
    (hcorner : ∀ B : Mat, Corner B → F B ≤ 0)
    (ha : OpenBox A) : F A ≤ 0 := by
  let v : Vec := ![1,0]
  have hv : v ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have cut {B : Mat} (hb : B.PD) (hle : B ≤ 1) :
      F (B + (-B.span v) • outer v) ≤ 0 ∧ F (1 - (B + (-B.span v) • outer v)) ≤ 0 := by
    apply singular h hf hcorner
    · rw [hb.det_add_outer _ hv]; simp
    · simpa [v] using hb.diag_pos 1
    · rw [neg_smul, ← sub_eq_add_neg]
      exact (sub_le_self _ (smul_nonneg (hb.span_pos hv).le (outer_nonneg v))).trans hle
  have low := (cut ha.1 ha.box.2).1
  have high := (cut ha.2 ha.box.flip.2).2
  rw [← sub_sub, sub_sub_cancel, neg_smul, sub_neg_eq_add] at high
  have hm := h.segment _ _ low high (neg_nonpos.mpr (ha.1.span_pos hv).le) (ha.2.span_pos hv).le
  simpa using hm

def LineAffine (F : Mat → ℝ) : Prop :=
  ∀ A (v : Vec) (t : ℝ), F (A + t • outer v) = F A + t * (F (A + outer v) - F A)

theorem LineConvex.add {G} (hf : LineConvex F) (hg : LineConvex G) :
    LineConvex (fun X => F X + G X) := fun A v => (hf A v).add (hg A v)

theorem LineConvex.sub {G} (hf : LineConvex F) (hg : LineAffine G) :
    LineConvex (fun X => F X - G X) := by
  intros A v
  refine (hf A v).sub (g := fun t => G (A + t • outer v)) ⟨convex_univ, ?_⟩
  intros x _ y _ a b _ _ hab
  dsimp only
  rw [hg, hg A v y, hg A v]
  simp only [smul_eq_mul]
  cash

namespace LineAffine

theorem add {G} (hf : LineAffine F) (hg : LineAffine G) :
    LineAffine (fun X => F X + G X) := by
  intros A v t; dsimp only; rw [hf A v t, hg A v t]; cash

theorem sub {G} (hf : LineAffine F) (hg : LineAffine G) :
    LineAffine (fun X => F X - G X) := by
  intros A v t; dsimp only; rw [hf A v t, hg A v t]; cash

theorem mul (hf : LineAffine F) (r : ℝ) : LineAffine (fun X => F X * r) := by
  intros A v t; dsimp only; rw [hf A v t]; cash

theorem mul' (hf : LineAffine F) (r : ℝ) : LineAffine (fun X => r * F X) := by
  intros A v t; dsimp only; rw [hf A v t]; cash

theorem entry (i j) : LineAffine (fun X => X i j) := by
  intros A v t; simp

theorem det : LineAffine det := det_plus
end LineAffine

/-! ## An endpoint lemma for intersections -/

def DiagOK (A : Mat) : Prop := ∀ i, A i i ∈ Set.Icc (0:ℝ) 1

theorem Box.diagOK (h : Box A) : DiagOK A := fun _ => ⟨h.entry0 _, h.entry1 _⟩

variable {M : ℝ}

theorem LineConvex.mul_bound (h : LineConvex F)
    (hbd : ∀ X : Mat, DiagOK X → ∀ i, F X ≤ M * X i i)
    (ha : DiagOK A) : F A ≤ M * (A 0 0 * A 1 1) := by
  let a := A 0 0
  let v : Vec := ![1,0]
  let X (t : ℝ) := A + (t - a) • outer v
  have d0 t : X t 0 0 = t := by simp [X, a, v]
  have d1 t : X t 1 1 = A 1 1 := by simp [X, v]
  have ok {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : DiagOK (X t) := by
    intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [d0]; exact ht
    · rw [d1]; exact ha _
  have h0 := hbd _ (ok (t := 0) ⟨le_rfl, zero_le_one⟩) 0
  have h1 := hbd _ (ok (t := 1) ⟨zero_le_one, le_rfl⟩) 1
  rw [d0] at h0
  rw [d1] at h1
  obtain ⟨ha0,ha1⟩ : a ∈ Set.Icc (0:ℝ) 1 := ha 0
  have hc := (h A v).2 (Set.mem_univ (0-a)) (Set.mem_univ (1-a))
    (sub_nonneg.mpr ha1) ha0 (sub_add_cancel 1 a)
  simp only [smul_eq_mul] at hc
  rw [show (1-a)*(0-a)+a*(1-a) = 0 by cash, zero_smul, add_zero] at hc
  refine hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ha1))
    (mul_le_mul_of_nonneg_left h1 ha0)).trans_eq ?_)
  cash

theorem Box.between (ha : Box A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Box (A + t • (1-A)) := by
  have h := sub_nonneg.mpr ha.2
  refine ⟨add_nonneg ha.1 (smul_nonneg ht h), ?_⟩
  have k := smul_nonneg (sub_nonneg.mpr ht') h
  rwa [sub_smul, one_smul, sub_sub, sub_nonneg] at k

theorem Thin.between_det (ha : Thin A) (t : ℝ) :
    (A + t • (1-A)).det = t := by
  have h := ha.det
  rw [det_formula] at h ⊢
  simp
  linear_combination (1-t)^2*h + t*(1-t)*ha.trace

theorem LineConvex.smul (h : LineConvex F) (U : Mat) {Z : Mat}
    {v : Vec} {c : ℝ} (hZ : Z = c • outer v) :
    ConvexOn ℝ Set.univ (fun t : ℝ => F (U + t • Z)) := by
  subst Z
  simp only [smul_smul]
  refine ⟨convex_univ, ?_⟩
  intros x _ y _ a b ha hb hab
  dsimp only
  rw [show (a • x + b • y) * c = a • (x*c) + b • (y*c) by simp only [smul_eq_mul]; cash]
  exact (h U v).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

open Filter Topology

/-- On the segment (A,I) starting at a rank-one corner, a reverse midpoint
    inequality and diagonal upper bounds force nonpositivity at A. Indeed,
    the bound by product of diagonal entries has second-order contact with the
    determinant at I. Take the slope from midpoint to a point near I. -/
theorem LineConvex.thin (h : LineConvex F)
    (hbd : ∀ X : Mat, DiagOK X → ∀ i, F X ≤ M * X i i)
    (ha : Thin A)
    (hmid : F A + M ≤ 2 * F (A + (1/2 : ℝ) • (1-A))) :
    F A ≤ 0 := by
  let C := M * A 0 0 * A 1 1
  have ht : Tendsto (fun t => C*(1-t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t => t) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := 1)).sub h1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1/2 : ℝ) < 1 by cash))] with t ht1 ht2
  change t < 1 at ht1
  change 1/2 < t at ht2
  have ht0 := lt_trans (by cash : (0 : ℝ) < 1/2) ht2
  obtain ⟨c, v, _, he⟩ := ha.opp
  have hs := (h.smul A he).slope_mono_adjacent (Set.mem_univ 0) (Set.mem_univ t)
    (by cash) ht2
  rw [zero_smul, add_zero, div_le_div_iff₀ (by cash) (by cash)] at hs
  have hm := h.mul_bound hbd (ha.box.between ht0.le ht1.le).diagOK
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht1)
  simp at hm
  dsimp only [C]
  linear_combination 2 * hs + t * hmid + hm + M*t*(1-t)*ha.trace

end OAI.NumberTheory.BSD.C05.Probe

/-!
# Cut algebra for the score

At the probe point, four restrictions from curves give cuts A,B,H,C.
The score test solution space consists of pairs (u,v) with
u ∈ A, v ∈ B, u−v ∈ H, u ∈ C.
-/

namespace OAI.NumberTheory.BSD.C05.Probe

open ShaFiniteness Stage Obj HeckeWeil.AR

section
variable {S : Stage} {P : S.Obj} (A B H C : P.Cut)

def sol : (P ×ₒ P).Cut :=
  (A ⊓ C).prod B ⊓ (P.fst P - P.snd P).comap H

@[simp]
theorem mem_sol {u v} :
    (u,v) ∈ sol A B H C ↔ ((u ∈ A ∧ u ∈ C) ∧ v ∈ B) ∧ u-v ∈ H := Iff.rfl

theorem sol_len :
    len (sol A B H C) = len ((P.fst P).map (sol A B H C)) + len (B ⊓ H) := by
  have he : sol A B H C ⊓ (P.fst P).ker = (⊥ : P.Cut).prod (B ⊓ H) := by
    ext ⟨u,v⟩
    by_cases hu : u = 0
    · subst u; simp; rw [mem_sol]; simp
      exact fun _ => ⟨fun h => by simpa using H.neg_mem h, H.neg_mem⟩
    · simp [hu]
  rw [← (P.fst P).rank, he]
  simp

theorem sol_le :
    len (sol A B H C) ≤ len (A ⊓ C) + len (B ⊓ H) := by
  rw [sol_len]; exact add_le_add (len_mono (Hom.map_le.mpr fun _ h => h.1.1)) le_rfl

theorem le_sol :
    len (B ⊓ H) + len (A ⊓ C ⊓ B) + len (A ⊓ C ⊓ H) - len (A ⊓ C ⊓ B ⊓ H) ≤ len (sol A B H C) := by
  have h : (A ⊓ C ⊓ B) ⊔ (A ⊓ C ⊓ H) ≤ (P.fst P).map (sol A B H C) := by
    apply sup_le
    · intro u hu
      exact Hom.mem_map.mpr ⟨(u,u), (mem_sol ..).mpr ⟨hu, by simp⟩, rfl⟩
    · intro u hu
      exact Hom.mem_map.mpr ⟨(u,0), (mem_sol ..).mpr ⟨⟨hu.1,B.zero_mem⟩, by simpa using hu.2⟩, rfl⟩
  have hv := len_val (A ⊓ C ⊓ B) (A ⊓ C ⊓ H)
  rw [← inf_assoc, inf_eq_left.mpr inf_le_left] at hv
  rw [sol_len]
  cash only [hv, len_mono h]

theorem sol_double (hab : A ⊓ B = ⊥) (hhc : H ⊓ C = ⊥) :
    len (sol A B H C) + len (A ⊓ H) ≤ len H := by
  let f := P.fst P - P.snd P
  have he : sol A B H C ⊓ f.comap (A ⊓ H) = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨u,v⟩ ⟨hu,h⟩
    have hu' := (mem_sol ..).mp hu
    have hva : v ∈ A := by simpa using A.sub_mem hu'.1.1.1 (show u-v ∈ A from h.1)
    have hv : v = 0 := Cut.mem_bot.mp (hab ▸ (show v ∈ A ⊓ B from ⟨hva,hu'.1.2⟩))
    subst v
    have hu0 : u = 0 := Cut.mem_bot.mp
      (hhc ▸ (show u ∈ H ⊓ C from ⟨by simpa using hu'.2, hu'.1.1.2⟩))
    subst u
    exact Cut.mem_bot.mpr rfl
  rw [← f.len_grade, he, Cut.len_bot, zero_add]
  exact len_mono (sup_le (Hom.map_le.mpr fun _ h => h.2) inf_le_right)

/-- The charge subtracted from normalized test length. -/
def charge (U V : Mat) : ℝ :=
  U 0 0 * V 1 1 + U 1 1 * V 0 0 - (U 0 0 - U.det)*(V 1 1 - V.det)

theorem charge_le (U V : Mat) (M : ℝ)
    (h₁ : M * (U 1 1 * V 0 0) ≤ len (B ⊓ H))
    (h₂ : M * (U.det * V 1 1) ≤ len (A ⊓ C ⊓ B))
    (h₃ : M * (U 0 0 * V.det) ≤ len (A ⊓ C ⊓ H))
    (h₄ : len (A ⊓ C ⊓ B ⊓ H) ≤ M * (U.det * V.det)) :
    M * charge U V ≤ len (sol A B H C) := by
  cash [le_sol A B H C] unfold [charge]

section
variable {A B H C}

structure Edge (M : ℝ) (A B : P.Cut) (U : Mat) : Prop where
  corner : Corner U
  len0 : len A = M * U 0 0
  len1 : len B = M * U 1 1
  disjoint : Thin U → A ⊓ B = ⊥

variable {M : ℝ} {U V : Mat}

theorem Edge.thin_or (h : Edge M A B U) :
    U = 1 ∨ (U.det = 0 ∧ len (A ⊓ B) ≤ 0) := by
  rcases h.corner with rfl|rfl|ht
  · right
    exact ⟨by simp [det_formula], (len_mono inf_le_left).trans (by simp [h.len0])⟩
  · left; rfl
  · right; exact ⟨ht.det, by simp [h.disjoint ht]⟩

theorem fourfold_le (hu : Edge M A B U) (hv : Edge M H C V) :
    len (A ⊓ C ⊓ B ⊓ H) ≤ M * (U.det * V.det) := by
  rcases hu.thin_or with rfl|⟨h,l⟩
  · rcases hv.thin_or with rfl|⟨h,l⟩
    · exact (len_mono inf_le_right).trans (by simp [hv.len0, det_formula])
    · simp only [h, mul_zero]
      refine (len_mono ?_).trans l
      exact le_inf inf_le_right (inf_le_left.trans (inf_le_left.trans inf_le_right))
  · simp only [h, zero_mul, mul_zero]
    exact (len_mono (inf_le_left.trans (inf_le_inf inf_le_left le_rfl))).trans l

theorem sol_corner (hu : Edge M A B U) (hv : Edge M H C V) :
    len (sol A B H C) + len (A ⊓ H) ≤ M * (charge U V + U 0 0 * V 0 0) := by
  have l : _ ≤ len A + len B + len A := add_le_add ((sol_le A B H C).trans
    (add_le_add (len_mono inf_le_left) (len_mono inf_le_left))) (len_mono (inf_le_left (b := H)))
  have r : _ ≤ len C + len H + len H := add_le_add ((sol_le A B H C).trans
    (add_le_add (len_mono inf_le_right) (len_mono inf_le_right))) (len_mono (inf_le_right (a := A)))
  rw [hu.len0, hu.len1] at l
  rw [hv.len0, hv.len1] at r
  rcases hu.corner with rfl|rfl|ht
  · refine l.trans_eq ?_; simp [charge, det_formula]
  · refine r.trans_eq ?_; simp [charge, det_formula]; cash
  rcases hv.corner with rfl|rfl|ht'
  · refine r.trans_eq ?_; simp [charge, det_formula]
  · refine l.trans_eq ?_; simp [charge, det_formula]; cash
  refine (sol_double A B H C (hu.disjoint ht) (hv.disjoint ht')).trans_eq ?_
  rw [hv.len0, charge, ht.det, ht'.det]
  congr 1
  cash only [ht.trace]

end
end

/-! ## Two interpolation bounds -/

variable {U V : Mat} {M : ℝ}

structure ConvexPair (F : Mat → Mat → ℝ) : Prop where
  cont₁ y : Continuous (fun x => F x y)
  cont₂ x : Continuous (F x)
  left y : LineConvex (fun x => F x y)
  right x : LineConvex (F x)

variable {F G : Mat → Mat → ℝ}

theorem ConvexPair.add (hf : ConvexPair F) (hg : ConvexPair G) :
    ConvexPair (fun x y => F x y + G x y) where
  cont₁ _ := (hf.cont₁ _).add (hg.cont₁ _)
  cont₂ _ := (hf.cont₂ _).add (hg.cont₂ _)
  left _ := (hf.left _).add (hg.left _)
  right _ := (hf.right _).add (hg.right _)

theorem ConvexPair.le_affine (hf : ConvexPair F)
    (g₁ : ∀ y, Continuous (fun x => G x y))
    (g₂ : ∀ x, Continuous (G x))
    (gl : ∀ y, LineAffine (fun x => G x y))
    (gr : ∀ x, LineAffine (G x))
    (hu : OpenBox U) (hv : OpenBox V)
    (hcorner : ∀ x y, Corner x → Corner y → F x y ≤ G x y) :
    F U V ≤ G U V := by
  apply sub_nonpos.mp
  refine ((hf.left V).sub (gl V)).nonpos ((hf.cont₁ V).sub (g₁ V)) ?_ hu
  intro x hx
  exact ((hf.right x).sub (gr x)).nonpos ((hf.cont₂ x).sub (g₂ x))
    (fun y hy => sub_nonpos.mpr (hcorner x y hx hy)) hv

open LineAffine

theorem ConvexPair.le_fourfold (hf : ConvexPair F)
    (hu : OpenBox U) (hv : OpenBox V)
    (hcorner : ∀ x y, Corner x → Corner y → F x y ≤ M * (x.det * y.det)) :
    F U V ≤ M * (U.det * V.det) :=
  hf.le_affine (G := fun x y => M * (x.det * y.det))
    (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun _ => (det.mul _).mul' M) (fun _ => (det.mul' _).mul' M)
    hu hv hcorner

theorem ConvexPair.le_charge (hf : ConvexPair F)
    (hu : OpenBox U) (hv : OpenBox V)
    (hcorner : ∀ x y, Corner x → Corner y → F x y ≤ M * (charge x y + x 0 0 * y 0 0)) :
    F U V ≤ M * (charge U V + U 0 0 * V 0 0) := by
  refine hf.le_affine (G := fun x y => M * (charge x y + x 0 0 * y 0 0)) ?_ ?_ ?_ ?_ hu hv hcorner
  · intro y; unfold charge; fun_prop
  · intro x; unfold charge; fun_prop
  · intro y
    exact (((((entry _ _).mul _).add ((entry _ _).mul _)).sub
      (((entry _ _).sub det).mul _)).add ((entry _ _).mul _)).mul' M
  · intro x
    exact (((((entry _ _).mul' _).add ((entry _ _).mul' _)).sub
      (((entry _ _).sub det).mul' _)).add ((entry _ _).mul' _)).mul' M

end OAI.NumberTheory.BSD.C05.Probe
