module

public import OAI.NumberTheory.Langlands.Hyper.Grade.Projection
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite gradings on normed spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper

namespace CGrade

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Weight condition before bundling. -/
def Pure (s : ℂˣ → V →L[ℂ] V) (i : ℤ) (x : V) : Prop :=
  ∀ t, s t x = (t : ℂ) ^ i • x

/-- A spanning condition that's convenient across completions: only test closed predicates. -/
def Generates (height : ℕ) (s : ℂˣ → V →L[ℂ] V) : Prop :=
  ∀ P : V → Prop,
    IsClosed {x | P x} →
    (∀ (i : ℤ) x, 0 ≤ i → i ≤ height → Pure s i x → P x) →
    (∀ x y, P x → P y → P (x+y)) → ∀ x, P x

end CGrade

/-- A finite nonnegative grading with bounded scaling operators. -/
structure CGrade (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  height : ℕ
  scale : ℂˣ → V →L[ℂ] V
  generates : CGrade.Generates height scale

namespace CGrade

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  (g : CGrade V)

/-- Degree predicate. -/
def Homog (i : ℤ) (x : V) : Prop := Pure g.scale i x

variable {g} {i j : ℤ} {x y : V}

lemma Homog.scale (hx : g.Homog i x) (t) : g.scale t x = (t : ℂ) ^ i • x := hx t

lemma Homog.add (hx : g.Homog i x) (hy : g.Homog i y) : g.Homog i (x+y) :=
  fun _ => by rw [map_add, hx, hy, smul_add]

lemma Homog.smul (hx : g.Homog i x) (c : ℂ) : g.Homog i (c • x) :=
  fun _ => by rw [map_smul, hx, smul_comm]

variable (g)

@[simp] lemma homog_zero (i) : g.Homog i 0 := fun _ => by simp

lemma isClosed (i) : IsClosed {x | g.Homog i x} := by
  unfold Homog Pure
  rw [← Set.iInter_ofPred]
  exact isClosed_iInter fun t => isClosed_eq (by fun_prop) (by fun_prop)

@[elab_as_elim]
private lemma generate {P : V → Prop} (x : V)
    (closed : IsClosed {x | P x})
    (homog : ∀ (i : ℤ) x, 0 ≤ i → i ≤ g.height → g.Homog i x → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  g.generates P closed homog add x

lemma exists_interp (i : ℤ) (s : Finset ℤ) :
    ∃ p : V →L[ℂ] V, ∀ j, (j = i ∨ j ∈ s) → ∀ x, g.Homog j x →
      p x = if i = j then x else 0 := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨.id _ _, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨p, hp⟩ := ih
    simp only [Finset.mem_insert]
    by_cases hik : i = k
    · subst k
      exact ⟨p, fun j hj => hp _ (by tauto)⟩
    let t : ℂˣ := Units.mk0 2 (by norm_num)
    have hne : (t:ℂ)^i - (t:ℂ)^k ≠ 0 := sub_ne_zero.mpr (Grade.pow_injective.ne hik)
    refine ⟨((t:ℂ)^i - (t:ℂ)^k)⁻¹ • (p.comp (g.scale t) - (t:ℂ)^k • p), ?_⟩
    intro j hj x hx
    simp only [smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, hx t, map_smul, ← sub_smul]
    by_cases h : j = k
    · subst j; simp [hik]
    · rw [hp j (by tauto) x hx]
      split
      · subst j; exact inv_smul_smul₀ hne _
      · simp


/-- Degrees present. -/
def degrees : Finset ℤ := Finset.Icc 0 g.height

lemma mem_degrees : i ∈ g.degrees ↔ 0 ≤ i ∧ i ≤ g.height := Finset.mem_Icc

/-- Continuous degree projection. -/
def proj (i : ℤ) : V →L[ℂ] V := (g.exists_interp i g.degrees).choose

private lemma proj_aux (hx : g.Homog j x) (hj : j ∈ g.degrees) (i) :
    g.proj i x = if i = j then x else 0 :=
  (g.exists_interp i g.degrees).choose_spec j (.inr hj) x hx

lemma homog_proj (i) (x : V) : g.Homog i (g.proj i x) := by
  induction x using g.generate with
  | closed => exact (g.isClosed i).preimage (g.proj i).continuous
  | homog j x h1 h2 hx =>
    rw [g.proj_aux hx (g.mem_degrees.mpr ⟨h1,h2⟩)]
    split
    · subst j; exact hx
    · simp
  | add x y hx hy => rw [map_add]; exact hx.add hy

lemma decomp (x : V) : ∑ i ∈ g.degrees, g.proj i x = x := by
  induction x using g.generate with
  | closed => exact isClosed_eq (by fun_prop) continuous_id'
  | homog j x h1 h2 hx =>
    have hj : j ∈ g.degrees := g.mem_degrees.mpr ⟨h1,h2⟩
    simp [g.proj_aux hx hj, hj]
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

@[elab_as_elim]
lemma induction {P : V → Prop} (x : V)
    (homog : ∀ (i : ℤ) x, 0 ≤ i → i ≤ g.height → g.Homog i x → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  rw [← g.decomp x]
  refine Finset.sum_induction _ P add ?_ ?_
  · exact homog 0 0 (le_refl _) (Int.natCast_nonneg _) (g.homog_zero _)
  · intro i hi
    rw [g.mem_degrees] at hi
    exact homog i _ hi.1 hi.2 (g.homog_proj i x)

/-- Forget topology. -/
abbrev grade : Grade ℂ V where
  scale t := (g.scale t).toLinearMap
  spanning _ hom add x := g.induction x (fun i x _ _ hx => hom i x hx) add

lemma proj_eq (i x) : g.proj i x = g.grade.proj i x := by
  induction x using g.induction with
  | homog j x h1 h2 hx =>
    exact (g.proj_aux hx (g.mem_degrees.mpr ⟨h1,h2⟩) i).trans
      (Grade.Homog.proj_eq (g := g.grade) hx _).symm
  | add x y hx hy => rw [map_add,map_add,hx,hy]

@[simp] lemma proj_out (hi : i ∉ g.degrees) : g.proj i = 0 := by
  ext x
  induction x using g.induction with
  | homog j x h1 h2 hx =>
    have hj : j ∈ g.degrees := g.mem_degrees.mpr ⟨h1,h2⟩
    have h : i ≠ j := by rintro rfl; contradiction
    simp [g.proj_aux hx hj, h]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

variable {g}

lemma Homog.proj (hx : g.Homog j x) (i) : g.proj i x = if i = j then x else 0 := by
  rw [g.proj_eq]; exact Grade.Homog.proj_eq (g := g.grade) hx _

lemma Homog.proj_self (hx : g.Homog i x) : g.proj i x = x := by
  rw [hx.proj, ite_eq_left rfl]

lemma Homog.zero (hx : g.Homog i x) (hi : i ∉ g.degrees) : x = 0 := by
  rw [← hx.proj_self, g.proj_out hi, zero_apply]

lemma Homog.zero_high (hx : g.Homog i x) (hi : (g.height:ℤ) < i) : x = 0 :=
  hx.zero (by rw [g.mem_degrees]; omega)

variable (g)

@[simp] lemma scale_one : g.scale 1 = .id _ _ := by
  ext x
  exact LinearMap.congr_fun g.grade.scale_one x

lemma scale_mul (t u x) : g.scale (t*u) x = g.scale t (g.scale u x) :=
  g.grade.scale_mul ..

/-- Homogeneous piece. -/
def piece (i) := g.grade.piece i

lemma mem_piece : x ∈ g.piece i ↔ g.Homog i x := .rfl

instance [CompleteSpace V] (i) : CompleteSpace (g.piece i) :=
  IsClosed.completeSpace_coe (hs := g.isClosed i)

/-- Projection with codomain restricted. -/
def coord (i) : V →L[ℂ] g.piece i :=
  (g.proj i).codRestrict _ (g.homog_proj i)

@[simp] lemma coord_val (i x) : (g.coord i x : V) = g.proj i x := rfl

/-- Apply a degree-dependent family. -/
def assemble (f : ℤ → V →L[ℂ] W) : V →L[ℂ] W :=
  ∑ i ∈ g.degrees, (f i).comp (g.proj i)

variable {g}

lemma Homog.assemble (hx : g.Homog i x) (f : ℤ → V →L[ℂ] W) :
    g.assemble f x = f i x := by
  by_cases hi : i ∈ g.degrees
  · rw [CGrade.assemble,sum_apply,Finset.sum_eq_single_of_mem i hi]
    · simp [hx.proj_self]
    · intro j _ h; simp [hx.proj,h]
  · simp [hx.zero hi]

variable {σ : ℂ →+* ℂ} (g)

/-- Degree-preserving maps. -/
def Pres (h : CGrade W) (f : V →SL[σ] W) : Prop :=
  ∀ ⦃i x⦄, g.Homog i x → h.Homog i (f x)

variable {g} {h : CGrade W}

lemma pres_id : g.Pres g (.id _ _) := fun _ _ hx => hx

lemma Pres.scale {f : V →SL[σ] W} (hf : g.Pres h f) (t x) :
    h.scale (Units.map σ.toMonoidHom t) (f x) = f (g.scale t x) := by
  induction x using g.induction with
  | homog i x _ _ hx =>
    rw [hf hx,hx,map_smulₛₗ,map_zpow₀]; rfl
  | add x y hx hy => simp only [map_add,hx,hy]

lemma Pres.eq {f : V →L[ℂ] W} (hf : g.Pres h f) (t x) :
    h.scale t (f x) = f (g.scale t x) := hf.scale t x

lemma pres_of_eq {f : V →L[ℂ] W} (hf : ∀ t x, h.scale t (f x) = f (g.scale t x)) :
    g.Pres h f := fun _ _ hx _ => by rw [hf,hx,map_smul]

lemma Pres.degree {f : V →L[ℂ] W} (hf : g.Pres h f) :
    g.grade.Degree h.grade 0 f.toLinearMap := Grade.degree_zero_iff.mpr hf.eq

lemma Pres.proj {f : V →SL[σ] W} (hf : g.Pres h f) (i x) :
    h.proj i (f x) = f (g.proj i x) := by
  induction x using g.induction with
  | homog j x _ _ hx => rw [(hf hx).proj,hx.proj]; split <;> simp
  | add x y hx hy => simp only [map_add,hx,hy]

end CGrade
end OAI.NumberTheory.Langlands
