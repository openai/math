module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Definiteness by deformation

Finite-dimensional Hermitian forms invariant for a varying family
of operators, with a cyclicity condition implying nondegeneracy. A
definite form can't go indefinite. Normalize sign at a fixed nonzero
vector, and size by the norm.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.FormDeformation

open scoped ComplexConjugate
open Set



variable {T G V : Type} [TopologicalSpace T] [Inv G]
variable [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (V) in
abbrev Form := V →L[ℝ] V →L[ℂ] ℂ

def Invariant (A : G → V → V) (B : Form V) : Prop :=
  (∀ x y, conj (B x y) = B y x) ∧ (∀ g x y, B x (A g y) = B (A g⁻¹ x) y)

def PD (B : Form V) : Prop := ∀ x : V, x ≠ 0 → 0 < (B x x).re

private def PSD (B : Form V) : Prop := ∀ x : V, 0 ≤ (B x x).re

def Cyclic (A : G → V → V) : Prop :=
  ∀ (x : V), x ≠ 0 → ∀ L : V →ₗ[ℂ] ℂ, (∀ g, L (A g x) = 0) → L = 0

variable {A : G → V → V} {B C : Form V}

private lemma PD.semidef (h : PD B) : PSD B := fun x => by
  rcases eq_or_ne x 0 with rfl | n
  · simp
  · exact (h _ n).le

private lemma upgrade (h : Cyclic A) (i : Invariant A B) (n : B ≠ 0)
    (p : PSD B) : PD B := by
  let c : PreInnerProductSpace.Core ℂ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun _ _ => i.1 _ _
      re_inner_nonneg := p
      add_left := by intros; simp
      smul_left := by intros; rw [← i.1, map_smul, smul_eq_mul, map_mul, i.1] }
  intro x nx
  refine lt_of_le_of_ne (p x) (fun e => n ?_)
  ext y z
  apply DFunLike.congr_fun (h x nx (B y).toLinearMap _) z
  intro g
  change B y (A g x) = 0
  rw [i.2]
  generalize A g⁻¹ y = w
  have l : ‖B w x‖ * ‖B x w‖ ≤ (B w w).re * (B x x).re :=
    InnerProductSpace.Core.inner_mul_inner_self_le (c := c) w x
  rw [← e,mul_zero, ← i.1 w, Complex.norm_conj] at l
  by_contra nz
  exact l.not_gt (mul_pos (norm_pos_iff.mpr nz) (norm_pos_iff.mpr nz))

private lemma Invariant.smul (i : Invariant A B) (r : ℝ) : Invariant A (r • B) :=
  ⟨by simp [i.1], by simp [i.2]⟩

private lemma Invariant.add (i : Invariant A B) (j : Invariant A C) :
    Invariant A (B+C) :=
  ⟨by simp [i.1,j.1], by simp [i.2,j.2]⟩

private lemma closed_exists {X : Type} [TopologicalSpace X] [CompactSpace X]
    (p : T → X → Prop) (h : IsClosed {z : T × X | p z.1 z.2}) :
    IsClosed {t | ∃ x, p t x} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext; simp

private lemma closedPSD : IsClosed {B : Form V | PSD B} := by
  simp only [PSD, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)

variable [FiniteDimensional ℂ V]

private lemma openPD : IsOpen {B : Form V | PD B} := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have := isCompact_iff_compactSpace.mp (isCompact_sphere (0:V) 1)
  have c : IsClosed {B : Form V | ∃ x : Metric.sphere (0:V) 1, (B x x).re ≤ 0} :=
    closed_exists _ (isClosed_le
      (Complex.continuous_re.comp ((continuous_fst.clm_apply continuous_snd.subtype_val).clm_apply
        continuous_snd.subtype_val)) continuous_const)
  convert c.isOpen_compl using 1
  ext B
  simp only [mem_ofPred, mem_compl_iff, not_exists, not_le]
  refine ⟨fun h x => h _ ?_, fun h x hx => ?_⟩
  · have : ‖x.val‖ = 1 := by simp
    exact norm_pos_iff.mp (by rw [this]; norm_num)
  have pos := norm_pos_iff.mpr hx
  have q : ‖x‖⁻¹ • x ∈ Metric.sphere (0:V) 1 := by simp [norm_smul, hx]
  have z : 0 < (B (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)).re := h ⟨_,q⟩
  rwa [map_smul B, smul_apply, (B x).map_smul_of_tower,
    Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr pos), mul_pos_iff_of_pos_left (inv_pos.mpr pos)] at z

private lemma fiber (h : Cyclic A) (i : Invariant A B) (p : PD B)
    {v : V} (hv : v ≠ 0) (j : Invariant A C) (n : C ≠ 0) (z : 0 ≤ (C v v).re) : PD C := by
  let : NormedSpace ℝ V := inferInstance
  let : NormedAddCommGroup (V →L[ℂ] ℂ) := inferInstance
  let : NormedSpace ℝ (V →L[ℂ] ℂ) := inferInstance
  let : NormedAddCommGroup (Form V) := inferInstance
  let : NormedSpace ℝ (Form V) := inferInstance
  let f (t : unitInterval) := (1-t.val) • B + t.val • C
  have c : Continuous f := by fun_prop
  have ne (t) : f t ≠ 0 := by
    rcases t.property.2.eq_or_lt with e | l
    · simpa [f, e] using n
    have : 0 < (f t v v).re := by
      simp only [f, add_apply, smul_apply, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (p _ hv)) (mul_nonneg t.property.1 z)
    intro eq
    simp [eq] at this
  have cl : IsClopen {t | PD (f t)} := by
    refine ⟨?_, openPD.preimage c⟩
    convert closedPSD.preimage c using 1
    ext t
    exact ⟨fun q => PD.semidef q,
      upgrade h ((i.smul _).add (j.smul _)) (ne t)⟩
  have all := cl.eq_univ ⟨0,show PD (f 0) by simpa [f]⟩
  have : (1 : unitInterval) ∈ {t | PD (f t)} := all.symm ▸ mem_univ _
  simpa [f]

variable (v : V)

private def Good (A : G → V → V) : Prop :=
  ∃ B, Invariant A B ∧ PD B

omit [FiniteDimensional ℂ V] in
private lemma normalize (i : Invariant A B) (n : B ≠ 0) (b : 0 ≤ (B v v).re) :
    ∃ C : Metric.sphere (0:Form V) 1, Invariant A C.val ∧ 0 ≤ (C.val v v).re := by
  let : NormedSpace ℝ V := inferInstance
  let : NormedAddCommGroup (V →L[ℂ] ℂ) := inferInstance
  let : NormedSpace ℝ (V →L[ℂ] ℂ) := inferInstance
  let : NormedAddCommGroup (Form V) := inferInstance
  let : NormedSpace ℝ (Form V) := inferInstance
  refine ⟨⟨‖B‖⁻¹ • B,?_⟩,i.smul _,?_⟩
  · simp [norm_smul,n]
  · change 0 ≤ ((‖B‖⁻¹ • B) v v).re
    rw [smul_apply, smul_apply, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) b

omit [FiniteDimensional ℂ V] in
private lemma closedInvariant (A : T → G → V → V) (c : ∀ g x, Continuous (A · g x)) :
    IsClosed {z : T × Form V | Invariant (A z.1) z.2 ∧ 0 ≤ (z.2 v v).re} := by
  simp only [Invariant, ofPred_and]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) (isClosed_le continuous_const
    (Complex.continuous_re.comp ((continuous_snd.clm_apply continuous_const).clm_apply
      continuous_const)))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)

private lemma clopen_lift {X : Type} [TopologicalSpace X] [CompactSpace X]
    (P : T → Prop) (R : T → X → Prop)
    (cl : IsClosed {z : T × X | R z.1 z.2})
    (ex : ∀ t, ∃ x, R t x)
    (o f : Set X) (oo : IsOpen o) (cf : IsClosed f) (le : o ⊆ f)
    (good : ∀ t x, R t x → P t → x ∈ o)
    (ofgood : ∀ t x, R t x → x ∈ f → P t) :
    IsClopen {t | P t} := by
  constructor
  · have eq : {t | P t} = {t | ∃ x, R t x ∧ x ∈ f} := by
      ext t
      obtain ⟨x,r⟩ := ex t
      exact ⟨fun p => ⟨x,r,le (good _ _ r p)⟩,fun ⟨_,r',p⟩ => ofgood _ _ r' p⟩
    rw [eq]
    exact closed_exists _ (cl.inter (cf.preimage continuous_snd))
  · have eq : {t | P t}ᶜ = {t | ∃ x, R t x ∧ x ∉ o} := by
      ext t
      obtain ⟨x,r⟩ := ex t
      exact ⟨fun n => ⟨x,r,fun p => n (ofgood _ _ r (le p))⟩,
        fun ⟨_,r',n⟩ p => n (good _ _ r' p)⟩
    rw [← isClosed_compl_iff, eq]
    exact closed_exists _ (cl.inter (oo.isClosed_compl.preimage continuous_snd))

variable (A : T → G → V → V)

private lemma clopen (hv : v ≠ 0)
    (c : ∀ g x, Continuous (A · g x)) (h : ∀ t, Cyclic (A t))
    (ex : ∀ t, ∃ B, Invariant (A t) B ∧ B ≠ 0 ∧ 0 ≤ (B v v).re) :
    IsClopen {t | Good (A t)} := by
  let : NormedSpace ℝ V := inferInstance
  let : NormedAddCommGroup (V →L[ℂ] ℂ) := inferInstance
  let : NormedSpace ℝ (V →L[ℂ] ℂ) := inferInstance
  let : NormedAddCommGroup (Form V) := inferInstance
  let : NormedSpace ℝ (Form V) := inferInstance
  have : ProperSpace (Form V) := FiniteDimensional.proper ℝ _
  let X := Metric.sphere (0:Form V) 1
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ne (x : X) : x.val ≠ 0 := norm_pos_iff.mp (by simp [X])
  refine clopen_lift _ (fun t (x : X) => Invariant (A t) x.val ∧ 0 ≤ (x.val v v).re)
    ((closedInvariant v A c).preimage
      (continuous_fst.prodMk continuous_snd.subtype_val)) ?_
    _ _ (openPD.preimage continuous_subtype_val) (closedPSD.preimage continuous_subtype_val)
    (fun x => PD.semidef) ?_ ?_
  · intro t
    obtain ⟨B,i,n,b⟩ := ex t
    exact normalize v i n b
  · rintro t x ⟨j,b⟩ ⟨B,i,p⟩
    exact fiber (h t) i p hv j (ne x) b
  · exact fun t x r s => ⟨_,r.1,upgrade (h t) r.1 (ne x) s⟩

theorem deform [PreconnectedSpace T] (hv : v ≠ 0)
    (c : ∀ g x, Continuous (A · g x)) (h : ∀ t, Cyclic (A t))
    (ex : ∀ t, ∃ B, Invariant (A t) B ∧ B ≠ 0 ∧ 0 ≤ (B v v).re)
    (base : ∃ t B, Invariant (A t) B ∧ PD B)
    (t : T) (i : Invariant (A t) B) (n : B ≠ 0) (b : 0 ≤ (B v v).re) :
    PD B := by
  obtain ⟨C,j,p⟩ : Good (A t) := by
    change t ∈ {t | Good (A t)}
    rw [(clopen v A hv c h ex).eq_univ base]
    trivial
  exact fiber (h t) j p hv i n b

end OAI.NumberTheory.Langlands.BZ.FormDeformation
