module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Marks
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational modular functions for Γ₁

Consider functions fixed by Γ₁(N), with rational q-expansion.
They form a finite extension of ℚ(j). `curtain_test`: they
detect membership in ±Γ₁(N). The structure `Window` will
be convenient for viewing a complex curve function field as
Γ₁(N)-fixed functions, containing all the rational ones.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct

open UpperHalfPlane Auto CongruenceSubgroup
open scoped MatrixGroups LaurentSeries

structure Rational (N : ℕ) (f : F) : Prop where
  slash (γ : SL(2, ℤ)) (h : γ ∈ Gamma1 N) : F.slash (GQ.int γ) f = f
  gal (σ : ℂ ≃+* ℂ) : F.gal σ f = f

def curtain (N : ℕ) : IntermediateField (RatFunc ℚ) F where
  carrier := {f | Rational N f}
  algebraMap_mem' r := by exact ⟨fun γ _ => F.slash_baseQ r γ, fun σ => F.gal_baseQ σ r⟩
  add_mem' := by
    rintro f g ⟨hf,kf⟩ ⟨hg,kg⟩
    exact ⟨fun γ h => by rw [map_add,hf γ h,hg γ h], fun σ => by rw [map_add,kf,kg]⟩
  mul_mem' := by
    rintro f g ⟨hf,kf⟩ ⟨hg,kg⟩
    exact ⟨fun γ h => by rw [map_mul,hf γ h,hg γ h], fun σ => by rw [map_mul,kf,kg]⟩
  inv_mem' := by
    rintro f ⟨hf,kf⟩
    exact ⟨fun γ h => by rw [map_inv₀,hf γ h], fun σ => by rw [map_inv₀,kf]⟩

variable {N : ℕ}

lemma gamma_one : Γ(N) ≤ Gamma1 N := by
  intro g hg
  simp_all [Gamma_mem,Gamma1_mem]

lemma Rational.level {f : F} (hf : Rational N f) : f.Level N :=
  fun γ h => hf.slash γ (gamma_one h)

lemma curtain_rat (f : curtain N) : Rational N f := f.property

-- Take a maximal independent family over ℂ(j);
-- coordinates of rational functions are then Galois fixed.
instance [NeZero N] : FiniteDimensional (RatFunc ℚ) (curtain N) := by
  obtain ⟨b,hb,sp,hi⟩ := exists_linearIndependent (RatFunc ℂ) (curtain N : Set F)
  have hr (i : b) : Rational N i := hb i.property
  let w (i : b) : F.over N := ⟨i,(hr i).level⟩
  have hw : LinearIndependent (RatFunc ℂ) w :=
    .of_comp (F.over N).val.toLinearMap hi
  have := hw.finite
  let := Fintype.ofFinite b
  let v (i : b) : curtain N := ⟨i,hr i⟩
  apply Module.Finite.of_fg_top
  refine Submodule.fg_def.mpr ⟨_,Set.finite_range v,eq_top_iff.mpr ?_⟩
  intro x _
  have hx : (x:F) ∈ Submodule.span (RatFunc ℂ) (Set.range (Subtype.val (p:=fun i => i ∈ b))) := by
    rw [Subtype.range_val, sp]
    exact Submodule.subset_span x.property
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  have hl (i) := F.level_baseC.mpr ⟨c i,rfl⟩
  have hf (i) (σ) : F.gal σ (algebraMap (RatFunc ℂ) F (c i)) = algebraMap _ _ (c i) := by
    choose d hd using fun j => F.level_baseC.mp ((hl j).gal σ)
    rw [←hd]
    have he : d i = c i := by
      refine Fintype.linearIndependent_iffₛ.mp hi d c ?_ i
      rw [hc, ←(curtain_rat x).gal σ, ←hc,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def,hd,Algebra.smul_def,map_mul,(hr j).gal]
    rw [he]
  choose d hd using fun i => F.rational (hl i) (hf i)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨d,(curtain N).val.injective ?_⟩
  change (curtain N).val _ = x.val
  rw [←hc,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def,map_mul,AlgHom.commutes,hd,Algebra.smul_def]
  rfl

theorem curtain_q [NeZero N] : Nonempty (curtain N →+* ℚ⸨X⸩) := by
  let p : ℚ⸨X⸩ →+* ℂ⸨X⸩ :=
    { toFun := fun s => s.map (algebraMap ℚ ℂ)
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := by intros; ext; simp
      map_mul' := fun _ _ => HahnSeries.map_mul (algebraMap ℚ ℂ).toNonUnitalRingHom }
  let j := (curtain N).val.toRingHom.codRestrict (F.levelField N)
    (fun f => (curtain_rat f).level)
  let q := (F.qmap N).toRingHom.comp j
  have h (f : curtain N) (n) : ∃ c, algebraMap ℚ ℂ c = (q f).coeff n := by
    have hq : (F.mer f).HasQ N (q f) := by
      change (F.mer f).HasQ N (F.qmap N (j f))
      rw [F.qmap_apply]
      exact (curtain_rat f).level.hasQ (NeZero.pos _)
    apply Common.fixed_aut
    intro σ _
    have h := F.q_gal σ hq
    rw [(curtain_rat f).gal] at h
    rw [←coeffMap_coeff,h.unique hq]
  have h' (f) : ∃ s, p s = q f := by
    choose c hc using h f
    refine ⟨⟨c,?_⟩,HahnSeries.ext (funext hc)⟩
    refine (q f).isPWO_support'.mono ?_
    intro n hn
    rw [Function.mem_support,←hc]
    exact (map_ne_zero _).mpr hn
  choose l hl using h'
  exact ⟨{ toFun := l
           map_zero' := p.injective (by simp [hl])
           map_one' := p.injective (by simp [hl])
           map_add' := fun _ _ => p.injective (by simp [hl])
           map_mul' := fun _ _ => p.injective (by simp [hl]) }⟩

variable [NeZero N]

open Ell

private def isobar := e4 * e6 / delta

private lemma mass (t : Mark N) :
    Weight N 0 (fun g => X (t.act g) * isobar) :=
  (wt_X t).mul (((wt_e4.mul wt_e6).div wt_delta).lift_const N)

private def fricke (t : Mark N) : F := (mass t).toF 1

private lemma fricke_mer (t : Mark N) :
    F.mer (fricke t) = X t * isobar := by
  simp [fricke]

private lemma fricke_slash (t : Mark N) (γ : SL(2,ℤ)) :
    F.slash (GQ.int γ) (fricke t) = fricke (t.act (GF.red N γ)) := by
  unfold fricke
  rw [Weight.slash_toF]
  exact F.ext (by simp)

private lemma fricke_gal (t : Mark N) (σ : ℂ ≃+* ℂ) :
    F.gal σ (fricke t) = fricke (t.act (dmat N σ)) := by
  unfold fricke
  rw [Weight.gal_toF]
  exact F.ext (by simp)

private def tag (a : ZMod N) : Mark N := ![0,a]

omit [NeZero N] in
private lemma tag_slash (a : ZMod N) (γ : SL(2,ℤ)) (h : γ ∈ Gamma1 N) :
    (tag a).act (GF.red N γ) = tag a := by
  rw [Gamma1_mem] at h
  ext i
  fin_cases i <;> simp [Mark.act_apply,tag,h]

private lemma tag_gal (a : ZMod N) (σ) :
    (tag a).act (dmat N σ) = tag (a * (cyc N σ).val) := by
  ext i
  fin_cases i <;> simp [Mark.act_apply,tag,dmat]

private def star (a : ZMod N) : F := algebraMap ℂ F (root N a)

private lemma fourier (k : ℕ) :
    Rational N (∑ a : ZMod N, fricke (tag a) * star a ^ k) := by
  constructor
  · intro γ h
    simp [fricke_slash, tag_slash _ γ h, star]
  · intro σ
    rw [map_sum]
    apply Fintype.sum_equiv ((cyc N σ).mulRight)
    intro a
    rw [map_mul, map_pow, fricke_gal, tag_gal]
    rw [star,F.gal_const,map_root]
    rfl

-- Fixing the Fourier sums forces fixing each of these Fricke functions.
private lemma matches_one (γ : SL(2,ℤ))
    (h : ∀ f : curtain N, F.slash (GQ.int γ) f = f) :
    let t := tag (1 : ZMod N)
    t.act (GF.red N γ) = t ∨ t.act (GF.red N γ) = -t := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  let v := fun a : ZMod N => F.slash (GQ.int γ) (fricke (tag a)) - fricke (tag a)
  have hv (k : ℕ) : ∑ a, v a * star a ^ k = 0 := by
    have := h ⟨_,fourier k⟩
    simp [star] at this
    simp only [v,star,sub_mul,Finset.sum_sub_distrib, this, sub_self]
  have inj : Function.Injective (star (N:=N)) :=
    (algebraMap ℂ F).injective.comp (root_injective N)
  let e := (Fintype.equivFin (ZMod N)).symm
  have he : v ∘ e = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (inj.comp e.injective) ?_
    intro i
    exact (e.sum_comp (fun a => v a * star a ^ i.val)).trans (hv i.val)
  have he1 : v 1 = 0 := by simpa using congrFun he (e.symm 1)
  have hy := congrArg F.mer (sub_eq_zero.mp he1)
  rw [fricke_slash,fricke_mer,fricke_mer] at hy
  have hi : isobar ≠ 0 := div_ne_zero (mul_ne_zero e4_ne e6_ne) delta_ne
  apply (X_fiber (by simpa) ht I).mp
  rw [mul_right_cancel₀ hi hy]

omit [NeZero N] in
lemma gamma1_of (γ : SL(2,ℤ)) (h : (γ 1 0 : ZMod N) = 0)
    (k : (γ 1 1 : ZMod N) = 1) : γ ∈ Gamma1 N := by
  rw [Gamma1_mem]
  refine ⟨?_, k,h⟩
  have := congrArg (fun z : ℤ => (z : ZMod N)) γ.property
  rw [Matrix.det_fin_two] at this
  simpa [h,k] using this

theorem curtain_test (γ : SL(2,ℤ))
    (h : ∀ f : curtain N, F.slash (GQ.int γ) f = f) :
    γ ∈ Gamma1 N ∨ -γ ∈ Gamma1 N := by
  rcases matches_one γ h with e | e
  · left
    apply gamma1_of
    · simpa [Mark.act_apply, tag] using congrFun e 0
    · simpa [Mark.act_apply, tag] using congrFun e 1
  · right
    apply gamma1_of
    · simpa [Mark.act_apply, tag] using congrFun e 0
    · simpa [Mark.act_apply, tag] using congrArg Neg.neg (congrFun e 1)

structure Window (N : ℕ) (L : Type) [Field L] [Algebra ℂ L] where
  showF : L →ₐ[ℂ] F
  slash (f : L) (γ : SL(2,ℤ)) (h : γ ∈ Gamma1 N) :
    F.slash (GQ.int γ) (showF f) = showF f
  contains (r : curtain N) : ∃ f, showF f = r

omit [NeZero N] in
lemma T_mem : ModularGroup.T ∈ Gamma1 N := by
  simp [Gamma1_mem,ModularGroup.T]

namespace Window

variable {L : Type} [Field L] [Algebra ℂ L] (w : Window N L)

def mer : L →ₐ[ℂ] Mer := F.mer.comp w.showF

section
omit [NeZero N]

lemma level (f : L) : (w.showF f).Level N :=
  fun γ h => w.slash f γ (gamma_one h)

lemma q (f : L) :
    (w.mer f).HasQ 1 (F.qexp 1 (w.showF f)) := by
  refine F.qexp_spec (f:=w.showF f) (by decide) ?_
  unfold Mer.Period
  rw [←F.mer_slash, show GQ.upper ↑(1:ℕ) = GQ.int ModularGroup.T from ?_,
    w.slash _ _ T_mem]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

def first : L →ₐ[ℂ] ℂ⸨X⸩ where
  toFun f := F.qexp 1 (w.showF f)
  map_zero' := by rw [map_zero]; apply F.qexp_eq; rw [map_zero]; exact Mer.q_zero (by decide)
  map_one' := by rw [map_one]; apply F.qexp_eq; rw [map_one]; exact Mer.q_one (by decide)
  map_add' f g := by
    apply (w.q _).unique
    rw [map_add]
    exact (w.q f).add (w.q g)
  map_mul' f g := by
    apply (w.q _).unique
    rw [map_mul]
    exact (w.q f).mul (w.q g)
  commutes' c := by
    apply (w.q _).unique
    rw [w.mer.commutes]
    exact Mer.q_const (by decide) _

lemma first_spec (f) : (w.mer f).HasQ 1 (w.first f) := w.q f

lemma has_j : ∃ f, w.showF f = F.j := by
  rw [← F.baseQ_X]
  exact w.contains ⟨_,(curtain N).algebraMap_mem _⟩

def dial : L := w.has_j.choose

lemma dial_eq : w.showF w.dial = F.j := w.has_j.choose_spec

end

def side (γ : SL(2,ℤ)) : L →ₐ[ℂ] ℂ⸨X⸩ :=
  (F.qmap N).comp (((F.slash (GQ.int γ)).toAlgHom.comp w.showF).codRestrict
    (F.levelField N).toSubalgebra (fun f => (w.level f).slash γ))

lemma side_spec (γ : SL(2,ℤ)) (f) :
    (F.mer (F.slash (GQ.int γ) (w.showF f))).HasQ N (w.side γ f) := by
  unfold side
  rw [AlgHom.comp_apply, F.qmap_apply]
  exact ((w.level f).slash γ).hasQ (NeZero.pos _)

end Window

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
