module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DivisionArrays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BoundedArray.BoundedArray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Coord
public import Mathlib.RingTheory.MvPolynomial.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
open Common

local notation "Ω" => AlgebraicClosure ℚ

variable (G : GS ℚ)

/-- Any division point. -/
def Spot (s : Set (G.pts Ω)) :=
  {x : G.pts Ω // ∃ m : ℕ, 0 < m ∧ m • x ∈ s}

instance {s} : CoeOut (Spot G s) (G.pts Ω) := ⟨Subtype.val⟩

/-- An affine test object Z, with simultaneous evaluations over division points. -/
structure Stage (s : Set (G.pts Ω)) where
  Z : Type
  [ring : CommRing Z]
  [rat : Algebra ℚ Z]
  pt : G.pts Z
  y (i : Spot G s) : Z →ₐ[ℚ] Ω
  point (i : Spot G s) : G.mapPts (y i) pt = i.1
  bounded (a : Z) : BoundedArray.IsBounded (fun i => y i a)
  Var : Type
  X : Var → Z
  induction {P : Z → Prop} (a : Z)
    (cast : ∀ c, P (algebraMap ℚ Z c))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a i, P a → P (a*X i)) : P a
  lift (i : Spot G s) {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (ρ : R →ₐ[ℚ] S) (hρ : (RingHom.ker ρ)^2 = ⊥) (j : Ω →ₐ[ℚ] S) (x : Var → R)
    (hx : ∀ v, ρ (x v) = j (y i (X v))) :
    ∃ f : Z →ₐ[ℚ] R, ρ.comp f = j.comp (y i) ∧ ∀ v, f (X v) = x v

attribute [instance] Stage.ring Stage.rat

namespace Build

open MvPolynomial

variable (R : Type) [CommRing R] [Algebra ℚ R]

private def root : MvPolynomial R ℚ →ₐ[ℚ] R := aeval id

private abbrev Thick := MvPolynomial R ℚ ⧸ (RingHom.ker (root R))^2
private def mk : MvPolynomial R ℚ →ₐ[ℚ] Thick R := Ideal.Quotient.mkₐ ℚ _
private def gen (a : R) := mk R (X a)

private def red : Thick R →ₐ[ℚ] R :=
  Ideal.Quotient.liftₐ _ (root R) (fun _ hx => Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0) hx)

private theorem red_gen (a) : red R (gen R a) = a := by
  change aeval _ (X _) = _
  rw [aeval_X]; rfl

private theorem ker_red : (RingHom.ker (red R))^2 = ⊥ := by
  rw [sq (RingHom.ker (red R)), ← le_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [←map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [sq]
  exact Ideal.mul_mem_mul hx hy

private theorem induction {P : Thick R → Prop} (a : Thick R)
    (cast : ∀ c, P (algebraMap ℚ _ c))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a i, P a → P (a * gen R i)) : P a := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change P (mk R b)
  induction b using MvPolynomial.induction_on with
  | C c =>
    change P (mk R (algebraMap ℚ _ c))
    rw [AlgHom.commutes]; exact cast _
  | add a b ia ib => rw [map_add]; exact add _ _ ia ib
  | mul_X a i ia => rw [map_mul]; exact mul _ _ ia

private theorem lift {S T : Type} [CommRing S] [Algebra ℚ S] [CommRing T] [Algebra ℚ T]
    (ρ : S →ₐ[ℚ] T) (hρ : (RingHom.ker ρ)^2 = ⊥)
    (j : R →ₐ[ℚ] T) (x : R → S) (hx : ∀ v, ρ (x v) = j v) :
    ∃ f : Thick R →ₐ[ℚ] S, ρ.comp f = j.comp (red R) ∧ ∀ v, f (gen R v) = x v := by
  have e : ρ.comp (aeval x : MvPolynomial R ℚ →ₐ[ℚ] S) = j.comp (root R) := by
    ext v
    simp [hx, root]
  have h : Ideal.map (aeval x) (RingHom.ker (root R)) ≤ RingHom.ker ρ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (ρ.comp (aeval x)) a = 0
    rw [e, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]

  have h' : (RingHom.ker (root R))^2 ≤ RingHom.ker (aeval x) := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    exact le_bot_iff.mp ((Ideal.pow_right_mono h 2).trans hρ.le)
  refine ⟨Ideal.Quotient.liftₐ _ (aeval x) (fun _ ha => h' ha), ?_, ?_⟩
  · apply AlgHom.ext; intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun e b
  · intro i; exact aeval_X _ _

private theorem make [G.IsSmooth] (s) (pt : G.pts R)
    (e : Spot G s → R →ₐ[ℚ] Ω) (he : ∀ i, G.mapPts (e i) pt = i.1)
    (h : ∀ a, BoundedArray.IsBounded (fun i => e i a)) : Nonempty (Stage G s) := by
  obtain ⟨x,hx⟩ : ∃ x, G.mapPts (red R) x = pt :=
    G.surjective_map_nilpotent _ (red R).comp_algebraMap
      (fun a => ⟨_,red_gen R a⟩) ⟨2,ker_red R⟩ pt
  refine ⟨⟨_, x, fun i => (e i).comp (red R), ?_, fun a => h _, R, gen R, induction R, ?_⟩⟩
  · intro i; rw [←GS.mapPts_mapPts, hx, he]
  · intro i S T _ _ _ _ ρ hρ j y hy
    apply lift R ρ hρ (j.comp (e i))
    simpa only [AlgHom.comp_apply, red_gen] using hy

end Build

theorem exists_stage [G.IsSplitSemiAV] {s} (hs : s.Finite) :
    Nonempty (Stage G s) := by
  choose m hm hs' using fun i : Spot G s => i.2
  obtain ⟨pt,h⟩ := G.divisionArrays_rat (fun i => i.1) m hm (hs.subset (Set.range_subset_iff.mpr hs'))
  exact Build.make G _ s pt _ h (fun a => a.property)

/-! ## Pairs and displacement -/

open scoped TensorProduct

variable {G}

namespace Stage
open Algebra.TensorProduct

variable {s : Set (G.pts Ω)} (D : Stage G s) (d : Differential G)

abbrev Duo := D.Z ⊗[ℚ] D.Z

def diff : G.pts D.Duo :=
  G.mapPts includeRight D.pt - G.mapPts includeLeft D.pt

def van := fault G D.diff
def Q := d.val D.diff

variable {R : Type} [CommRing R] [Algebra ℚ R] (f g : D.Z →ₐ[ℚ] R)

theorem twin_diff :
    G.mapPts (twin f g) D.diff = G.mapPts g D.pt - G.mapPts f D.pt := by
  simp [diff, GS.mapPts_mapPts]

variable [G.Separated]

theorem Q_mem : D.Q d ∈ D.van := d.val_mem D.diff

theorem twin_Q (h : (fault G (G.mapPts g D.pt - G.mapPts f D.pt))^2 = ⊥) :
    twin f g (D.Q d) = d.val (G.mapPts g D.pt - G.mapPts f D.pt) := by
  rw [←twin_diff] at h ⊢
  exact d.travel _ _ h

/-- Four endpoint Taylor correction. -/
theorem taylor (f' g' : D.Z →ₐ[ℚ] R)
    (E : AddSubgroup R) (J : Ideal R) (hJ : J^2 = ⊥)
    (hf : ∀ a, f' a - f a ∈ J) (hg : ∀ a, g' a - g a ∈ J)
    (hf' : ∀ b ∈ D.van, ∀ a, twin f g b * (f' a - f a) ∈ E)
    (hg' : ∀ b ∈ D.van, ∀ a, twin f g b * (g' a - g a) ∈ E) :
    twin f' g' (D.Q d) - (twin g g' (D.Q d) - twin f f' (D.Q d)) -
      twin f g (D.Q d) ∈ E := by
  have sf := fault_match D.pt _ _ hf
  have sg := fault_match D.pt _ _ hg
  have e :
    twin g g' (D.Q d) - twin f f' (D.Q d) =
      d.val (G.mapPts (twin f' g') D.diff - G.mapPts (twin f g) D.diff) := by
    rw [twin_Q, twin_Q, twin_diff, twin_diff, ← d.val_minus hJ sg sf]
    · congr 1; abel
    · exact le_bot_iff.mp ((Ideal.pow_right_mono sf 2).trans hJ.le)
    · exact le_bot_iff.mp ((Ideal.pow_right_mono sg 2).trans hJ.le)
  have e' (a c : D.Z) : twin f' g' (a ⊗ₜ[ℚ] c) - twin f g (a ⊗ₜ[ℚ] c) =
      f a * (g' c - g c) + g c * (f' a - f a) := by
    have hz := Ideal.mul_mem_mul (hf a) (hg c)
    rw [←sq,hJ,Ideal.mem_bot] at hz
    rw [twin_pure,twin_pure]
    linear_combination hz
  rw [e]
  refine d.taylor _ _ _ E J hJ ?_ ?_
  · intro a
    induction a with
    | tmul a c =>
      rw [e']; exact J.add_mem (J.mul_mem_left _ (hg c)) (J.mul_mem_left _ (hf a))
    | add x y ix iy => rw [map_add, map_add, add_sub_add_comm]; exact J.add_mem ix iy

  · intro b hb a
    induction a with
    | tmul a c =>
      rw [e',mul_add, ← mul_assoc, ← mul_assoc _ (g c)]
      apply E.add_mem
      · simpa using hg' _ (D.van.mul_mem_right (a ⊗ₜ[ℚ] 1) hb) c
      · simpa using hf' _ (D.van.mul_mem_right (1 ⊗ₜ[ℚ] c) hb) a
    | add x y ix iy =>
      rw [map_add, map_add, add_sub_add_comm, mul_add]
      exact E.add_mem ix iy

end Stage

theorem small_fault {R : Type} [CommRing R] [Algebra ℚ R] {I : Ideal R} {x : G.pts R}
    (hI : I^2 = ⊥) (hx : fault G x ≤ I) : (fault G x)^2 = ⊥ :=
  le_bot_iff.mp ((Ideal.pow_right_mono hx 2).trans hI.le)

namespace Stage

open Algebra.TensorProduct

variable {s : Set (G.pts Ω)} (D : Stage G s) (d : Differential G)
variable {R : Type} [CommRing R] [Algebra ℚ R] {J : Ideal R}
  (f g : D.Z →ₐ[ℚ] R)

def dm (m : ℕ) (f : D.Z →ₐ[ℚ] R) : R := d.val (m • G.mapPts f D.pt)

/-- The one-step error. -/
def step (p : ℕ) : D.Duo :=
  d.val (p • G.mapPts includeLeft D.pt - G.mapPts includeRight D.pt)

variable [G.Separated]

theorem dm_one (hJ : J^2 = ⊥) (h : fault G (G.mapPts f D.pt) ≤ J) :
    D.dm d 1 f = f (d.val D.pt) := by
  rw [dm,one_smul,d.travel _ _ (small_fault hJ h)]

theorem dm_step (hJ : J^2 = ⊥) (k p : ℕ)
    (h : fault G (k • G.mapPts g D.pt) ≤ J)
    (h' : fault G (p • G.mapPts f D.pt - G.mapPts g D.pt) ≤ J) :
    D.dm d (k * p) f = D.dm d k g + k • twin f g (D.step d p) := by
  rw [dm,dm,step,d.travel]
  · simp only [map_sub,map_nsmul,GS.mapPts_mapPts,twin_L,twin_R]
    rw [← d.val_nsmul hJ h', ← d.val_plus hJ h (fault_nsmul h' _),
      ←smul_add, add_sub_cancel, mul_smul]
  · simp only [map_sub,map_nsmul,GS.mapPts_mapPts,twin_L,twin_R]
    exact small_fault hJ h'

theorem dm_compare (hJ : J^2 = ⊥) (hf : ∀ a, g a - f a ∈ J)
    (m : ℕ) (h : fault G (m • G.mapPts f D.pt) ≤ J) :
    D.dm d m g = D.dm d m f + m • twin f g (D.Q d) := by
  have s := fault_match D.pt _ _ hf
  rw [dm,dm,twin_Q _ _ _ _ (small_fault hJ s), ← d.val_nsmul hJ s,
    ← d.val_plus hJ h (fault_nsmul s _), ←smul_add, add_sub_cancel]

theorem dm_correct (hJ : J^2 = ⊥) (hf : ∀ a, g a - f a ∈ J)
    (m : ℕ) (h : m • G.mapPts f D.pt = 0) :
    D.dm d m g = m • twin f g (D.Q d) := by
  rw [D.dm_compare d f g hJ hf m (by simp [h]), dm, h, d.val_zero, zero_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Stage
