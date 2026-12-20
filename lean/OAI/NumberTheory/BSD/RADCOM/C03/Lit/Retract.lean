module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Sector
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-! # Finite contractive retraction for nonarchimedean absolute value -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.NF

variable (F : NF)

variable {p : Nat.Primes}

private lemma peel (v : Abs (some p)) (s : Finset KB) (x : KB)
    (hx : x ∈ s) (hn : x ∉ F) :
    ∃ (r : KB →ₗ[F] KB), r 1 = 1 ∧ (∃ y ∈ s, r y = 0) ∧
      ∀ z ∈ s, v.abs (r z) ≤ v.abs z := by
  classical
  let i : F →ₗ[F] KB := Algebra.linearMap F KB
  have h : x ∉ LinearMap.range i := by
    rintro ⟨a,rfl⟩
    exact hn a.property
  obtain ⟨φ,n,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have zero : φ 1 = 0 := by
    change φ 1 ∈ (⊥ : Submodule F F)
    rw [← k]
    exact ⟨1,⟨1,rfl⟩,rfl⟩
  obtain ⟨y,hy,min⟩ := Finset.exists_min_image (s.filter fun z => φ z ≠ 0)
    (fun z => v.abs z / v.abs (φ z)) ⟨x,Finset.mem_filter.mpr ⟨hx,n⟩⟩
  simp only [Finset.mem_filter] at hy min
  have ny : (φ y : KB) ≠ 0 := by exact_mod_cast hy.2
  let c := y / (φ y : KB)
  refine ⟨LinearMap.id - φ.smulRight c, ?_, ⟨y,hy.1,?_⟩, fun z hz => ?_⟩
  · simp [zero]
  · change y - (φ y : KB) * c = 0
    unfold c
    rw [mul_div_cancel₀ _ ny, sub_self]
  · apply (v.sub_le z ((φ z : KB)*c)).trans
    rw [archLoss_some, one_mul, max_le_iff, map_mul]
    refine ⟨le_rfl, ?_⟩
    by_cases nz : φ z = 0
    · simp [nz]
    have pos : 0 < v.abs (φ z) := v.abs.pos (by exact_mod_cast nz)
    rw [← le_div_iff₀' pos, map_div₀]
    exact min z ⟨hz,nz⟩

/-- A linear retraction onto F simultaneously nonexpanding at
finitely many inputs. -/
lemma retract (v : Abs (some p)) (s : Finset KB) :
    ∃ f : KB →ₗ[F] KB, (∀ x, f x ∈ F) ∧ f 1 = 1 ∧ ∀ x ∈ s, v.abs (f x) ≤ v.abs x := by
  classical
  induction e : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
  by_cases hall : ∀ x ∈ s, x ∈ F
  · obtain ⟨φ,eq⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := KB))
    let f := (Algebra.linearMap F KB).comp φ
    have one : f 1 = 1 := by simp [f,eq]
    refine ⟨f, fun x => (φ x).property, one, fun x hx => ?_⟩
    let a : F := ⟨x,hall x hx⟩
    have : x = a • (1 : KB) := (mul_one x).symm
    rw [this, map_smul, one]
  push Not at hall
  obtain ⟨x,hx,hn⟩ := hall
  obtain ⟨r,one,⟨y,hy,kill⟩,le⟩ := peel F v s x hx hn
  let t := (s.erase y).image r
  have lt : t.card < n :=
    Finset.card_image_le.trans_lt ((Finset.card_erase_lt_of_mem hy).trans_eq e)
  obtain ⟨g,mem,g1,gle⟩ := ih _ lt t rfl
  refine ⟨g.comp r,fun z => mem _, by simp [one,g1], fun z hz => ?_⟩
  apply le_trans _ (le z hz)
  by_cases eq : z = y
  · simp [eq,kill]
  exact gle _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨eq,hz⟩))

end OAI.NumberTheory.BSD.RADCOM.NF
