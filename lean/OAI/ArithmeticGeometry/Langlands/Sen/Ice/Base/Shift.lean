module

public import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base.Last
public import OAI.NumberTheory.Langlands.LocalRamificationLaw.Ramification
import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Scale
import OAI.NumberTheory.Langlands.DegreeMap

/-!
# Raising values of a character, via (the upper-group part of) class field theory
-/

public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base

open Analysis.Langlands GroupTheory.Langlands NumberTheory.Langlands

open LocalRamificationLaw

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (F : Base H)

abbrev alg : NormedAlgebra ℚ_[p] F.K :=
  normedAlgebraOfIsometry F.f.base (F.f.base.isometry_of_continuous_local F.ct)

variable [LocalRamificationLaw] {n : ℕ} (c : Ch H n)

lemma raise {g : H} {a b : ℝ} (hg : F.high g a) (m : ℕ)
    (hm : ∀ x ∈ unitFiltration F.K ⌈absRamIndex F.K * a⌉₊,
      x ^ m ∈ unitFiltration F.K ⌈absRamIndex F.K * b⌉₊) :
    ∃ h, F.high h b ∧ c.chi h = c.chi g ^ m := by
  obtain ⟨σ,hσ,rfl⟩ := hg
  obtain ⟨x,hx,e⟩ := (artLocal_upper F.K _).ge ⟨σ,hσ,rfl⟩
  change artLocal F.K x = TopAb.mk _ σ at e
  obtain ⟨τ,hτ,d⟩ := (artLocal_upper F.K _).le ⟨_,hm x hx,rfl⟩
  refine ⟨_,⟨τ,hτ,rfl⟩,?_⟩
  change TopAb.mk _ τ = artLocal F.K (x ^ m) at d
  rw [map_pow, e] at d
  simpa only [map_pow, TopAb.lift_mk] using! congrArg (TopAb.lift (c.chi.comp F.map)) d

lemma ignite (hn : 2 ≤ n) (g : H) (hg : (g : Gp p) ∈ AbsGal.inertia ℚ_[p])
    (hc : Depth p (c.q g) 0) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∃ h, F.high h a ∧ Depth p (c.q h) 0 := by
  let := F.alg
  have start : F.high g 0 := by
    obtain ⟨σ,rfl⟩ := F.surj g
    refine ⟨σ,?_,rfl⟩
    rw [mul_zero, AbsGal.upper_zero, ← F.f.galMap_mem_inertia F.ct]
    exact hg
  obtain ⟨m,hm,u⟩ := pow_start F.K p
  let a := (absRamIndex F.K : ℝ)⁻¹
  obtain ⟨h,hh,d⟩ := F.raise c (b := a) start m (by
    simpa [a,mul_inv_cancel₀ F.index_pos.ne'] using u)
  exact ⟨_,inv_pos.mpr F.index_pos,inv_le_one_of_one_le₀
    (by exact_mod_cast absRamIndex_pos _),_,hh,c.depth_unit _ _ (by omega) hc hm d⟩

lemma step {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : a ≤ b)
    (g) (hg : F.high g b) :
    ∃ h, F.high h (b+a) ∧ c.chi h = c.chi g ^ p :=
  letI := F.alg
  F.raise c hg p (pow_shift p ha ha' hb)

lemma heat (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : a ≤ b)
    (g) (hg : F.high g b) (hc : Depth p (c.q g) 0) :
    ∃ h, F.high h (b+a) ∧ Depth p (c.q h) 1 := by
  obtain ⟨h,hh,e⟩ := F.step c ha ha' hb g hg
  exact ⟨_,hh,by simpa using c.depth_shift g h hc hn (by simpa)⟩

lemma detect {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hn : 0 < n)
    (g) (hg : F.high g a) (hc : Depth p (c.q g) 0) :
    ∃ h, F.high h (n*a) ∧ c.chi h ≠ 1 := by
  have climb (m : ℕ) : ∃ h, F.high h ((m+1)*a) ∧ c.chi h = c.chi g ^ (p^m) := by
    induction m with
    | zero => exact ⟨g,by simpa,by simp⟩
    | succ m ih =>
        obtain ⟨h,hh,e⟩ := ih
        obtain ⟨u,hu,d⟩ := F.step c ha ha' (by nlinarith) h hh
        exact ⟨_,by rwa [Nat.cast_succ,add_mul,one_mul],by rw [d,e,pow_succ,pow_mul]⟩
  obtain ⟨h,hh,e⟩ := climb (n-1)
  rw [← Nat.cast_succ, show (n-1).succ = n from Nat.sub_add_cancel hn] at hh
  have m : n-1 < n := Nat.pred_lt hn.ne'
  refine ⟨_,hh,?_⟩
  rw [Ne,c.chi_one, (c.depth_shift _ _ hc m e).deep_iff, not_le]
  exact_mod_cast m

end OAI.ArithmeticGeometry.Langlands.Sen.Ice.Base
