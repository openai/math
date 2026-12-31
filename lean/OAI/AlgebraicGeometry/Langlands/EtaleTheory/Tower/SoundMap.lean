module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice

/-! # Maps out of lattice towers -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower

open Function
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {T U V : Tower ℓ}

section scale

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  [Module ℤ_[ℓ] M] [Module ℤ_[ℓ] N]

/-- Uniform exponent on image of a finitely generated module. -/
lemma finite_clear [Module.Finite ℤ_[ℓ] M] (P : Submodule ℤ_[ℓ] N)
    (f : M →ₗ[ℤ_[ℓ]] N) (h : ∀ x, ∃ k : ℕ, (ℓ ^ k : ℕ) • f x ∈ P) :
    ∃ k : ℕ, ∀ x, (ℓ ^ k : ℕ) • f x ∈ P := by
  let S (k : ℕ) := P.comap ((ℓ ^ k : ℕ) • f)
  have g : Monotone S :=
    monotone_nat_of_le_succ (fun k x h => by
      change (ℓ ^ (k+1) : ℕ) • f x ∈ P
      rw [pow_succ', mul_smul]
      exact P.smul_of_tower_mem _ h)
  obtain ⟨k,e⟩ := monotone_stabilizes_iff_noetherian.mpr (by infer_instance) ⟨S,g⟩
  refine ⟨k,fun x => ?_⟩
  obtain ⟨j,t⟩ := h x
  change x ∈ S k
  rw [show S k = _ from e (max k j) (le_max_left ..)]
  exact g (le_max_right k j) t

end scale

namespace Sound

variable (t : T.Sound)
include t

lemma injective_of : Function.Injective T.of := by
  have := t.free
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k,h⟩ := (of_eq_zero _).mp hx
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ]] at h
  exact (smul_eq_zero.mp h).resolve_left
    (by exact_mod_cast pow_ne_zero k (Fact.out (p := ℓ.Prime)).ne_zero)

lemma ext_lim {f g : T.Hom U} (e : f.lim = g.lim) : f = g := by
  ext n x
  obtain ⟨x,rfl⟩ := t.surj n x
  exact congrArg (fun j => (j x).val n) e

lemma ext_Q (u : U.Sound) {f g : T.Hom U} (e : f.Q = g.Q) : f = g := by
  apply t.ext_lim
  ext x : 1
  apply u.injective_of
  rw [← Hom.Q_of, ← Hom.Q_of, e]

lemma full_lim (f : T.lim →+ U.lim) : ∃ F : T.Hom U, ∀ x, F.lim x = f x := by
  let a := T.fromLattice
  let b := realize f
  let g n := (b.app n).comp (AddEquiv.ofBijective (a.app n)
    (t.fromLattice n)).symm.toAddMonoidHom
  have eval n x : g n (a.app n x) = b.app n x :=
    congrArg _ ((AddEquiv.ofBijective (a.app n) (t.fromLattice n)).symm_apply_apply x)
  refine ⟨⟨g, fun n y => ?_⟩,fun x => lim.ext' fun n => eval n (mod ℓ T.lim _ x)⟩
  obtain ⟨x,rfl⟩ := (t.fromLattice _).2 y
  rw [eval,a.comm,b.comm,eval]

lemma full_Q (f : T.Q →ₗ[ℚ_[ℓ]] U.Q) :
    ∃ k : ℕ, ∃ F : T.Hom U, F.Q = (ℓ ^ k : ℕ) • f := by
  have := t.finite
  have := t.free
  let g := (f.restrictScalars ℤ_[ℓ]).comp T.of
  obtain ⟨k,hk⟩ := finite_clear (LinearMap.range U.of) g (fun x => by
    obtain ⟨n,y,e⟩ := clear (g x)
    exact ⟨n,y,e.symm⟩)
  obtain ⟨l,hl⟩ := Module.projective_lifting_property _
    (((ℓ ^ k : ℕ) • g).codRestrict _ hk) U.of.surjective_rangeRestrict
  obtain ⟨F,hF⟩ := t.full_lim l.toAddMonoidHom
  refine ⟨k,F,Q_ext (fun x => ?_)⟩
  rw [Hom.Q_of,hF]
  exact congrArg (fun a => (a x).1) hl

/-- Lifter, clearing also any torsion obstruction to intertwining. -/
lemma lift_Q (u : U.FG) (f : T.Q →ₗ[ℚ_[ℓ]] U.Q) :
    ∃ k : ℕ, ∃ F : T.Hom U, F.Q = (ℓ ^ k : ℕ) • f ∧
      ∀ (a : T.Hom T) (b : U.Hom U),
        (∀ x, b.Q (f x) = f (a.Q x)) → b.comp F = F.comp a := by
  obtain ⟨k,F,e⟩ := t.full_Q f
  obtain ⟨n,h⟩ := u.torsion
  obtain ⟨G,hG⟩ := t.full_lim (((ℓ ^ n : ℕ) • F.lim).toAddMonoidHom)
  change ∀ x, G.lim x = (ℓ ^ n : ℕ) • F.lim x at hG
  refine ⟨n+k,G, Q_ext (fun x => ?_), fun a b c => ?_⟩
  · rw [Hom.Q_of,hG,map_nsmul,← Hom.Q_of,e,pow_add,mul_smul]
    rfl
  · apply t.ext_lim
    ext x : 1
    rw [Hom.comp_lim,Hom.comp_lim,LinearMap.comp_apply,LinearMap.comp_apply,hG,hG,
      map_nsmul,← sub_eq_zero,← smul_sub]
    apply h
    rw [map_sub, sub_eq_zero, ← Hom.Q_of, ← Hom.Q_of, ← Hom.Q_of, ← Hom.Q_of, e,
      LinearMap.smul_apply,map_nsmul,c]
    rfl

lemma transfer {f : T.Hom U} (hf : f.Bijective) : U.Sound := by
  have := t.finite
  have := t.free
  exact (sound_of f.lim.toAddMonoidHom
    (fun n => (hf n).2.comp (t.surj n))
    (fun n x h => t.ker _ _ ((hf n).1 (h.trans (map_zero _).symm)))).1

end Sound

lemma Hom.Bijective.sound {f : T.Hom U} (hf : f.Bijective) (t : T.Sound) : U.Sound :=
  t.transfer hf

/-! ## Continuity on finite type limits -/

lemma padic_bound (x : ℚ_[ℓ]) : ∃ k : ℕ, ‖(ℓ ^ k : ℕ) • x‖ ≤ 1 := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (one_div_pos.mpr (norm_pos_iff.mpr h)) (Padic.norm_p_lt_one (p := ℓ))
  exact ⟨k, by rw [nsmul_eq_mul, Nat.cast_pow,norm_mul,norm_pow]
               exact ((lt_div_iff₀ (norm_pos_iff.mpr h)).mp hk).le⟩

lemma FG.small (t : T.FG) (f : T.lim →ₗ[ℤ_[ℓ]] ℚ_[ℓ]) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ x : T.lim, x.val n = 0 → ‖f x‖ < ε := by
  have := t.module
  obtain ⟨k,h⟩ := finite_clear (LinearMap.range (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ])) f
    (fun x => by
      obtain ⟨k,h⟩ := padic_bound (f x)
      exact ⟨k,⟨_,h⟩,rfl⟩)
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := ℓ))
  obtain ⟨n,hn⟩ := t.deep (j+k)
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := hn x hx
  obtain ⟨z,e⟩ := h y
  rw [map_nsmul,pow_add,mul_smul,← e,nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) z.2) hj

open Topology Filter

variable {I : Type*} [TopologicalSpace I]

lemma FG.continuous (t : T.FG) (x : I → T.lim)
    (h : ∀ n i, ∀ᶠ j in 𝓝 i, (x j).val n = (x i).val n)
    (f : T.lim →ₗ[ℤ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun i => f (x i)) := by
  refine continuous_iff_continuousAt.mpr (fun i => Metric.tendsto_nhds.mpr (fun ε hε => ?_))
  obtain ⟨n,hn⟩ := t.small f ε hε
  filter_upwards [h n i] with j hj
  rw [dist_eq_norm,← map_sub]
  apply hn
  rw [lim.sub_val,hj,sub_self]

lemma FG.continuous_Q (t : T.FG) (g : I → U.Hom T)
    (h : ∀ n x i, ∀ᶠ j in 𝓝 i, (g j).app n x = (g i).app n x)
    (x : U.Q) (f : T.Q →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun i => f ((g i).Q x)) := by
  induction x using Q_induction with
  | of x =>
    simp only [Hom.Q_of]
    exact t.continuous (fun i => (g i).lim x) (fun n => h n _)
      ((f.restrictScalars ℤ_[ℓ]).comp T.of)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a _ hx => simp only [map_smul]; exact hx.const_smul a

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
