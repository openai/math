module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Num
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.SchurGoal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SS
import Mathlib.Topology.Algebra.ClopenNhdofOne

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Abelian Sato Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

/-! ### Specialize the Schur result at the trivial twist -/

omit [Algebra K ℂ] in
private lemma transfer_localRoots {F : Frame K} {v : F.V}
    {U U' : Rho (F.decomp v)} {B : Multiset ℂ}
    (h : Schur.LocalRoots F v U B) (he : U.Iso U') :
    Schur.LocalRoots F v U' B := by
  obtain ⟨g, P, f, hg, hP, hf, rfl⟩ := h
  obtain ⟨e⟩ := he
  let P' := P.map e.toLinearEquiv.toLinearMap
  let a : P ≃ₗ[ℂ] P' := e.toLinearEquiv.submoduleMap P
  refine ⟨g, P', a.conj f, hg, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
    rw [show e.toLinearEquiv x ∈ P' ↔ x ∈ P from by simp [P'], hP]
    refine forall₂_congr fun i _ => ?_
    rw [← e.toLinearEquiv.injective.eq_iff,
      show e.toLinearEquiv (U.ρ i x) = _ from e.isIntertwining _ _ i x]
    rfl
  · intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    change ((a (f (a.symm (a x)))) : U') = _
    rw [a.symm_apply_apply]
    change e (f x : U) = U'.ρ g (e x)
    rw [hf]; exact e.isIntertwining _ _ g x
  · rw [LinearEquiv.charpoly_conj]

/-- Pole formula, using the full local theorem and semisimplicity. -/
theorem from_schur {F : Framing} (hs : Schur.Goal F)
    (hA : A.IsAV) (M : Mark A η) (j : ℕ)
    (hr : ∃ r : Schur.Recipe Unit, ∀ v : View,
      Schur.Realizes (fun _ => A) r (2 * j) v.ℓ (wedgeRep M v (2 * j))) :
    ∃ B : (F K).V → Multiset ℂ, ∀ v : View,
      (tateRep M v j).Semisimple ∧
      (∀ w, v.ℓ ≠ (F K).p w → Schur.LocalRoots (F K) w
        ((wedgeRep M v (2 * j)).pull ((F K).decomp w).subtype) (B w)) ∧
      Log.Valid (F K).q B j ∧
      Pole.HasPole (F K).q B j (tateRep M v j).invDim := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨⟨L, hL⟩, result⟩ := hs.2 K _ (fun _ => hA) r (2 * j)
  refine ⟨Schur.twisted L (.triv _), fun v => ?_⟩
  have gg := result L hL v.ℓ _ _ (hr v) (.refl _)
  refine ⟨gg.semisimple_cohom.twist _, ?_, ?_⟩
  · intro w hw
    apply transfer_localRoots _ (Rho.tprod_triv _)
    exact (hL w (.triv _) (by rw [Rho.ker_triv]; infer_instance)).2.1 v.ℓ hw _ (hr v)
  · have active : Transfer.Active j := by simp [Transfer.Active]
    have act : Transfer.m j = j := by simp [Transfer.m]
    have e : (↑(2 * j) : ℝ) / 2 = j := by push_cast; ring
    have i := gg.invariants _ Rho.artin_triv
    have d := gg.detail _ Rho.artin_triv
    simp only [e, _root_.ite_eq_left active, act,
      (((wedgeRep M v (2 * j)).tprod_triv).twist (cyclo K v.ℓ ^ j)).invDim_eq] at i
    simp only [e, i] at d
    exact ⟨d.valid, d.hasPole⟩

/-! ### Norms specialize cycles from a finite Galois extension -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (V : Rho G) (S : Set V)

theorem norms_le : norms V S ≤ V.ρ.invariants := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H, x, -, hx, rfl⟩ g
  let : Fintype (G ⧸ H.toSubgroup) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, map_sum]
  let t := Equiv.mulLeft (g : G ⧸ H.toSubgroup)
  apply Fintype.sum_equiv t
  intro q
  have h : ((g * q.out : G) : G ⧸ H.toSubgroup) = ((t q).out : G ⧸ H.toSubgroup) := by
    simp [t]
  rw [← Module.End.mul_apply, ← map_mul]
  calc
    _ = V.ρ (g * q.out) (V.ρ ((g * q.out)⁻¹ * (t q).out) x) := by rw [hx _ (QuotientGroup.eq.mp h)]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- If locally invariant elements of S span invariants, then norms suffice.
Reduce to finitely many; take common open normal subgroup fixing them; then
average over quotient (the norm sum divided by the degree). -/
theorem norms_eq [TotallyDisconnectedSpace G]
    (hs : V.ρ.invariants ≤ Submodule.span ℂ {x | x ∈ S ∧ ∀ᶠ g in 𝓝 1, V.ρ g x = x}) :
    norms V S = V.ρ.invariants := by
  apply le_antisymm (norms_le V S)
  intro x hx
  obtain ⟨T, hT, hxT⟩ := Submodule.mem_span_finite_of_mem_span (hs hx)
  have he : ∀ᶠ g in 𝓝 1, ∀ y ∈ T, V.ρ g y = y :=
    (eventually_all_finset _).mpr fun _ hy => (hT hy).2
  obtain ⟨U, hU, oU, u1⟩ := mem_nhds_iff.mp he
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU u1
  let : Fintype (G ⧸ H.toSubgroup) := Fintype.ofFinite _
  let f : Module.End ℂ V := ∑ q : G ⧸ H.toSubgroup, V.ρ q.out
  have hh : Submodule.span ℂ (T : Set V) ≤ (norms V S).comap f := by
    apply Submodule.span_le.mpr
    intro y hy
    change f y ∈ norms V S
    exact Submodule.subset_span
      ⟨H, y, (hT hy).1, fun _ hg => hU (hH hg) y hy, by simp [f, finsum_eq_sum_of_fintype]⟩
  have hf : f x ∈ norms V S := hh hxT
  change ∀ g, V.ρ g x = x at hx
  have hfx : f x = (Fintype.card (G ⧸ H.toSubgroup) : ℂ) • x := by
    simp [f, hx, ← Nat.cast_smul_eq_nsmul ℂ]
  have hn : (Fintype.card (G ⧸ H.toSubgroup) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rwa [hfx, Submodule.smul_mem_iff _ hn] at hf

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- To show the pairing with an invariant vanishes identically it
suffices to test on invariants. -/
private lemma vanish {D : Type} [AddCommGroup D] [Module ℂ D]
    (hs : V.Semisimple) (f : V →ₗ[ℂ] D)
    (hf : ∀ g x, f (V.ρ g x) = f x)
    (hz : ∀ x ∈ V.ρ.invariants, f x = 0) (x : V) : f x = 0 := by
  let P : Subrepresentation V.ρ := ⟨LinearMap.ker f, fun g x hx => (hf g x).trans hx⟩
  obtain ⟨Q, hQ⟩ := hs.complement P
  have hx : x ∈ P.toSubmodule ⊔ Q.toSubmodule := hQ.sup_eq_top ▸ trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have hb' : b ∈ V.ρ.invariants := by
    intro g
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp hQ.disjoint
    · show f (V.ρ g b - b) = 0
      rw [map_sub, hf, sub_self]
    · exact Q.toSubmodule.sub_mem (Q.apply_mem_toSubmodule g hb) hb
  rw [map_add, hz b hb', add_zero]
  exact ha

/-! ### The action on exterior products -/

variable {n m i k : ℕ}

open scoped Matrix in
lemma val_pull (R : Matrix (Fin n) (Fin n) ℂ) (x : Coh n m) :
    (pull m R x).val = ExteriorAlgebra.map Rᵀ.toLin' x.val := by
  suffices x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ m)) by
    induction this using Submodule.span_induction with
    | mem x h =>
      obtain ⟨u, rfl⟩ := h
      simp only [pull, exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.map_apply_ιMulti]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; simp only [Submodule.coe_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul]; simp only [Submodule.coe_smul_of_tower, map_smul, hx]
  rw [exteriorPower.ιMulti_span]
  trivial

private theorem cup_line {d : ℕ} (hd : n = 2 * d) {h : Coh n 2} (hh : h.val ^ d ≠ 0)
    (eqn : i + k = d) (x : Coh n (2 * i)) (y : Coh n (2 * k)) :
    ∃ c : ℂ, c • h.val ^ d = x.val * y.val := by
  have a : h.val ^ d ∈ ⋀[ℂ]^n (Fin n → ℂ) := by
    simpa only [ExteriorAlgebra.exteriorPower, ← pow_mul, ← hd] using
      Submodule.pow_mem_pow _ h.property d
  have b : x.val * y.val ∈ ⋀[ℂ]^n (Fin n → ℂ) := by
    simpa only [ExteriorAlgebra.exteriorPower, ← pow_add, ← mul_add, eqn, ← hd] using
      Submodule.mul_mem_mul x.property y.property
  have fr : Module.finrank ℂ (Coh n n) = 1 := by simp [Coh, exteriorPower.finrank_eq]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ)
    (⟨_, a⟩ : Coh n n) (fun he => hh (congrArg Subtype.val he))).mp fr ⟨_, b⟩
  exact ⟨c, congrArg Subtype.val hc⟩

variable (M : Mark A η) (v : View)

omit [NumberField K] in
open scoped Matrix in
private theorem cup_action (hd : M.n = 2 * M.d) (eqn : i + k = M.d)
    {h : Coh M.n 2} (hh : h.val ^ M.d ≠ 0) (hg : h ∈ (tateRep M v 1).ρ.invariants)
    (g : Galois K) (x : Coh M.n (2 * i)) (y : Coh M.n (2 * k)) :
    ((tateRep M v i).ρ g x).val * ((tateRep M v k).ρ g y).val = x.val * y.val := by
  let f := ExteriorAlgebra.map ((M.rho v g⁻¹).valᵀ.toLin')
  let b := cyclo K v.ℓ g
  have act (m) (z : Coh M.n (2 * m)) : ((tateRep M v m).ρ g z).val = b ^ m • f z.val := by
    change ((cyclo K v.ℓ ^ m) g) • (pull _ _ z).val = _
    rw [val_pull, MonoidHom.pow_apply]
  have bh : b • f h.val = h.val := by
    have hact := act 1 h
    rw [hg g, pow_one] at hact
    exact hact.symm
  obtain ⟨c, hc⟩ := cup_line hd hh eqn x y
  rw [act, act, smul_mul_smul_comm, ← map_mul, ← pow_add, eqn, ← hc, map_smul, map_pow,
    smul_comm, ← smul_pow, bh]

omit [NumberField K] in
/-- To test cup against an invariant it suffices to test cup against invariants. -/
theorem cup_test (hd : M.n = 2 * M.d) (eqn : i + k = M.d)
    {h : Coh M.n 2} (hh : h.val ^ M.d ≠ 0) (hg : h ∈ (tateRep M v 1).ρ.invariants)
    (hs : (tateRep M v k).Semisimple)
    {x : Coh M.n (2 * i)} (hx : x ∈ (tateRep M v i).ρ.invariants)
    (hz : ∀ y : Coh M.n (2 * k), y ∈ (tateRep M v k).ρ.invariants → x.val * y.val = 0)
    (y : Coh M.n (2 * k)) : x.val * y.val = 0 := by
  refine vanish (tateRep M v k) hs ((LinearMap.mulLeft ℂ x.val).comp
    (⋀[ℂ]^(2 * k) (Fin M.n → ℂ)).subtype) (fun g z => ?_) hz y
  have he := cup_action M v hd eqn hh hg g x z
  rw [hx g] at he
  exact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric
