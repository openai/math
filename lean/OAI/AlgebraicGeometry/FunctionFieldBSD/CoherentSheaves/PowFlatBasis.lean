module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlatBasic

/-!
# Lifting a basis of a power-flat module from the first layer
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace IsPowFlat

open Module Function

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  {s : R} {m : ℕ}

lemma next_layer (h : IsPowFlat M s m) {a} (ha : a < m) {v : M} (e : s^a • v = 0) :
    ∃ w, s • w = v := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_lt ha
  obtain ⟨w,hw⟩ := (h (show b+1+a = m by omega) _).mp e
  exact ⟨s^b • w, by rw [← mul_smul, ← pow_succ']; exact hw⟩

lemma bijective (h : IsPowFlat M s m) (hn : s^m = 0) (f : N →ₗ[R] M)
    (inj : ∀ v w, f v = s • w → ∃ z, s • z = v)
    (surj : ∀ w, ∃ v z, w = f v + s • z) : Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    suffices ∀ a ≤ m, ∀ v, s^a • f v = 0 → s^a • v = 0 by simpa using this 0 (Nat.zero_le _)
    intro a ha
    induction ha using Nat.decreasingInduction with
    | self => simp [hn]
    | of_succ a ha ih =>
      intro v e
      obtain ⟨w,hw⟩ := h.next_layer ha e
      obtain ⟨z,rfl⟩ := inj _ _ hw.symm
      rw [f.map_smul, ← mul_smul, ← pow_succ] at e
      rw [← mul_smul, ← pow_succ]
      exact ih z e
  · suffices ∀ a ≤ m, ∀ v, ∃ w, f w = s^a • v by unfold Function.Surjective; simpa using this 0 (Nat.zero_le _)
    intro a ha
    induction ha using Nat.decreasingInduction with
    | self => exact fun _ => ⟨0, by simp [hn]⟩
    | of_succ a ha ih =>
      intro v
      obtain ⟨w,z,rfl⟩ := surj v
      obtain ⟨y,hy⟩ := ih z
      exact ⟨s^a • w + y, by rw [map_add, map_smul, hy, pow_succ, smul_add, mul_smul]⟩

variable {S P I : Type*} [CommRing S] [AddCommGroup P] [Module S P] [Fintype I]

lemma nonempty_basis (h : IsPowFlat M s m) (hn : s^m = 0)
    (σ : R →+* S) (hs : Surjective σ) (he : Exact (s * ·) σ)
    (f : M →ₛₗ[σ] P) (fs : Surjective f) (fe : Exact (s • ·) f)
    (b : Basis I S P) :
    Nonempty (Basis I R M) := by
  choose v hv using fun i => fs (b i)
  let g := Fintype.linearCombination R v
  have eq (x : I → R) : f (g x) = b.equivFun.symm (σ ∘ x) := by
    simp [g, Fintype.linearCombination_apply, b.equivFun_symm_apply, f.map_smulₛₗ, hv]

  refine ⟨Basis.ofEquivFun (LinearEquiv.ofBijective g (h.bijective hn g ?_ ?_)).symm⟩
  · intro x w hw
    have e : σ ∘ x = (0 : I → S) := by
      apply b.equivFun.symm.injective
      rw [← eq, map_zero, fe]
      exact ⟨w,hw.symm⟩
    choose z hz using fun i => (he (x i)).mp (congrFun e i)
    exact ⟨z,funext hz⟩
  · intro w
    choose x hx using fun i => hs (b.equivFun (f w) i)
    obtain ⟨z,hz⟩ := (fe (w - g x)).mp (by
      rw [map_sub, eq, show σ ∘ x = _ from funext hx, LinearEquiv.symm_apply_apply, sub_self])
    exact ⟨x,z, (sub_eq_iff_eq_add'.mp hz.symm)⟩

end IsPowFlat

namespace OAI.NumberTheory.Transcendence.ModSh.PowFlat

lemma nonempty_basis {X Y : Scheme.{0}} {s : X.Raw} {M : X.Mod} {m : ℕ}
    (h : M.PowFlat s m) (hn : s ^ m = 0)
    {i : Y ⟶ X} (hi : i.IsHypersurface s)
    {N : Y.Mod} {u : Map i.map𝒪 M N} (hu : u.IsBC) (y : Y)
    {I : Type*} [Fintype I] (b : Module.Basis I (Y.𝒪 y) (N y)) :
    Nonempty (Module.Basis I (X.𝒪 (i y)) (M (i y))) := by
  have := hi.closed
  exact (h (i y)).nonempty_basis (congrFun hn _) (i.map𝒪 y)
    (SurjectiveOnStalks.stalkMap_surjective i y)
    (hi.exact_stalk i.map𝒪.isBC_toMod y)
    (u y) (hu.surjective_stalk_closed y) (hi.exact_stalk hu y) b

end OAI.NumberTheory.Transcendence.ModSh.PowFlat
