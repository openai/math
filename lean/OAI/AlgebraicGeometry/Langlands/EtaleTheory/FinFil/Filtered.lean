module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-! # Finite filtrations split -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

structure FinFil (K : Type*) (X : Type*) [Field K] [AddCommGroup X] [Module K X] where
  F : ℕ → Submodule K X
  zero : F 0 = ⊤
  anti : Antitone F
  bounded : ∃ n, F n = ⊥

namespace FinFil

variable {K : Type*} {X : Type*} {Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

variable (A : FinFil K X) (B : FinFil K Y)

lemma all (x : X) : x ∈ A.F 0 := A.zero.symm ▸ Submodule.mem_top

def Maps (f : X →ₗ[K] Y) : Prop := ∀ ⦃p x⦄, x ∈ A.F p → f x ∈ B.F p

lemma splitting (f : X →ₗ[K] Y) (mf : A.Maps B f)
    (sf : ∀ p y, y ∈ B.F p → ∃ x ∈ A.F p, f x = y) :
    ∃ g : Y →ₗ[K] X, B.Maps A g ∧ ∀ y, f (g y) = y := by
  obtain ⟨m, hm⟩ := B.bounded
  suffices ∀ n, ∃ g : Y →ₗ[K] X,
      (∀ p ≤ n, ∀ y, y ∈ B.F p → g y ∈ A.F p) ∧ ∀ y, f (g y) = y by
    obtain ⟨g, h, e⟩ := this m
    refine ⟨g, ?_, e⟩
    intro p y hy
    obtain k|k := le_total p m
    · exact h p k y hy
    · have hz : y ∈ (⊥ : Submodule K Y) := hm ▸ B.anti k hy
      rw [Submodule.mem_bot _ |>.mp hz, map_zero]
      exact Submodule.zero_mem _
  intro n
  induction n with
  | zero =>
    obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr fun y => by obtain ⟨x, _, e⟩ := sf _ y (B.all y); exact ⟨x, e⟩)
    refine ⟨g, ?_, DFunLike.congr_fun hg⟩
    simp [A.zero]
  | succ n ih =>
    obtain ⟨g, hg, eg⟩ := ih
    let U := B.F (n+1)
    let V := A.F (n+1)
    obtain ⟨r, hr⟩ := (LinearMap.id : U →ₗ[K] U).exists_extend
    let F : V →ₗ[K] U := LinearMap.codRestrict _ (f ∘ₗ V.subtype) fun x => mf x.2
    have hF : Function.Surjective F := fun y => by
      obtain ⟨x, hx, e⟩ := sf _ _ y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    obtain ⟨s, hs⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
    refine ⟨(V.subtype ∘ₗ s ∘ₗ r) + g ∘ₗ (LinearMap.id - U.subtype ∘ₗ r), ?_, ?_⟩
    · intro p h y hy
      change (s (r y)).val + g (y - (r y).val) ∈ A.F p
      apply Submodule.add_mem _ (A.anti h (s (r y)).2)
      obtain e|e := h.eq_or_lt
      · subst p
        have : (r y).val = y := congrArg Subtype.val (DFunLike.congr_fun hr ⟨y, hy⟩)
        simp [this]
      · exact hg p (by omega) _ ((B.F p).sub_mem hy (B.anti h (r y).2))
    · intro y
      change f ((s (r y)).val + g (y - (r y).val)) = y
      rw [map_add, eg, show f (s (r y)).val = (r y).val from
        congrArg Subtype.val (DFunLike.congr_fun hs (r y)), add_sub_cancel]

def sub (U : Submodule K X) : FinFil K U where
  F p := (A.F p).comap U.subtype
  zero := by simp [A.zero]
  anti _ _ e := Submodule.comap_mono (A.anti e)
  bounded := by obtain ⟨p,h⟩ := A.bounded; exact ⟨p, by simp [h]⟩

def image (f : X →ₗ[K] Y) (h : Function.Surjective f) : FinFil K Y where
  F p := (A.F p).map f
  zero := by rw [A.zero, Submodule.map_top, LinearMap.range_eq_top.mpr h]
  anti _ _ e := Submodule.map_mono (A.anti e)
  bounded := by obtain ⟨p,h⟩ := A.bounded; exact ⟨p, by simp [h]⟩

lemma project (U : Submodule K X) :
    ∃ r : X →ₗ[K] U, A.Maps (A.sub U) r ∧ ∀ x : U, r x.val = x := by
  obtain ⟨s, m, e⟩ := A.splitting (A.image U.mkQ U.mkQ_surjective)
    U.mkQ (fun _ _ h => ⟨_, h, rfl⟩) (fun _ _ h => h)
  let t := LinearMap.id - s ∘ₗ U.mkQ
  have ht (x) : t x ∈ U := by
    rw [← U.ker_mkQ]
    exact LinearMap.mem_ker.mpr (by change U.mkQ (x - s (U.mkQ x)) = _; rw [map_sub, e, sub_self])
  refine ⟨LinearMap.codRestrict U t ht, fun p x h => (A.F p).sub_mem h (m ⟨x,h,rfl⟩),
    fun x => Subtype.ext ?_⟩
  change x.val - s (U.mkQ x.val) = _
  rw [(show U.mkQ x.val = 0 from LinearMap.mem_ker.mp (U.ker_mkQ.symm ▸ x.2)), map_zero, sub_zero]

lemma late : ∃ n, ∀ p ≥ n, A.F p = ⊥ := by
  obtain ⟨n, h⟩ := A.bounded
  exact ⟨n, fun _ e => le_bot_iff.mp ((A.anti e).trans_eq h)⟩

def prod : FinFil K (X × Y) where
  F p := (A.F p).prod (B.F p)
  zero := by simp [A.zero, B.zero]
  anti _ _ e _ hx := ⟨A.anti e hx.1, B.anti e hx.2⟩
  bounded := by
    obtain ⟨n,h⟩ := A.late
    obtain ⟨m,k⟩ := B.late
    exact ⟨max n m, by rw [h _ (le_max_left ..), k _ (le_max_right ..)]; simp⟩

def trivial (K : Type*) (X : Type*) [Field K] [AddCommGroup X] [Module K X] : FinFil K X where
  F p := if p = 0 then ⊤ else ⊥
  zero := by simp
  anti p q e := by dsimp; split_ifs <;> first | omega | simp
  bounded := ⟨1, by simp⟩

end FinFil
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
