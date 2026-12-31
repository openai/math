module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensor

/-! # Pure filtrations, stupid filtration -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace FinFil

variable {K : Type} [Field K] {X : Type*} [AddCommGroup X] [Module K X]

def Pure (F : FinFil K X) (i : ℕ) : Prop :=
  ∀ ⦃p x⦄, x ∈ F.F p ↔ p ≤ i ∨ x = 0

lemma Pure.maps {F : FinFil K X} {i} (h : F.Pure i)
    {Y : Type*} [AddCommGroup Y] [Module K Y] {G : FinFil K Y}
    {f : X →ₗ[K] Y} (m : ∀ x, f x ∈ G.F i) : F.Maps G f := by
  intro p x hx
  obtain le|rfl := h.mp hx
  · exact G.anti le (m _)
  · simp

variable (K X)

def point (i : ℕ) : FinFil K X where
  F p := if p ≤ i then ⊤ else ⊥
  zero := by simp
  anti p q h := by dsimp; split_ifs <;> first | omega | simp
  bounded := ⟨i+1, by simp⟩

lemma pure_point (i : ℕ) : (point K X i).Pure i := by
  intro p x; by_cases h : p ≤ i <;> simp [point,h]

end FinFil

namespace FCx

variable {K : Type} [Field K]

def Stupid (A : FCx K) := ∀ i, (A.flag i).Pure i

def stupid (A : LinCx K) : FCx K where
  X := A.term
  flag i := .point _ _ i
  d := A.d
  d_d := A.cx.d_d
  d_flag i := (FinFil.pure_point _ _ i).maps fun _ =>
    (FinFil.pure_point _ _ _).mpr (.inl (by omega))

lemma stupid_stupid (A : LinCx K) : (stupid A).Stupid :=
  fun _ => FinFil.pure_point ..

def stupidPair {A B C : LinCx K} (r : A.Pair B C) :
    (stupid A).Pair (stupid B) (stupid C) where
  pair := r.term
  d_pair := r.p.d_cup
  flag := by
    intro n i j e a b x y hx hy
    obtain le|rfl := (stupid_stupid A i).mp hx
    · obtain le'|rfl := (stupid_stupid B j).mp hy
      · exact (stupid_stupid C n).mpr (.inl (by omega))
      · erw [map_zero]; exact Submodule.zero_mem _
    · erw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _

variable {A B C : FCx K}

lemma desc_bij (p : A.Pair B C) (k : GMod.Kunneth p.pair) (i) :
    Function.Bijective (p.desc.f i) :=
  (k i).comp (kunPure.equiv i).symm.bijective

lemma good_stupid (x : A.Stupid) (y : B.Stupid) (z : C.Stupid)
    (p : A.Pair B C) (k : GMod.Kunneth p.pair) : p.desc.Good := by
  intro n
  refine Cx.Hom.qi_of_bijective _ fun i => ⟨?_,?_⟩
  · exact fun _ _ h => Subtype.ext ((desc_bij p k i).1 (congrArg Subtype.val h))
  · intro c
    obtain le|zero := (z i).mp c.2
    · obtain ⟨b,hb⟩ := (desc_bij p k i).2 c.val
      refine ⟨⟨b,((A.tensor B).flag i).anti le ?_⟩,Subtype.ext hb⟩
      clear hb
      induction b using inductionT with
      | zero => exact Submodule.zero_mem _
      | add _ _ h k => exact Submodule.add_mem _ h k
      | tmul e _ _ =>
        subst i
        exact pure_mem _ ((x _).mpr (.inl le_rfl)) ((y _).mpr (.inl le_rfl))
    · exact ⟨0,(map_zero _).trans (Subtype.ext zero.symm)⟩

lemma square_good {D : FCx K} {f : A.Hom B} {g : C.Hom D} {a : A.Hom C} {b : B.Hom D}
    (e : b.comp f = g.comp a) (hf : f.Good) (ha : a.Good) (hb : b.Good) : g.Good := by
  intro p
  have h : (b.fil p).comp (f.fil p) = (g.fil p).comp (a.fil p) :=
    congrArg (Hom.fil · p) e
  apply (ha p).of_comp'
  rw [← h]
  exact (hb p).comp (hf p)

end FCx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
