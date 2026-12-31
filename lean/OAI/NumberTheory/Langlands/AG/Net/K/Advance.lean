module

public import OAI.NumberTheory.Langlands.AG.Net.K.Tide

/-!
# Steps to improve a sail: adding cells
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Function

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P Q R : BComplex A} {F : ModuleCat.{0} A} {s : Bath A}
  {φ : A ⟶ B} {ψ : B ⟶ C} {n : ℤ}

section Sum

/-- Add a direct summand in degree n (as cone on a zero map). -/
abbrev plus (P : BComplex A) (F : ModuleCat.{0} A) (n : ℤ) :=
  cone (0 : Hom (single F (n+1)) P)

def getL : Hom (plus P F n) P where
  m := LinearMap.fst ..
  p_m := by intros; rfl
  d_m := by
    rintro ⟨x, y⟩
    change P.d x = P.d x + 0
    rw [add_zero]

def getR : Hom (plus P F n) (single F n) where
  m := LinearMap.snd ..
  p_m := by
    rintro i ⟨x, y⟩
    change (single F n).p i y = (single F (n+1)).p (i+1) y
    simp [single]
  d_m := by
    intro x
    change (0 : F) = -0
    rw [neg_zero]

abbrev putL : Hom P (plus P F n) := inCone 0

def putR : Hom (single F n) (plus P F n) where
  m := LinearMap.inr ..
  p_m := by
    intro i y
    refine Prod.ext (map_zero (P.p i)) ?_
    change (single F (n+1)).p (i+1) y = (single F n).p i y
    simp [single]
  d_m := by
    intro y
    change (P.d 0 + 0, -(0 : F)) = (0, 0)
    rw [map_zero, add_zero, neg_zero]

variable {D : Deck s} (r : D.Sail P) (t : D.Sail (single F n))

def Deck.Sail.plusSail : D.Sail (plus P F n) :=
  (r.back getL).add (t.back getR)

lemma Deck.Sail.plus_putL (i x) :
    (r.plusSail t).band i (putL.H i x) = r.band i x := by
  rw [plusSail, band_add, band_back, band_back, ← comp_H, ← comp_H]
  erw [id_H, zero_H, map_zero, add_zero]

lemma Deck.Sail.plus_putR (i x) :
    (r.plusSail t).band i (putR.H i x) = t.band i x := by
  rw [plusSail, band_add, band_back, band_back, ← comp_H, ← comp_H]
  erw [zero_H, id_H, map_zero, zero_add]

end Sum

lemma bij_thru {f : Hom P Q} {M : ModuleCat.{0} A} {u : P.H n →ₗ[A] M}
    {v : Q.H n →ₗ[A] M} (e : ∀ x, v (f.H n x) = u x)
    (s : Surjective (f.H n)) (h : Bijective u) :
    Bijective v := by
  constructor
  · intro x y t
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, rfl⟩ := s y
    rw [e, e] at t
    rw [h.1 t]
  · intro y
    obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨_, e x⟩

lemma finite_cover {M : Type} [AddCommGroup M] [Module A M] (h : Module.Finite A M) :
    ∃ (F : ModuleCat.{0} A) (g : F →ₗ[A] M), FiniteProjective A F ∧ Surjective g := by
  obtain ⟨m, f, s⟩ := Module.Finite.exists_fin' A M
  exact ⟨ModuleCat.of A _, f, FiniteProjective.of_instances A (Fin m → A), s⟩

namespace Deck.Sail

variable {D : Deck s} (r : D.Sail P)

/-- Reach surjectivity in degree n. -/
lemma reach_surj (p : P.IsPerf) (v : r.Reached n) (b : Base P n) :
    ∃ (Q : BComplex A) (t : D.Sail Q), Q.IsPerf ∧ t.Reached n ∧ Base Q n ∧
      Surjective (t.band n) := by
  obtain ⟨F, f, h, surj⟩ := finite_cover (r.coker_fin p v)
  have := h.projective
  let R := (r.band n).range
  obtain ⟨g, e⟩ := Module.projective_lifting_property R.mkQ f R.mkQ_surjective
  obtain ⟨t, m⟩ := cell h.projective g
  refine ⟨plus P F n, r.plusSail t, perf_cone _ h p, ?_, Base.single.cone b, ?_⟩
  · intro i l
    apply bij_thru (r.plus_putL t i) _ (v _ l)
    exact in_surj (inj_van (single_vanish _ _ _ (by omega)))
  · intro y
    obtain ⟨z, a⟩ := surj (R.mkQ y)
    have l : R.mkQ (y - g z) = 0 := by
      rw [map_sub, ← a, ← e, LinearMap.comp_apply, sub_self]
    obtain ⟨x, j⟩ := (Submodule.Quotient.mk_eq_zero R).mp l
    refine ⟨putL.H n x + putR.H n (singleH F n z), ?_⟩
    rw [map_add, plus_putL, plus_putR, m, j, sub_add_cancel]

lemma cell_hom (p : Module.Projective A F) (g : F →ₗ[A] P.H n) :
    ∃ f : Hom (single F n) P, ∀ x, f.H n (singleH F n x) = g x := by
  obtain ⟨a, m, j⟩ := from_cell (𝟙 A) p g
  obtain ⟨f, rfl⟩ := exists_hit a m
  exact ⟨f, fun x => (runH_hit _ f _).symm.trans (j x)⟩

/-- Kill the kernel in degree n using the cell F. At the last step we'll
have g itself bijective; thus no accidental homology appears below n. -/
lemma reach_next (p : P.IsPerf) (v : r.Reached n) (b : Base P n)
    (surj : Surjective (r.band n))
    (h : FiniteProjective A F) (g : F →ₗ[A] (r.band n).ker) (sg : Surjective g) :
    ∃ (Q : BComplex A) (t : D.Sail Q), Q.IsPerf ∧ t.Reached (n-1) ∧
      Base Q (n-1) ∧ (Injective g → ∀ i, i < n → Q.Vanish i) := by
  obtain ⟨f, lift⟩ := cell_hom h.projective ((r.band n).ker.subtype.comp g)
  change ∀ x, f.H n (singleH F n x) = (g x).val at lift
  obtain ⟨t, e⟩ := r.extend p h f (fun u => by
    obtain ⟨x, rfl⟩ := (singleH F n).surjective u
    rw [lift]
    exact (g x).property)
  refine ⟨cone f, t, perf_cone _ h p, ?_, ?_, ?_⟩
  · intro i l
    have s : Surjective ((inCone f).H i) :=
      in_surj (inj_van (single_vanish _ _ _ (by omega)))
    rcases (show n ≤ i by omega).lt_or_eq with u | u
    · exact bij_thru (e i) s (v i u)
    subst i
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
    · intro y z
      obtain ⟨x, rfl⟩ := s y
      rw [e] at z
      obtain ⟨u, k⟩ := sg ⟨x, z⟩
      exact ((les_cone f).at2 n x).mpr ⟨_, (lift u).trans (congrArg Subtype.val k)⟩
    · intro y
      obtain ⟨x, rfl⟩ := surj y
      exact ⟨_, e n x⟩
  · apply Base.cone _ (b.mono (by omega))
    rw [sub_add_cancel]
    exact Base.single
  · intro inj i l
    refine ((les_cone f).criterion _).mpr ⟨fun x => ⟨0, ?_⟩, ?_⟩
    · rw [map_zero, b.van i l x]
    by_cases eq : i + 1 = n
    · rw [eq]
      intro x y z
      obtain ⟨x, rfl⟩ := (singleH F n).surjective x
      obtain ⟨y, rfl⟩ := (singleH F n).surjective y
      rw [lift, lift] at z
      rw [inj (Subtype.ext z)]
    exact inj_van (single_vanish _ _ _ eq)

end Deck.Sail
end Net.K
end OAI.NumberTheory.Langlands.AG
