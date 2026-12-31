module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Graded

/-! Künneth criteria. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Sail
open EtaleTheory Function

variable {K : Type} [Field K]

private lemma finish {X Y Z : Sort*} {d : X → Y} {f : Y → Z} {c : X → Z}
    (s : Surjective d) (hc : Bijective c) (e : ∀ x, f (d x) = c x) : Bijective f := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := s x
    obtain ⟨y,rfl⟩ := s y
    rw [e,e]
    exact fun h => congrArg _ (hc.1 h)
  · intro x
    obtain ⟨x,rfl⟩ := hc.2 x
    exact ⟨_,e x⟩

lemma carry {A B C A' B' C' : GMod K}
    {p : A.Bilin B C} {p' : A'.Bilin B' C'}
    (hp : GMod.Kunneth p)
    (a : ∀ n, A n →ₗ[K] A' n) (b : ∀ n, B n →ₗ[K] B' n) (c : ∀ n, C n →ₗ[K] C' n)
    (ha : ∀ n, Surjective (a n)) (hb : ∀ n, Surjective (b n))
    (hc : ∀ n, Bijective (c n))
    (h : ∀ {n i j} (e : i+j=n) x y, c n (p e x y) = p' e (a i x) (b j y)) :
    GMod.Kunneth p' := by
  intro n
  let d := hp.desc (n := n)
    (fun {i j} e => ((GMod.tmul A' B' e).compl₂ (b j)).comp (a i))
  have run {i j} (e : i+j=n) x y : d (p e x y) = GMod.tmul _ _ e (a i x) (b j y) :=
    hp.desc_apply ..
  have s : Surjective d := by
    intro z
    induction z using GMod.tensor_induction with
    | zero => exact ⟨_,map_zero d⟩
    | add _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨_,map_add d x y⟩
    | tmul e x y =>
      obtain ⟨x,rfl⟩ := ha _ x
      obtain ⟨y,rfl⟩ := hb _ y
      exact ⟨_,run e x y⟩
  have comp (x : C n) : GMod.lift (@p' n) (d x) = c n x := by
    induction x using hp.induction with
    | zero => simp
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add]
    | pure => rw [run,GMod.lift_tmul,h]
  exact finish s (hc n) comp

lemma plank {A B C : GAlg K} (f : A.Hom C) (g : B.Hom C) (ha : A.Point)
    (hg : ∀ n, Bijective (g n)) : GMod.Kunneth (GAlg.cross f g) := by
  intro n
  let d := GMod.tmul A.toGMod B.toGMod (zero_add n) A.one
  have s : Surjective d := by
    intro x
    induction x using GMod.tensor_induction with
    | zero => exact ⟨_,map_zero d⟩
    | add _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨_,map_add d x y⟩
    | @tmul i j e x y =>
      by_cases h : i = 0
      · subst i
        rw [zero_add] at e; subst j
        obtain ⟨c,rfl⟩ := ha.1.2 x
        exact ⟨c • y,by rw [map_smul,map_smul,LinearMap.smul_apply]⟩
      · exact ⟨0,by rw [(ha.2 _ h).allEq x 0,map_zero,map_zero,LinearMap.zero_apply]⟩
  have comp (x) : GMod.lift (fun {_ _} e => GAlg.cross f g e) (d x) = g n x := by simp [d,GAlg.cross_apply]
  exact finish s (hg n) comp

end OAI.AlgebraicGeometry.Langlands.Betti.Sail
