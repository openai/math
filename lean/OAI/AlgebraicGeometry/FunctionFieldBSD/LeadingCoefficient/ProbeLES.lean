module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Frame
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import OAI.NumberTheory.Transcendence.Geo.Cx.ModCone

/-!
# Bockstein probes from a derived reduction

Uses the LES for triples of fibers.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function OAI.NumberTheory.Transcendence Cx

namespace Kummer

variable (X : Cx) {ℓ a b c d : ℕ}

private abbrev M (a : ℕ) := a • Hom.id X

private lemma comp (h : a*b = c) : (M X b).comp (M X a) = M X c := by
  subst c
  ext
  simp [M, mul_comm a, mul_smul]

private def up (h : a*b = c) : X.mf a ⟶ₖ X.mf c :=
  fiber.Triple.left (comp X h)

private def down (h : a*b = c) : X.mf c ⟶ₖ X.mf b :=
  fiber.Triple.right (comp X h)

private lemma les (h : a*b = c) :
    LES (up X h).H (down X h).H
      (fun _ _ e => (fiber.δ _ e).comp ((fiber.π _).H _)) :=
  fiber.triple (comp X h)

private lemma factor (h : a*b = c) (h' : b*a = c) (i : ℤ) (x : (X.mf c).H i) :
    (up X h').H i ((down X h).H i x) = a • x := by
  have e : (up X h').comp (down X h) = a • Hom.id _ := by
    ext <;> rfl
  rw [← AddMonoidHom.comp_apply,← Hom.comp_H,e,Hom.nsmul_H,Hom.id_H]
  rfl

lemma kill (a : ℕ) (i : ℤ) (x : (X.mf a).H i) : a • x = 0 := by
  have : Subsingleton ((X.mf 1).H i) := fiber.acyclic_iff.mpr (by simp) i
  rw [← factor X (mul_one a) (one_mul a), Subsingleton.elim ((down X _).H _ x) 0, map_zero]

/-- Bockstein with minus sign chosen for our Frobenius twist. -/
def β (a : ℕ) : (X.mf a).H 1 →+ (X.mf a).H 2 :=
  -((fiber.δ _ (show 1+1=2 from rfl)).comp ((fiber.π _).H 1))

private lemma β_ker (h : a*b = c) (h' : b*a = c) (hd : a*d = b)
    (hi : Injective ((up X h').H 1)) (x : (X.mf a).H 1) :
    β X a x = 0 ↔ ∃ y, a • y = (up X h).H 1 x := by
  have p : (fiber.π _).comp (up X hd) = fiber.π _ := rfl
  have u : (up X h').comp (up X hd) = up X h := by
    ext i t
    · rfl
    · change a • d • (fiber.snd t) = b • fiber.snd t
      rw [← mul_smul,hd]
  rw [β,AddMonoidHom.neg_apply,neg_eq_zero,← p,Hom.comp_H, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
      (les X h).right, ← u, Hom.comp_H, AddMonoidHom.comp_apply]
  exact exists_congr fun y => by rw [← factor X h h', hi.eq_iff]

variable {m n : ℕ}

lemma probes (hm : 0 < m) (hn : 2*m ≤ n)
    (low : ∀ k, 0 < k → k ≤ n → Subsingleton ((X.mf (ℓ^k)).H 0)) :
    ∃ ι : (X.mf (ℓ^m)).H 1 →+ (X.mf (ℓ^n)).H 1, Probes ℓ m ι (β X (ℓ^m)) := by
  have h : ℓ^m*ℓ^(n-m) = ℓ^n := by rw [← pow_add]; congr; omega
  have h' := (mul_comm ..).trans h
  have hi := inj_of_exact_zero ((les X h').left (show 0+1=1 from rfl)) (low _ hm (by omega))
  have hd : ℓ^m*ℓ^(n-2*m) = ℓ^(n-m) := by rw [← pow_add]; congr 1; omega
  refine ⟨_, fun x => ⟨n, kill X _ _ x⟩,
    inj_of_exact_zero ((les X h).left (show 0+1=1 from rfl)) (low _ (by omega) (by omega)),
    fun x => ?_, β_ker X h h' hd hi⟩
  rw [← factor X h h', map_eq_zero_iff _ hi]
  exact (les X h).mid 1 x

lemma reduction [Fact ℓ.Prime] [Finite ((X.mf (ℓ^n)).H 3)] (hm : 0 < m) (hn : 2*m ≤ n)
    (high : ∀ k, 0 < k → k ≤ n → Subsingleton ((X.mf (ℓ^k)).H 4))
    (small : len ℓ ((X.mf (ℓ^m)).H 3) < m) :
    len ℓ ((X.mf (ℓ^n)).H 3) = len ℓ ((X.mf (ℓ^m)).H 3) := by
  have h : ℓ^m*ℓ^(n-m) = ℓ^n := by rw [← pow_add]; congr 1; omega
  have h' := (mul_comm ..).trans h
  have ds := surj_of_exact_zero ((les X h).right (show 3+1=4 from rfl)) (high _ hm (by omega))
  refine length_reduction (fun x => ⟨n, kill X _ _ x⟩) _
    (surj_of_exact_zero ((les X h').right (show 3+1=4 from rfl)) (high _ (by omega) (by omega)))
    (fun x => ?_) small
  rw [(les X h').mid]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := ds y
    exact ⟨z,(factor X h h' 3 z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,factor X h h' 3 z⟩

end Kummer
end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
