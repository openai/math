module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs

/-!
Basic notation for twisted elliptic cocycles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Patch

variable {G R ι : Type*} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι]

def postLin (ρ : RepMat G ι R) : (ι → R) →ₗ[R] G → ι → R where
  toFun := post ρ
  map_add' x y := funext fun _ => by simp only [post, act_add, Pi.add_apply]; abel
  map_smul' c x := funext fun _ => by simp [post, act_smul, smul_sub]

lemma postLin_apply (ρ : RepMat G ι R) (x : ι → R) : postLin ρ x = post ρ x := rfl

lemma post_add_ring (ρ : RepMat G ι R) (x y : ι → R) :
    post ρ (x + y) = post ρ x + post ρ y := map_add (postLin ρ) _ _

lemma post_zero_ring (ρ : RepMat G ι R) : post ρ (0 : ι → R) = 0 := map_zero (postLin ρ)

lemma post_neg_ring (ρ : RepMat G ι R) (x : ι → R) :
    post ρ (-x) = -post ρ x := map_neg (postLin ρ) _

lemma post_sub_ring (ρ : RepMat G ι R) (x y : ι → R) :
    post ρ (x - y) = post ρ x - post ρ y := map_sub (postLin ρ) _ _

lemma post_smul_ring (ρ : RepMat G ι R) (a : R) (x : ι → R) :
    post ρ (a • x) = a • post ρ x := map_smul (postLin ρ) _ _

lemma post_mulVec (ρ : RepMat G ι R) (x : ι → R) (g : G) :
    post ρ x g = (ρ g - 1).mulVec x := by rw [post, act_eq,
      Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Componentwise image of a cochain. No ring assumptions in the definition. -/
def rinse {X Y I H : Type*} (f : X → Y) (z : H → I → X) : H → I → Y :=
  fun g i => f (z g i)

section Rinse

variable {A : Type*} [CommRing A] (f : R →+* A) {H I : Type*} (z w : H → I → R)

lemma rinse_def : rinse f z = fun g i => f (z g i) := rfl

lemma rinse_zero : rinse f (0 : H → I → R) = 0 :=
  funext fun _ => funext fun _ => map_zero f

lemma rinse_add : rinse f (z + w) = rinse f z + rinse f w :=
  funext fun _ => funext fun _ => map_add f _ _

lemma rinse_neg : rinse f (-z) = -rinse f z :=
  funext fun _ => funext fun _ => map_neg f _

lemma rinse_sub : rinse f (z - w) = rinse f z - rinse f w :=
  funext fun _ => funext fun _ => map_sub f _ _

lemma rinse_smul (a : R) (v : H → I → R) : rinse f (a • v) = f a • rinse f v :=
  funext fun _ => funext fun _ => map_mul f _ _

lemma rinse_rinse {B : Type*} [CommRing B] (g : A →+* B) :
    rinse g (rinse f z) = rinse (g.comp f) z := rfl

lemma rinse_post (ρ : RepMat G ι R) (x : ι → R) :
    rinse f (post ρ x) = post (pushM f ρ) (f ∘ x) := by
  funext g i
  simp only [rinse, post, act_eq, Pi.sub_apply, map_sub, RingHom.map_mulVec,
    pushM_apply, Function.comp_apply]

end Rinse

lemma continuous_post_ring [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
    {ρ : RepMat G ι R} (hc : Continuous ρ) (x : ι → R) :
    Continuous (post ρ x) :=
  (hc.matrix_mulVec continuous_const).sub continuous_const

/-- Equality up to a coboundary. -/
def Coin (ρ : RepMat G ι R) (z z' : G → ι → R) : Prop :=
  ∃ x : ι → R, z = z' + post ρ x

variable {ρ : RepMat G ι R} {z z' w w' : G → ι → R}

lemma Law.neg_ring (h : Law ρ z) : Law ρ (-z) := by
  simpa using h.smul (-1 : R)

lemma Law.sub_ring (h : Law ρ z) (h' : Law ρ z') : Law ρ (z - z') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg_ring

namespace Coin

@[refl] lemma refl (z : G → ι → R) : Coin ρ z z :=
  ⟨0, by rw [post_zero_ring, add_zero]⟩

@[symm] lemma symm (h : Coin ρ z z') : Coin ρ z' z := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨-x, by rw [post_neg_ring]; abel⟩

lemma trans (h : Coin ρ z z') (h' : Coin ρ z' w) : Coin ρ z w := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨y + x, by rw [post_add_ring, add_assoc]⟩

lemma of_eq (h : z = z') : Coin ρ z z' := h ▸ refl _

lemma add (h : Coin ρ z z') (h' : Coin ρ w w') : Coin ρ (z + w) (z' + w') := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨x + y, by rw [post_add_ring]; abel⟩

lemma smul (h : Coin ρ z z') (a : R) : Coin ρ (a • z) (a • z') := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨a • x, by rw [post_smul_ring, smul_add]⟩

lemma neg (h : Coin ρ z z') : Coin ρ (-z) (-z') := by
  simpa using h.smul (-1 : R)

lemma sub (h : Coin ρ z z') (h' : Coin ρ w w') : Coin ρ (z - w) (z' - w') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma map {A : Type*} [CommRing A] (f : R →+* A) (h : Coin ρ z z') :
    Coin (pushM f ρ) (rinse f z) (rinse f z') := by
  obtain ⟨x, rfl⟩ := h
  rw [rinse_add, rinse_post]
  exact ⟨_, rfl⟩

lemma law (h : Coin ρ z z') (hz : Law ρ z) : Law ρ z' := by
  obtain ⟨_, rfl⟩ := h.symm
  exact hz.add (Law.post _ _)

lemma continuous [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
    (h : Coin ρ z z') (hc : Continuous ρ) (hz : Continuous z) :
    Continuous z' := by
  obtain ⟨_, rfl⟩ := h.symm
  exact hz.add (continuous_post_ring hc _)

end Coin

section

variable {S : Finset Nat.Primes} [TopologicalSpace R] [IsTopologicalRing R]
variable {ρ : RepMat Γ ι R} {z z' : Γ → ι → R}

lemma Relative.neg_ring (h : Relative S ρ z) : Relative S ρ (-z) := by
  simpa using h.smul (-1 : R)

lemma Relative.sub_ring (h : Relative S ρ z) (h' : Relative S ρ z') :
    Relative S ρ (z - z') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg_ring

lemma Ready.post_ring (h : Ready S ρ) {x : ι → R} (hx : (ρ qbarConj).mulVec x = x) :
    Relative S ρ (post ρ x) where
  law := Law.post _ _
  continuous := continuous_post_ring h.continuous _
  quiet q hq _ hg := by rw [post, h.quiet q hq _ hg, one_act, sub_self]
  arch := by rw [post, act_eq, hx, sub_self]

end

end BSD.P6.Patch

namespace BSD.Common.EC

open P6.Patch
open Nat (Primes)

variable (E : EC ℚ) (p : Primes)
variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] (χ : Γ →* R)

/-- Twist of the Tate representation. -/
def gear : RepMat Γ E.cofShape R :=
  twistM χ (pushM (algebraMap ℤ_[p] R) (E.cof.act p))

lemma gear_apply (g : Γ) :
    E.gear p χ g = χ g • (E.cof.act p g).map (algebraMap ℤ_[p] R) := rfl

lemma gear_conj :
    E.gear p χ qbarConj = χ qbarConj • E.cof.conj.castInt R := by
  rw [gear_apply, E.cof.act_conj]
  congr 1
  ext i j
  simp

lemma continuous_gear [TopologicalSpace R] [IsTopologicalRing R]
    (hf : Continuous (algebraMap ℤ_[p] R)) (hc : Continuous χ) :
    Continuous (E.gear p χ) := by
  apply hc.smul
  apply continuous_matrix
  exact fun i j => hf.comp ((E.cof.continuous_act p).matrix_elem i j)

variable {A : Type*} [CommRing A] [Algebra ℤ_[p] A]

lemma pushM_gear_ring (f : R →+* A) (hf : ∀ x, f (algebraMap ℤ_[p] R x) = algebraMap _ _ x) :
    pushM f (E.gear p χ) = E.gear p (pushC f χ) := by
  ext
  simp [gear_apply, pushM_apply, pushC_apply, hf]

lemma pushM_gear (f : R →ₐ[ℤ_[p]] A) :
    pushM f.toRingHom (E.gear p χ) = E.gear p (pushC f.toRingHom χ) :=
  E.pushM_gear_ring p χ _ f.commutes

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
