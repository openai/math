module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Pultr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Fence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochains

/-!
# Integral replay via fences

For lattice coefficients we do finite replay with all precisions
and reduction arrows on a fence; then take fiber of difference.
This recovers the integral localization bicomplex up to vertical
quasi-isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common Fence

variable {J : Type*} [Category* J] {F : Scene J}
  {S : Finset Nat.Primes} {p : Nat.Primes}

/-- Integral coefficients. -/
abbrev Long (F : Scene J) (p : Nat.Primes) := Banner F ℤ_[p] none

def Lat (M : Long F p) : Prop := ∀ j, latticeCoeff p _ (M.obj j)

/-- Scene repeated along a fence. -/
abbrev Scene.fence (F : Scene J) := F.reindex (CategoryTheory.Prod.fst J Fence)

namespace Lat
variable {M N : Long F p}

def obj (h : Lat M) (j : J) : LRep p (F.grp j) :=
  ⟨M.obj j,h j⟩

def map (h : Lat M) {j k : J} (f : j ⟶ k) :
    (h.obj j).obj.res (F.φ f) ⟶ (h.obj k).obj :=
  M.map f

def level (h : Lat M) (x : J × Fence) : CRep ℤ_[p] (F.grp x.1) :=
  (h.obj x.1).obj.modPow x.2.n

def move (h : Lat M) {x y : J × Fence} (f : x ⟶ y) :
    (h.level x).res (F.φ f.1) ⟶ h.level y :=
  ((h.map f.1).modPow x.2.n) ≫
    (h.obj y.1).obj.modPowDesc (Fence.le f.2)


def reduce (h : Lat M) (x : J × Fence) : M.obj x.1 ⟶ h.level x :=
  (h.obj x.1).obj.toModPow x.2.n

lemma surj (h : Lat M) (x : J × Fence) : Function.Surjective (h.reduce x) :=
  (h.obj x.1).obj.toModPow_surjective x.2.n

lemma move_reduce (h : Lat M) {x y : J × Fence} (f : x ⟶ y) (a : M.obj x.1) :
    h.move f (h.reduce x a) = h.reduce y (M.map f.1 a) :=
  (congrArg ((h.obj y.1).obj.modPowDesc (Fence.le f.2))
    (CRep.map_modPow_mk (h.map f.1) x.2.n a)).trans (CRep.modPowDesc_mk ..)


def small (h : Lat M) (hp : p ∈ S) : Short F.fence ℤ_[p] S where
  obj := h.level
  map := h.move
  map_id x a := by
    obtain ⟨a,rfl⟩ := h.surj x a
    exact (h.move_reduce _ _).trans (congrArg _ (M.map_id _ _))
  map_comp {x y z} f g a := by
    obtain ⟨a,rfl⟩ := h.surj x a
    rw [move_reduce, move_reduce, move_reduce]
    exact congrArg (h.reduce z) (M.map_comp f.1 g.1 a)
  good' T e x := by
    cases e
    change Good S ((h.obj x.1).obj.modPow x.2.n)
    exact ⟨inferInstance,
      KilledBy.admissible ModPow.nsmul_eq_zero ((SupportedOn.prime hp).pow x.2.n)⟩


def app (h : Lat M) (k : Lat N) (u : M ⟶ N) (x : J × Fence) :
    h.level x ⟶ k.level x :=
  CRep.Hom.modPow (show (h.obj x.1).obj ⟶ (k.obj x.1).obj from u.app x.1) _

lemma app_reduce (h : Lat M) (k : Lat N) (u : M ⟶ N) (x : J × Fence) (a : M.obj x.1) :
    h.app k u x (h.reduce x a) = k.reduce x (u.app x.1 a) :=
  CRep.map_modPow_mk (show (h.obj x.1).obj ⟶ (k.obj x.1).obj from u.app x.1) _ a

def smallMap (h : Lat M) (k : Lat N) (hp : p ∈ S) (u : M ⟶ N) :
    h.small hp ⟶ k.small hp :=
  ⟨h.app k u, by
    intro x y f a
    obtain ⟨a,rfl⟩ := h.surj x a
    change h.app k u y (h.move f (h.reduce x a)) =
      k.move f (h.app k u x (h.reduce x a))
    rw [move_reduce, app_reduce, app_reduce, move_reduce, u.comm]⟩

lemma ext (h : Lat M) (k : Lat N) (hp : p ∈ S)
    {u v : h.small hp ⟶ k.small hp}
    (hv : ∀ x a, u.app x (h.reduce x a) = v.app x (h.reduce x a)) :
    u = v :=
  Banner.ext (fun x ↦ CRep.hom_ext ((h.surj x).forall.mpr (hv x)))

lemma smallMap_zero (h : Lat M) (k : Lat N) (hp : p ∈ S) :
    h.smallMap k hp 0 = 0 :=
  h.ext k hp (fun x a ↦ (h.app_reduce k 0 x a).trans (map_zero _))


lemma smallMap_comp {O : Long F p} (h : Lat M) (k : Lat N) (l : Lat O)
    (hp : p ∈ S) (u : M ⟶ N) (v : N ⟶ O) :
    h.smallMap k hp u ≫ k.smallMap l hp v = h.smallMap l hp (u ≫ v) := by
  apply h.ext
  intro x a
  change k.app l v x (h.app k u x (h.reduce x a)) = h.app l (u ≫ v) x (h.reduce x a)
  rw [app_reduce, app_reduce, app_reduce]
  rfl

end Lat


def Lattice (X : CochainComplex (Long F p) ℤ) : Prop :=
  ∀ i, Lat (X.X i)

variable {X : CochainComplex (Long F p) ℤ}

/-- Fence of reductions. -/
def Lattice.small (h : Lattice X) (hp : p ∈ S) :
    CochainComplex (Short F.fence ℤ_[p] S) ℤ where
  X i := (h i).small hp
  d i j := (h i).smallMap (h j) hp (X.d i j)
  shape i j r := by rw [X.shape i j r, Lat.smallMap_zero]
  d_comp_d' _ _ _ _ _ := by rw [Lat.smallMap_comp, d_comp_d, Lat.smallMap_zero]

lemma Band.small {a b : J → ℤ} (hb : Band a b X) (h : Lattice X) (hp : p ∈ S) :
    Band (a ∘ Prod.fst) (b ∘ Prod.fst) (h.small hp) := by
  intro x i r
  have := hb x.1 i r
  exact ((h i).surj x).subsingleton


namespace Lat

variable {M N : Long F p} (h : Lat M) (hp : p ∈ S)

def q (j : J) (n : ℕ) :
    M.cochains.obj j ⟶ (h.level (j,V n)).cochains :=
  (h.reduce (j,V n)).cochains


lemma nat {j k : J} (f : j ⟶ k) (n : ℕ) :
    M.cochains.map f ≫ h.q k n =
      h.q j n ≫ (h.small hp).cochains.map (Prod.mkHom f (𝟙 (V n))) := by
  dsimp only [Banner.cochains, q, CRep.Hom.cochains]
  erw [← CRep.map_comp, ← CRep.map_comp]
  exact map_congr rfl (fun x ↦ (h.move_reduce (Prod.mkHom f (𝟙 (V n))) x).symm)

lemma chain (k : Lat N) (u : M ⟶ N) (j : J) (n : ℕ) :
    (u.app j).cochains ≫ k.q j n =
      h.q j n ≫ (h.app k u (j,V n)).cochains := by
  dsimp only [q, CRep.Hom.cochains]
  erw [← CRep.map_comp, ← CRep.map_comp]
  exact map_congr rfl (fun x ↦ (h.app_reduce k u (j,V n) x).symm)

def strand (j : J) : Sys ℤ_[p] :=
  (Functor.curry.obj (h.small hp).cochains).obj j


lemma strand_map (j : J) {x y : Fence} (f : x ⟶ y) :
    (h.strand hp j).map f =
      ((h.obj j).obj.modPowDesc (Fence.le f)).cochains := by
  refine map_congr (F.id j) ?_
  intro a
  obtain ⟨a,rfl⟩ := h.surj (j,x) a
  exact (h.move_reduce (Prod.mkHom (𝟙 j) f) a).trans <|
    (congrArg (h.reduce (j,y)) (M.map_id j a)).trans
      ((h.obj j).obj.modPowDesc_mk (Fence.le f) a).symm

lemma strand_left (j : J) (n : ℕ) :
    (h.strand hp j).map (.left n) = 𝟙 (((h.obj j).obj.modPow n).cochains) := by
  refine (h.strand_map hp j (.left n)).trans ?_
  change ((h.obj j).obj.modPowDesc (le_refl n)).cochains = _
  rw [CRep.modPowDesc_refl]
  exact (CRep.cochainsFunctor _ _).map_id _

private lemma changeDiff {R : Type} [CommRing R]
    {A B : ℕ → CochainComplex (Modules R) ℤ}
    {l l' : ∀ n, A n ⟶ B n} {r r' : ∀ n, A (n+1) ⟶ B n}
    {C : CochainComplex (Modules R) ℤ} {f : ∀ n, C ⟶ A n}
    (h : IsSES (piComplex.lift f) (zigzagDiff l' r'))
    (e : ∀ n, l n = l' n) (e' : ∀ n, r n = r' n) :
    IsSES (piComplex.lift f) (zigzagDiff l r) := by
  rwa [funext e, funext e']


lemma full (j : J) :
    CompleteOne (M.cochains.obj j) (h.strand hp j) (h.q j) :=
  changeDiff (l := fun n ↦ (h.strand hp j).map (.left n))
    (r := fun n ↦ (h.strand hp j).map (.right n))
    ((h.obj j).obj.cochains_tower.diff_isSES)
    (h.strand_left hp j) (fun n ↦ h.strand_map hp j (.right n))

end Lat

lemma Lattice.complete (h : Lattice X) (hp : p ∈ S) :
    Complete (Loc X) (Loc (h.small hp)) :=
  Replay.complete _ _
    (fun i j n ↦ (h i).q j n)
    (fun i j ↦ (h i).full hp j)
    (fun i {_ _} f n ↦ (h i).nat hp f n)
    (fun i l j n ↦ (h i).chain (h l) (X.d i l) j n)


lemma Approx.padic (p : Nat.Primes) : Approx ℤ_[p] := by
  intro n hn r
  have h : 0 < ‖(n:ℤ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast hn.ne')
  obtain ⟨z,hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt r h
  rw [dist_eq_norm] at hz
  refine ⟨z,(ValuationRing.dvd_total _ _).resolve_right ?_⟩
  rintro ⟨a,e⟩
  rw [e] at hz
  exact hz.not_ge ((norm_mul_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) a.norm_le_one))


variable {D : Type*} [Category* D] [Abelian D]
  (W : Modules ℤ_[p] ⥤ D) [W.Additive]

/-- Criterion for integral derived recovery. -/
structure IntRecovers (a : J → ℤ) (X : CochainComplex (Long F p) ℤ)
    (Z : Grid (J × Fence) D) : Prop where
  exists_match : ∃ Y, Match W Z Y
  any_match (Y) (h : Match W Z Y) :
    VMatch a (Loc X) ((unfence J _).obj Y)


variable {a b : J → ℤ}

variable {W} in
/-- From finite recovery on the fence. -/
theorem int_recovers (h : Lattice X) (hp : p ∈ S) (band : Band a b X)
    {Z : Grid (J × Fence) D} (recov : Recovers W (a ∘ Prod.fst) (h.small hp) Z) :
    IntRecovers W a X Z :=
  ⟨recov.exists_match, fun Y m ↦
    (recov.any_match Y m).complete (h.complete hp) band.loc⟩


open Filter

variable [FinitePast J]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {k : Key F.fence}

/-- Integral replay from the section model with finite auxiliary coefficients. -/
theorem recover_integral (h : Lattice X) (hp : p ∈ S) (band : Band a b X)
    (g : Adequate ℤ_[p] S k) (counts : Counts W)
    (H : Short F.fence ℤ_[p] S ⥤ J × Fence ⥤ D) [H.Additive]
    (e : Nonempty ((F.fence.C _ (some S)).H ⋙ post _ W ≅ H)) :
    ∀ᶠ s : Tuner F.fence in atBot, ∀ᶠ t : Tuner F.fence in atBot,
      IntRecovers W a X (model H k s t (h.small hp)) :=
  (recover W g (counts.rigid (.padic p) _) H e (band.small h hp)).mono
    (fun _ hs ↦ hs.mono (fun _ ht ↦ int_recovers h hp band ht))

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
