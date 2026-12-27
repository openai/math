module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.ConvOn

/-!
# The mask axes and their common ends
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask

open CAT H.Row
variable {X A : Slot}

abbrev Translation (X A : Slot) := ∀ i, X i → A i

section

variable [∀ i, AddCommGroup (A i)]

def slide (f : Translation X A) : Reindex (X*A) (X*A) := fun i =>
  { toFun := fun p => (p.1,p.2 + f i p.1)
    invFun := fun p => (p.1,p.2 - f i p.1)
    left_inv := by intro ⟨x,a⟩; simp
    right_inv := by intro ⟨x,a⟩; simp }

def last (f : Translation X A) : Reindex (X*A*A) (X*A*A) :=
  slide fun i x => f i x.1

def both (f : Translation X A) : Reindex (X*A*A) (X*A*A) :=
  ((slide f).mul (.refl _)).trans (last f)

end

variable [Live X] [Live A] [∀ i, AddCommGroup (A i)]
variable {a : Ambient} {l m u : ℝ}
variable (hx : a.Rated X) (ha : a.Rated A) (lm : l ≤ m) (mu : m ≤ u)
variable (f : Translation X A)

/-- Shift the two mask-axis labels simultaneously. -/
def path (a : Ambient) (f : Translation X A) (l m u t : ℝ) : Core a.env (X*A*A) :=
  both f ◂ₛ (Reindex.assoc X A A).symm ◂ₛ (a.ghz X l m ⊗ₛ a.crossBot A l m u t)

def knot (a : Ambient) (f : Translation X A) (l m u t : ℝ) : Core a.env (X*A*A) :=
  last f ◂ₛ ((a.ghz X l m ⊗ₛ a.ghz A l m) ⊗ₛ a.ghz A t u)

include hx ha lm in
theorem path_eq {t : ℝ} (lo : l ≤ t) (hi : t ≤ u) :
    path a f l m u t = knot a f l m u t := by
  rw [path,knot,a.crossBot_right _ lo, a.plane_of_le lm, a.plane_of_le hi,
    ← Core.ten_assoc,Core.perm_symm_perm,both,Core.perm_trans,Core.perm_mul,Core.perm_refl,
    a.control_ghz hx ha le_rfl lm le_rfl (slide f) (fun _ _ => rfl)]

abbrev rig (X A : Slot) [∀ i, AddCommGroup (A i)] :=
  let e := Reindex.assoc X A A
  e.trans (((Reindex.refl X).mul (Cross.XP A)).trans e.symm)

omit [Live X] [Live A] in
theorem rig_both :
    (rig X A).trans (both f) = ((slide f).mul (.refl A)).trans (rig X A) := by
  funext i; apply Equiv.ext
  rintro ⟨⟨x,r⟩,s⟩
  exact Prod.ext rfl (add_assoc s r (f i x))

include hx ha in
theorem path_common (lu : l ≤ u) (t : ℝ) :
    path a f l u u t =
      rig X A ◂ₛ ((a.ghz X l u ⊗ₛ a.ghz A l u) ⊗ₛ a.plane A t u) := by
  rw [path,a.crossBot_pure ha lu,a.plane_of_le lu]
  have e : (Reindex.assoc X A A).symm ◂ₛ (a.ghz X l u ⊗ₛ
        (Cross.XP A ◂ₛ (a.ghz A l u ⊗ₛ a.plane A t u))) =
      rig X A ◂ₛ ((a.ghz X l u ⊗ₛ a.ghz A l u) ⊗ₛ a.plane A t u) := by
    simp only [rig,Core.perm_trans,Core.ten_assoc,Core.perm_mul,Core.perm_refl]
  rw [e,← Core.perm_trans,rig_both,Core.perm_trans,Core.perm_mul,Core.perm_refl,
    a.control_ghz hx ha le_rfl lu le_rfl (slide f) (fun _ _ => rfl)]

include ha lm mu in
theorem path_gap (t : ℝ) :
    dist (path a f l m u t) (path a f l u u t)^2 =
      dist (a.ghz X l m) (a.ghz X l u)^2 + a.rate A / 2 * (m-u)^2 := by
  rw [path,path,Core.dist_perm,Core.dist_perm,Core.dist_sq_ten]
  rcases le_total l t with lt|tl
  · rw [a.crossBot_right _ lt,a.crossBot_right _ lt,Core.dist_sq_ten,
      Ambient.dist_plane_sq A a,dist_self]
    ring
  · rw [a.crossBot_left ha lm mu tl,a.crossBot_left ha (lm.trans mu) le_rfl tl,
      Core.dist_perm,Core.dist_sq_ten,Ambient.dist_plane_sq A a,dist_self]
    ring

variable {Z : Type*} [MetricSpace Z] {φ : Core a.env (X*A*A) → Z} (i : Isometry φ)

def rail (ha : a.Rated A) (lm : l ≤ m) (mu : m ≤ u) (f : Translation X A)
    (i : Isometry φ) : Axis Z where
  atTime t := φ (path a f l m u t)
  speed := √(a.rate A / 2)
  dist_eq s t := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity),i.dist_eq,path,path,
      Core.dist_perm,Core.dist_perm,Core.dist_sq_ten,a.dist_crossBot_sq ha lm mu,dist_self,
      mul_pow,sq_abs,Real.sq_sqrt (by have := a.rate_nonneg A; positivity)]
    ring

variable [CAT0 Z] [CompleteSpace Z]
include hx ha lm mu i

theorem parallel :
    (rail ha lm mu f i).Parallel (rail ha (lm.trans mu) le_rfl 0 i) := by
  refine Axis.parallel_of_bounded _ _ (C:=√(dist (a.ghz X l m) (a.ghz X l u)^2 +
    a.rate A/2 * (m-u)^2)) (fun t => ?_)
  change dist (φ (path ..)) (φ (path ..)) ≤ _
  rw [i.dist_eq, ← path_gap ha lm mu f t, Real.sqrt_sq dist_nonneg,
    path_common hx ha f (lm.trans mu),path_common hx ha 0 (lm.trans mu)]

/-- Common flows exchanging endpoint knots. -/
theorem exchange :
    ∃ d e : Direction Z, ∀ f : Translation X A,
      d.flow (φ (knot a f l m u u)) (u-l) = φ (knot a f l m u l) ∧
      e.flow (φ (knot a f l m u l)) (u-l) = φ (knot a f l m u u) := by
  let lu := lm.trans mu
  let L := rail ha lu le_rfl 0 i
  refine ⟨L.neg,L.pos,fun f => ?_⟩
  let J := rail ha lm mu f i
  have h : J.Parallel L := parallel hx ha lm mu f i
  rw [← path_eq hx ha lm f lu le_rfl, ← path_eq hx ha lm f le_rfl lu,
    ← h.1, ← h.2, ← J.shift_pos (sub_nonneg.mpr lu), ← J.shift_neg (sub_nonneg.mpr lu)]
  change J.shift _ (J u) = J l ∧ J.shift _ (J l) = J u
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Mask
