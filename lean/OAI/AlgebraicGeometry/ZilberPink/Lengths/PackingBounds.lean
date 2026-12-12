module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.OperandFormat
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.GeometricSeeds

/-!
# Packing complexity of menu syntax

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds VolumeComparison

namespace Packing

@[simp] def mass : ResidueForm → ℝ
  | .src => 4
  | .tile t => 4 + max t 0
  | .perm a => mass a + 4
  | .tensor a b | .seg _ a b => mass a + mass b + 4

lemma mass_min (a : ResidueForm) : 4 ≤ mass a := by
  induction a with
  | tile => simp
  | _ => simp only [mass]; linarith

lemma mass_nonneg (a : ResidueForm) : 0 ≤ mass a := by linarith [mass_min a]

lemma leaves_le_mass (a : ResidueForm) : a.leaves ≤ mass a := by
  induction a with
  | tile t =>
    simp only [ResidueForm.leaves, mass, Nat.cast_one]
    linarith [le_max_right t (0 : ℝ)]
  | _ => simp only [ResidueForm.leaves, mass]; push_cast; linarith

lemma spill (p a : ResidueForm) : mass (p.spill a) ≤ mass p * mass a := by
  have := mass_min a
  induction p with
  | tile t =>
    simp only [mass, ResidueForm.spill]
    nlinarith [le_max_right t (0 : ℝ)]
  | _ => simp only [mass, ResidueForm.spill]; linarith

lemma pad (p a : ResidueForm) : mass (p.pad a) ≤ (mass p)^2 * mass a := by
  have ha := mass_min a
  induction p with
  | src => simp only [mass, ResidueForm.pad]; linarith
  | tile t =>
    simp only [ResidueForm.pad, mass]
    nlinarith [le_max_right t (0 : ℝ),
      mul_nonneg (sq_nonneg (max t 0)) (mass_nonneg a)]

  | perm p =>
    simp only [ResidueForm.pad, mass]
    nlinarith [mass_nonneg p]
  | tensor p q | seg _ p q =>
    simp only [ResidueForm.pad, mass]
    linarith [spill p a, spill q a, mul_nonneg (mass_nonneg p) (mass_nonneg a),
      mul_nonneg (mass_nonneg q) (mass_nonneg a),
      mul_nonneg (mul_nonneg (mass_nonneg p) (mass_nonneg q)) (mass_nonneg a)]

/-- Charge a shape by the max of the two Cartan format budgets. -/
def tag (s : Seed.Shape) := max (s.depth : ℝ) s.bound

lemma tag_nonneg (s : Seed.Shape) : 0 ≤ tag s := (Nat.cast_nonneg _).trans (le_max_left ..)

lemma tag_O : tag .O = 0 := by simp [tag]

lemma tag_perm (s : Seed.Shape) : tag (.perm s) ≤ tag s + 1 := by
  simp [tag]
  linarith [le_max_right (s.depth:ℝ) s.bound]

lemma tag_tensor (s t : Seed.Shape) :
    tag (.tensor s t) ≤ max (tag s) (tag t) + 1 := by
  have hs : tag s ≤ max (tag s) (tag t) := le_max_left ..
  have ht : tag t ≤ max (tag s) (tag t) := le_max_right ..
  simp only [tag,max_le_iff] at hs ht
  simp only [tag, Seed.Shape.depth, Seed.Shape.bound, Nat.cast_add, Nat.cast_max,
    Nat.cast_one, max_le_iff, add_le_add_iff_right]
  constructor
  · exact ⟨hs.1, ht.1⟩
  · constructor <;> linarith

lemma tag_seg (s t : Seed.Shape) (u : unitInterval) :
    tag (.seg u s t) ≤ max (tag s) (tag t) + 1 := by
  simpa [tag] using tag_tensor s t

lemma tag_tensor' (s t : Seed.Shape) :
    tag (.tensor s t) ≤ tag s + tag t + 1 :=
  (tag_tensor ..).trans (add_le_add_left (max_le
    (le_add_of_nonneg_right (tag_nonneg _))
    (le_add_of_nonneg_left (tag_nonneg _))) _)

lemma logo_le (a : ResidueForm) : tag (logo a) ≤ mass a := by
  induction a with
  | src => rw [logo, tag_O]; exact mass_nonneg _
  | tile t => simp [logo,tag,mass,abs_of_nonneg (le_max_right t (0:ℝ))]
  | seg => rw [logo, tag_O]; exact mass_nonneg _
  | perm a =>
    rw [logo,mass]
    linarith [tag_perm (logo a)]
  | tensor a b =>
    rw [logo,mass]
    linarith [tag_perm (.tensor (logo a) (logo b)), tag_tensor' (logo a) (logo b)]

@[simp] def weightedMass : Menu → ℝ
  | .leaf b => tag (face b)
  | .seg _ m n => max (weightedMass m) (weightedMass n) + 1

lemma tag_le (m : Menu) : tag (shape m) ≤ weightedMass m := by
  induction m with
  | leaf => simp
  | seg _ _ _ ih ik =>
    rw [weightedMass,shape]
    exact (tag_seg ..).trans (add_le_add_left (max_le_max ih ik) _)

lemma weightedMass_nonneg (m : Menu) : 0 ≤ weightedMass m := (tag_nonneg _).trans (tag_le _)

lemma known (p : Pile) (a : ResidueForm) : weightedMass (.known p a) ≤ mass a + 1 := by
  rw [Menu.known, weightedMass, face]
  exact (tag_tensor ..).trans (add_le_add_left (max_le (logo_le _) (by rw [tag_O]; exact mass_nonneg _)) _)

lemma shot (c : ℕ) (a : ResidueForm) : weightedMass (.shot c a) ≤ mass a + 5 := by
  rw [Menu.shot,weightedMass,face]
  have h := logo_le a
  simp only [tag,max_le_iff] at h
  have := mass_nonneg a
  simp [tag]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma blend (t : unitInterval) (m n : Menu) :
    weightedMass (.blend t m n) ≤ weightedMass m + weightedMass n + 1 := by
  rw [Menu.blend, weightedMass]
  exact add_le_add_left (max_le
    (le_add_of_nonneg_right (weightedMass_nonneg _))
    (le_add_of_nonneg_left (weightedMass_nonneg _))) _

lemma perm (m : Menu) : weightedMass m.perm ≤ weightedMass m + 1 := by
  unfold Menu.perm
  induction m with
  | leaf b => rw [Rope.map,weightedMass,weightedMass,face]; exact tag_perm _
  | seg _ _ _ ih ik =>
    rw [Rope.map,weightedMass,weightedMass,add_le_add_iff_right, ← max_add_add_right]
    exact max_le_max ih ik

lemma tensor (m n : Menu) : weightedMass (.tensor m n) ≤ weightedMass m + weightedMass n + 2 := by
  unfold Menu.tensor Rope.bi
  induction m with
  | leaf a =>
    rw [Rope.bind,weightedMass]
    induction n with
    | leaf b =>
      rw [Rope.map,weightedMass,weightedMass,face]
      linarith [tag_tensor' (face a) (face b), tag_perm (.tensor (face a) (face b))]
    | seg _ _ _ ih ik =>
      have := max_le_max ih ik
      rw [max_add_add_right,max_add_add_left] at this
      rw [Rope.map,weightedMass,weightedMass]
      linarith
  | seg _ _ _ ih ik =>
    have := max_le_max ih ik
    rw [max_add_add_right,max_add_add_right] at this
    rw [Rope.bind,weightedMass,weightedMass]
    linarith

lemma idle (p : Pile) : weightedMass (.idle p) ≤ 5 :=
  (known ..).trans (by norm_num [mass])

lemma splice (p q : Pile) (t : unitInterval) (m n : Menu) :
    weightedMass (.splice p q t m n) ≤ weightedMass m + weightedMass n + 17 := by
  refine (blend _ _ _).trans ?_
  linarith [perm (.tensor m (.idle q)), tensor m (.idle q), idle q,
    perm (.tensor (.idle p) n), tensor (.idle p) n, idle p]

lemma pile_min (p : Pile) : 1 ≤ size p := by
  induction p <;> rw [size]; linarith

lemma cook_size (p : Pile) (a : ResidueForm) : size (cookPile p a) ≤ mass a * size p := by
  have := pile_min p
  induction a with
  | tile t =>
    rw [cookPile,size]
    exact one_le_mul_of_one_le_of_one_le (by linarith [mass_min (.tile t)]) ‹_›
  | _ => simp only [cookPile, mass, size]; linarith

lemma weightedMass_bound (p : Pile) (m : Menu) (a : ResidueForm) :
    weightedMass (cookMenu p m a) ≤ mass a * (weightedMass m + 5) := by
  have := weightedMass_nonneg m
  induction a with
  | src => rw [cookMenu, mass]; linarith
  | tile t =>
    rw [cookMenu]
    apply (known ..).trans
    nlinarith [mass_min (.tile t)]
  | tensor => rw [cookMenu,mass]; apply (tensor ..).trans; linarith
  | perm => rw [cookMenu,mass]; apply (perm ..).trans; linarith
  | seg => rw [cookMenu,mass]; apply (splice ..).trans; linarith

def weight (r : Recipe) : ℝ := weightedMass r.menu + mass r.side + size r.pile

lemma side_le (r : Recipe) : mass r.side ≤ weight r := by
  unfold weight
  linarith [weightedMass_nonneg r.menu, pile_min r.pile]

lemma weight_nonneg (r : Recipe) : 0 ≤ weight r := (mass_nonneg _).trans (side_le r)

lemma hefty {J t B : ℝ} (hJ : 0 ≤ J) (ht : 0 ≤ t) (hB : 0 ≤ B) (r : Recipe) (D : ℕ)
    (h : weight r + B + 2 * J + t + 32 ≤ D) : large D r J t B := by
  have hm := weightedMass_nonneg r.menu
  have hs := mass_nonneg r.side
  have hp := pile_min r.pile
  unfold weight at h
  have h₁ : tag (shape r.menu) ≤ D := (tag_le _).trans (by linarith)
  have h₂ : tag (shape (r.refMenu J t)) ≤ D := by
    apply (tag_le _).trans
    rw [Recipe.refMenu]
    apply (known ..).trans
    simp [probeSide, max_eq_left hJ, max_eq_left (add_nonneg ht hJ)]
    linarith
  simp only [tag, max_le_iff, Nat.cast_le] at h₁ h₂
  exact ⟨h₁.1,h₁.2,h₂.1,h₂.2, by linarith⟩

lemma relabel (r : Recipe) : weight r.relabel ≤ weight r + 1 := by
  dsimp [weight,Recipe.relabel]
  linarith [perm r.menu]

lemma prod (r s : Recipe) : weight (r.prod s) ≤ weight r + weight s + 7 := by
  dsimp only [weight,Recipe.prod]
  rw [mass,size]
  linarith [perm (.tensor r.menu s.menu), tensor r.menu s.menu]

lemma single {x : ℝ} (hx : 0 ≤ x) : weight (.single x) ≤ x + 18 := by
  have := known .one (.tensor (.tile x) (.tile 0))
  simp only [weight, Recipe.single, size, mass, max_self, max_eq_left hx] at *
  linarith

lemma torch (c : ℕ) (t : unitInterval) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    weight (.torch c t u v) ≤ 64 + 2*(u+v) + u/t + v/t := by
  dsimp only [weight, Recipe.torch]
  apply (add_le_add_left (add_le_add_left (blend ..) _) _).trans
  have h := shot c (blaze u v)
  have h' := known .one (.tensor (.tile 0) (blaze (u/t) (v/t)))

  simp only [blaze,mass,size,max_self,max_eq_left hu,max_eq_left hv,
    max_eq_left (div_nonneg hu t.2.1),max_eq_left (div_nonneg hv t.2.1)] at h h' ⊢
  linarith

end Packing
end OAI.AlgebraicGeometry.ZilberPink.Lengths
