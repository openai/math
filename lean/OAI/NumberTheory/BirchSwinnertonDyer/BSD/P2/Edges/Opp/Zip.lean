module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Tensor

/-!
# Coherence needed for two simultaneous duplications
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp

open SharedCat

variable {O : H.Arith} {U U' V V' W W' X X' : Glass O}

/-! `zip`: map cuts on $(U,V),(W,X)$ across to $(U,W),(V,X)$.
We use it for comparing two tapes at once; no coherence with other
permutation or bracketing maps is needed. -/

def switchDrop (U V W : Glass O) : Drop (V ⧓ U ⧓ W) (U ⧓ V ⧓ W) :=
  unassDrop V U W ≫ₑ (swapDrop U V ⧓ₑ reflDrop W) ≫ₑ assDrop U V W

def zipDrop (U V W X : Glass O) : Drop ((U ⧓ W) ⧓ V ⧓ X) ((U ⧓ V) ⧓ W ⧓ X) :=
  assDrop _ _ _ ≫ₑ reflDrop U ⧓ₑ switchDrop V W X ≫ₑ unassDrop _ _ _

def zip (x : Cut ((U ⧓ V) ⧓ W ⧓ X)) : Cut ((U ⧓ W) ⧓ V ⧓ X) :=
  pre (zipDrop _ _ _ _) x


section Naturality

theorem unass_nat (f : Drop U U') (g : Drop V V') (h : Drop W W') :
    unassDrop U V W ≫ₑ (f ⧓ₑ g) ⧓ₑ h = f ⧓ₑ g ⧓ₑ h ≫ₑ unassDrop U' V' W' := by
  have n := congrArg (fun a => unassDrop U V W ≫ₑ a ≫ₑ unassDrop U' V' W')
    (ass_nat f g h)
  rw [chain_assoc, ← chain_assoc, chain_unass_ass, refl_chain,
    chain_assoc, chain_ass_unass, chain_refl] at n
  exact n.symm

theorem switch_nat (f : Drop U U') (g : Drop V V') (h : Drop W W') :
    switchDrop U V W ≫ₑ f ⧓ₑ g ⧓ₑ h = g ⧓ₑ f ⧓ₑ h ≫ₑ switchDrop U' V' W' := by
  unfold switchDrop
  rw [chain_assoc, chain_assoc, ass_nat,
    ← chain_assoc (_ ⧓ₑ _), chain_pair, swap_nat, refl_chain,
    ← chain_assoc (g ⧓ₑ _), ← unass_nat, chain_assoc,
    ← chain_assoc (_ ⧓ₑ _), chain_pair, chain_refl]

theorem zip_nat (f : Drop U U') (g : Drop V V') (h : Drop W W') (i : Drop X X') :
    zipDrop U V W X ≫ₑ (f ⧓ₑ g) ⧓ₑ h ⧓ₑ i =
      (f ⧓ₑ h) ⧓ₑ g ⧓ₑ i ≫ₑ zipDrop U' V' W' X' := by
  unfold zipDrop
  rw [chain_assoc, chain_assoc, unass_nat,
    ← chain_assoc (_ ⧓ₑ _), chain_pair, switch_nat, refl_chain,
    ← chain_assoc ((f ⧓ₑ h) ⧓ₑ _), ← ass_nat, chain_assoc,
    ← chain_assoc (_ ⧓ₑ _), chain_pair, chain_refl]

theorem zip_pre_pair (f : Drop U U') (g : Drop V V') (h : Drop W W') (i : Drop X X')
    (x : Cut ((U' ⧓ V') ⧓ W' ⧓ X')) :
    zip (pre ((f ⧓ₑ g) ⧓ₑ h ⧓ₑ i) x) = pre ((f ⧓ₑ h) ⧓ₑ g ⧓ₑ i) (zip x) := by
  rw [zip, ← pre_chain, zip_nat, pre_chain, zip]

theorem rass_pre_pair (f : Drop U U') (g : Drop V V') (h : Drop W W')
    (x : Cut (U' ⧓ V' ⧓ W')) :
    rass (pre (f ⧓ₑ g ⧓ₑ h) x) = pre ((f ⧓ₑ g) ⧓ₑ h) (rass x) := by
  rw [rass, ← pre_chain, ass_nat, pre_chain, rass]

end Naturality

@[simp] theorem swap_swap (x : Cut (U ⧓ V)) : swap (swap x) = x := by
  rw [swap, swap, ← pre_chain, chain_swap_swap, pre_refl]

@[simp] theorem unrass_rass (x : Cut (U ⧓ V ⧓ W)) : unrass (rass x) = x := by
  rw [unrass, rass, ← pre_chain, chain_unass_ass, pre_refl]

section

variable (x y : Cut (U ⧓ V))

@[simp] theorem swap_sup : swap (x ⊔ y) = swap x ⊔ swap y := pre_sup ..

@[simp] theorem swap_inf : swap (x ⊓ y) = swap x ⊓ swap y := pre_inf ..

@[simp] theorem swap_top : swap (⊤ : Cut (U ⧓ V)) = ⊤ := pre_top ..

@[simp] theorem size_swap : size (swap x) = size x :=
  size_pre_of_dim (swapDrop U V) (by simp [mul_comm]) _

@[simp] theorem swap_bot : swap (⊥ : Cut (U ⧓ V)) = ⊥ := size_eq_zero.mp (by simp)

@[simp] theorem dirDist_swap : dirDist (swap x) (swap y) = dirDist x y := dirDist_pre ..

@[simp] theorem swap_le : swap x ≤ swap y ↔ x ≤ y := pre_le_pre _

variable {x}

theorem Free.swap (hx : Free x) : Free (swap x) := hx.pre _

end

section

variable (x y : Cut (U ⧓ V ⧓ W))

@[simp] theorem rass_sup : rass (x ⊔ y) = rass x ⊔ rass y := pre_sup ..

@[simp] theorem rass_inf : rass (x ⊓ y) = rass x ⊓ rass y := pre_inf ..

@[simp] theorem rass_top : rass (⊤ : Cut (U ⧓ V ⧓ W)) = ⊤ := pre_top ..

@[simp] theorem size_rass : size (rass x) = size x :=
  size_pre_of_dim (assDrop U V W) (by simp [mul_assoc]) _

@[simp] theorem rass_bot : rass (⊥ : Cut (U ⧓ V ⧓ W)) = ⊥ := size_eq_zero.mp (by simp)

@[simp] theorem dirDist_rass : dirDist (rass x) (rass y) = dirDist x y := dirDist_pre ..

@[simp] theorem rass_le : rass x ≤ rass y ↔ x ≤ y := pre_le_pre _

variable {x}

theorem Free.rass (hx : Free x) : Free (rass x) := hx.pre _

end

section

variable (x y : Cut ((U ⧓ V) ⧓ W ⧓ X))

@[simp] theorem zip_sup : zip (x ⊔ y) = zip x ⊔ zip y := pre_sup ..

@[simp] theorem zip_inf : zip (x ⊓ y) = zip x ⊓ zip y := pre_inf ..

@[simp] theorem zip_top : zip (⊤ : Cut ((U ⧓ V) ⧓ W ⧓ X)) = ⊤ := pre_top ..

@[simp] theorem size_zip : size (zip x) = size x :=
  size_pre_of_dim (zipDrop U V W X) (by simp only [dim_pair]; ac_rfl) _

@[simp] theorem zip_bot : zip (⊥ : Cut ((U ⧓ V) ⧓ W ⧓ X)) = ⊥ := size_eq_zero.mp (by simp)

@[simp] theorem dirDist_zip : dirDist (zip x) (zip y) = dirDist x y := dirDist_pre ..

@[simp] theorem zip_le : zip x ≤ zip y ↔ x ≤ y := pre_le_pre _

variable {x}

theorem Free.zip (hx : Free x) : Free (zip x) := hx.pre _

end

attribute [simp] swap_plus rass_plus

@[simp] theorem unrass_plus (x : Cut U) (y : Cut V) (z : Cut W) :
    unrass ((x ⊞ₑ y) ⊞ₑ z) = x ⊞ₑ y ⊞ₑ z := by rw [← rass_plus, unrass_rass]

private theorem switch_plus (x : Cut U) (y : Cut V) (z : Cut W) :
    pre (switchDrop U V W) (x ⊞ₑ y ⊞ₑ z) = y ⊞ₑ x ⊞ₑ z := by
  rw [switchDrop, pre_chain, pre_chain, ← rass, rass_plus, pre_pair_plus,
    ← swap, swap_plus, pre_refl, ← unrass, unrass_plus]

@[simp] theorem zip_plus (x : Cut U) (y : Cut V) (z : Cut W) (w : Cut X) :
    zip ((x ⊞ₑ y) ⊞ₑ z ⊞ₑ w) = (x ⊞ₑ z) ⊞ₑ y ⊞ₑ w := by
  rw [zip, zipDrop, pre_chain, pre_chain, ← unrass, unrass_plus, pre_pair_plus,
    switch_plus, pre_refl, ← rass, rass_plus]

@[simp] theorem swap_lc (x : Cut U) (V : Glass O) : swap (lc x V) = rc V x := swap_plus ..

@[simp] theorem swap_rc (U : Glass O) (y : Cut V) : swap (rc U y) = lc y U := swap_plus ..

@[simp] theorem swap_rect (x : Cut U) (y : Cut V) : swap (x ⊠ y) = y ⊠ x := by
  simp [rect, inf_comm]

private theorem three_rect (x : Cut U) (y : Cut V) (z : Cut W) :
    x ⊠ y ⊠ z = (x ⊞ₑ ⊥ ⊞ₑ ⊥) ⊓ ((⊥ ⊞ₑ y ⊞ₑ ⊥) ⊓ (⊥ ⊞ₑ ⊥ ⊞ₑ z)) := by
  simp only [rect, lc, rc, plus_inf, bot_plus_bot]

@[simp] theorem rass_rect (x : Cut U) (y : Cut V) (z : Cut W) :
    rass (x ⊠ y ⊠ z) = (x ⊠ y) ⊠ z := by
  rw [three_rect, rass_inf, rass_inf, rass_plus, rass_plus, rass_plus]
  simp only [rect, lc, rc, inf_plus, bot_plus_bot, inf_assoc]

private theorem four_rect (x : Cut U) (y : Cut V) (z : Cut W) (w : Cut X) :
    (x ⊠ y) ⊠ z ⊠ w =
      (((x ⊞ₑ ⊥) ⊞ₑ ⊥ ⊞ₑ ⊥) ⊓ ((⊥ ⊞ₑ y) ⊞ₑ ⊥ ⊞ₑ ⊥)) ⊓
      (((⊥ ⊞ₑ ⊥) ⊞ₑ z ⊞ₑ ⊥) ⊓ ((⊥ ⊞ₑ ⊥) ⊞ₑ ⊥ ⊞ₑ w)) := by
  simp only [rect, lc, rc, inf_plus, plus_inf, bot_plus_bot]

@[simp] theorem zip_rect (x : Cut U) (y : Cut V) (z : Cut W) (w : Cut X) :
    zip ((x ⊠ y) ⊠ z ⊠ w) = (x ⊠ z) ⊠ y ⊠ w := by
  rw [four_rect, four_rect]
  simp only [zip_inf, zip_plus]
  ac_rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp
