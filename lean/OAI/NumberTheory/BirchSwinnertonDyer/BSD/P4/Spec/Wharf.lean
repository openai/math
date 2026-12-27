module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test.Fits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet

/-!
# The berth at each test and cutoff

Below the inventory we will have an ocean at each test-star and cutoff,
the very one used in the open port. Its underlying `wide` data is read
by Merlin: this is the definition coming from the ribbon at base sheet.
We similarly need compatible readings for movements and change of
coefficients.

* `strut`: the star for Merlin.
* `berth`: the ocean.
* `convey`: movement on the wide.
* `attachCoeff`: change of coefficients on the wide.

Both arrows give smooth movement at the stated cutoff parameters.
We record the formulas specifying the static system of the port
(`pondY`) from these.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory
open P3.Raw P3.Stars OpenPort Shore

variable (B : Basin)

/-- The star for Merlin. -/
abbrev strut (a : Test) : Spokes :=
  ((route B).obj a).val.uniform

/-- The star as a coast. -/
abbrev sandbar (a : Test) : B.Coast :=
  ⟨_, ((route B).obj a).property.1⟩

lemma sandbar_mono : Monotone (sandbar B) :=
  fun _ _ h => leOfHom ((route B).map (homOfLE h))

lemma strut_valid (a : Test) : Valid B.toContext (strut B a) :=
  ⟨(sandbar B a).property.1, fun _ => IsLocallyConstant.const _⟩

lemma strut_mono : Monotone (strut B) :=
  fun _ _ h => B.rock_star (sandbar_mono B h)

variable {a b : Test} {r s : ℝ}

lemma strut_can (h : a.Fits b r s) :
    (strut B a).CanSwitch (strut B b) r s := by
  refine (Aster.canSwitch_uniform ..).mpr ⟨fun e => h.1 (B.axis.injective e), ?_⟩
  intro e g t
  rw [route_root, route_wind]
  exact h.2 (ne_of_apply_ne B.axis e) t

variable (a)

/-- The arithmetic object with all cutoffs. -/
abbrev quay (X : Primary) : Test → Shore B.R :=
  fun a => (B.pond X).obj (sandbar B a)

/-- The ocean at cutoff. -/
abbrev berth (X : Primary) : Test → ℝ → Ocean B.R.W :=
  fun a => (quay B X a).sea

lemma good_quay (X : Primary) : Good (quay B X a) :=
  B.good_buoy X (sandbar B a)

variable {a}

/-- Movement. -/
abbrev convey (X : Primary) :
    (berth B X a r).wide ⟶ (berth B X b s).wide :=
  (B.rock_valid (sandbar B a)).passage (B.rock_valid (sandbar B b)) X r s

lemma convey_dry (X : Primary) (hab : a ≤ b) (h : a.Fits b r s) :
    ((B.pond X).arr (sandbar_mono B hab)).Dry (convey B (r := r) (s := s) X) :=
  (B.rock_valid _).dry_ferry (B.rock_valid _) (B.rock_via (sandbar_mono B hab))
    (.inl (strut_can B h))

lemma convey_lifts (X : Primary) (hab : a ≤ b) (h : a.Fits b r s) :
    (berth B X a r).Lifts (berth B X b s) (convey B X) :=
  (convey_dry B X hab h).wet

variable {X X' : Primary}

/-- Change coefficients. -/
abbrev attachCoeff (f : X ⟶ X') (a : Test) (r : ℝ) :
    (berth B X a r).wide ⟶ (berth B X' a r).wide :=
  (B.cCoeff f (sandbar B a)).app r

lemma attachCoeff_dry (f : X ⟶ X') (a : Test) (r : ℝ) :
    ((B.pondCoeff f).app (sandbar B a)).Dry (attachCoeff B f a r) :=
  (B.cCoeff f (sandbar B a)).dry r

lemma attachCoeff_lifts (f : X ⟶ X') (a : Test) (r : ℝ) :
    (berth B X a r).Lifts (berth B X' a r) (attachCoeff B f a r) :=
  (attachCoeff_dry B f a r).wet

/-- Movement, smoothed. -/
abbrev switch (X : Primary) (hab : a ≤ b) (h : a.Fits b r s) :
    berth B X a r ⟶ berth B X b s :=
  Atlantic.ofSmooth _ _ _ (convey_lifts B X hab h)

/-- Change coefficients, smoothed. -/
abbrev switchCoeff (f : X ⟶ X') (a : Test) (r : ℝ) :
    berth B X a r ⟶ berth B X' a r :=
  Atlantic.ofSmooth _ _ _ (attachCoeff_lifts B f a r)

lemma switch_self (X : Primary) (a : Test) (h : r ≤ s) :
    switch B X le_rfl (a.fits_self h) = (quay B X a).rise h := by
  rfl

lemma iso_switchL (X : Primary) (a : Test) (hr : 0 ≤ r) (h : r ≤ s) (v) :
    IsIso (litLMap v (switch B X le_rfl (a.fits_self h))) := by
  rw [switch_self]
  exact (good_quay B a X).riseL_iso v hr h

variable {S : Finset Nat.Primes} (hs : Guarded S)

lemma iso_switchY (S : Finset Nat.Primes) (X : Primary) (a : Test)
    (hr : 0 ≤ r) (h : r ≤ s) :
    IsIso (litYMap (opens S) 0 0 (arch_mem_opens _) (switch B X le_rfl (a.fits_self h))) := by
  rw [switch_self]
  exact (good_quay B a X).riseY_iso _ _ _ hr h

/-! ### Compatibility with static system -/

variable (X₀ : Entries S)

include hs in
lemma free_arr (hab : a ≤ b) :
    ((B.pond X₀.obj).arr (sandbar_mono B hab)).Free (opens S) 0 0 :=
  (((inlet B S hs).bound X₀).arr
    (leOfHom ((route B).map (homOfLE hab)))).mem.free

include hs in
lemma allows_switch (hab : a ≤ b) (h : a.Fits b r s) :
    (switch B X₀.obj hab h).AllowsOff (opens S) 0 0 :=
  (free_arr B hs X₀ hab).atRep (convey_dry B X₀.obj hab h).rep

variable {X₀} {X₁ : Entries S}

include hs in
lemma free_coeff (f : X₀ ⟶ X₁) (a : Test) :
    ((B.pondCoeff f.hom).app (sandbar B a)).Free (opens S) 0 0 :=
  (((inlet B S hs).bounds.map f).app ((route B).obj a)).mem.free

include hs in
lemma allows_switchCoeff (f : X₀ ⟶ X₁) (a : Test) (r : ℝ) :
    (switchCoeff B f.hom a r).AllowsOff (opens S) 0 0 :=
  (free_coeff B hs f a).atRep (attachCoeff_dry B f.hom a r).rep

lemma static_step (X₀ : Entries S) (hab : a ≤ b) (h : a.Fits b 0 r) (hr : 0 ≤ r) :
    ((inlet B S hs).pondY X₀).arr (leOfHom ((route B).map (homOfLE hab))) ≫
      litYMap (opens S) 0 0 (arch_mem_opens _) (switch B X₀.obj le_rfl (b.fits_self hr)) =
      litYMap (opens S) 0 0 (arch_mem_opens _) (switch B X₀.obj hab h) := by
  rw [switch_self]
  exact archY_rule' _ _ _ _ (good_quay B b _) hr (convey_dry B _ hab h).rep

lemma static_coeff (f : X₀ ⟶ X₁) (a : Test) :
    ((inlet B S hs).pondYCoeff f).app ((route B).obj a) =
      litYMap (opens S) 0 0 (arch_mem_opens _) (switchCoeff B f.hom a 0) :=
  archY_eq _ _ _ _ (good_quay B a _) (attachCoeff_dry B f.hom a 0).rep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
