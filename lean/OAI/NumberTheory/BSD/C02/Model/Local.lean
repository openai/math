module
public import OAI.NumberTheory.BSD.C02.Model.Base
public import OAI.NumberTheory.BSD.C02.Tape.Table
public import OAI.NumberTheory.BSD.C02.Model.Enough

/-!
# Distinguished lattices and transport

Integer matrices give pullback on model lattices. An age-frequency
box on a set of colors also defines a particular model lattice at
each duration. The associated slot is the quotient by this lattice.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter NumberField RankCircuits

variable {s : Scale} {F K : NF} {v : K.Pl}

namespace Tower

variable (T : Tower v) {X Y : Coord s}

/-- Matrix action on the local ambient. -/
@[expose] def act (f : Tbl X Y ℤ) (n : ℕ+) :
    (Y n → T.R n) →ₗ[T.R n] (X n → T.R n) :=
  (f.over (T.R n) n).mulVecLin

namespace Lat

variable {T} {k : ℕ}

/-- Pullback of lattices through an integer matrix. -/
def comap (U : T.Lat X k) (f : Tbl X Y ℤ) : T.Lat Y k :=
  .of (fun n c => (U.app n c).comap (T.act f n)) (by
    obtain ⟨h, h0, e⟩ := U.bd
    refine ⟨h, h0, e.mono fun n hn c => Submodule.map_le_iff_le_comap.mp ?_⟩
    exact ((T.P n).map_liftSub_le _).trans (((T.P n).liftSub_mono le_top).trans (hn c)))

lemma eventually_comap (U : T.Lat X k) (f : Tbl X Y ℤ) :
    ∀ᶠ n in divF, ∀ c, (U.comap f).app n c = (U.app n c).comap (T.act f n) :=
  eventually_of

end Lat
end Tower

/-- Whether a branch shift is active at a frequency.
The log frequency -log(p^j r) is in the left-open, right-closed band. -/
@[expose] def Active (p : Nat.Primes) (I : Band) (j : ℤ) (r : ℝ) : Prop :=
  (p.val : ℝ)^j * r ∈ Set.Ico I.upper⁻¹ I.lower⁻¹

@[expose] def RingPrism.pack {p : Nat.Primes} (P : RingPrism p) (F : NF) (ι : Type) :
    (ι × F.Ix → P.R) ≃ₗ[P.R] (ι → P.T F) :=
  let e : (ι × F.Ix → P.R) ≃ₗ[P.R] (ι → F.Ix → P.R) := {
    Equiv.curry _ _ _ with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  e.trans (.piCongrRight fun _ => ((RingOfIntegers.basis F).baseChange P.R).equivFun.symm)

namespace Tower

variable (T : Tower v)
  (leF : F ≤ K) (X : Coord s) (k : ℕ) (B : Box) (A : Finset F.Gal) (D : ℝ)

open scoped Classical in
@[expose] def slotβ (n : ℕ+) (c : Cell n) : (T.P n).T F :=
  if h : ∃ j : WPrism.Shift (T.P n).J, Active v.1 B.band j.val (c.left v.1) then
    ∏ σ ∈ A, (T.packet n leF).β (h.choose, σ)
  else 1

@[expose] def slotIdeal (n : ℕ+) (c : Cell n) : Ideal ((T.P n).T F) :=
  Ideal.span {T.slotβ leF B A n c ^ ⌈(n : ℝ) * B.h⌉₊,
    (T.P n).U F ^ T.d D n c}

@[expose] def slotKer (n : ℕ+) (c : Cell n) : T.ambient (X.base F) n :=
  (Submodule.pi Set.univ (fun _ => (T.slotIdeal leF B A D n c).restrictScalars (T.R n))).comap
    ((T.P n).pack F (X n)).toLinearMap

/-- The kernel lattice representing the slot quotient.
The anchor term will be redundant at sufficient precision. -/
def slot : T.Lat (X.base F) k :=
  .of (fun n c => T.slotKer leF X B A D n c ⊔ T.rect (X.base F) k D n c)
    ⟨max D 0, le_max_right ..,
      .of_forall fun n c => le_sup_of_le_right (T.rect_max_zero _ _ _ n c).le⟩

lemma eventually_slot :
    ∀ᶠ n in divF, ∀ c, (T.slot leF X k B A D).app n c =
      T.slotKer leF X B A D n c ⊔ T.rect (X.base F) k D n c :=
  Lat.eventually_of

lemma anchor_le_slot : T.anchor (X.base F) k D ≤ T.slot leF X k B A D := by
  rw [anchor_le_iff]
  filter_upwards [T.eventually_slot leF X k B A D] with n hn c
  rw [hn c]
  exact le_sup_right

end Tower
end OAI.NumberTheory.BSD.C02
