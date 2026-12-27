module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Lattice
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Elementary two-groups and their character table

Orthogonalities and Smith form over ℤ. For the latter, with coordinates
±1 on m axes, `pulse` gives a ℤ-basis indexed by subsets of the axes:
the tensor products choosing between “constant” and “indicator of -1”
on each axis. The span of the sign columns has a basis given by the same
products scaled by powers of two (each indicator scaled by two). See
`edge_column` and `pulse_two` for change-of-basis formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII

open BSDSpec.P8.VII

variable {G : Type} [Group G]

/-- Elementary abelian 2-group. -/
def Binary (G : Type) [Group G] : Prop := ∀ g : G, g ^ 2 = 1

namespace Binary

lemma mul_self (b : Binary G) (g : G) : g * g = 1 := (sq g).symm.trans (b g)

lemma inv (b : Binary G) (g : G) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_left (b.mul_self g)

lemma comm (b : Binary G) (g h : G) : g * h = h * g := by
  rw [← b.inv (g*h), mul_inv_rev, b.inv, b.inv]

private lemma card_cube {m : ℕ} (e : G ≃* (Fin m → ℤˣ)) :
    Nat.card G = 2 ^ m := by
  rw [Nat.card_congr e.toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

private lemma cube [Finite G] (b : Binary G) :
    ∃ (m : ℕ), Nonempty (G ≃* (Fin m → ℤˣ)) := by
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := b.comm }
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun g => b g
  let : Module.Finite (ZMod 2) (Additive G) := .of_finite
  let c := (Module.finBasis (ZMod 2) (Additive G)).equivFun
  let d : Multiplicative (ZMod 2) ≃* ℤˣ :=
    mulEquivOfPrimeCardEq (p := 2) (by simp) (by simp [Nat.card_eq_fintype_card])
  exact ⟨_, ⟨(AddEquiv.toMultiplicative c.toAddEquiv).trans <|
    (MulEquiv.piMultiplicative _).trans (MulEquiv.piCongrRight fun _ => d)⟩⟩

lemma card [Finite G] (b : Binary G) : ∃ m : ℕ, Nat.card G = 2 ^ m := by
  obtain ⟨_,⟨e⟩⟩ := b.cube
  exact ⟨_, card_cube e⟩

private def coord {m : ℕ} (e : G ≃* (Fin m → ℤˣ)) (i : Fin m) : Char G where
  toFun g := e g i
  map_one' := by simp
  map_mul' _ _ := by simp

end Binary

lemma sum_sign_zero [Fintype G] {χ : Char G} (hχ : χ ≠ 1) :
    ∑ g, (χ g : ℤ) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! h
    exact hχ (DFunLike.ext _ _ h)
  have h := Equiv.sum_comp (Equiv.mulLeft g) (fun x => (χ x : ℤ))
  simp [(Int.units_eq_one_or _).resolve_left hg] at h
  omega

namespace Binary

lemma sum_char_zero [Finite G] (b : Binary G) {g : G} (hg : g ≠ 1) :
    ∑ χ : Char G, (χ g : ℤ) = 0 := by
  let ev : Char (Char G) := { toFun := fun χ => χ g, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine sum_sign_zero (χ := ev) (fun h => hg ?_)
  obtain ⟨m, ⟨e⟩⟩ := b.cube
  apply e.injective
  rw [map_one]
  ext i : 1
  exact DFunLike.congr_fun h (coord e i)

lemma card_char [Finite G] (b : Binary G) : Nat.card (Char G) = Nat.card G := by
  let := Fintype.ofFinite G
  have h : ∑ g, ∑ χ : Char G, (χ g : ℤ) = ∑ χ : Char G, ∑ g, (χ g : ℤ) :=
    Finset.sum_comm
  rw [Fintype.sum_eq_single 1 (fun _ => b.sum_char_zero),
    Fintype.sum_eq_single 1 (fun _ => sum_sign_zero)] at h
  simpa [Nat.card_eq_fintype_card] using h

lemma sum_char [Finite G] [DecidableEq G] (b : Binary G) (g : G) :
    ∑ χ : Char G, (χ g : ℤ) = if g = 1 then (Nat.card G : ℤ) else 0 := by
  split
  · subst g
    rw [← b.card_char]
    simp [Nat.card_eq_fintype_card]
  · exact b.sum_char_zero ‹_›

end Binary

lemma sign_sq (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma sum_sign_mul [Fintype G] [DecidableEq (Char G)] (χ ψ : Char G) :
    ∑ g, (χ g : ℤ) * (ψ g : ℤ) =
      if χ = ψ then (Nat.card G : ℤ) else 0 := by
  split
  · subst ψ
    simp [Nat.card_eq_fintype_card]
  · rename_i h
    refine sum_sign_zero (χ := χ * ψ) (fun he => h (mul_right_cancel (he.trans ?_)))
    symm
    ext g
    exact sign_sq _

/-- The columns of the sign table. -/
def column (χ : Char G) : G → ℤ := fun g => χ g

def columns (G : Type) [Group G] : AddSubgroup (G → ℤ) :=
  AddSubgroup.closure (Set.range column)

namespace Binary

variable {m : ℕ} (e : G ≃* (Fin m → ℤˣ))

private def edge (s : Finset (Fin m)) : Char G := ∏ i ∈ s, coord e i

private lemma edge_eq (s) (g) :
    column (edge e s) g = ∏ i ∈ s, (e g i : ℤ) := by
  simp [column, edge, coord]

private lemma edge_surjective (b : Binary G) [Finite G] :
    Function.Surjective (edge e) := by
  rw [← Finite.injective_iff_surjective_of_equiv]
  · intro s t h
    ext i
    have h' := congr(column $h (e.symm (fun j => if j = i then -1 else 1)))
    simp [edge_eq, apply_ite Units.val] at h'
    split_ifs at h' <;> simp_all
  · apply Fintype.equivOfCardEq
    rw [← Nat.card_eq_fintype_card (α := Char G), b.card_char, card_cube e]
    simp

private def bit (u : ℤˣ) : ℤ := if u = 1 then 0 else 1

private def pulse (s : Finset (Fin m)) (g : G) : ℤ := ∏ i ∈ s, bit (e g i)

private lemma edge_column (s) :
    column (edge e s) = ∑ t ∈ s.powerset, (-2 : ℤ) ^ t.card • pulse e t := by
  funext g
  have h (u : ℤˣ) : (u : ℤ) = 1 + -2 * bit u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  rw [edge_eq]
  conv_lhs => enter [2, i]; rw [h]
  simp [-neg_mul, pulse, Finset.prod_one_add, Finset.prod_mul_distrib]

private lemma pulse_two (s) :
    (2 : ℤ) ^ s.card • pulse e s =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card • column (edge e t) := by
  funext g
  have h (u : ℤˣ) : 1 + -1 * (u : ℤ) = 2 * bit u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  simpa only [h, pulse, edge_eq, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (Finset.prod_one_add (f := fun i => -1 * (e g i : ℤ)) s)

private lemma pulse_single [DecidableEq G] (g : G) :
    Pi.single g (1 : ℤ) ∈ Submodule.span ℤ (Set.range (pulse e)) := by
  let a i := -(e g i : ℤ)
  let b i := 1 - bit (e g i)
  let c (s : Finset (Fin m)) := (∏ i ∈ s, a i) * ∏ i ∈ Finset.univ \ s, b i
  suffices Pi.single g (1 : ℤ) = ∑ s, c s • pulse e s by
    rw [this]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  funext j
  have h i : a i * bit (e j i) + b i = if e j i = e g i then 1 else 0 := by
    unfold a b
    rcases Int.units_eq_one_or (e j i) with d | d <;>
      rcases Int.units_eq_one_or (e g i) with f | f <;>
      rw [d, f] <;> decide
  trans ∏ i, (a i * bit (e j i) + b i)
  · rw [Pi.single_apply]
    split
    · subst j; simp [h]
    · have : e j ≠ e g := e.injective.ne ‹_›
      obtain ⟨i, hi⟩ := Function.ne_iff.mp this
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, _root_.ite_eq_right hi])).symm
  · simp [Finset.prod_add, Finset.prod_mul_distrib, pulse, c, mul_right_comm]

variable [Finite G]

private lemma pulse_basis :
    ∃ b : Module.Basis (Finset (Fin m)) ℤ (G → ℤ), ∀ s, b s = pulse e s := by
  classical
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range (pulse e)) := by
    rw [← (Pi.basisFun ℤ G).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    rw [Pi.basisFun_apply]
    exact pulse_single e g
  have li := linearIndependent_of_top_le_span_of_card_eq_finrank sp
    (by rw [Module.finrank_eq_nat_card_basis (Pi.basisFun ℤ G), card_cube e]; simp)
  exact ⟨.mk li sp, by simp⟩

private abbrev Slots (m : ℕ) := (s : Finset (Fin m)) → ZMod (2 ^ s.card)

private lemma smith_aux (b : Binary G) (e : G ≃* (Fin m → ℤˣ)) :
    Nonempty (((G → ℤ) ⧸ columns G) ≃+ Slots m) := by
  obtain ⟨B, hB⟩ := pulse_basis e
  let f : (G → ℤ) →+ Slots m :=
    AddMonoidHom.mk' (fun x s => (B.equivFun x s : ZMod _)) (fun x y => by ext; simp)
  refine ⟨QuotientAddGroup.liftEquiv _ (φ := f) ?_ ?_⟩
  · intro y
    choose x hx using fun s => ZMod.intCast_surjective (y s)
    obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    exact ⟨z, funext hx⟩
  have ker x : x ∈ f.ker ↔ ∀ s, (2:ℤ) ^ s.card ∣ B.equivFun x s := by
    change f x = 0 ↔ _
    simp [f, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨χ, rfl⟩
    obtain ⟨s, rfl⟩ := edge_surjective e b χ
    rw [edge_column]
    refine AddSubgroup.sum_mem _ (fun t _ => (ker _).mpr (fun i => ?_))
    rw [← hB, map_smul, Pi.smul_apply, B.equivFun_self]
    split
    · subst i
      rw [smul_eq_mul, mul_one]
      exact pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl _)) _
    · simp
  · intro x hx
    rw [← B.sum_equivFun x]
    refine AddSubgroup.sum_mem _ fun s _ => ?_
    obtain ⟨t, ht⟩ := (ker x).mp hx s
    rw [ht, mul_comm, mul_smul, hB, pulse_two]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.sum_mem _ fun _ _ =>
      (columns G).zsmul_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) _) _

private lemma card_slots (m : ℕ) : Nat.card (Slots m) ^ 2 = (2 ^ m) ^ (2 ^ m) := by
  rw [Nat.card_pi, sq]
  let f (s : Finset (Fin m)) := Nat.card (ZMod (2 ^ s.card))
  have eq s : f s = 2 ^ s.card := by simp [f, Nat.card_eq_fintype_card, ZMod.card]
  conv_lhs =>
    lhs
    rw [← Equiv.prod_comp (⟨compl,compl,compl_compl,compl_compl⟩) f]
  rw [← Finset.prod_mul_distrib]
  change (∏ s, f sᶜ * f s) = _
  simp [eq, ← pow_add, Finset.card_compl_add_card]

/-- Smith form of the sign table. -/
theorem smith (b : Binary G) :
    (∃ m, Nat.card G = 2 ^ m ∧
      Nonempty (((G → ℤ) ⧸ columns G) ≃+
        ((s : Finset (Fin m)) → ZMod (2 ^ s.card)))) ∧
    (columns G).index ^ 2 = Nat.card G ^ Nat.card G := by
  obtain ⟨m, ⟨e⟩⟩ := b.cube
  obtain ⟨i⟩ := smith_aux b e
  refine ⟨⟨m, card_cube e, ⟨i⟩⟩, ?_⟩
  rw [AddSubgroup.index, Nat.card_congr i.toEquiv, card_cube e, card_slots]

end Binary
end BSD.P8.VII

/-!
# Actions of an elementary two-group
-/


namespace BSD.P8.VII

open BSDSpec.P8.VII

variable {G M N : Type} [Group G] [AddCommGroup M] [AddCommGroup N]
  (u : G → M →+ M)

/-- Assertions for an action by an elementary two-group. -/
structure Acts : Prop where
  binary : Binary G
  one (x) : u 1 x = x
  mul (g h) (x) : u (g*h) x = u g (u h x)

abbrev fixed := eigen u 1

variable {u} {v : G → N →+ N}

lemma mem_eigen {χ} {x} : x ∈ eigen u χ ↔ ∀ g, u g x = (χ g : ℤ) • x := .rfl

lemma mem_fixed {x} : x ∈ fixed u ↔ ∀ g, u g x = x := by simp [fixed, mem_eigen]

lemma mem_E {x} : x ∈ E u ↔ x ∈ ⨆ χ, eigen u χ := .rfl

lemma eigen_le_E (χ) : eigen u χ ≤ E u := le_iSup _ χ

variable (u)

/-- Regular representation (coordinates as coefficients in group ring). -/
def shift (M : Type) [AddCommGroup M] (g : G) : (G → M) →+ (G → M) where
  toFun x h := x (g⁻¹ * h)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma shift_apply (g : G) (x : G → M) (h) :
    shift M g x h = x (g⁻¹ * h) := rfl

lemma acts_shift (b : Binary G) : Acts (shift (G := G) M) where
  binary := b
  one x := by ext; simp [shift_apply]
  mul g h x := by ext; simp [shift_apply, mul_assoc]

lemma eigen_shift {χ} {x : G → M} (b : Binary G) :
    x ∈ eigen (shift M) χ ↔ ∀ g, x g = (χ g : ℤ) • x 1 := by
  refine ⟨fun hx g => ?_, fun hx g => ?_⟩
  · simpa [shift_apply, b.inv] using congrFun (hx g) 1
  · funext h
    rw [shift_apply, b.inv, hx, Pi.smul_apply, hx h, map_mul, Units.val_mul, mul_smul]

lemma E_shift (b : Binary G) : E (shift ℤ) = columns G := by
  refine le_antisymm (iSup_le fun χ x hx => ?_) ((AddSubgroup.closure_le _).mpr ?_)
  · have h : x = x 1 • column χ := by
      funext g
      exact ((eigen_shift b).mp hx g).trans (mul_comm _ _)
    rw [h]
    exact (columns G).zsmul_mem (AddSubgroup.subset_closure ⟨_, rfl⟩) _
  · rintro _ ⟨χ, rfl⟩
    apply eigen_le_E χ
    rw [eigen_shift b]
    simp [column]

def Intertwines (v : G → N →+ N) (f : M →+ N) : Prop :=
  ∀ g x, f (u g x) = v g (f x)

variable {u} {f : M →+ N}

lemma Intertwines.eigen (hf : Intertwines u v f) {x χ} (hx : x ∈ eigen u χ) :
    f x ∈ eigen v χ := by
  intro g
  rw [← hf, hx g, map_zsmul]

lemma Intertwines.mem_E (hf : Intertwines u v f) {x} (hx : x ∈ E u) :
    f x ∈ E v :=
  (show E u ≤ (E v).comap f from iSup_le fun χ _ h => eigen_le_E χ (hf.eigen h)) hx

namespace Acts

lemma sq (a : Acts u) (g : G) (x) : u g (u g x) = x := by
  rw [← a.mul, a.binary.mul_self, a.one]

lemma comm (a : Acts u) (g h : G) (x) : u g (u h x) = u h (u g x) := by
  rw [← a.mul, a.binary.comm, a.mul]

/-- A stable subgroup containing a nonzero element killed by 2
also contains such an invariant. -/
lemma reach [Finite G] (a : Acts u)
    (S : AddSubgroup M) (stable : ∀ g {x}, x ∈ S → u g x ∈ S)
    {x} (hx : x ∈ S) (hx2 : (2:ℕ) • x = 0) (hx0 : x ≠ 0) :
    ∃ y ∈ S, (2:ℕ) • y = 0 ∧ y ≠ 0 ∧ y ∈ fixed u := by
  classical
  let := Fintype.ofFinite G
  suffices ∀ s : Finset G, ∃ y ∈ S, (2:ℕ) • y = 0 ∧ y ≠ 0 ∧ ∀ g ∈ s, u g y = y by
    simpa only [mem_fixed, Finset.mem_univ, forall_true_left] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,hx2,hx0, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨y,hy,h2,h0,h⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases hg : u g y = y
    · exact ⟨y,hy,h2,h0,hg,h⟩
    refine ⟨u g y + y, S.add_mem (stable _ hy) hy, ?_, ?_, ?_, ?_⟩
    · rw [smul_add, ← map_nsmul, h2, map_zero, add_zero]
    · rw [← h2, two_smul]
      exact fun e => hg (add_right_cancel e)
    · rw [map_add, a.sq, add_comm]
    · intro k hk
      rw [map_add, a.comm, h k hk]

lemma injective [Finite G] (a : Acts u) (hf : Intertwines u v f)
    (two : ∀ x : M, (2:ℕ) • x = 0) (h : ∀ x ∈ fixed u, f x = 0 → x = 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hn
  have stable g {y} (hy : f y = 0) : f (u g y) = 0 := by rw [hf, hy, map_zero]
  obtain ⟨y,hy,-,h0,hf⟩ := a.reach f.ker stable hx (two x) hn
  exact h0 (h _ hf hy)

end Acts

variable [Fintype G] (u)

/-- Integral sweep with signs. -/
def sweep (χ : Char G) : M →+ M :=
  ∑ g, (χ g : ℤ) • u g

lemma sweep_apply (χ : Char G) (x : M) : sweep u χ x = ∑ g, (χ g : ℤ) • u g x := by
  simp [sweep]

lemma sweep_one (x : M) : sweep u 1 x = ∑ g, u g x := by simp [sweep_apply]

variable {u}

lemma Intertwines.sweep (hf : Intertwines u v f) (χ : Char G) (x : M) :
    f (sweep u χ x) = sweep v χ (f x) := by
  unfold Intertwines at hf
  simp [sweep_apply, hf]

lemma sweep_eq_one (χ : Char G) {x : M} (hx : (2:ℕ) • x = 0) :
    sweep u χ x = sweep u 1 x := by
  rw [sweep_one, sweep_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rcases Int.units_eq_one_or (χ g) with e | e
  · simp [e]
  · simp [e, neg_eq_iff_add_eq_zero, ← map_nsmul, ← two_smul ℕ, hx]

lemma sweep_eigen [DecidableEq (Char G)] (χ) {ψ} {x : M} (hx : x ∈ eigen u ψ) :
    sweep u χ x = if χ = ψ then Nat.card G • x else 0 := by
  rw [mem_eigen] at hx
  simp_rw [sweep_apply, hx, ← mul_smul]
  rw [← Finset.sum_smul, sum_sign_mul]
  split <;> simp

lemma sweep_sum {Q : Char G → M} (h : ∀ χ, Q χ ∈ eigen u χ) (χ) :
    sweep u χ (∑ ψ, Q ψ) = Nat.card G • Q χ := by
  classical
  rw [map_sum]
  simp_rw [fun ψ => sweep_eigen χ (h ψ)]
  simp

lemma Acts.sweep_mem (a : Acts u) (χ) (x) :
    sweep u χ x ∈ eigen u χ := by
  intro g
  rw [sweep_apply, map_sum, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change _ = (χ g : ℤ) • (χ (g*h) : ℤ) • u (g*h) x
  rw [map_mul, Units.val_mul, ← mul_smul, ← mul_assoc, sign_sq, one_mul, a.mul, map_zsmul]

lemma Acts.sum_sweep (a : Acts u) (x) :
    ∑ χ : Char G, sweep u χ x = Nat.card G • x := by
  classical
  simp_rw [sweep_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, a.binary.sum_char]
  simp [ite_smul, a.one]

lemma Acts.card_mem_E (a : Acts u) (x) :
    Nat.card G • x ∈ E u := by
  rw [← a.sum_sweep]
  exact AddSubgroup.sum_mem _ fun χ _ => eigen_le_E χ (a.sweep_mem χ x)

section axes

variable {Q : Char G → M}

omit [Fintype G] in
lemma axes_mem (h : Axes u Q) (χ) : Q χ ∈ eigen u χ := by
  rw [← (h χ).1]
  exact AddSubgroup.mem_zmultiples _

omit [Fintype G] in
lemma axes_E (h : Axes u Q) : E u = AddSubgroup.closure (Set.range Q) := by
  refine le_antisymm (iSup_le fun χ => ?_) ((AddSubgroup.closure_le _).mpr ?_)
  · rw [← (h χ).1]
    exact AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure ⟨_, rfl⟩)
  · rintro _ ⟨χ,rfl⟩
    exact eigen_le_E χ (axes_mem h χ)

variable [IsAddTorsionFree M]

lemma independent_eigen {X : Char G → M} (h : ∀ χ, X χ ∈ eigen u χ)
    (hx : (∑ χ, X χ) = 0) (χ) : X χ = 0 := by
  have H := sweep_sum h χ
  rw [hx, map_zero] at H
  exact (smul_eq_zero.mp H.symm).resolve_left Nat.card_pos.ne'

lemma axes_li (h : Axes u Q) : LinearIndependent ℤ Q := by
  refine Fintype.linearIndependent_iff.mpr fun c hc χ => ?_
  have := independent_eigen (fun χ => AddSubgroup.zsmul_mem _ (axes_mem h χ) (c χ)) hc χ
  exact (smul_eq_zero.mp this).resolve_right (h χ).2

omit [Fintype G] in
lemma axes_primitive (h : Axes u Q) (χ) (x : M) : (2:ℕ) • x ≠ Q χ := by
  intro hx
  have h1 : x ∈ eigen u χ := by
    intro g
    apply smul_right_injective _ (by decide : (2:ℕ) ≠ 0)
    dsimp only
    rw [← map_nsmul, smul_comm (2:ℕ), hx]
    exact axes_mem h χ g
  rw [← (h χ).1] at h1
  obtain ⟨n, rfl⟩ := h1
  have he : (2 * n - 1) • Q χ = 0 := by rw [sub_smul, mul_smul]; simpa [two_smul, sub_eq_zero] using hx
  have := (smul_eq_zero.mp he).resolve_right (h χ).2
  omega

end axes


omit [Fintype G] in
/-- ℓ-orbit map as in the Selmer bound and one-place test. -/
def orbitMap (u : G → M →+ M) (l : M →+ N) : M →+ (G → N) where
  toFun x g := l (u g⁻¹ x)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

omit [Fintype G] in
lemma orbitMap_apply (l : M →+ N) (x g) :
    orbitMap u l x g = l (u g⁻¹ x) := rfl

omit [Fintype G] in
lemma Acts.orbitMap_intertwines (a : Acts u) (l : M →+ N) :
    Intertwines u (shift N) (orbitMap u l) := by
  intro g x
  ext h
  simp [orbitMap_apply, shift_apply, a.mul]

lemma Acts.orbitMap_injective (a : Acts u) (l : M →+ N)
    (two : ∀ x : M, (2:ℕ) • x = 0) (h : ∀ x ∈ fixed u, l x = 0 → x = 0) :
    Function.Injective (orbitMap u l) := by
  refine a.injective (a.orbitMap_intertwines l) two (fun x hx he => h _ hx ?_)
  simpa [orbitMap_apply, a.one] using congrFun he 1

end BSD.P8.VII

end OAI.NumberTheory.BirchSwinnertonDyer
