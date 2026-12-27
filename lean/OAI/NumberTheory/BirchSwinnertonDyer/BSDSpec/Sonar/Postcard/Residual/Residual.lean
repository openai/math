module

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.exteriorPower.Exterior
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Set.Card

/-!
# Test algebra: span reduction mod 2, support
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Postcard.Residual

variable {R G : Type} [Ring R] [Group G]

section

variable {H : Type} [AddCommGroup H] [Finite G] [Finite R]

/-- On a finite group the translates of nonempty support cover.
For support of a linear form we can use few translates. -/
lemma support (m : ℕ) (q : G →* R) (f : R →+ H) (h : ∃ x, f (q x) ≠ 0)
    (hr : Nat.card R ≤ 2^m) :
    Nat.card G ≤ m * ({x | f (q x) ≠ 0} : Set G).ncard := by
  classical
  obtain ⟨y,hy⟩ := h
  let cover (s : Set G) := ∀ x, ∃ a ∈ s, f (q (x*a)) ≠ 0
  obtain ⟨s,hs,min⟩ := (Set.toFinite {s | cover s}).exists_minimal (by
    exact ⟨Set.univ, fun x => ⟨x⁻¹*y, trivial, by rwa [mul_inv_cancel_left]⟩⟩)

  change cover s at hs
  let := Fintype.ofFinite s
  have few : Nat.card s ≤ m := by
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    rw [show 2 ^ Nat.card s = Nat.card (s → Bool) by simp]
    refine le_trans (Nat.card_le_card_of_injective
      (fun b : s → Bool => ∑ a : s, if b a then q a else 0) ?_) hr
    intro b c e
    funext a
    have nc : ¬ cover (s \ {a.val}) :=
      fun yes => (min yes Set.sdiff_subset a.property).2 rfl
    unfold cover at nc
    push Not at nc
    obtain ⟨x,hx⟩ := nc
    obtain ⟨v,hv,hf⟩ := hs x
    obtain rfl : v = a.val := by_contra fun ne => hf (hx _ ⟨hv,ne⟩)
    let read := f.comp (AddMonoidHom.mulLeft (q x))
    have recov (d : s → Bool) :
        read (∑ i : s, if d i then q i else 0) = if d a then f (q (x*a)) else 0 := by
      rw [map_sum, Finset.sum_eq_single a]
      · split
        · rw [map_mul]; rfl
        · exact map_zero _
      · intro i _ hi
        split
        · exact (congrArg f (map_mul q x i).symm).trans
            (hx _ ⟨i.property,fun h => hi (Subtype.ext h)⟩)
        · exact map_zero _
      · simp
    apply_fun read at e
    rw [recov, recov] at e
    revert e
    cases b a <;> cases c a <;> simp [-map_mul, hf, Ne.symm hf]
  refine le_trans ?_ (Nat.mul_le_mul_right _ few)
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  apply Nat.card_le_card_of_surjective (fun z => z.2.val * z.1.val⁻¹)
  intro x
  obtain ⟨a,ha,h⟩ := hs x
  exact ⟨(⟨a,ha⟩,⟨_,h⟩), mul_inv_cancel_right _ _⟩

end

section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def dbl (A : Type) [AddCommGroup A] : A →+ A := .id A + .id A

abbrev bits (A : Type) [AddCommGroup A] : ℕ := Nat.card (dbl A).ker

lemma bits_eq_index [Finite A] : bits A = (dbl A).range.index := by
  apply mul_right_cancel₀ (Nat.card_pos (α := (dbl A).range)).ne'
  rw [AddSubgroup.index_mul_card, ← AddSubgroup.index_ker]
  exact AddSubgroup.card_mul_index _

lemma bits_mono [Finite B] (i : A →+ B) (h : Function.Injective i) : bits A ≤ bits B := by
  exact Nat.card_le_card_of_injective
    (fun x : (dbl A).ker => (⟨i x, by
      have e : x.val + x.val = 0 := x.property
      change i x.val + i x.val = 0
      rw [← map_add, e, map_zero]⟩ : (dbl B).ker))
    (fun _ _ e => Subtype.ext (h (congrArg Subtype.val e)))

end

private def ideal (R : Type) [Ring R] : Ideal R := Ideal.span {2}

private lemma mem_ideal (x : R) : x ∈ ideal R ↔ ∃ y, y + y = x := by
  simp [ideal, Ideal.mem_span_singleton', mul_two]

private lemma ideal_eq :
    (ideal R).toAddSubgroup = (dbl R).range := by
  ext x
  exact mem_ideal x

private local instance : (ideal R).IsTwoSided := by
  constructor
  intro a b ha
  obtain ⟨x,rfl⟩ := (mem_ideal a).mp ha
  exact (mem_ideal _).mpr ⟨_, (add_mul ..).symm⟩

omit [Group G] in
/-- Multiply a form by a power of two so on the group it is
nonzero but killed by two. -/
private lemma scale {h : ℕ} (f : G → ZMod (2^h)) (hne : ∃ x, f x ≠ 0) :
    ∃ c : ZMod (2^h), (∃ x, c * f x ≠ 0) ∧ ∀ x, 2 * (c * f x) = 0 := by
  classical
  have kill : ∃ n : ℕ, ∀ x, 2^n * f x = 0 := by
    refine ⟨h, fun x => ?_⟩
    have : (2 : ZMod (2^h))^h = 0 := by exact_mod_cast ZMod.natCast_self (2^h)
    rw [this, zero_mul]
  have hk := Nat.find_spec kill
  cases e : Nat.find kill with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    exact (hx (by simpa [e] using hk x)).elim
  | succ n =>
    refine ⟨2^n, not_forall.mp (Nat.find_min kill (by rw [e]; exact Nat.lt_succ_self n)), ?_⟩
    intro x
    rw [← mul_assoc, ← pow_succ', ← e]
    exact hk x

/-- If a linear form reads nonzero somewhere on the group,
a scalar multiple, still nonzero, reads on a small residual ring.
Bound: number of elements killed by two in the ambient. -/
lemma compress [Finite R] {h : ℕ} (p : G →* R) (t : R →+ ZMod (2^h))
    (hne : ∃ x, t (p x) ≠ 0) :
    ∃ (S : Type) (_ : Ring S) (_ : Finite S) (q : G →* S) (f : S →+ ZMod (2^h)) (c : ZMod (2^h)),
      Nat.card S ≤ bits R ∧ (∃ x, f (q x) ≠ 0) ∧ ∀ x, f (q x) = c * t (p x) := by
  obtain ⟨c,hc,kill⟩ := scale _ hne
  let B := Subring.closure (MonoidHom.mrange p : Set R)
  let i : B →+ R := B.toAddSubgroup.subtype
  let S := B ⧸ ideal B
  let π := Ideal.Quotient.mk (ideal B)
  let q := π.toMonoidHom.comp (p.codRestrict B (fun x => Subring.subset_closure ⟨x,rfl⟩))
  let u := (AddMonoidHom.mulLeft c).comp t
  have hu : (ideal B).toAddSubgroup ≤ (u.comp i).ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := (mem_ideal x).mp hx
    have le : AddSubgroup.closure (MonoidHom.mrange p : Set R) ≤
        ((dbl _).comp u).ker := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨g,rfl⟩
      change u (p g) + u (p g) = 0
      rw [← two_mul]
      exact kill g
    have hy := Subring.mem_closure_iff.mp y.property
    rw [Submonoid.closure_eq] at hy
    rw [AddMonoidHom.mem_ker, map_add]
    exact le hy
  let f : S →+ ZMod (2^h) := QuotientAddGroup.lift _ _ hu
  have : Finite S := Finite.of_surjective π Ideal.Quotient.mk_surjective
  refine ⟨S, inferInstance, inferInstance, q, f, c, ?_, hc, fun _ => rfl⟩
  change (ideal B).toAddSubgroup.index ≤ _
  rw [ideal_eq, ← bits_eq_index]
  exact bits_mono i Subtype.val_injective

lemma bits_fun (I : Type) [Finite I] (h : ℕ) :
    bits (I → ZMod (2^h)) ≤ 2^Nat.card I := by
  let Z := ZMod (2^h)
  have rep (x : Z) : ∃ (b : Fin 2) (y : Z), y + y = x - b.val := by
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    let b : Fin 2 := ⟨(a % 2).toNat, by omega⟩
    refine ⟨b,(↑(a/2 : ℤ) : Z), ?_⟩
    rw [← Int.cast_add, show (↑b.val:Z) = (↑(b.val:ℤ) : Z) by rw [Int.cast_natCast],
      ← Int.cast_sub]
    exact congrArg _ (by dsimp [b]; omega)
  rw [bits_eq_index, show 2 ^ (Nat.card I) = Nat.card (I → Fin 2) by rw [Nat.card_fun, Nat.card_fin]]
  apply Nat.card_le_card_of_surjective
    (fun b : I → Fin 2 =>
      (↑(fun i => ((b i).val : Z)) : (I → Z) ⧸ (dbl _).range))
  intro x
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  choose b y hy using fun i => rep (x i)
  refine ⟨b,Eq.symm (QuotientAddGroup.eq_iff_sub_mem.mpr ?_)⟩
  exact ⟨y,funext hy⟩

end BSDSpec.Sonar.Postcard.Residual

/-! ## Full exterior representation and determinant test -/

namespace BSDSpec.Sonar.Postcard.Residual

abbrev Label (n k : ℕ) := (Set.powersetCard (Fin n) k : Type)

abbrev Block (R : Type) (n : ℕ) :=
  ∀ k : Fin (n+1), Matrix (Label n k) (Label n k) R

variable {R : Type} [CommRing R] {n : ℕ}

/-- Act on the full exterior algebra, writing out the blocks. -/
def wedge : Matrix (Fin n) (Fin n) R →* Block R n where
  toFun A k :=
    let b := (Pi.basisFun R (Fin n)).exteriorPower k
    LinearMap.toMatrix b b (exteriorPower.map k (Matrix.toLin' A))
  map_one' := by
    funext k
    dsimp only
    rw [Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
    rfl
  map_mul' A B := by
    funext k
    dsimp only
    rw [Matrix.toLin'_mul, exteriorPower.map_comp]
    exact LinearMap.toMatrix_comp _ ((Pi.basisFun R (Fin n)).exteriorPower k) _ _ _

/-- Alternating trace. -/
def probe : Block R n →+ R where
  toFun X := ∑ k, (-1 : R) ^ (k : Fin (n+1)).val * (X k).trace
  map_zero' := by simp
  map_add' := by simp [mul_add, Finset.sum_add_distrib]

lemma probe_wedge [Nontrivial R] (A : Matrix (Fin n) (Fin n) R) :
    probe (wedge A) = (1 - A).det := by
  rw [← map_one (Matrix.scalar (Fin n)), ← Matrix.eval_charpoly, Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← Finset.sum_range_reflect, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
  change ∑ k, (-1 : R)^(k : Fin (n+1)).val * (wedge A k).trace = _
  refine Finset.sum_congr rfl fun k _ => ?_
  have eq : Module.finrank R (Fin n → R) = n := by simp
  have h := exteriorPower.charpoly_coeff_eq_trace (Matrix.toLin' A) k
    (by rw [eq]; exact Nat.lt_succ_iff.mp k.isLt)
  rw [eq, Matrix.charpoly_toLin', LinearMap.trace_eq_matrix_trace R
    ((Pi.basisFun R (Fin n)).exteriorPower k)] at h
  exact h.symm

abbrev Position (n : ℕ) := Σ k : Fin (n+1), Label n k × Label n k

lemma card_position : Nat.card (Position n) ≤ (2^n)^2 := by
  let f : Position n → Finset (Fin n) × Finset (Fin n) :=
    fun p => (p.2.1.val, p.2.2.val)
  rw [sq, show (2:ℕ)^n = Nat.card (Finset (Fin n)) by
    simp [Nat.card_eq_fintype_card], ← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨k,a,b⟩ ⟨l,c,d⟩ h
  obtain ⟨ac,bd⟩ := Prod.mk.inj h
  obtain rfl : k = l := Fin.ext <| calc
    k.val = a.val.card := (show a.val.card = k.val from a.property).symm
    _ = c.val.card := congrArg _ ac
    _ = l.val := c.property
  obtain rfl : a = c := Subtype.ext ac
  obtain rfl : b = d := Subtype.ext bd
  rfl

lemma bits_blocks (h g : ℕ) :
    bits (Block (ZMod (2^h)) (2*g) × Block (ZMod (2^h)) (2*g)) ≤ 2^(2*16^g) := by
  let B := Block (ZMod (2^h)) (2*g)
  let i : (B × B) →+ (Bool × Position (2*g) → ZMod (2^h)) := {
    toFun := fun z p => (if p.1 then z.1 else z.2) p.2.1 p.2.2.1 p.2.2.2
    map_zero' := by funext p; split <;> rfl
    map_add' := fun a b => by funext p; rw [Pi.add_apply]; split <;> rfl }
  have hi : Function.Injective i := by
    intro a b e
    apply Prod.ext
    · ext k s t
      exact congrFun e (true,⟨k,s,t⟩)
    · ext k s t
      exact congrFun e (false,⟨k,s,t⟩)
  refine (bits_mono i hi).trans ((bits_fun ..).trans (Nat.pow_le_pow_right (by decide) ?_))
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp]
  refine Nat.mul_le_mul_left _ (card_position.trans ?_)
  rw [pow_mul, ← pow_right_comm]
  exact le_rfl

/-- Failure of agreement somewhere ⇒ nonzero test on small ring. -/
lemma det_test {G : Type} [Group G] {h g : ℕ} (hh : 0 < h)
    (a b : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod (2^h)))
    (hne : ∃ x, (1 - a x).det ≠ (1 - b x).det) :
    ∃ (S : Type) (_ : Ring S) (_ : Finite S) (q : G →* S) (f : S →+ ZMod (2^h)) (c : ZMod (2^h)),
      Nat.card S ≤ 2^(2*16^g) ∧ (∃ x, f (q x) ≠ 0) ∧
      ∀ x, f (q x) = c * ((1 - a x).det - (1 - b x).det) := by
  have : Fact (1 < (2:ℕ)^h) := ⟨Nat.one_lt_pow hh.ne' (by decide)⟩
  let B := Block (ZMod (2^h)) (2*g)
  let p : G →* B × B := (wedge.comp a).prod (wedge.comp b)
  let t : (B × B) →+ ZMod (2^h) :=
    probe.comp (AddMonoidHom.fst ..) - probe.comp (AddMonoidHom.snd ..)
  have e (x) : t (p x) = (1 - a x).det - (1 - b x).det :=
    congrArg₂ _ (probe_wedge _) (probe_wedge _)
  obtain ⟨S,r,fin,q,f,c,size,some,read⟩ := compress p t (by simpa [e, sub_eq_zero])
  exact ⟨S,r,fin,q,f,c,size.trans (bits_blocks h g),some,fun x => by rw [read,e]⟩

end BSDSpec.Sonar.Postcard.Residual

end OAI.NumberTheory.BirchSwinnertonDyer
