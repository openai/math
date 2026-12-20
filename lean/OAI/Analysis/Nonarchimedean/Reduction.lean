module

public import OAI.Analysis.Nonarchimedean.UnitBall
public import Mathlib.Algebra.Field.IsField
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Reduction modulo a radius

For `r > 0`, `Reduction r A` is the quotient of the closed unit ball of
an ultrametric ring by the ideal of elements of norm less than `r`.
Contractions induce homomorphisms of reductions. Increasing the radius
gives a natural surjection `Reduction.weaken`.

At radius one this construction gives `ResidueRing A`. If `A` is a normed
field, every element of the unit ball with nonzero residue is a unit.
Consequently the residue ring is itself a field.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

variable {A : Type*} [SeminormedCommRing A] [IsUltrametricDist A] [NormOneLeOne A]
variable {B C : Type*}
  [SeminormedCommRing B] [IsUltrametricDist B] [NormOneLeOne B]
  [SeminormedCommRing C] [IsUltrametricDist C] [NormOneLeOne C]
variable {S : Type*} [Semiring S]

variable {r s t : ℝ}

/-- Ideal defining the `r`-reduction. For nonpositive `r`, we take the zero ideal. -/
def Reduction.ideal (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] : Ideal (UnitBall A) where
  carrier := {x | ‖x‖ < r ∨ x = 0}
  zero_mem' := Or.inr rfl
  add_mem' {x y} hx hy := by
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · exact Or.inl ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy))
      · rw [add_zero]
        exact Or.inl hx
    · simpa only [zero_add] using hy
  smul_mem' x y hy := by
    rcases hy with hy | rfl
    · exact Or.inl (((norm_mul_le x y).trans
        (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one)).trans_lt hy)
    · exact Or.inr (smul_zero _)

/--
The `r`-reduction, quotient of `UnitBall A` by `Reduction.ideal r A`. Used for `0 < r`.
See `Reduction.mk`, `Reduction.lift`, `Reduction.mk_eq_mk`, `Reduction.induction_on`.
The implementation is not exposed, to avoid expensive unfolding in downstream code.
-/
@[no_expose] def Reduction (r : ℝ) (A : Type*) [SeminormedCommRing A] [IsUltrametricDist A]
    [NormOneLeOne A] := UnitBall A ⧸ Reduction.ideal r A

variable (A) in
/-- Ordinary reduction. -/
abbrev ResidueRing := Reduction 1 A

namespace Reduction

@[no_expose] instance : CommRing (Reduction r A) :=
  inferInstanceAs (CommRing (UnitBall A ⧸ ideal r A))

theorem mem_ideal' {x : UnitBall A} :
    x ∈ ideal r A ↔ ‖x‖ < r ∨ x = 0 := Iff.rfl

theorem mem_ideal (hr : 0 < r) {x : UnitBall A} : x ∈ ideal r A ↔ ‖x‖ < r :=
  mem_ideal'.trans <| or_iff_left_of_imp (by rintro rfl; simpa using hr)

/-- Quotient map. -/
@[no_expose] def mk (r : ℝ) : UnitBall A →+* Reduction r A :=
  Ideal.Quotient.mk (ideal r A)

theorem mk_surjective : Function.Surjective (mk (A := A) r) :=
  Ideal.Quotient.mk_surjective

theorem mk_eq_zero_iff_mem {x : UnitBall A} : mk r x = 0 ↔ x ∈ ideal r A :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_zero' {x : UnitBall A} :
    mk r x = 0 ↔ ‖x‖ < r ∨ x = 0 := mk_eq_zero_iff_mem.trans mem_ideal'

theorem mk_eq_zero (hr : 0 < r) {x : UnitBall A} :
    mk r x = 0 ↔ ‖x‖ < r := mk_eq_zero_iff_mem.trans (mem_ideal hr)

theorem mk_eq_mk' {x y : UnitBall A} :
    mk r x = mk r y ↔ ‖x - y‖ < r ∨ x = y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero', sub_eq_zero]

theorem mk_eq_mk (hr : 0 < r) {x y : UnitBall A} :
    mk r x = mk r y ↔ ‖x - y‖ < r := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero hr]

theorem mk_eq_zero_of_lt {x : UnitBall A} (h : ‖x‖ < r) :
    mk r x = 0 := mk_eq_zero'.mpr (Or.inl h)

theorem mk_eq_mk_of_lt {x y : UnitBall A} (h : ‖x - y‖ < r) :
    mk r x = mk r y := mk_eq_mk'.mpr (Or.inl h)

@[elab_as_elim]
theorem induction_on {P : Reduction r A → Prop} (x : Reduction r A)
    (mk : ∀ a, P (mk r a)) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact mk a

theorem forall_mk {P : Reduction r A → Prop} : (∀ x, P x) ↔ ∀ a, P (mk r a) :=
  mk_surjective.forall

/-- Lift a ring homomorphism to the quotient. -/
@[no_expose] def lift (r : ℝ) (f : UnitBall A →+* S) (h : ∀ x, ‖x‖ < r → f x = 0) :
    Reduction r A →+* S :=
  Ideal.Quotient.lift (ideal r A) f fun x hx =>
    (mem_ideal'.mp hx).elim (h x) (by rintro rfl; exact map_zero _)

@[simp] theorem lift_mk (f : UnitBall A →+* S) (h) (x) :
    lift r f h (mk r x) = f x :=
  Ideal.Quotient.lift_mk _ _ _

@[simp] theorem lift_comp_mk (f : UnitBall A →+* S) (h) :
    (lift r f h).comp (mk r) = f :=
  RingHom.ext (lift_mk f h)

/-- Extensionality by precomposition with `mk`. -/
theorem hom_ext {f g : Reduction r A →+* S} (h : f.comp (mk r) = g.comp (mk r)) : f = g :=
  RingHom.ext <| forall_mk.mpr (DFunLike.congr_fun h)

theorem ext {f g : Reduction r A →+* S} (h : ∀ x, f (mk r x) = g (mk r x)) : f = g :=
  RingHom.ext <| forall_mk.mpr h

/-- Functoriality of reduction. -/
@[no_expose] def map (r : ℝ) (f : A →+*₁ B) : Reduction r A →+* Reduction r B :=
  lift r ((mk r).comp (UnitBall.map f)) fun x hx =>
    mk_eq_zero_of_lt ((UnitBall.norm_map_le f x).trans_lt hx)

@[simp] theorem map_mk (f : A →+*₁ B) (x) :
    map r f (mk r x) = mk r (UnitBall.map f x) :=
  lift_mk _ _ _

theorem map_comp_mk (f : A →+*₁ B) :
    (map r f).comp (mk r) = (mk r).comp (UnitBall.map f) :=
  RingHom.ext (map_mk f)

@[simp] theorem map_id : map r (ContractiveHom.id A) = RingHom.id _ :=
  ext fun _ => by rw [map_mk, UnitBall.map_id]; rfl

theorem map_comp (r : ℝ) (f : B →+*₁ C) (g : A →+*₁ B) :
    map r (f.comp g) = (map r f).comp (map r g) :=
  ext fun _ => by rw [RingHom.comp_apply, map_mk, map_mk, map_mk, UnitBall.map_comp]; rfl

theorem map_eq_iff (hr : 0 < r) {f g : A →+*₁ B} :
    map r f = map r g ↔ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ < r := by
  have iff (x : UnitBall A) :
      map r f (mk r x) = map r g (mk r x) ↔ ‖f x - g x‖ < r := by
    rw [map_mk, map_mk]
    exact mk_eq_mk hr
  exact ⟨fun h x hx => (iff ⟨x, hx⟩).mp (by rw [h]),
    fun h => ext fun x => (iff x).mpr (h _ x.norm_le)⟩

/-- Transition map between reductions. -/
@[no_expose] def weaken (h : r ≤ s) : Reduction r A →+* Reduction s A :=
  lift r (mk s) fun _ hx => mk_eq_zero_of_lt (hx.trans_le h)

@[simp] theorem weaken_mk (h : r ≤ s) (x : UnitBall A) :
    weaken h (mk r x) = mk s x :=
  lift_mk _ _ _

@[simp] theorem weaken_comp_mk (h : r ≤ s) :
    (weaken h).comp (mk r) = mk (A := A) s :=
  RingHom.ext (weaken_mk h)

@[simp] theorem weaken_refl : weaken (A := A) (le_refl r) = RingHom.id _ :=
  ext (weaken_mk _)

@[simp] theorem weaken_comp_weaken (h : s ≤ t) (h' : r ≤ s) :
    (weaken h).comp (weaken h') = weaken (A := A) (h'.trans h) := by
  apply ext
  simp

@[simp] theorem weaken_weaken (h : s ≤ t) (h' : r ≤ s) (x : Reduction r A) :
    weaken h (weaken h' x) = weaken (h'.trans h) x :=
  DFunLike.congr_fun (weaken_comp_weaken h h') x

theorem weaken_surjective (h : r ≤ s) : Function.Surjective (weaken (A := A) h) := by
  rintro x
  obtain ⟨x, rfl⟩ := mk_surjective x
  exact ⟨_, weaken_mk h x⟩

theorem weaken_comp_map (h : r ≤ s) (f : A →+*₁ B) :
    (weaken h).comp (map r f) = (map s f).comp (weaken h) := by
  apply ext
  simp

theorem weaken_map (h : r ≤ s) (f : A →+*₁ B) (x : Reduction r A) :
    weaken h (map r f x) = map s f (weaken h x) :=
  DFunLike.congr_fun (weaken_comp_map h f) x

theorem map_eq_mono (h : r ≤ s) {f g : A →+*₁ B} (hfg : map r f = map r g) :
    map s f = map s g := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := weaken_surjective h x
  rw [← weaken_map, ← weaken_map, hfg]

theorem map_injective (hr : 0 < r) {f : A →+*₁ B} (hf : Isometry f) :
    Function.Injective (map r f) := by
  intro x y
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  rw [map_mk, map_mk, mk_eq_mk hr, mk_eq_mk hr,
    UnitBall.norm_eq, UnitBall.coe_sub, UnitBall.coe_map, UnitBall.coe_map, ← dist_eq_norm_sub, hf.dist_eq]
  rw [dist_eq_norm_sub]
  exact id

theorem map_surjective {f : A →+*₁ B} (hf : Function.Surjective (UnitBall.map f)) :
    Function.Surjective (map r f) := by
  intro y
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨_, map_mk f x⟩

theorem map_bijective (hr : 0 < r) {f : A →+*₁ B} (hf : Isometry f)
    (hd : DenseRange f) : Function.Bijective (map r f) := by
  refine ⟨map_injective hr hf, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := mk_surjective y
  obtain ⟨x, hx⟩ := hd.exists_dist_lt (y : B) (lt_min hr one_pos)
  rw [dist_comm, dist_eq_norm_sub, lt_min_iff] at hx
  have hx' : ‖x‖ ≤ 1 := by
    rw [← (AddMonoidHomClass.isometry_iff_norm f).mp hf]
    exact le_trans (by rw [sub_add_cancel]) <|
      (IsUltrametricDist.norm_add_le_max (f x - y) (y : B)).trans (max_le hx.2.le y.norm_le)
  exact ⟨mk r ⟨x, hx'⟩, (map_mk _ _).trans (mk_eq_mk_of_lt hx.1)⟩

/-- Functoriality of reduction for equivalences. -/
def mapEquiv (r : ℝ) (e : A ≃+*₁ B) : Reduction r A ≃+* Reduction r B where
  __ := map r e.hom
  invFun := map r e.symm.hom
  left_inv := by
    change ∀ x, ((map r e.symm.hom).comp (map r e.hom)) x = x
    rw [← map_comp, e.symm_comp_self, map_id]
    intro; rfl
  right_inv := by
    change ∀ x, ((map r e.hom).comp (map r e.symm.hom)) x = x
    rw [← map_comp, e.self_comp_symm, map_id]
    intro; rfl

@[simp] theorem mapEquiv_apply (e : A ≃+*₁ B) (x) :
    mapEquiv r e x = map r e.hom x := rfl

@[simp] theorem mapEquiv_symm (e : A ≃+*₁ B) :
    (mapEquiv r e).symm = mapEquiv r e.symm := rfl

theorem subsingleton (h : 1 < r) : Subsingleton (Reduction r A) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := mk_surjective x
  obtain ⟨y, rfl⟩ := mk_surjective y
  exact mk_eq_mk_of_lt ((x - y).norm_le_one.trans_lt h)

theorem nontrivial [NormOneClass A] (h : r ≤ 1) : Nontrivial (Reduction r A) := by
  refine ⟨mk r 1, 0, fun e => ?_⟩
  rcases mk_eq_zero'.mp e with h' | h'
  · exact h.not_gt (by rwa [norm_one] at h')
  · have : (1 : ℝ) = 0 := by simpa using congrArg norm h'
    exact one_ne_zero this

end Reduction

namespace ResidueRing

/-- Quotient map for the ordinary reduction. Abbreviation for `Reduction.mk 1`. -/
abbrev mk : UnitBall A →+* ResidueRing A := Reduction.mk 1

/-- Functoriality of ordinary reduction. -/
abbrev map (f : A →+*₁ B) : ResidueRing A →+* ResidueRing B := Reduction.map 1 f

theorem mk_surjective : Function.Surjective (mk (A := A)) :=
  Reduction.mk_surjective

theorem mk_eq_zero {x : UnitBall A} : mk x = 0 ↔ ‖x‖ < 1 :=
  Reduction.mk_eq_zero one_pos

theorem mk_ne_zero {x : UnitBall A} : mk x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, mk_eq_zero, not_lt]
  exact ⟨fun h => x.norm_le_one.antisymm h, Eq.ge⟩

theorem mk_eq_mk {x y : UnitBall A} : mk x = mk y ↔ ‖x - y‖ < 1 :=
  Reduction.mk_eq_mk one_pos

theorem map_eq_iff {f g : A →+*₁ B} :
    map f = map g ↔ ∀ x, ‖x‖ ≤ 1 → ‖f x - g x‖ < 1 :=
  Reduction.map_eq_iff one_pos

instance [NormOneClass A] : Nontrivial (ResidueRing A) :=
  Reduction.nontrivial le_rfl

end ResidueRing

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem ResidueRing.isField : IsField (ResidueRing K) where
  exists_pair_ne := exists_pair_ne _
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
    exact isUnit_iff_exists_inv.mp ((UnitBall.isUnit_iff.mpr (ResidueRing.mk_ne_zero.mp ha)).map ResidueRing.mk)

instance : Field (ResidueRing K) := fast_instance% ResidueRing.isField.toField

end Field

variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  {p : ℕ} [CharP R p]

scoped instance (priority := 500) residueRingCharP [Nontrivial (ResidueRing R)] [Fact p.Prime] :
    CharP (ResidueRing R) p := by
  apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
  rw [← map_natCast ResidueRing.mk, CharP.cast_eq_zero, map_zero]

end OAI.Analysis.Nonarchimedean
