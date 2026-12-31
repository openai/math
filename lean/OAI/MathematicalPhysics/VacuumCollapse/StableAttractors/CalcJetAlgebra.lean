module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Jet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import Mathlib.RingTheory.Derivation.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Algebra of formal jets

* Shuffle multiplication, commutative ring and algebra structure
* Invertibility iff constant term invertible
* Prolongation along commuting derivations
* Substitution (ignoring constants in inner jets); construction via
  prolongation on the double jet algebra
* Compatibility (`Jet.Matches`) with pointwise jets of functions, up
  to any finite differentiability order

The algebraic constructions do not require rational coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Jet

variable {ι R S : Type}

instance [Zero R] : Zero (Jet ι R) := ⟨⟨fun _ => 0, fun _ => rfl⟩⟩

instance [Add R] : Add (Jet ι R) where
  add f g := ⟨fun w => f.coeff w + g.coeff w, fun h => by rw [f.perm h, g.perm h]⟩

instance [Neg R] : Neg (Jet ι R) := ⟨map (-·)⟩

instance [Sub R] : Sub (Jet ι R) where
  sub f g := ⟨fun w => f.coeff w - g.coeff w, fun h => by rw [f.perm h, g.perm h]⟩

instance [SMul S R] : SMul S (Jet ι R) := ⟨fun s => map (s • ·)⟩

@[simp] theorem coeff_zero [Zero R] (w : List ι) : (0 : Jet ι R).coeff w = 0 := rfl

@[simp] theorem coeff_add [Add R] (f g : Jet ι R) (w : List ι) :
    (f + g).coeff w = f.coeff w + g.coeff w := rfl

@[simp] theorem coeff_neg [Neg R] (f : Jet ι R) (w : List ι) :
    (-f).coeff w = -f.coeff w := rfl

@[simp] theorem coeff_sub [Sub R] (f g : Jet ι R) (w : List ι) :
    (f - g).coeff w = f.coeff w - g.coeff w := rfl

@[simp] theorem coeff_smul [SMul S R] (s : S) (f : Jet ι R) (w : List ι) :
    (s • f).coeff w = s • f.coeff w := rfl

theorem coeff_injective : Function.Injective (coeff : Jet ι R → _) :=
  fun _ _ h => ext (congrFun h)

instance [AddCommGroup R] : AddCommGroup (Jet ι R) :=
  Function.Injective.addCommGroup coeff coeff_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [AddCommGroup R] [Semiring S] [Module S R] : Module S (Jet ι R) :=
  Function.Injective.module S ⟨⟨coeff, rfl⟩, fun _ _ => rfl⟩ coeff_injective (fun _ _ => rfl)

def coeffAdd [AddCommGroup R] (w : List ι) : Jet ι R →+ R where
  toFun f := f.coeff w
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coeff_sum [AddCommGroup R] {κ : Type*} (s : Finset κ) (f : κ → Jet ι R)
    (w : List ι) : (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w :=
  map_sum (coeffAdd w) _ _

theorem diff_comm (i j : ι) (f : Jet ι R) : (f.diff i).diff j = (f.diff j).diff i := by
  ext w
  simp only [coeff_diff, List.append_assoc, List.cons_append, List.nil_append]
  exact f.perm ((List.Perm.swap ..).append_left _)

@[simp] theorem diff_zero [Zero R] (i : ι) : diff i (0 : Jet ι R) = 0 := rfl
@[simp] theorem diff_add [Add R] (i : ι) (f g : Jet ι R) :
    (f + g).diff i = f.diff i + g.diff i := rfl
@[simp] theorem diff_neg [Neg R] (i : ι) (f : Jet ι R) : (-f).diff i = -f.diff i := rfl
@[simp] theorem diff_sub [Sub R] (i : ι) (f g : Jet ι R) :
    (f - g).diff i = f.diff i - g.diff i := rfl
@[simp] theorem diff_smul [SMul S R] (i : ι) (s : S) (f : Jet ι R) :
    (s • f).diff i = s • f.diff i := rfl
@[simp] theorem diff_sum [AddCommGroup R] (i : ι) {κ : Type*} (s : Finset κ)
    (f : κ → Jet ι R) : (∑ j ∈ s, f j).diff i = ∑ j ∈ s, (f j).diff i := by
  ext; simp

theorem coeff_snoc (f : Jet ι R) (w : List ι) (i : ι) :
    f.coeff (w ++ [i]) = (f.diff i).coeff w := rfl

theorem perm_snoc_induction {P : List ι → List ι → Prop}
    (nil : P [] [])
    (snoc : ∀ u v i, P u v → P (u ++ [i]) (v ++ [i]))
    (swap : ∀ w i j, P (w ++ [i] ++ [j]) (w ++ [j] ++ [i]))
    (trans : ∀ u v w, P u v → P v w → P u w)
    {u v} (h : u.Perm v) : P u v := by
  have aux {u v : List ι} (h : u.Perm v) : P u.reverse v.reverse := by
    induction h with
    | nil => exact nil
    | cons _ _ ih =>
      rw [List.reverse_cons, List.reverse_cons]
      exact snoc _ _ _ ih
    | swap =>
      simp only [List.reverse_cons]
      exact swap ..
    | trans _ _ h h' => exact trans _ _ _ h h'
  simpa using aux (show u.reverse.Perm v.reverse by simpa)

def const [Zero R] (r : R) : Jet ι R where
  coeff
    | [] => r
    | _ :: _ => 0
  perm {u v} h := by cases u <;> cases v <;> simp_all

@[simp] theorem coeff_const_nil [Zero R] (r : R) :
    (const r : Jet ι R).coeff [] = r := rfl

theorem coeff_const_ne [Zero R] (r : R) {w : List ι} (hw : w ≠ []) :
    (const r).coeff w = 0 := by cases w <;> [contradiction; rfl]

@[simp] theorem diff_const [Zero R] (i : ι) (r : R) : diff i (const r) = 0 :=
  ext fun w => coeff_const_ne _ (show w ++ [i] ≠ [] by simp)

variable [CommRing R]

def mulCoeff (f g : Jet ι R) (w : List ι) : R :=
  ((splits w).map fun p => f.coeff p.1 * g.coeff p.2).sum

theorem mulCoeff_snoc (f g : Jet ι R) (w : List ι) (i : ι) :
    mulCoeff f g (w ++ [i]) = mulCoeff (f.diff i) g w + mulCoeff f (g.diff i) w := by
  simp [mulCoeff, splits_snoc, Function.comp_def]

theorem mulCoeff_perm {u v : List ι} (h : u.Perm v) :
    ∀ (f g : Jet ι R), mulCoeff f g u = mulCoeff f g v := by
  refine perm_snoc_induction (P := fun u v =>
    ∀ (f g : Jet ι R), mulCoeff f g u = mulCoeff f g v) ?_ ?_ ?_ ?_ h
  · exact fun _ _ => rfl
  · intro u v i ih f g
    rw [mulCoeff_snoc, mulCoeff_snoc, ih, ih]
  · intro w i j f g
    simp only [mulCoeff_snoc]
    rw [diff_comm j i f, diff_comm j i g]
    exact add_add_add_comm ..
  · exact fun _ _ _ h h' f g => (h f g).trans (h' f g)

instance : Mul (Jet ι R) where
  mul f g := ⟨mulCoeff f g, fun h => mulCoeff_perm h f g⟩

instance : One (Jet ι R) := ⟨const 1⟩

theorem diff_mul (i : ι) (f g : Jet ι R) :
    (f * g).diff i = f.diff i * g + f * g.diff i :=
  ext fun _ => mulCoeff_snoc ..

@[simp] theorem diff_one (i : ι) : diff i (1 : Jet ι R) = 0 := diff_const ..

theorem coeff_mul (f g : Jet ι R) (w : List ι) :
    (f * g).coeff w = ((splits w).map fun p => f.coeff p.1 * g.coeff p.2).sum := rfl

@[simp] theorem coeff_mul_nil (f g : Jet ι R) :
    (f * g).coeff [] = f.coeff [] * g.coeff [] := by
  simp [coeff_mul, splits_nil]

@[simp] theorem coeff_one_nil : (1 : Jet ι R).coeff [] = 1 := rfl

theorem mul_comm' (f g : Jet ι R) : f * g = g * f := by
  ext w
  induction w using List.reverseRecOn generalizing f g with
  | nil => simp [mul_comm]
  | append_singleton w i ih =>
    rw [coeff_snoc, coeff_snoc, diff_mul, diff_mul, coeff_add, coeff_add,
      ih (f.diff i), ih f, add_comm]

theorem add_mul' (f g h : Jet ι R) : (f + g) * h = f*h + g*h := by
  ext w
  induction w using List.reverseRecOn generalizing f g h with
  | nil => simp [add_mul]
  | append_singleton w i ih =>
    rw [coeff_snoc, coeff_snoc, diff_mul, diff_add, coeff_add, ih, ih]
    simp only [diff_add, diff_mul, coeff_add]
    exact add_add_add_comm ..

theorem mul_add' (f g h : Jet ι R) : f * (g + h) = f*g + f*h := by
  rw [mul_comm', add_mul', mul_comm' g, mul_comm' h]

theorem zero_mul' (f : Jet ι R) : 0 * f = 0 := by
  simpa using (add_mul' 0 0 f).symm

theorem const_mul (r : R) (f : Jet ι R) : const r * f = r • f := by
  ext w
  induction w using List.reverseRecOn generalizing f with
  | nil => simp
  | append_singleton w i ih =>
    rw [coeff_snoc, coeff_snoc, diff_mul, diff_const, zero_mul', zero_add, ih, diff_smul]

theorem one_mul' (f : Jet ι R) : 1 * f = f :=
  (const_mul 1 f).trans (one_smul R f)

theorem const_zero : (const 0 : Jet ι R) = 0 :=
  ext fun w => by cases w <;> rfl

theorem const_add (r s : R) : (const (r+s) : Jet ι R) = const r + const s :=
  ext fun w => by cases w <;> [rfl; exact (zero_add _).symm]

theorem const_neg (r : R) : (const (-r) : Jet ι R) = -const r :=
  ext fun w => by cases w <;> [rfl; exact neg_zero.symm]

instance : CommRing (Jet ι R) where
  natCast n := const n
  intCast n := const n
  natCast_zero := by rw [Nat.cast_zero, const_zero]
  natCast_succ n := by rw [Nat.cast_succ, const_add]; rfl
  intCast_ofNat n := by rw [Int.cast_natCast]; rfl
  intCast_negSucc n := by rw [Int.cast_negSucc, const_neg]; rfl
  mul_comm := mul_comm'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero f := (mul_comm' f 0).trans (zero_mul' f)
  one_mul := one_mul'
  mul_one f := (mul_comm' f 1).trans (one_mul' f)
  mul_assoc f g h := by
    ext w
    induction w using List.reverseRecOn generalizing f g h with
    | nil => simp [mul_assoc]
    | append_singleton w i ih =>
      rw [coeff_snoc, coeff_snoc]
      simp only [diff_mul, add_mul', mul_add', coeff_add, ih, add_assoc]

def C : R →+* Jet ι R where
  toFun := const
  map_one' := rfl
  map_zero' := const_zero
  map_add' := const_add
  map_mul' r s := by
    rw [const_mul]
    ext w
    cases w with
    | nil => rfl
    | cons => exact (mul_zero r).symm

section Algebra
variable [CommSemiring S] [Algebra S R]

instance : Algebra S (Jet ι R) where
  algebraMap := C.comp (algebraMap S R)
  commutes' _ _ := mul_comm ..
  smul_def' s f := by
    change _ = const _ * _
    rw [const_mul]
    ext
    rw [coeff_smul, coeff_smul, Algebra.smul_def, smul_eq_mul]

theorem algebraMap_eq (s : S) :
    algebraMap S (Jet ι R) s = const (algebraMap S R s) := rfl

@[simp]
theorem diff_algebraMap (i : ι) (s : S) : diff i (algebraMap S (Jet ι R) s) = 0 :=
  diff_const ..

def eval₀ : Jet ι R →ₐ[S] R where
  toFun f := f.coeff []
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' := coeff_mul_nil
  commutes' _ := rfl

variable (S) in
def diffDerivation (i : ι) : Derivation S (Jet ι R) (Jet ι R) where
  toFun := diff i
  map_add' := diff_add i
  map_smul' s f := diff_smul i s f
  map_one_eq_zero' := diff_one i
  leibniz' f g := by
    change (f * g).diff i = f * g.diff i + g * f.diff i
    rw [diff_mul, add_comm, mul_comm _ g]

end Algebra

variable [CommRing S]

theorem map_const {φ : R → S} (h : φ 0 = 0) (r : R) :
    (const r : Jet ι R).map φ = const (φ r) :=
  ext fun w => by cases w <;> [rfl; exact h]

def mapRing (φ : R →+* S) : Jet ι R →+* Jet ι S where
  toFun := map φ
  map_one' := (map_const φ.map_zero 1).trans (congrArg const φ.map_one)
  map_zero' := ext fun _ => φ.map_zero
  map_add' _ _ := ext fun _ => φ.map_add _ _
  map_mul' f g := by
    ext w
    simp [coeff_mul, map_list_sum, Function.comp_def]

@[simp]
theorem coeff_mapRing (φ : R →+* S) (f : Jet ι R) (w : List ι) :
    (mapRing φ f).coeff w = φ (f.coeff w) := rfl

section
variable {T : Type} [CommSemiring T] [Algebra T R] [Algebra T S]

def mapAlg (φ : R →ₐ[T] S) : Jet ι R →ₐ[T] Jet ι S where
  __ := mapRing φ.toRingHom
  commutes' s :=
    (map_const φ.map_zero _).trans (congrArg const (φ.commutes s))

@[simp]
theorem coeff_mapAlg (φ : R →ₐ[T] S) (f : Jet ι R) (w : List ι) :
    (mapAlg φ f).coeff w = φ (f.coeff w) := rfl

def constAlg : R →ₐ[T] Jet ι R where
  __ := C
  commutes' _ := rfl

end

def EqTo (n : ℕ) (f g : Jet ι R) : Prop :=
  ∀ w : List ι, w.length ≤ n → f.coeff w = g.coeff w

namespace EqTo

variable {n : ℕ} {f f' g g' : Jet ι R}

section
omit [CommRing R]

@[refl] theorem refl (f : Jet ι R) : EqTo n f f := fun _ _ => rfl

@[symm] theorem symm (h : EqTo n f g) : EqTo n g f := fun w hw => (h w hw).symm

theorem trans (h : EqTo n f g) (k : EqTo n g f') : EqTo n f f' :=
  fun w hw => (h w hw).trans (k w hw)

theorem lower (h : EqTo n f g) {m : ℕ} (hm : m ≤ n) : EqTo m f g :=
  fun w hw => h w (hw.trans hm)

theorem zero_iff : EqTo 0 f g ↔ f.coeff [] = g.coeff [] := by simp [EqTo]

theorem diff (h : EqTo (n+1) f g) (i : ι) : EqTo n (f.diff i) (g.diff i) :=
  fun w hw => h (w ++ [i]) (by simpa)

end

theorem add (h : EqTo n f f') (k : EqTo n g g') : EqTo n (f+g) (f'+g') :=
  fun w hw => congrArg₂ (·+·) (h w hw) (k w hw)

theorem mul (h : EqTo n f f') (k : EqTo n g g') : EqTo n (f*g) (f'*g') := by
  intro w hw
  rw [coeff_mul, coeff_mul]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [← (splits_perm hp).length_eq, List.length_append] at hw
  exact congrArg₂ (·*·) (h _ (by omega)) (k _ (by omega))

theorem mul_succ (h : EqTo n f f') (k : g.coeff [] = 0) :
    EqTo (n+1) (f*g) (f'*g) := by
  intro w hw
  rw [coeff_mul, coeff_mul]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [← (splits_perm hp).length_eq, List.length_append] at hw
  by_cases he : p.2 = []
  · rw [he, k, mul_zero, mul_zero]
  · have := List.length_pos_iff.mpr he
    rw [h _ (by omega)]

end EqTo

omit [CommRing R] in
theorem complete (f : ℕ → Jet ι R) (h : ∀ n, EqTo n (f n) (f (n+1))) :
    ∃ g : Jet ι R, ∀ n, EqTo n g (f n) := by
  refine ⟨⟨fun w => (f w.length).coeff w, fun {u v} p => ?_⟩, fun n w hw => ?_⟩
  · rw [p.length_eq]
    exact (f _).perm p
  · induction n, hw using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (h n w hn)

private theorem geometric (f : Jet ι R) (h : f.coeff [] = 0) :
    ∃ g : Jet ι R, g = 1 + g*f := by
  let a : ℕ → Jet ι R := Nat.rec 1 fun _ x => 1 + x*f
  have ha (n : ℕ) : EqTo n (a n) (a (n+1)) := by
    induction n with
    | zero =>
      change EqTo 0 1 (1 + 1*f)
      simp [EqTo.zero_iff, h]
    | succ n ih => exact (EqTo.refl 1).add (ih.mul_succ h)
  obtain ⟨g, hg⟩ := complete a ha
  refine ⟨g, ext fun w => ?_⟩
  have : EqTo (w.length+1) (a (w.length+1)) (1 + g*f) :=
    (EqTo.refl 1).add ((hg w.length).symm.mul_succ h)
  exact (hg _).trans this w (Nat.le_succ _)

theorem isUnit_iff (f : Jet ι R) : IsUnit f ↔ IsUnit (f.coeff []) := by
  refine ⟨fun h => h.map (eval₀ (S := R)), fun h => ?_⟩
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨g, hg⟩ := geometric (1 - f * const r) (by simp [hr])
  refine isUnit_iff_exists_inv.mpr ⟨const r * g, ?_⟩
  rw [mul_sub, mul_one] at hg
  rw [← mul_assoc, mul_comm _ g]
  exact add_right_cancel (by rw [add_comm, sub_add_cancel, ← hg])

section Cofree

variable {T : Type} [CommSemiring T] [Algebra T R]
  (D : ι → Derivation T R R)
  (comm : ∀ i j r, D i (D j r) = D j (D i r))

def iterate (w : List ι) : R →ₗ[T] R :=
  w.foldr (fun i f => (D i).toLinearMap.comp f) LinearMap.id

theorem iterate_snoc (w : List ι) (i : ι) (r : R) :
    iterate D (w ++ [i]) r = iterate D w (D i r) := by
  induction w with
  | nil => rfl
  | cons j w ih => exact congrArg (D j) ih

include comm in
theorem iterate_perm {u v : List ι} (h : u.Perm v) (r : R) :
    iterate D u r = iterate D v r := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (D i) ih
  | swap => exact comm ..
  | trans _ _ h k => exact h.trans k

def prolongLin : R →ₗ[T] Jet ι R where
  toFun r := ⟨fun w => iterate D w r, fun h => iterate_perm D comm h r⟩
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_smul' _ _ := ext fun _ => map_smul _ _ _

theorem diff_prolongLin (i : ι) (r : R) :
    diff i (prolongLin D comm r) = prolongLin D comm (D i r) :=
  ext fun _ => iterate_snoc ..

@[simp] theorem coeff_prolongLin_nil (r : R) :
    (prolongLin D comm r).coeff [] = r := rfl

/-- Going from commuting derivations to formal jets. -/
def prolong : R →ₐ[T] Jet ι R := AlgHom.ofLinearMap (prolongLin D comm)
  (by
    ext w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton =>
      rw [coeff_snoc, coeff_snoc, diff_prolongLin]
      simp)
  (by
    intro r s
    ext w
    induction w using List.reverseRecOn generalizing r s with
    | nil => simp
    | append_singleton w i ih =>
      rw [coeff_snoc, coeff_snoc, diff_prolongLin, diff_mul, diff_prolongLin, diff_prolongLin]
      have : D i (r*s) = D i r * s + r * D i s := by
        rw [(D i).leibniz, smul_eq_mul, smul_eq_mul, mul_comm s, add_comm]
      rw [this, map_add, coeff_add, coeff_add, ih, ih])

theorem diff_prolong (i : ι) (r : R) :
    diff i (prolong D comm r) = prolong D comm (D i r) :=
  diff_prolongLin D comm i r

@[simp] theorem coeff_prolong_nil (r : R) :
    (prolong D comm r).coeff [] = r := rfl

end Cofree

section
variable {T : Type} [CommSemiring T] [Algebra T R]

/-- Applying a derivation coefficientwise. -/
def coeffDerivation (D : Derivation T R R) : Derivation T (Jet ι R) (Jet ι R) where
  toFun := map D
  map_add' _ _ := ext fun _ => map_add D _ _
  map_smul' _ _ := ext fun _ => D.map_smul_of_tower _ _
  map_one_eq_zero' := by
    change (const 1).map D = (0 : Jet ι R)
    rw [map_const (map_zero D), Derivation.map_one_eq_zero, const_zero]
  leibniz' f g := by
    change (f*g).map D = f * g.map D + g * f.map D
    rw [mul_comm g]
    ext w
    simp only [coeff_map, coeff_mul, coeff_add, map_list_sum, List.map_map,
      Function.comp_def, D.leibniz, smul_eq_mul]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun _ _ => ?_)
    rw [mul_comm (g.coeff _)]

end

section Substitution

variable {κ : Type} [Fintype κ] (g : κ → Jet ι R)

namespace Subst

/-- Derivations (indexed by `ι`) on double jets: inner variables indexed
by `ι`, outer variables indexed by `κ` and linked to the inner ones via `g`.
Use the chain rule. -/
def D (i : ι) : Derivation R (Jet κ (Jet ι R)) (Jet κ (Jet ι R)) :=
  coeffDerivation (diffDerivation R i) +
    ∑ j : κ, (const ((g j).diff i) : Jet κ (Jet ι R)) • diffDerivation R j

theorem D_apply (i : ι) (f : Jet κ (Jet ι R)) :
    D g i f = f.map (diff i) + ∑ j : κ, const ((g j).diff i) * f.diff j := by
  let ev : Derivation R (Jet κ (Jet ι R)) (Jet κ (Jet ι R)) →+ Jet κ (Jet ι R) :=
    ⟨⟨fun d => d f, rfl⟩, fun _ _ => rfl⟩
  change ev (D g i) = _
  rw [D, map_add, map_sum]
  rfl

theorem coeff_D (i : ι) (f : Jet κ (Jet ι R)) (w : List κ) :
    (D g i f).coeff w = (f.coeff w).diff i +
      ∑ j, (g j).diff i * f.coeff (w ++ [j]) := by
  rw [D_apply]
  simp [const_mul]

theorem comm (i k : ι) (f : Jet κ (Jet ι R)) : D g i (D g k f) = D g k (D g i f) := by
  apply Jet.ext
  intro w
  simp only [coeff_D, diff_add, diff_sum, diff_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, diff_comm k i]
  simp only [add_assoc, add_right_inj]
  rw [add_left_comm]
  refine congrArg (_ + ·) (congrArg (_ + ·) ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  have he : (w ++ [l] ++ [j]).Perm (w ++ [j] ++ [l]) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [mul_left_comm, f.perm he]

/-- Read off an ordinary jet in variables `ι` by taking these new derivatives
of the double jet, then evaluating at zero (both families of variables).
Multiplicative, commutes with differentiation: see `diff_out`. -/
def out : Jet κ (Jet ι R) →ₐ[R] Jet ι R :=
  (mapAlg (eval₀.comp eval₀)).comp (prolong (D g) (comm g))

theorem out_nil (f : Jet κ (Jet ι R)) :
    (out g f).coeff [] = (f.coeff []).coeff [] := rfl

theorem diff_out (i : ι) (f : Jet κ (Jet ι R)) :
    (out g f).diff i = out g (D g i f) :=
  congrArg (mapAlg (eval₀.comp eval₀)) (diff_prolong (D g) (comm g) i f)

theorem D_const (i : ι) (h : Jet ι R) : D g i (const h) = const (h.diff i) := by
  rw [D_apply, map_const (diff_zero i)]
  simp

theorem out_const (h : Jet ι R) : out g (const h) = h := by
  ext w
  induction w using List.reverseRecOn generalizing h with
  | nil => rfl
  | append_singleton w i ih =>
    rw [coeff_snoc, diff_out, D_const, ih, coeff_snoc]

theorem D_embed (i : ι) (f : Jet κ R) :
    D g i (f.map const) = ∑ j, const ((g j).diff i) * (f.diff j).map const := by
  rw [D_apply]
  have hz : ((f.map const).map (diff i)) = 0 := Jet.ext fun _ => diff_const ..
  rw [hz, zero_add]; rfl

end Subst

/-- Substitute `g` for formal variables of an outer jet. Ignores
the constant coefficients of `g`. -/
def subst : Jet κ R →ₐ[R] Jet ι R :=
  (Subst.out g).comp (mapAlg constAlg)

@[simp] theorem coeff_subst_nil (f : Jet κ R) :
    (subst g f).coeff [] = f.coeff [] := rfl

theorem diff_subst (f : Jet κ R) (i : ι) :
    (subst g f).diff i = ∑ j, (g j).diff i * subst g (f.diff j) := by
  change (Subst.out g (f.map const)).diff i = _
  rw [Subst.diff_out, Subst.D_embed, map_sum]
  simp only [map_mul, Subst.out_const]
  rfl

end Substitution

instance [Algebra S R] : IsScalarTower S R (Jet ι R) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end Jet

open Filter Topology

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι κ : Type} [Axes E ι]
  {k l : ℕ∞} {n : ℕ} {x : E} {f g : E → F} {j j' : Jet ι F}

open Classical in
/-- Formal jet at a point. A coefficient defaults to zero when we lack
ambient regularity to that order. -/
def jetAt (f : E → F) (x : E) : Jet ι F where
  coeff w := if CAt w.length f x then pds w f x else 0
  perm {u v} h := by
    rw [← h.length_eq]
    split
    · exact pds_perm h ‹_›
    · rfl

theorem CAt.matchesJet (hf : CAt k f x) : (jetAt f x).Matches k x f :=
  ⟨hf, fun _ hw => (ite_eq_left (hf.lower hw)).symm⟩

namespace Jet.Matches

theorem lower (hf : Matches k x j f) (h : l ≤ k) : Matches l x j f :=
  ⟨hf.reg.lower h, fun w hw => hf.eq w (hw.trans h)⟩

theorem congr (hf : Matches k x j f) (h : g =ᶠ[𝓝 x] f) : Matches k x j g :=
  ⟨hf.reg.congr h, fun w hw => (pds_congr w h).trans (hf.eq w hw)⟩

theorem val (hf : Matches k x j f) : f x = j.coeff [] := hf.eq [] (by simp)

theorem pd (hf : Matches k x j f) (i : ι) (h : l + 1 ≤ k) :
    Matches l x (j.diff i) (pd i f) := by
  refine ⟨hf.reg.pd i h, fun w hw => ?_⟩
  rw [coeff_diff, ← pds_snoc]
  exact hf.eq _ (by simpa using (add_le_add_left hw 1).trans h)

theorem add (hf : Matches k x j f) (hg : Matches k x j' g) :
    Matches k x (j+j') (fun y => f y + g y) := by
  refine ⟨hf.reg.add hg.reg, fun w hw => ?_⟩
  rw [pds_add w (hf.reg.lower hw) (hg.reg.lower hw), hf.eq w hw, hg.eq w hw, coeff_add]

theorem neg (hf : Matches k x j f) : Matches k x (-j) (fun y => -f y) := by
  refine ⟨hf.reg.neg, fun w hw => ?_⟩
  rw [pds_neg, hf.eq w hw, coeff_neg]

theorem sub (hf : Matches k x j f) (hg : Matches k x j' g) :
    Matches k x (j-j') (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const (a : F) : Matches k x (const a) (fun _ => a) := by
  refine ⟨contDiffAt_const, fun w _ => ?_⟩
  by_cases he : w = []
  · subst w; rfl
  · rw [coeff_const_ne _ he, pds_const_of_ne_nil w he]

theorem zero : Matches k x 0 (fun _ => (0 : F)) :=
  ⟨contDiffAt_const, fun w _ => by simp⟩

theorem sum (s : Finset κ) {f : κ → E → F} {j : κ → Jet ι F}
    (hf : ∀ i ∈ s, Matches k x (j i) (f i)) :
    Matches k x (∑ i ∈ s, j i) (fun y => ∑ i ∈ s, f i y) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ add zero hf

theorem map (hf : Matches k x j f) (L : F →L[ℝ] G) :
    Matches k x (j.map L) (fun y => L (f y)) :=
  ⟨hf.reg.clm L, fun w hw => by rw [pds_clm _ _ (hf.reg.lower hw), hf.eq w hw, coeff_map]⟩

theorem mul {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : E → A} {j j' : Jet ι A} (hf : Matches k x j f) (hg : Matches k x j' g) :
    Matches k x (j*j') (fun y => f y * g y) := by
  refine ⟨hf.reg.mul hg.reg, fun w hw => ?_⟩
  rw [pds_mul w (hf.reg.lower hw) (hg.reg.lower hw), coeff_mul]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [← (splits_perm hp).length_eq, List.length_append] at hw
  rw [hf.eq p.1 ((Nat.cast_le.mpr (Nat.le_add_right ..)).trans hw),
    hg.eq p.2 ((Nat.cast_le.mpr (Nat.le_add_left ..)).trans hw)]

theorem of_pd (hf : CAt (n+1) f x) (hv : f x = j.coeff [])
    (hd : ∀ i, Matches n x (j.diff i) (StableAttractors.pd i f)) : Matches (n+1) x j f := by
  refine ⟨hf, fun w hw => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact hv
  | append_singleton w i _ =>
    rw [pds_snoc, coeff_snoc]
    rw [← Nat.cast_succ, Nat.cast_le] at hw
    exact (hd i).eq _ (by simpa using hw)

theorem of_fin (hf : CAt k f x) (h : ∀ n : ℕ, n ≤ k → Matches n x j f) : Matches k x j f :=
  ⟨hf, fun w hw => (h _ hw).eq w le_rfl⟩

variable [Axes F κ] [Fintype κ] {g : F → ℝ} {a : Jet κ ℝ} {b : κ → Jet ι ℝ}

private theorem comp_fin (hg : Matches n (f x) a g)
    (hf : CAt n f x) (hb : ∀ j, Matches n x (b j) (fun y => Axes.coord j (f y))) :
    Matches n x (subst b a) (g ∘ f) := by
  induction n generalizing g a with
  | zero =>
    refine ⟨hg.reg.chain hf, fun w hw => ?_⟩
    have : w = [] := by simpa using hw
    subst w; exact hg.val
  | succ n ih =>
    have en : (n : ℕ∞) + 1 ≤ (n.succ : ℕ∞) := by simp
    have le : (n : ℕ∞) ≤ (n.succ : ℕ∞) := by simp
    rw [Nat.cast_succ]
    refine of_pd (by rw [← Nat.cast_succ]; exact hg.reg.chain hf) hg.val ?_
    intro i
    rw [diff_subst]
    have h (j : κ) := ((hb j).pd i en).mul (ih (hg.pd j en) (hf.lower le) fun l => (hb l).lower le)
    refine (sum _ fun j _ => h j).congr ?_
    filter_upwards [hf.ev_nat, hf.continuousAt.eventually hg.reg.ev_nat] with y hy hy'
    have hk : (1 : ℕ∞) ≤ (n.succ : ℕ∞) := by simp
    refine (pd_comp i (hy'.diff hk) (hy.diff hk)).trans ?_
    exact Finset.sum_congr rfl fun j _ => by rw [pd_clm _ _ (hy.diff hk)]; rfl

theorem comp (hg : Matches k (f x) a g) (hf : CAt k f x)
    (hb : ∀ j, Matches k x (b j) (fun y => Axes.coord j (f y))) :
    Matches k x (subst b a) (g ∘ f) :=
  of_fin (hg.reg.chain hf) fun _ hn =>
    comp_fin (hg.lower hn) (hf.lower hn) fun j => (hb j).lower hn

end Jet.Matches

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
