import OAI.Geometry.Skein.Khovanov.Cube
import OAI.Geometry.Skein.Lee.TangleMatrices

/-!
The sign of the relative boundary permutation compensates for the change in cycle count under a
quarter turn.
-/

/-! ## Arc determinant signs -/

namespace OAI.Geometry.Skein.Lee

noncomputable section
open Function Fintype Equiv Equiv.Perm Finset
open scoped BigOperators Matrix

namespace ModFour
open Khovanov
variable {A B G : Type} [Fintype A] [DecidableEq A]

lemma card_orbits_swap (p : Perm A) {u v : A} (h : u ≠ v) : let x := swap u v * p
    Fintype.card (Orbit p) = Fintype.card (Orbit x)+1 ∨ Fintype.card (Orbit x) =
      Fintype.card (Orbit p)+1 :=
   OrbitSurgery.card_orbits_adjacent ⟨h, rfl⟩

abbrev complexSign (p : Perm A) : ℂ := (↑((_root_.Equiv.Perm.sign p).val) : ℂ)

lemma parity_unit (p : ℤˣ) : (↑p.val : ℂ) * p.val = 1 := by
  rcases Int.units_eq_one_or p with rfl|rfl<;>simp

lemma complexSign_sq (p : Perm A) : complexSign p * complexSign p = 1 := parity_unit _

lemma sgn_mul (p q : Perm A) : complexSign (p*q) = complexSign p * complexSign q := by
  unfold complexSign; rw [map_mul]; simp

lemma sgn_swap {u v : A} (h : u ≠ v) : complexSign (swap u v) = -1 := by
  unfold complexSign; rw [sign_swap h]; simp

lemma sign_eq_pow (p : Perm A) :
    complexSign p = (-1 : ℂ) ^ (Fintype.card A + Fintype.card (Orbit p)) := by
 classical
 induction p using Equiv.Perm.swap_induction_on with
 | one =>
    have k : Fintype.card (Orbit (1:Perm A))=Fintype.card A := Fintype.card_congr <| Equiv.ofBijective (orbit _) ⟨(fun i j m=> by
      rcases (on_cycle ..).1 m with ⟨z, k⟩; simpa using k), orbit_surjective _⟩ |>.symm
    rw [k, pow_add, ← mul_pow]; simp [complexSign]
 | swap_mul p u v h ih =>
   rw [sgn_mul,sgn_swap h, ih]; rcases card_orbits_swap p h with k|k
   · rw [k]; rw [← add_assoc, pow_succ]; simp
   rw [k, ← add_assoc, pow_succ, mul_comm]

variable (p : Perm A) (c : Orbit p→Bool)

abbrev NegativePoints := {x : A // c (orbit p x) = false}

instance : Fintype (NegativePoints p c) := inferInstanceAs (Fintype {_x : A // _})

omit [Fintype A] [DecidableEq A] in
lemma negative_iff (x : A) :
    c (orbit p (p x))=false ↔ c (orbit p x)=false := by rw [orbit_next]

abbrev restrictNegative : Perm (NegativePoints p c) := p.subtypePerm (negative_iff p c)

omit [Fintype A] [DecidableEq A] in
private lemma same_restricted_orbit_iff (i j : NegativePoints p c) :
    orbit p i.val = orbit p j.val ↔ orbit (restrictNegative p c) i =
      orbit (restrictNegative p c) j := by
  rw [on_cycle, on_cycle, sameCycle_subtypePerm]

def negativeCyclesEquiv : Orbit (restrictNegative p c) ≃ {i : Orbit p // c i = false} := by
  let f (i : NegativePoints p c) : {i : Orbit p // c i = false} := ⟨orbit p i.val, i.prop⟩
  let F : Orbit (restrictNegative p c) → {i : Orbit p // c i = false} :=
    Quotient.lift f (fun i j e => Subtype.ext ((same_restricted_orbit_iff p c i j).mpr
          ((on_cycle ..).mpr e)))
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro i j
    obtain ⟨i, rfl⟩ := orbit_surjective _ i
    obtain ⟨j, rfl⟩ := orbit_surjective _ j
    exact fun e => (same_restricted_orbit_iff p c i j).mp (congrArg Subtype.val e)
  rintro ⟨i, h⟩; obtain ⟨x, rfl⟩ := orbit_surjective _ i
  exact ⟨orbit _ ⟨x, h⟩, rfl⟩

lemma prod_σ (A : Type) [Fintype A] [DecidableEq A] (c : Colors A) :
    ∏ i, sign (c i) = (-1) ^ Fintype.card {i : A // c i = false} := by
 classical
 rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => c i = false) (fun i => sign (c i))]
 calc
  _ = (∏ _ : {i : A // c i = false}, (-1 : ℂ)) * 1 := by
      congr 1
      · exact Finset.prod_congr rfl (fun i _ => by erw [show c i.val = false from i.prop];rfl)
      exact Finset.prod_eq_one (fun i _ => by
        have h : c i.val=true := by cases e : c i.val; exacts [False.elim (i.prop e),rfl]
        rw [h];rfl)
  _=_ := by simp

lemma sign_restrictNegative :
    complexSign (restrictNegative p c) = (∏ i : A, sign (c (orbit p i))) * ∏ i : Orbit p,
      sign (c i) := by
   classical
   rw [sign_eq_pow, Fintype.card_congr (negativeCyclesEquiv p c), pow_add, prod_σ, prod_σ]

end ModFour
namespace ModFour
open Khovanov
open Complexes Complexes.Matching ColoringSystem Sum
variable {A B : Type} [Fintype A] [Finite B] [DecidableEq A]
variable {U : Type}

structure Decomposition (M : Matching A B) where
  circles : Type
  [finiteCircles : Fintype circles]
  boundaryEquiv : A ≃ B
  components : Components M boundaryEquiv circles
attribute [instance] Decomposition.finiteCircles
variable {M N O : Matching A B}
variable (P : Decomposition M) (Q : Decomposition N)

noncomputable def Decomposition.choose (M : Matching A B) : Decomposition M := Classical.choice <| by
 obtain ⟨V, _, s, ⟨v⟩⟩ := Components.exists_components M
 exact ⟨{circles := V, finiteCircles := Fintype.ofFinite V, boundaryEquiv := s, components := v}⟩

abbrev boundaryPermutation := P.boundaryEquiv.trans Q.boundaryEquiv.symm

abbrev ClosedComponents := Orbit (boundaryPermutation P Q) ⊕ P.circles ⊕ Q.circles

instance finiteClosedComponents : Fintype (ClosedComponents P Q) :=
  inferInstanceAs (Fintype (_ ⊕ _))

namespace ClosedColoring
open Function

local notation "pa"=> P.boundaryEquiv

abbrev arc (f : ClosedComponents P Q→U) (i : A) := f (inl (orbit (boundaryPermutation P Q) i))

omit [DecidableEq A] [Finite B] [Fintype A] in
lemma arc_invariant (f : ClosedComponents P Q→U) (x) :
    arc P Q f ((boundaryPermutation P Q) x) = arc P Q f x := by
  unfold arc; rw [orbit_next]

def fromComponents (f : ClosedComponents P Q→U) : CompatiblePair M N U := by
  let L := arc P Q f
  let s := P.components.coloringEquiv _ (L, f ∘ inr ∘ inl)
  let t := Q.components.coloringEquiv _ (L, f ∘ inr ∘ inr)
  have i : s.L = L := P.components.left_extend _ _
  have j : t.L = L := Q.components.left_extend _ _
  refine ⟨s, t, i.trans j.symm, ?_⟩
  ext y; rw [P.components.right_eq, Q.components.right_eq, i, j, Function.comp_apply, Function.comp_apply]
  have k := ClosedColoring.arc_invariant P Q f (P.boundaryEquiv.symm y); simp only [trans_apply, apply_symm_apply] at k
  exact k.symm

omit [Fintype A] [Finite B] [DecidableEq A] in
lemma agrees (u : CompatiblePair M N U) (x) :
    u.source.L ((boundaryPermutation P Q) x) = u.source.L x := by
 show u.source.L (Q.boundaryEquiv.symm (pa x)) = _
 conv_rhs => rw [P.components.across u.source x]
 rw [u.left_eq, Q.components.across, Q.boundaryEquiv.apply_symm_apply, u.right_eq]

omit [DecidableEq A] in
lemma constant {D : Type*} (f : Perm A) {x y : A} (g : A → D)
    (h : ∀z, g (f z) = g z) (e : SameCycle f x y) : g x = g y := by
 obtain ⟨n, k, rfl⟩ := e.exists_pow_eq'; suffices ∀ n : ℕ, g ((f^n) x) = g x from (this n).symm
 intro i; induction i with | zero => simp | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih]

def toComponents (u : CompatiblePair M N U) : ClosedComponents P Q→U := Sum.elim
  (Quotient.lift u.source.L (fun _ _ h => constant _ _ (ClosedColoring.agrees P Q u) h))
  (Sum.elim (P.components.loop u.source) (Q.components.loop u.target))

omit [Finite B] [DecidableEq A] in
@[simp] lemma toComponents_arc (u : CompatiblePair M N U) (x) :
    toComponents P Q u (.inl (orbit (boundaryPermutation P Q) x)) = u.source.L x := rfl

omit [Fintype A] [Finite B] [DecidableEq A] in
@[simp] lemma source_left (f : ClosedComponents P Q→U) :
    (fromComponents P Q f).source.L = arc P Q f :=
  P.components.left_extend ..

omit [Fintype A] [Finite B] [DecidableEq A] in
@[simp] lemma target_left (f : ClosedComponents P Q→U) :
    (fromComponents P Q f).target.L = arc P Q f :=
  Q.components.left_extend ..

omit [Fintype A] [Finite B] [DecidableEq A] in
private lemma colour_I {f : ClosedComponents P Q→U} :
    P.components.loop (fromComponents P Q f).source = f ∘ inr ∘ inl :=
  congrArg Prod.snd ((P.components.coloringEquiv U).symm_apply_apply _)

omit [Fintype A] [Finite B] [DecidableEq A] in
private lemma colour_O {f : ClosedComponents P Q→U} :
    Q.components.loop (fromComponents P Q f).target = f ∘ inr ∘ inr :=
  congrArg Prod.snd ((Q.components.coloringEquiv U).symm_apply_apply _)

omit [Finite B] [DecidableEq A] in
lemma to_from (f : ClosedComponents P Q→ U) : toComponents P Q (fromComponents P Q f) = f := by
 funext x; cases x with
 | inl i => obtain ⟨x,rfl⟩:= orbit_surjective _ i; rw [toComponents_arc,source_left]
 | inr i => cases i with
   | inl v => exact congrFun (colour_I P Q) v
   | inr v => exact congrFun (colour_O P Q) v

omit [Finite B] [DecidableEq A] in
lemma injective_toComponents : Injective (toComponents P Q (U := U)) := by
 intro u v h
 have k : u.source.L = v.source.L := congrArg (arc P Q) h
 exact CompatiblePair.ext_of_eq (P.components.coloring_ext k
     (funext (fun x => congrFun h (.inr (.inl x))))) (Q.components.coloring_ext
     (u.left_eq.symm.trans (k.trans v.left_eq)) (funext (fun x => congrFun h (.inr (.inr x)))))

def componentCoordinates : (M.pairSystem N).Coordinates (ClosedComponents P Q) := by
  refine {
   equiv := fun X => {
                 toFun := fromComponents P Q (U := X), invFun := toComponents P Q (U := X),
                 left_inv := ClosedColoring.to_from P Q,
                 right_inv := fun _ => injective_toComponents P Q (ClosedColoring.to_from P Q _) }
   natural := ?_ }
  intro A B f x
  show fromComponents P Q (f∘ x) = (fromComponents P Q x).recolor f
  exact CompatiblePair.ext_of_eq (P.components.natural .. |>.symm) (Q.components.natural .. |>.symm)

end ClosedColoring

namespace Orientation

abbrev NegativeFiber {D : Type} (x : D→Color) := {i : D // x i = false}

abbrev referenceEquiv {x : A→Color} {y : B→ Color} (u : NegativeFiber x≃NegativeFiber y) :=
  Classical.choice (Nonempty.intro u)

omit [Fintype A] [Finite B] [DecidableEq A] in
lemma referenceEquiv_eq {x : A→Color} {y : B→ Color} (u v : NegativeFiber x≃NegativeFiber y) :
    referenceEquiv u = referenceEquiv v := rfl

open Classical

def restrictEquiv (e : A≃B) (x : Colors A) (y : Colors B) (h : ∀ i, x i = y (e i)) :
    NegativeFiber x≃NegativeFiber y :=
  subtypeEquiv e fun a => by simp only [h]

def relativeSign {x : A→Color} {y : B→ Color} (u : NegativeFiber x≃NegativeFiber y) :=
  complexSign (u.trans (referenceEquiv u).symm)

omit [Finite B] in
lemma rel {x : A→Color} {y : B→ Color} (u v : NegativeFiber x≃NegativeFiber y) :
    complexSign (u.trans v.symm) = relativeSign u * relativeSign v := by
 unfold relativeSign
 let k := referenceEquiv u
 rw [referenceEquiv_eq v u]
 let l := u.trans (referenceEquiv u).symm
 let r := v.trans (referenceEquiv u).symm
 have : u.trans v.symm = r.symm*l := by
    apply Equiv.ext; intro i
    dsimp [r, l]; simp
 rw [this, sgn_mul, mul_comm]; congr 1
 change complexSign r.symm = complexSign r
 rw [← mul_one (complexSign r.symm), ← complexSign_sq r, ← mul_assoc, ←sgn_mul]; have h : r.symm *r = 1 := r.self_trans_symm
 rw [h]; simp [complexSign]

omit [Finite B] in
lemma relativeSign_congr (M : Matching A B) (x : State M) {e : A≃ B} (w : ∀ i, x.L i = x.R (e i))
    {l : Colors A} {r : Colors B} (h : x.L = l) (g : x.R = r) :
    relativeSign (restrictEquiv e x.L x.R w) = relativeSign (restrictEquiv e l r (h ▸ g ▸ w)) := by
 subst l r; rfl

omit [Finite B] in
lemma formula (p : Colors (ClosedComponents P Q)) :
 let M := ClosedColoring.fromComponents P Q p
 let c := p ∘ (inl : Orbit (boundaryPermutation P Q) → ClosedComponents P Q)
 complexSign (restrictNegative (boundaryPermutation P Q) c) = relativeSign
   (restrictEquiv P.boundaryEquiv M.source.L M.source.R (P.components.across _)) *
   relativeSign (restrictEquiv Q.boundaryEquiv M.target.L M.target.R (Q.components.across _)) := by
 dsimp only
 let d := ClosedColoring.fromComponents P Q p
 let L := ClosedColoring.arc P Q p
 obtain i : d.source.L = L := ClosedColoring.source_left ..
 obtain j : d.target.L = L := ClosedColoring.target_left ..
 let R := d.source.R
 have r : d.source.R = R := rfl
 have t : d.target.R = R := d.right_eq.symm
 change _ = relativeSign (restrictEquiv _ d.source.L d.source.R _) * relativeSign
   (restrictEquiv _ d.target.L d.target.R _)
 erw [relativeSign_congr _ _ _ i r, relativeSign_congr _ _ _ j t]; rw [← rel]
 congr 1

noncomputable def correctionSign (x : M.State) :=
  relativeSign (restrictEquiv P.boundaryEquiv x.L x.R (P.components.across _)) * ∏ i,
    sign (P.components.loop x i)

omit [Finite B] in
lemma correctionSign_sq (x : M.State) : correctionSign P x * correctionSign P x = 1 := by
  unfold correctionSign relativeSign; rw [mul_mul_mul_comm, complexSign_sq, ← Finset.prod_mul_distrib]; simp

omit [Finite B] in
lemma compensate (p : Colors (ClosedComponents P Q)) :
    correctionSign P (ClosedColoring.fromComponents P Q p).source * correctionSign Q
      (ClosedColoring.fromComponents P Q p).target =
    (∏ i, sign (p i))* ∏ i, sign (ClosedColoring.fromComponents P Q p|>.source.L i) := by
 rw [correctionSign, correctionSign, mul_mul_mul_comm, ← formula, sign_restrictNegative]
 simp only [ClosedColoring.source_left, ClosedColoring.colour_I, ClosedColoring.colour_O,
     ClosedColoring.arc, Fintype.prod_sum_type, comp_apply]
 ring

end Orientation

end ModFour

end

end OAI.Geometry.Skein.Lee
