module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Sound
public import Mathlib.LinearAlgebra.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism

/-! Alternating traces on Ext into U. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Weights

open Function Plate

variable {K X Y Z : Type} [Field K]
  [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]
variable {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z}
variable {a : Module.End K X} {b : Module.End K Y} {c : Module.End K Z}

lemma Matches.pow (h : Matches a b) (n : ℕ) : Matches (a^n) (b^n) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun x => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,ih,h]; rfl⟩

private lemma finite_of_exact (eg : Exact f g)
    (hx : Module.Finite K X) (hz : Module.Finite K Z) :
    Module.Finite K Y :=
  Module.Finite.of_exact (f:=f) (g:=g.rangeRestrict) (fun y => by
    rw [← eg]; exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩)
    g.surjective_rangeRestrict

variable (hf : ∀ x, b (f x) = f (a x)) (hg : ∀ y, c (g y) = g (b y))

/-- Line through an exact row: the trace on the range of the horizontal map. -/
private def current (h : ∀ x, b (f x) = f (a x)) :
    Module.End K (LinearMap.range f) :=
  b.restrict (by rintro _ ⟨x,rfl⟩; exact ⟨_,(h x).symm⟩)

private def flux (h : ∀ x, b (f x) = f (a x)) :=
  LinearMap.trace K _ (current h)

private lemma split [Module.Finite K Y] (eg : Exact f g) :
    LinearMap.trace K Y b = flux hf + flux hg := by
  let j := (LinearMap.range f).subtype
  let p := g.rangeRestrict
  have := Module.Finite.of_surjective p g.surjective_rangeRestrict
  obtain ⟨s,hs⟩ := Module.projective_lifting_property p .id g.surjective_rangeRestrict
  let r := (LinearMap.id - s ∘ₗ p).codRestrict (LinearMap.range f) (fun y =>
    (eg _).mp (congrArg Subtype.val (show p (y - s (p y)) = 0 by
      rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self])))
  have dec : j ∘ₗ r + s ∘ₗ p = .id :=
    LinearMap.ext fun _ => sub_add_cancel ..
  have left : r ∘ₗ j = .id := by
    ext x
    change j x - s (p (j x)) = _
    rw [show p (j x) = 0 from Subtype.ext ((eg _).mpr x.prop),map_zero,sub_zero]; rfl
  have l : b ∘ₗ j = j ∘ₗ current hf := rfl
  have k : p ∘ₗ b = current hg ∘ₗ p :=
    LinearMap.ext fun x => Subtype.ext (hg x).symm
  conv_lhs => rw [← LinearMap.comp_id b, ← dec,LinearMap.comp_add,map_add]
  congr 1
  · rw [← LinearMap.comp_assoc,l,LinearMap.comp_assoc,
      LinearMap.trace_comp_comm',LinearMap.comp_assoc,left,LinearMap.comp_id]; rfl
  · rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      ← LinearMap.comp_assoc,k, LinearMap.comp_assoc,hs,LinearMap.comp_id]; rfl

private lemma flux_zero [Subsingleton Y] : flux hf = 0 := by
  rw [flux,show current hf = 0 from Subsingleton.elim ..,map_zero]

private lemma finiteTw (u : ℤ → K) (hu : (support u).Finite) :
    (support (fun i => tw i (u i))).Finite :=
  hu.subset fun _ hi hz => hi (by dsimp only; rw [hz,tw_zero])

private lemma cancel (x y z w : ℤ → K) (hx : (support x).Finite)
    (hz : (support z).Finite) (hw : (support w).Finite)
    (h : ∀ i, x i + z i = y i + w i + w (i+1)) :
    ∑ᶠ i, tw i (y i) = (∑ᶠ i, tw i (x i)) + ∑ᶠ i, tw i (z i) := by
  have hz' := finiteTw z hz
  have hx' := finiteTw x hx
  have hw' := finiteTw w hw
  have hw'' : HasFiniteSupport (fun i => tw (i+1) (w (i+1))) :=
    hw'.preimage (Equiv.addRight (1 : ℤ)).injective.injOn
  have e (i : ℤ) : tw i (y i) =
      (tw i (x i) - tw i (w i)) + (tw i (z i) + tw (i+1) (w (i+1))) := by
    rw [tw_add_apply,show tw 1 (w (i+1)) = - w (i+1) by rfl,tw_neg,
      show y i = x i + z i - w i - w (i+1) by rw [h]; abel,
      tw_sub,tw_sub,tw_add]
    abel
  have d : ∑ᶠ i, tw (i+1) (w (i+1)) = ∑ᶠ i, tw i (w i) :=
    finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f:=fun i => tw i (w i))
  rw [finsum_congr e,finsum_add_distrib,finsum_sub_distrib hx' hw',finsum_add_distrib hz' hw'',d]
  · abel
  · exact (hx'.union hw').subset (support_sub ..)
  · exact (hz'.union hw'').subset (support_add ..)

end BSD.Moon.Weights

namespace BSD.Moon.Weights

open Plate CategoryTheory Box
open scoped TensorProduct nonZeroDivisors

variable {X Y : Land} {A B C : Box X} {i j : ℤ}
variable {r : Y ⟶ Y} {a : Y ⟶ X}
variable (p : Nat.Primes) (hr : r ≫ a = a)

/-- Rationalized Ext piece. -/
abbrev Tear (a : Y ⟶ X) (A : Box X) (i : ℤ) :=
  ℚ_[p] ⊗[ℤ_[p]] ↥(Piece p (pull a A) i)

/-- Finiteness of the Ext pieces. -/
structure TearFinite (a : Y ⟶ X) (A : Box X) : Prop where
  fin : ∀ i, Module.Finite ℚ_[p] (Tear p a A i)
  support : Set.Finite {i | ¬ Subsingleton (Tear p a A i)}

/-- Traces on pieces. -/
def drip (A : Box X) (n : ℕ) (i : ℤ) : ℚ_[p] :=
  LinearMap.trace ℚ_[p] _ (rationalTurn p A i hr ^ n)

/-- Alternating Ext trace. -/
def plunge (A : Box X) (n : ℕ) :=
  ∑ᶠ i, tw i (drip p hr A n i)

lemma drip_zero (hz : Subsingleton (Tear p a A i)) (n : ℕ) :
    drip p hr A n i = 0 := by
  rw [drip,show rationalTurn p A i hr ^ n = 0 from Subsingleton.elim ..,map_zero]

private lemma finite_drip (ha : TearFinite p a A) (n : ℕ) :
    (Function.support (drip p hr A n)).Finite :=
  ha.support.subset fun _ hi hz => hi (drip_zero p hr hz n)

variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A} {k l m : ℤ}

private def rmap (a : Y ⟶ X) (df : Deg k f) (e : k+i=j) :
    Tear p a B i →ₗ[ℚ_[p]] Tear p a A j :=
  (premap (df.pb a) e).baseChange ℚ_[p]

private lemma rsq (n : ℕ) (df : Deg k f) (e : k+i=j) (x) :
    (rationalTurn p A j hr ^ n) (rmap p a df e x) =
      rmap p a df e ((rationalTurn p B i hr ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,ih]
    exact base_commute _ (turn_premap hr df e) _

private lemma rex (a : Y ⟶ X) (df : Deg k f) (dg : Deg l g) (t : Exact f g)
    (e : k+j=m) (d : l+i=j) :
    Function.Exact (rmap p a dg d) (rmap p a df e) :=
  have := IsLocalization.flat ℚ_[p] (ℤ_[p])⁰
  Module.Flat.lTensor_exact _ (premap_exact _ _ (t.pb df _) d e)

lemma finite_triangle (s : Triangle f g h) (ha : TearFinite p a A) (hc : TearFinite p a C) :
    TearFinite p a B where
  fin i := finite_of_exact (rex p a s.df s.dg s.middle (zero_add i) (zero_add i)) (hc.fin i) (ha.fin i)
  support := by
    refine (ha.support.union hc.support).subset fun i hi => ?_
    change (¬ Subsingleton (Tear p a A i)) ∨ (¬ Subsingleton (Tear p a C i))
    by_contra! e
    obtain ⟨h₁,h₂⟩ := e
    apply hi
    have z (x) : ∃ y, rmap p a s.dg (zero_add i) y = x :=
      (rex p a s.df s.dg s.middle (zero_add i) (zero_add i) x).mp (Subsingleton.elim ..)
    exact Function.Surjective.subsingleton z

private def fall (s : Triangle f g h) (n : ℕ) (j : ℤ) :=
  flux (rsq p hr n s.dh (show 1 + (j-1) = j by omega))

private lemma finite_fall (s : Triangle f g h) (hc : TearFinite p a C) (n : ℕ) :
    (Function.support (fall p hr s n)).Finite :=
  hc.support.subset fun _ hi _ => hi (flux_zero _)

private lemma fall_succ (s : Triangle f g h) (n : ℕ) (d : 1+i=j) :
    fall p hr s n j = flux (rsq p hr n s.dh d) := by
  have e : i = j-1 := by omega
  subst i; rfl

private lemma drip_split (hb : TearFinite p a B) (n : ℕ)
    (df : Deg k f) (dg : Deg l g) (t : Exact f g)
    (e : k+j=m) (d : l+i=j) :
    drip p hr B n j = flux (rsq p hr n dg d) + flux (rsq p hr n df e) :=
  have := hb.fin j
  split _ _ (rex p a df dg t e d)

lemma plunge_triangle (s : Triangle f g h) (ha : TearFinite p a A) (hc : TearFinite p a C) (n : ℕ) :
    plunge p hr B n = plunge p hr A n + plunge p hr C n := by
  apply cancel _ _ _ _ (finite_drip p hr ha n) (finite_drip p hr hc n) (finite_fall p hr s hc n)
  intro i
  rw [drip_split p hr ha n s.dh s.df s.left (add_comm 1 i) (zero_add i),
      drip_split p hr hc n s.dg s.dh s.right (zero_add i) (show 1 + (i-1) = i by omega),
      drip_split p hr (finite_triangle p s ha hc) n s.df s.dg s.middle (zero_add i) (zero_add i),
      fall_succ p hr s n (add_comm 1 i),fall]
  abel

end BSD.Moon.Weights

end OAI.NumberTheory.BirchSwinnertonDyer
