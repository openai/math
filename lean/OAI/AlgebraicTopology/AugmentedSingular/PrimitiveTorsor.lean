module

public import OAI.AlgebraicTopology.AugmentedSingular.LocalGenerators

/-! Relative primitives modulo relative boundaries form a torsor under local homology. -/

namespace OAI

@[expose] public section

/-!
# Primitive torsor

A local solver to `dz=...` on the relative complex of an open or compact support. Surjectivity of
its maps when stamps are iso. Ungraded sets of solutions (torsor seen via equivalence for a given
representative). The difference between two solutions is a *class* one degree higher.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]
 {K L M : Set X} {n : ℕ} {z : ChainGroup k X n} {a b c : ChainGroup k X (n+1)}

abbrev IsPrimitive (K : Set X) (z : ChainGroup k X n) (a : ChainGroup k X (n+1)) :=
    SupportedIn Kᶜ ((chain k X).d a-z)
lemma relativeBoundary_iff_exists_primitive :
    (awayFrom k K).RelativeBoundary z ↔ ∃ a, IsPrimitive K z a := (awayFrom k K).relativeBoundary_iff _
lemma primitive_zero_iff : IsPrimitive K 0 a ↔
    (awayFrom k K).RelativeCycle a := by rw [relativeCycle_iff]; simp [IsPrimitive, SupportedIn, awayFrom]
lemma IsPrimitive.trim (hx : IsPrimitive L z a) (w : K ⊆ L) : IsPrimitive K z a :=
    complement_inclusion w n hx
lemma IsPrimitive.change (h : IsPrimitive K z a) (p : (awayFrom k K).RelativeBoundary (b-a)) :
    IsPrimitive K z b := by
 have Z : (awayFrom k K).RelativeCycle (b-a) := IsBoundary.cycle p
 replace Z := ((awayFrom k K).relativeCycle_iff _).mp Z
 rw [map_sub] at Z
 rw [IsPrimitive, show (chain k X).d b-z = (chain k X).d b-(chain k X).d a+((chain k X).d a-z) by abel]
 exact SupportedIn.add Z h
lemma IsPrimitive.diff (h : IsPrimitive K z a) (p : IsPrimitive K z b) :
    (awayFrom k K).RelativeCycle (a-b) := by
 rw [relativeCycle_iff, map_sub]; exact (show (chain k X).d a-(chain k X).d b = ((chain k X).d a-z)-((chain k X).d b-z) by abel).symm ▸ SupportedIn.sub h p
lemma IsPrimitive.forward (ha : IsPrimitive K z a) (p : (awayFrom k K).RelativeCycle b) :
    IsPrimitive K z (b+a) := by
 rw [IsPrimitive, map_add, add_sub_assoc]; exact SupportedIn.add (((awayFrom k K).relativeCycle_iff _).mp p) ha

def primitiveSetoid (K : Set X) (z : ChainGroup k X n) : Setoid {a // IsPrimitive K z a} :=
 Setoid.ker (fun (y : {a // IsPrimitive K z a}) => (LinearMap.range (relativeComplex k K).d).mkQ ((awayFrom k K).quotientMap.f y.1))
-- ker: sol difference exact.S.A

def PrimitiveTorsor (K : Set X) (z : ChainGroup k X n) := Quotient (primitiveSetoid K z)

def primitiveClass (hx : IsPrimitive K z a) : PrimitiveTorsor K z :=
    Quotient.mk (primitiveSetoid K z) ⟨a, hx⟩

lemma primitiveClass_eq_iff (h : IsPrimitive K z a) (p : IsPrimitive K z b) :
    primitiveClass h = primitiveClass p ↔ (awayFrom k K).RelativeBoundary (a-b) := by
 change Quotient.mk (primitiveSetoid K z) _ = Quotient.mk _ _ ↔ _; rw [Quotient.eq]
 change ((LinearMap.range (relativeComplex k K).d).mkQ _ = (LinearMap.range (relativeComplex k K).d).mkQ _) ↔ _
 rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, AugmentedComplex.Subcomplex.RelativeBoundary, map_sub]
lemma exists_primitiveClass (x : PrimitiveTorsor K z) : ∃ (a : _)
    (h : IsPrimitive K z a), primitiveClass h = x := Quotient.inductionOn x fun y => ⟨y.val, y.2, rfl⟩
def restrictClass (p : K ⊆ L) (z : ChainGroup k X n) : PrimitiveTorsor L z → PrimitiveTorsor K z :=
 Quotient.lift (fun x : {a // IsPrimitive L z a} => primitiveClass (IsPrimitive.trim x.2 p)) fun x y h =>
  (primitiveClass_eq_iff ..).2 (RelativeBoundary.mono ((primitiveClass_eq_iff ..).1 (show primitiveClass (K:=L) (a:=x.val) x.2=primitiveClass (K:=L) (a:=y.val) y.2 from Quotient.sound h)) (complement_inclusion p))
lemma restrictClass_primitiveClass (h : IsPrimitive L z a) (p : K ⊆ L) : restrictClass p z
    (primitiveClass h) = primitiveClass (IsPrimitive.trim h p) := rfl
lemma restrictClass_comp (p : K ⊆ L) (q : L ⊆ M) (w : PrimitiveTorsor M z) : restrictClass p z
    (restrictClass q z w) = restrictClass
    (p.trans q) z w := by obtain ⟨a, h, rfl⟩ := exists_primitiveClass w; rfl
-- action relative to anchor a
def differenceClass (h : IsPrimitive K z a) : PrimitiveTorsor K z → (relativeComplex k K).H (n+1) :=
 Quotient.lift (fun x : {b // IsPrimitive K z b} => relativeClass (x.val-a) (IsPrimitive.diff x.2 h)) fun x y p => by
   apply (relativeClass_eq ..).2
   have w : (awayFrom k K).RelativeBoundary (x.val-y.val) := (primitiveClass_eq_iff x.2 y.2).1 (show primitiveClass (K := K) (z := z) (a := x.val) x.2 = primitiveClass (K := K) (z := z) (a := y.val) y.2 from Quotient.sound p)
   exact (show x.val-a-(y.val-a) = x.val-y.val by abel).symm ▸ w

noncomputable def primitiveEquivHomology (h : IsPrimitive K z a) : PrimitiveTorsor K z ≃
    (relativeComplex k K).H (n+1) := Equiv.ofBijective (differenceClass h) (by
 constructor
 · intro x y e; obtain ⟨b, hb, rfl⟩ := exists_primitiveClass x; obtain ⟨c, hc, rfl⟩ := exists_primitiveClass y
   apply (primitiveClass_eq_iff ..).2; rw [show b-c = b-a-(c-a) by abel]; exact (relativeClass_eq (hb.diff h) (hc.diff h)).1 e
 intro x; obtain ⟨b, hb, rfl⟩ := exists_representative x
 refine ⟨primitiveClass (h.forward hb), (relativeClass_eq (IsPrimitive.diff (h.forward hb) h) hb).2 ?_⟩
 rw [add_sub_cancel_right, sub_self]; exact RelativeBoundary.of IsBoundary.zero)
lemma primitiveEquiv_apply (h : IsPrimitive K z a) (p : IsPrimitive K z b) :
    primitiveEquivHomology h (primitiveClass p) = relativeClass (b-a) (p.diff h) := rfl
lemma primitiveEquiv_restrict (hx : IsPrimitive L z a) (p : K ⊆ L) (x : PrimitiveTorsor L z) :
    primitiveEquivHomology (hx.trim p) (restrictClass p z x) = (restrictionMap p).homologyMap (n+1)
    (primitiveEquivHomology hx x) := by obtain ⟨b, hb, rfl⟩ := exists_primitiveClass x; rfl
lemma bijective_restrictClass (hx : IsPrimitive L z a) (p : K ⊆ L)
    (h : Bijective ((restrictionMap (k := k) p).homologyMap (n+1))) : Bijective (restrictClass p z) := by
 rw [show restrictClass p z = (primitiveEquivHomology (hx.trim p)).symm ∘ ((restrictionMap p).homologyMap (n+1)) ∘ primitiveEquivHomology hx from funext (fun x => by
     rw [Function.comp_apply, Function.comp_apply,← primitiveEquiv_restrict]; simp)]
 exact (primitiveEquivHomology (hx.trim p)).symm.bijective.comp (h.comp (primitiveEquivHomology hx).bijective)

-- identify PrimitiveTorsor K 0 with Hgroup with *no choice of anchor*
abbrev zero_primitive (K : Set X) : IsPrimitive (k := k) (n := n) K 0 0 :=
    primitive_zero_iff.mpr (RelativeCycle.of Cycle.zero)
def zeroTorsorEquiv (K : Set X) : PrimitiveTorsor K (0 : ChainGroup k X n) ≃
    (relativeComplex k K).H (n+1) := primitiveEquivHomology (zero_primitive K)
lemma zeroTorsorEquiv_apply (h : IsPrimitive K 0 a) : zeroTorsorEquiv K
    (primitiveClass h) = relativeClass a (primitive_zero_iff.mp h) := by
 rw [zeroTorsorEquiv, primitiveEquiv_apply, relativeClass_eq, sub_zero, sub_self]; exact RelativeBoundary.of IsBoundary.zero
lemma zeroTorsorEquiv_restrictClass (p : K ⊆ L) (x : PrimitiveTorsor L (0 : ChainGroup k X n)) :
    zeroTorsorEquiv K (restrictClass p 0 x) = (restrictionMap p).homologyMap (n+1)
    (zeroTorsorEquiv L x) := primitiveEquiv_restrict (zero_primitive _) p x
end AlgebraicTopology.AugmentedSingular.LocalHomology

end

end

end OAI
