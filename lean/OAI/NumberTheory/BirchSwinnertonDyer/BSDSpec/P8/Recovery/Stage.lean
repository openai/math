module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite

/-!
# Probing embedding coordinates
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open BSD BSD.Common Abelian CategoryTheory Module
/-- An additive probe. Preserves jointly injective families. -/
structure Stage (R : Type) [CommRing R] where
  obj (X : Type) [AddCommGroup X] : Type
  [group (X : Type) [AddCommGroup X] : AddCommGroup (obj X)]
  [module_ (X : Type) [AddCommGroup X] : Module R (obj X)]
  arrow {X Y : Type} [AddCommGroup X] [AddCommGroup Y] :
    (X →+ Y) →+ (obj X →ₗ[R] obj Y)
  id (X : Type) [AddCommGroup X] : arrow (.id X) = .id
  comp {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (g : Y →+ Z) (f : X →+ Y) : arrow (g.comp f) = (arrow g).comp (arrow f)
  joint {X Y I : Type} [AddCommGroup X] [AddCommGroup Y] (f : I → (X →+ Y)) :
    (∀ x, (∀ i, f i x = 0) → x = 0) →
    ∀ x, (∀ i, arrow (f i) x = 0) → x = 0

namespace Stage

attribute [instance] group module_

section
local instance {X : Type} [AddCommGroup X] (n : ℕ) : Module (ZMod n) (ntors X n) :=
  AddCommGroup.zmodModule ntors.smul

@[instance_reducible] def torsion (n : ℕ) : Stage (ZMod n) where
  obj X _ := ntors X n
  arrow := {
    toFun f := (ntors.map n f).toZModLinearMap _
    map_zero' := rfl
    map_add' _ _ := rfl
  }
  id _ := rfl
  comp _ _ := rfl
  joint _ h _ hx := Subtype.ext (h _ (fun i => congrArg Subtype.val (hx i)))
end

@[instance_reducible] def integral (p : Nat.Primes) : Stage ℤ_[p] where
  obj X _ := Tate p X
  arrow := {
    toFun := Tate.map
    map_zero' := rfl
    map_add' _ _ := rfl
  }
  id _ := rfl
  comp _ _ := rfl
  joint _ h _ hx := Tate.ext fun n => h _ (fun i => congr($(hx i) n))

open scoped TensorProduct
section
variable {R : Type} [CommRing R] (T : Stage R) (S : Type) [CommRing S] [Algebra R S]

def Joint : Prop :=
  ∀ {X Y I : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : I → (T.obj X →ₗ[R] T.obj Y)),
    (∀ x, (∀ i, f i x = 0) → x = 0) →
    ∀ x, (∀ i, (f i).baseChange S x = 0) → x = 0

@[instance_reducible] def extend (j : T.Joint S) : Stage S where
  obj X _ := S ⊗[R] T.obj X
  arrow := (LinearMap.baseChangeHom R S _ _).toAddMonoidHom.comp T.arrow
  id _ := by intro; rw [AddMonoidHom.comp_apply, T.id]; exact LinearMap.baseChange_id
  comp _ _ := by rw [AddMonoidHom.comp_apply, T.comp]; exact LinearMap.baseChange_comp _ _
  joint f h := j _ (T.joint f h)
end

lemma rational_joint (p : Nat.Primes) : (integral p).Joint ℚ_[p] := by
  intro X Y I _ _ f h x hx
  have : IsTorsionFree ℤ_[p] ((integral p).obj Y) := inferInstanceAs (IsTorsionFree _ (Tate p Y))
  let u := TensorProduct.mk ℤ_[p] ℚ_[p] ((integral p).obj X) 1
  obtain ⟨⟨y,s⟩,hy⟩ := IsLocalizedModule.surj (nonZeroDivisors _) u x
  change (s.1 : ℤ_[p]) • x = u y at hy
  have zero : y = 0 := by
    apply h
    intro i
    let v := TensorProduct.mk ℤ_[p] ℚ_[p] ((integral p).obj Y) 1
    have q : v (f i y) = v 0 := by
      change (f i).baseChange ℚ_[p] (u y) = _
      rw [← hy, LinearMap.map_smul_of_tower, hx, smul_zero, map_zero]
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors _) q
    exact smul_right_injective _ (nonZeroDivisors.coe_ne_zero s) hs
  rw [zero, map_zero] at hy
  rw [← IsScalarTower.algebraMap_smul ℚ_[p]] at hy
  exact (smul_eq_zero.mp hy).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property)

lemma joint_free {R : Type} [CommRing R] (T : Stage R) (S : Type) [CommRing S] [Algebra R S]
    [Module.Free R S] : T.Joint S := by
  classical
  let b := Module.Free.chooseBasis R S
  let e (V : Type) [AddCommGroup V] [Module R V] :=
    (b.repr.rTensor V).trans (TensorProduct.finsuppScalarLeft R V _)
  intro X Y I _ _ f h x hx
  apply (e (T.obj X)).injective
  rw [map_zero]
  ext i
  refine h _ (fun j => ?_)
  have eq (x) : f j (e _ x i) = e _ ((f j).baseChange S x) i := by
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add, Finsupp.add_apply, map_add, a,b, map_add, map_add, Finsupp.add_apply]
    | tmul s y => simp [e]
  rw [eq, hx, map_zero, Finsupp.zero_apply]

@[instance_reducible] def rational (p : Nat.Primes) : Stage ℚ_[p] :=
  (integral p).extend _ (rational_joint p)

@[instance_reducible] def complex (p : Nat.Primes) [Algebra ℚ_[p] ℂ] : Stage ℂ :=
  (rational p).extend _ (joint_free _ _)

variable {R : Type} [CommRing R] (T : Stage R)
  {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

lemma rewrite (f g : X →+ Y) (h : ∀ x, f x = g x) :
    T.arrow f = T.arrow g := congrArg _ (AddMonoidHom.ext h)

section
variable {F : Type} [Field F]

abbrev W (A : Points F) := T.obj A.geom

def rep (A : AV F) : Representation R (GalAbs F) (T.W A.spec) where
  toFun g := T.arrow (A.spec.act g)
  map_one' := (T.rewrite _ (.id _) (fun x =>
    one_smul (GalAbs F) (x : A.pts _))).trans (T.id _)
  map_mul' g h := (T.rewrite _ ((A.spec.act g).comp (A.spec.act h)) (fun x =>
    @mul_smul _ (A.pts (AlgebraicClosure F)) _ _ g h x)).trans (T.comp _ _)

def act (A : AV F) : GalAbs F →* AddMonoid.End (T.W A.spec) where
  toFun g := (T.rep A g).toAddMonoidHom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl
end

variable {K : Base} [NumberField K] (M : Type) [Field M] [NumberField M] [Algebra K M]
  (A : AV K) (k : Variant)

local notation "B" => Out M A k
local notation "Letter" => M →ₐ[K] Ω

def proj (i : Letter) : T.W (B).spec →ₗ[R] T.W A.spec := T.arrow (Coord.proj A k i)
def anti (i u : Letter) : T.W A.spec →ₗ[R] T.W (B).spec := T.arrow (Coord.insert A k i u)

lemma chain {Z : Type} [AddCommGroup Z]
    (g : Y →+ Z) (f : X →+ Y) (a : T.obj X) :
    T.arrow g (T.arrow f a) = T.arrow (g.comp f) a := by rw [T.comp]; rfl

lemma lift_support (u : A.spec.geom →+ (B).spec.geom)
    (i : Letter) (g : G)
    (h : ∀ x, Coord.proj A k i ((B).spec.act g (u x)) = 0) (x) :
    T.proj M A k i (T.rep B g (T.arrow u x)) = 0 := by
  change T.arrow _ (T.arrow _ _) = _
  rw [T.chain, T.chain, T.rewrite _ 0 h, map_zero, LinearMap.zero_apply]

def frame : Frame K M (T.W (B).spec) (T.W A.spec) where
  act := T.act _
  coeff := (T.act _).comp (galAxis K).toMonoidHom
  proj i := (T.proj M A k i).toAddMonoidHom
  equiv i g x := by
    change T.arrow _ (T.arrow _ _) = T.arrow _ (T.arrow _ _)
    rw [T.chain, T.chain]
    exact congr($(T.rewrite _ _ (Coord.equiv A k i g)) x)
  detect x h := by
    apply T.joint (fun ig : (M →ₐ[K] Ω) × G => (Coord.proj A k ig.1).comp ((B).spec.act ig.2))
      (fun y z => Coord.detect A k y (fun i g => z (i,g)))
    intro ig
    rw [T.comp]
    exact h _ _
  anti i u := (T.anti M A k i u).toAddMonoidHom
  proj_l hi x := by
    change T.arrow _ (T.arrow _ _) = _
    rw [T.chain, T.rewrite _ (.id _) (Coord.proj_l _ _ hi), T.id]

    rfl
  proj_r hi x := by
    change T.arrow _ (T.arrow _ _) = _
    rw [T.chain, T.rewrite _ (-AddMonoidHom.id _) (Coord.proj_r _ _ hi), map_neg, T.id]; rfl
  proj_z hi hu x := by
    change T.arrow _ (T.arrow _ _) = _
    rw [T.chain, T.rewrite _ 0 (Coord.proj_z _ _ hi hu), map_zero]; rfl
  support i u v g hg := T.lift_support _ _ _ _ _ _ (Coord.support A k i u v g hg)

end Stage

variable {K : Base} [NumberField K] {M : Type} [Field M] [NumberField M] [Algebra K M]

local notation "Letter" => M →ₐ[K] Ω
local notation "H" => K.fixingSubgroup

open scoped Classical

namespace Coord
variable (A : AV K)
local notation "Y" => Out M A Variant.full

section
local notation "X" => Full M A
def single (i : Letter) : A.spec.geom →+ (Y).spec.geom :=
  (Outer.E X).comp (((Middle.ins A i).app (.id Ω)).comp (e A).symm.toAddMonoidHom)

lemma proj_single (i u : Letter) (x) :
    proj A .full i (single A u x) = if i = u then x else 0 := by
  change e A (((Middle.ins A u ≫ Outer.ins X) ≫ Outer.pr X ≫ Middle.pr A i).app (.id Ω) _) = _
  rw [Category.assoc, ← Category.assoc (Outer.ins X), Outer.ins_pr,
    Category.id_comp, Middle.ins_pr]
  split
  · exact (e A).apply_symm_apply x
  · exact map_zero _

lemma support_single (i u : Letter) (g : G) (hg : g ∉ H) (x) :
    proj A .full i ((Y).spec.act g (single A u x)) = 0 := by
  rw [proj_def, show Outer.P (Inner M A .full) ((Y).spec.act g (single A u x)) = 0 from
    Outer.support X g hg ((Middle.ins A u).app (.id Ω) ((e A).symm x))]
  rw [map_zero, map_zero, map_zero]

end
section
local notation "η" => algebraMap K Ω
local notation "X" => Inner M A Variant.kernel
local notation "XA" => Out M A Variant.kernel
lemma sum_zero (x : (XA).spec.geom) : ∑ i : Letter, Coord.proj A .kernel i x = 0 := by
  let y := Outer.P X x
  simp only [Coord.proj_def, ← map_sum]
  change Coord.e A (∑ i : Letter, (Middle.pr A i).app (.id Ω) y.val) = _
  have eq : ∑ i : Letter, Middle.pr A i = (A.resTrace M).bc η :=
    (A.resTrace_split (RingPushout.embeddings K M Ω)).symm
  rw [← GS.sum_app, eq, AddEquiv.map_eq_zero_iff]
  exact y.property

end
end Coord

namespace Stage
variable {R : Type} [CommRing R] (T : Stage R) (M) (A : AV K)

def oneSlot (i : Letter) : T.W A.spec →ₗ[R] T.W (Out M A .full).spec :=
  T.arrow (Coord.single A i)

lemma slot_proj (i u : Letter) (x) :
    T.proj M A .full i (T.oneSlot M A u x) = if i = u then x else 0 := by
  unfold proj oneSlot
  rw [T.chain]
  split
  · rw [T.rewrite _ (.id _) (fun a => (Coord.proj_single A i u a).trans (_root_.ite_eq_left ‹_›)), T.id]; rfl
  · rw [T.rewrite _ 0 (fun a => (Coord.proj_single A i u a).trans (_root_.ite_eq_right ‹_›)), map_zero]; rfl

lemma slot_supported (u : Letter) (x) :
    (T.frame M A .full).Supported (T.oneSlot M A u x) :=
  fun i g hg => T.lift_support _ _ _ _ i g (Coord.support_single A i u g hg) x

lemma contains_full (f) : (T.frame M A .full).Contains f := by
  refine ⟨∑ i, T.oneSlot M A i (f i), fun i g hg => ?_, fun i => ?_⟩
  · rw [map_sum, map_sum]
    exact Finset.sum_eq_zero fun _ _ => T.slot_supported _ _ _ _ i g hg
  · change T.proj M A .full i _ = _
    simp [slot_proj]

lemma sum_zero : (T.frame M A .kernel).SumZero := by
  intro x
  change ∑ i : Letter, T.arrow (Coord.proj A .kernel i) x = 0
  rw [← LinearMap.sum_apply, ← map_sum, T.rewrite _ 0, map_zero, LinearMap.zero_apply]
  intro y
  rw [AddMonoidHom.finsetSum_apply, Coord.sum_zero]; rfl

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
