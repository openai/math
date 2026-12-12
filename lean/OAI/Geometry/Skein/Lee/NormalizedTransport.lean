import OAI.Geometry.Skein.Projection.RegularTile

/-!
Normalized coefficients on isolated states compose multiplicatively. Counting independent color
changes determines the relative signs on disconnected supports.
-/

open OAI.Geometry.Skein.Lee.BasedTangle
open OAI.Geometry.Skein.Lee.BasedTangle.BasedResolution (label baseColoring)

namespace OAI.Geometry.Skein.Lee.ExtremalSupport

noncomputable section
section
open Finset
open scoped Matrix Classical
variable {V : Type} [Fintype V]

/-- A coloring is constrained by its values on a set of representatives. The constraint
relates each other color to a representative, relative to the base coloring `a`. -/
structure Partition (A : Colors V→Prop) (a : Colors V) where
  representatives : Finset V
  representative : V→V
  constraints : ∀x, A x ↔ ∀i ∉ representatives, (x i = a i ↔ x (representative i) = a (representative i))
  card_eq : Fintype.card {x//A x} = 2^representatives.card

def relativeSign (p q : Bool) : ℂ := sign p * sign q

def constraintAmplitude (a : Colors V) (s : Finset V) (j : V→V) (x : Colors V) :=
  monomial (fun _ : V => false) x * ∏ i ∈ s, (relativeSign (a i) (x i)+relativeSign (a (j i))
      (x (j i)))

lemma constraintAmplitude_ne_zero_iff {x a : Colors V} {s : Finset V} {j : V→V} :
    constraintAmplitude a s j x ≠ 0 ↔ ∀i ∈ s, (x i = a i ↔ x (j i) = a (j i)) := by
 simp only [constraintAmplitude, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
 rw [and_iff_right (monomial_ne_zero _ _)]
 exact forall₂_congr fun i _ => (show ∀p q r t : Bool, relativeSign p q+relativeSign r t ≠ 0 ↔ (q = p ↔ t = r) by unfold relativeSign; intro p q r t; cases p <;>cases q<;>cases r<;>cases t<;>norm_num) (a i) (x i) (a (j i)) (x (j i))

lemma constraintAmplitude_filtered {a : Colors V} {j} (s : Finset V) :
    constraintAmplitude a s j ∈ filtration V (-(Fintype.card V : ℤ)+2*s.card) := by
 induction s using Finset.induction with
 | empty=>
   have h : constraintAmplitude a ∅ j = monomial (fun _ : V => false) :=
     funext (by simp [constraintAmplitude])
   have t : degree (fun _ : V=>false)= -(Fintype.card V:ℤ) := by simp [degree,dotDegree]
   rw [h]; simp; exact monomial_mem_filtration _ _ t.le
 | @insert i s u e=>
    have h :
        constraintAmplitude a (insert i s) j = sign (a i) • BasedTangle.sign i
          (constraintAmplitude a s j) + sign (a (j i)) • BasedTangle.sign (j i)
          (constraintAmplitude a s j) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, BasedTangle.sign, smul_eq_mul, constraintAmplitude, prod_insert u, relativeSign]; ring
    rw [h, card_insert_of_notMem u, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ←add_assoc]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (BasedTangle.sign_filtered _ e))
      (Submodule.smul_mem _ _ (BasedTangle.sign_filtered _ e))

def Partition.minimalAmplitude {A : Colors V→Prop} {a : Colors V} (p : Partition A a) :
    Amplitude (Colors V) :=
  constraintAmplitude a p.representativesᶜ p.representative

variable {A : Colors V→Prop} {a : Colors V}

lemma Partition.minimalAmplitude_ne_zero_iff (p : Partition A a) (x : Colors V) :
    p.minimalAmplitude x ≠ 0 ↔ A x := by
 change constraintAmplitude .. ≠ 0 ↔ _
 rw [constraintAmplitude_ne_zero_iff, p.constraints]
 simp

lemma Partition.minimalAmplitude_filtered (p : Partition A a) :
    p.minimalAmplitude ∈ supportFiltration V p.representatives.card := by
 have h := constraintAmplitude_filtered (a := a) (j := p.representative) (p.representativesᶜ)
 rw [card_compl, Nat.cast_sub p.representatives.card_le_univ] at h
 unfold supportFiltration
 convert h using 2
 · ring
 · rfl

lemma unique (p : Partition A a)
   {f : Amplitude (Colors V)} (u : A a)
   (h : f ∈ supportFiltration V p.representatives.card)
   (r : ∀x, f x ≠ 0→A x) (x : Colors V) : f x * p.minimalAmplitude a = p.minimalAmplitude x *
     f a := by
 let m := p.minimalAmplitude a • f - f a • p.minimalAmplitude
 have g :=
   congrFun (eq_zero_of_small_support u p.card_eq (Submodule.sub_mem _
         ((supportFiltration _ _).smul_mem (p.minimalAmplitude a) h)
         ((supportFiltration _ _).smul_mem (f a) p.minimalAmplitude_filtered)) ?_) x
 · dsimp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at g; grind
 intro y v
 change p.minimalAmplitude a * f y - f a * p.minimalAmplitude y ≠ 0 at v
 refine ⟨?_, fun p => v (by rw [p, mul_comm _ (f a), sub_self])⟩
 contrapose! v
 rw [show f y = 0 from not_not.mp (fun h => v (r y h)), show p.minimalAmplitude y =
     0 from mt (p.minimalAmplitude_ne_zero_iff y).mp v |> not_not.mp, mul_zero, mul_zero, sub_self]

end

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching ColoringSystem
  Contraction BasedTangle.BasedComplex
open Fintype Finset
open scoped Matrix Classical
variable {I J : BasedBoundary} {V : Type} [Fintype V]
variable {d n : BasedTangle.BasedResolution I J}
  (B : (d.resolution.pairSystem n.resolution).Coordinates V)
variable {A : d.basedComplex.CompatiblePairs n.basedComplex→Prop} {q : ℤ}
  (r : SupportDegree d.basedComplex n.basedComplex (BasedTangle.BasedResolution.boundaryCard I J) q
    A)

include r in
private lemma filtration_eq (p : Partition (A ∘ label B)
      (BasedTangle.BasedResolution.baseColoring B)) :
    supportFiltration V p.representatives.card = Lee.filtration V
      (q-BasedTangle.BasedResolution.boundaryCard I J) := by
 obtain ⟨c, k, u, v, w⟩ := r.card_degree
 rw [←Fintype.card_congr (label B)] at u
 have t : c = Fintype.card V :=
   Nat.pow_right_injective (by decide : 1 < 2) (by simpa [Colors] using u.symm)
 apply congrArg (Lee.filtration V)
 have : card {x//A ((label B) x)} = card {x//A x} :=
   Fintype.card_congr ((label B).subtypeEquiv (q := A) (fun _ => Iff.rfl))
 have t' : k = p.representatives.card :=
   Nat.pow_right_injective (by decide : 1 < 2) (v.symm.trans (this.symm.trans p.card_eq))
 omega

include r in
omit [Fintype V] in
private lemma baseColoring_mem : A (label B (baseColoring B)) :=
  (label B).apply_symm_apply (d.basedComplex.basePair n.basedComplex) ▸ r.basePair

abbrev boundaryFactor (x : Colors V) := Matching.boundaryFactor (B.equiv Bool x).source.L

omit [Fintype V] in
private lemma normalize_eq (f : d.resolution.StateMatrix n.resolution) (x : Colors V) :
    B.pull (normalizedEntry f) x = atBoth (singletonMap f)
      (label B x) /ExtremalSupport.boundaryFactor B x := rfl

variable (f : d.basedComplex.complex.Matrices n.basedComplex.complex)
 (h : f ∈ d.basedComplex.complex.Hom n.basedComplex.complex 0 q) (a : ∀x, atBoth f x ≠ 0→A x)

include r h a in
lemma proportional_minimalAmplitude (p : Partition (A ∘ label B)
      (BasedTangle.BasedResolution.baseColoring B)) (x : Colors V) :
    atBoth f (label B x) /ExtremalSupport.boundaryFactor B x * p.minimalAmplitude
      (BasedTangle.BasedResolution.baseColoring B) = p.minimalAmplitude x *
      (atBoth f (label B (baseColoring B))/ExtremalSupport.boundaryFactor B
        (BasedTangle.BasedResolution.baseColoring B)) := by
 obtain ⟨g, u, rfl⟩ := (mem_unshifted_hom_iff ..).mp h
 rw [← normalize_eq, ← normalize_eq]
 apply unique p (baseColoring_mem B r)
 · have k := (mem_filteredMaps_iff.mp u).2
   erw [knownFiltration B, B.filtration_eq_pullback] at k
   rw [filtration_eq B r]
   exact k
 intro _ i
 exact a _ ((BasedTangle.BasedResolution.normalize_ne_zero_iff B _).mp i)

end

end OAI.Geometry.Skein.Lee.ExtremalSupport

namespace OAI.Geometry.Skein.Lee.ExtremalSupport

open Function Set Filter _root_.Topology
open scoped ContDiff Classical Matrix BigOperators
noncomputable section

open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex
variable {I J K D I' J' : BasedBoundary} {M N H T : BasedComplex I J} {X Y : BasedComplex K D}

namespace Transport
variable {r : BasedTangle.SupportTransport M N X Y}

structure ScalarTransport (r : BasedTangle.SupportTransport M N X Y) where
  scalar : M.CompatiblePairs N → ℂ
  scalar_ne_zero (x : M.CompatiblePairs N) : scalar x ≠ 0
  apply (q : ℤ) (f : M.complex.Matrices N.complex) (p : f ∈ Hom M.complex N.complex 0 q) (x) :
     atBoth (r.map f) (r.pairs x) = scalar x * atBoth f x

def ScalarTransport.trans {P Q : BasedComplex I' J'} {s : BasedTangle.SupportTransport X Y P Q}
    (a : ScalarTransport r) (b : ScalarTransport s) :
    ScalarTransport (r.trans s) := by
 refine ⟨fun x => b.scalar (r.pairs x)*a.scalar x, fun _ => mul_ne_zero (b.scalar_ne_zero _)
     (a.scalar_ne_zero _), ?_⟩
 intro q f p x
 calc
  _ = _ := b.apply q (r.map f) (r.hom p) (r.pairs x)
  _=_ := by rw [a.apply q f p,mul_assoc]

def forward (n : BasedTangle.BasedEquiv N T) :
    ScalarTransport (M := M) (BasedTangle.SupportTransport.forward n) := by
 refine ⟨fun x => n.homotopyEquiv.forward (n.equiv x.val.2).val x.val.2.val, fun _ => n.nonzero _,
     ?_⟩
 intro q f p x
 exact BasedTangle.BasedEquiv.mul_left_entry f p n _ _

def backward (n : BasedTangle.BasedEquiv H M) :
    ScalarTransport (N := N) (BasedTangle.SupportTransport.backward n) := by
 refine ⟨fun x => n.homotopyEquiv.forward (n.equiv (n.equiv.symm x.val.1)).val
     (n.equiv.symm x.val.1).val, fun _ => n.nonzero _, ?_⟩
 intro q f p x
 change (f*n.homotopyEquiv.forward) x.val.2.val (n.equiv.symm x.val.1).val = _
 rw [BasedTangle.BasedEquiv.mul_right_entry n p, n.equiv.apply_symm_apply]
 exact mul_comm _ _

def transport (m : BasedTangle.BasedEquiv M H) (n : BasedTangle.BasedEquiv N T) :
    ScalarTransport (BasedTangle.SupportTransport.through m n) :=
  (forward n).trans (backward m.symm)

def append {U : BasedComplex J K} {V : BasedComplex K J} (c : BijectiveEnds U)
    (i : HomotopyEquiv (U.complex◇V.complex) (identityComplex J.toBoundary) 0 0) :
    ScalarTransport (M := M) (N := N) (BasedTangle.SupportTransport.alongR c i) := by
 refine ⟨1, fun _ => one_ne_zero, ?_⟩
 intro q f p x
 let k := BasedTangle.SupportTransport.extendR c x
 have b : (Tangle.components k.val.2.val).2 = (Tangle.components k.val.1.val).2 :=
       congrArg Subtype.val (BasedTangle.SupportTransport.commonR c k).symm
 change appendHom U.complex f k.val.2.val k.val.1.val = 1*_
 erw [appendHom, tensorMap_at, Matrix.one_apply, b, ite_eq_left rfl, mul_one, zero_mul, χ_zero,
     one_mul, one_mul]
 change atBoth f (BasedTangle.SupportTransport.peelR c k) = _
 rw [BasedTangle.SupportTransport.peel_extend_right]

def prepend {X : BasedComplex K I} {Y : BasedComplex I K} (c : BijectiveEnds X)
    (i : HomotopyEquiv (Y.complex◇X.complex) (identityComplex I.toBoundary) 0 0) :
    ScalarTransport (M := M) (N := N) (BasedTangle.SupportTransport.alongL c i) := by
 refine ⟨1, fun _ => one_ne_zero, ?_⟩
 intro q f p x
 let k := BasedTangle.SupportTransport.extendL c x
 have b : (Tangle.components k.val.2.val).1 = (Tangle.components k.val.1.val).1 :=
    congrArg Subtype.val (BasedTangle.SupportTransport.commonL c k).symm
 change Prepend.prepend 0 X.complex f k.val.2.val k.val.1.val = 1*_
 erw [Prepend.prepend, tensorMap_at, Matrix.one_apply, b, ite_eq_left rfl, one_mul, zero_mul,
     χ_zero, one_mul, one_mul]
 change atBoth f (BasedTangle.SupportTransport.peelL c k) = _
 rw [BasedTangle.SupportTransport.peel_extend_left]

end Transport

end

end OAI.Geometry.Skein.Lee.ExtremalSupport

namespace OAI.Geometry.Skein.Lee.ExtremalSupport

open Function Set Filter _root_.Topology
open scoped ContDiff Classical Matrix BigOperators
noncomputable section
section
open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D I' J' : BasedBoundary}
variable {M N H T : BasedComplex I J} {X Y : BasedComplex K D}

private def ScalarOnDiagonal (M : BasedComplex I J) : Prop :=
  ∀ (f : M.complex.Matrices M.complex), f ∈ Hom M.complex M.complex 0 0 →
  (∀ x y : M.IsolatedState, f x.val y.val ≠ 0→x = y) → ∀ x y : M.IsolatedState, f x.val x.val =
    f y.val y.val

end
section
open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D I' J' : BasedBoundary} {M N H T : BasedComplex I J}

noncomputable def equivScalar (r : BasedTangle.BasedEquiv M N) (x : M.IsolatedState) :=
  r.homotopyEquiv.forward (r.equiv x).val x.val

lemma equivScalar_ne_zero (r : BasedTangle.BasedEquiv M N) (x : M.IsolatedState) :
    equivScalar r x ≠ 0 := r.nonzero x

noncomputable def normalizedScalar (r : BasedTangle.BasedEquiv M N) (x : M.IsolatedState) :=
  equivScalar r x / equivScalar r M.baseState

lemma equivScalar_trans (r : BasedTangle.BasedEquiv M N) (s : BasedTangle.BasedEquiv N H)
    (k : M.IsolatedState) :
 equivScalar (r.trans s) k = equivScalar r k*equivScalar s (r.equiv k) := by
 change (s.homotopyEquiv.forward*r.homotopyEquiv.forward) (s.equiv (r.equiv k)).val k.val = _
 rw [BasedTangle.BasedEquiv.mul_right_entry _ s.homotopyEquiv.forward_mem]
 exact mul_comm _ _

end

open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D I' J' : BasedBoundary} {M N H T : BasedComplex I J}

lemma normalizedScalar_trans (r : BasedTangle.BasedEquiv M N) (s : BasedTangle.BasedEquiv N H)
    (x : M.IsolatedState) :
    normalizedScalar (r.trans s) x = normalizedScalar r x*normalizedScalar s (r.equiv x) := by
 unfold normalizedScalar; rw [equivScalar_trans, equivScalar_trans, r.map_baseState]
 exact mul_div_mul_comm ..

end

end OAI.Geometry.Skein.Lee.ExtremalSupport

namespace OAI.Geometry.Skein.Lee.ExtremalSupport.DiagonalEntry

open Function Set Filter _root_.Topology
open scoped ContDiff Classical Matrix BigOperators
noncomputable section

open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D : BasedBoundary} {M N H : BasedComplex I J} {X Y : BasedComplex K D}

private def ScalarOnDiagonalRows (M : BasedComplex I J) :=
 ∀ (f : M.complex.Matrices M.complex), f ∈ Hom M.complex M.complex 0 0 →
   ∃ c : ℂ, ∀ x : M.IsolatedState, (∀ y : M.IsolatedState, f x.val y.val ≠ 0→y = x) →
     f x.val x.val = c

private def DiagonalRow (M : BasedComplex I J) (f : M.complex.Matrices M.complex)
    (x : M.IsolatedState) :=
  ∀ y : M.IsolatedState, f x.val y.val ≠ 0→y = x

abbrev EqualEntries (M : BasedComplex I J) :=
  ∀ (f : M.complex.Matrices M.complex), f ∈ Hom M.complex M.complex 0 0 → ∀ x y : M.IsolatedState,
    DiagonalRow M f x → DiagonalRow M f y → f x.val x.val = f y.val y.val

private lemma scalar_on_resolution (d : BasedResolution I J) :
    ScalarOnDiagonalRows d.basedComplex := by
 intro f h;
 obtain ⟨g, u, rfl⟩ := (mem_unshifted_hom_iff ..).mp h

 let P := Matching.orbitCoordinates d.resolution d.resolution
 obtain ⟨c, e⟩ := Matching.proportional_minimalMap P (by
    simpa using VerticalComposition.filtered (Matching.minimalMap_filtered P) u :
        g * Matching.minimalMap P ∈ Matching.filteredMaps d.resolution d.resolution _)
 refine ⟨c, fun x hx => ?_⟩
 let a := (d.coloring x)
 change g a a = c
 have E := congrFun (congrFun e a) a
 rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single a] at E
 · exact mul_right_cancel₀ (Matching.minimalMap_entry_ne_zero P ⟨a, a, rfl, rfl⟩) E
 · intro b _ v
   rw [show g a b = 0 from ?_, zero_mul]
   exact Classical.byContradiction fun w => v (congrArg d.coloring (hx (d.state b) w))
 simp

structure CompatibleEquiv (r : SupportTransport M M X X) where
 equiv : M.IsolatedState ≃ X.IsolatedState
 map_pair (x : M.CompatiblePairs M) : (r.pairs x).val = (equiv x.val.1, equiv x.val.2)

def ofBasedEquiv (r : BasedEquiv M H) :
    CompatibleEquiv (BasedTangle.SupportTransport.through r r) where
 equiv := r.equiv
 map_pair := fun _x => rfl

def append {U : BasedComplex J K} {V : BasedComplex K J} (c : BijectiveEnds U)
    (g : HomotopyEquiv (U.complex◇V.complex) (identityComplex J.toBoundary) 0 0) :
    CompatibleEquiv (alongR (M := M) (N := M) c g) := by
 let e : (M⋆U).IsolatedState ≃ M.IsolatedState :=
   Equiv.ofBijective (M.fst U) (bijective_first _ _ c)
 refine ⟨e.symm, fun x => Prod.ext ?_ ?_⟩
 · refine e.symm_apply_eq.mpr ?_ |>.symm
   exact Eq.symm (congrArg (fun t => t.val.1) (peel_extend_right c x))
 refine e.symm_apply_eq.mpr ?_ |>.symm
 exact Eq.symm (congrArg (fun t => t.val.2) (peel_extend_right c x))

def prepend {U : BasedComplex K I} {V : BasedComplex I K} (c : BijectiveEnds U)
    (g : HomotopyEquiv (V.complex◇U.complex) (identityComplex I.toBoundary) 0 0) :
    CompatibleEquiv (alongL (M := M) (N := M) c g) := by
 let e : (U⋆M).IsolatedState ≃ M.IsolatedState :=
   Equiv.ofBijective (U.snd M) (bijective_second _ _ c)
 refine ⟨e.symm, fun x => Prod.ext ?_ ?_⟩
 · refine e.symm_apply_eq.mpr ?_ |>.symm
   exact Eq.symm (congrArg (fun t => t.val.1) (peel_extend_left c x))
 refine e.symm_apply_eq.mpr ?_ |>.symm
 exact Eq.symm (congrArg (fun t => t.val.2) (peel_extend_left c x))

private abbrev diag (x : M.IsolatedState) : M.CompatiblePairs M := ⟨(x, x), rfl, rfl⟩

lemma equal_of_transport {r : SupportTransport M M X X}
   (v : CompatibleEquiv r)(p : Transport.ScalarTransport r) (h : EqualEntries X) :
     EqualEntries M := by
 let k (f : M.complex.Matrices M.complex) (m : f ∈ Hom M.complex M.complex 0 0)
     (x : M.IsolatedState) := v.equiv x

 have Φ (f : M.complex.Matrices M.complex) (m : f ∈ Hom M.complex M.complex 0 0)
     (x : M.IsolatedState) :
   p.scalar (diag x) * f x.val x.val = (r.map f) (v.equiv x).val (v.equiv x).val := by
     rw [←p.apply 0 f m]
     unfold atBoth; rw [v.map_pair]
 let P (f : M.complex.Matrices M.complex) (m : f ∈ Hom M.complex M.complex 0 0)
     (x y : M.IsolatedState) (d₁ : DiagonalRow M f x) (d₂ : DiagonalRow M f y) :
      p.scalar (diag x)* f x.val x.val = p.scalar (diag y)* f y.val y.val := by
   rw [Φ f m, Φ f m]
   have reach (z : M.IsolatedState) (e : DiagonalRow M f z) :
       DiagonalRow X (r.map f) (v.equiv z) := by
      intro j nz
      let s : X.CompatiblePairs X := ⟨(j, v.equiv z), same_fill (r.hom m) nz⟩
      obtain ⟨a, t⟩ := r.bijective.surjective s
      have w : (j, v.equiv z) = (v.equiv a.val.1, v.equiv a.val.2) :=
        ((congrArg Subtype.val t).symm.trans (v.map_pair a))
      have xz : a.val.2 = z := v.equiv.injective (congrArg Prod.snd w).symm
      apply (congrArg Prod.fst w).trans
      apply congrArg v.equiv
      apply e
      have nt : f a.val.2.val a.val.1.val ≠ 0 := right_ne_zero_of_mul (show p.scalar a * atBoth f a ≠ 0 by rw [← p.apply 0 f m a, t]; exact nz)
      rwa [xz] at nt
   exact h (r.map f) (r.hom m) _ _ (reach _ d₁) (reach _ d₂)
 intro f m x y i j
 have W (z : M.IsolatedState) : DiagonalRow M (1 : M.complex.Matrices M.complex) z :=
       fun y n => Subtype.ext (by contrapose! n; exact Matrix.one_apply_ne n.symm)
 have C : p.scalar (diag x) = p.scalar (diag y) := by
    have c := P _ one_mem_hom x y (W _) (W _)
    simpa using c
 apply mul_left_cancel₀ (p.scalar_ne_zero (diag x))
 rw [P f m x y i j, C]

theorem equal_of_conjugate (u : BasedComplex K I) (v : BasedComplex J D) (g : InvertibleTangle u)
   (t : InvertibleTangle v) (p : EquivalentToResolution (u⋆M⋆v)) : EqualEntries M := by
 obtain ⟨B, r, ⟨h⟩, z⟩ := t.exists_inverse
 obtain ⟨A, _, _, ⟨k⟩⟩ := g.exists_inverse
 obtain ⟨d, ⟨s⟩⟩ := p
 apply equal_of_transport (append t.bijectiveEnds h.homotopyEquiv)
   (Transport.append t.bijectiveEnds h.homotopyEquiv)
 apply equal_of_transport (prepend g.bijectiveEnds k.homotopyEquiv)
   (Transport.prepend g.bijectiveEnds k.homotopyEquiv)
 apply equal_of_transport (ofBasedEquiv s) (Transport.transport s s)
 intro f h x y i j; obtain ⟨c, k⟩ := scalar_on_resolution d f h
 exact (k _ i).trans (k _ j).symm

open Diagram

lemma normalizedScalar_symm (r : BasedEquiv M N) (x : M.IsolatedState) (w : N.IsolatedState)
    (i : r.equiv x = w) :
    normalizedScalar r x * normalizedScalar r.symm w = 1 := by
 subst w
 have κ (x : M.IsolatedState) : equivScalar r x * equivScalar r.symm (r.equiv x) = 1 := by
    rw [mul_comm]
    change r.homotopyEquiv.inverse (r.equiv.symm (r.equiv x)).val (r.equiv x).val *
      equivScalar r x = _
    rw [Equiv.symm_apply_apply, equivScalar, r.inverse_entry x x]
    simp
 dsimp [normalizedScalar]
 rw [div_mul_div_comm, κ, ← r.map_baseState, κ]; exact one_div_one

end

end OAI.Geometry.Skein.Lee.ExtremalSupport.DiagonalEntry

namespace OAI.Geometry.Skein.Lee.ExtremalSupport.SupportParity

open Function Set Filter _root_.Topology
open scoped ContDiff Classical Matrix BigOperators
noncomputable section
section
open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D : BasedBoundary} {M N H : BasedComplex I J} {X Y : BasedComplex K D} {Z : Type}
  [Fintype Z]
-- Signed sign measure.
abbrev sgn (a x : Bool) := sign x*sign a

abbrev relativeSign (x a : Colors Z) := ∏ i : Z, sgn (a i) (x i)

end

open Classical Matrix
open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D : BasedBoundary} {M N H : BasedComplex I J} {X Y : BasedComplex K D} {Z : Type}
  [Fintype Z] {d n : BasedResolution I J} (B : (d.resolution.pairSystem n.resolution).Coordinates Z)

def PrincipalInterval {G} (e : G→G→G) (x : G) := {y : G // e (e x y) (e x y) = y}

lemma card_interval_map {G U : Type*} {i : G→G→G} {j : U→U→U}
   (f : G ≃ U) (p : ∀ a b, f (i a b) = j (f a) (f b)) (x : G) :
      Nat.card (PrincipalInterval i x) = Nat.card (PrincipalInterval j (f x)) := by
   apply Nat.card_congr
   refine Equiv.subtypeEquiv f fun y => ?_
   rw [←f.injective.eq_iff, p, p]

def flipSet (x a : Colors Z) := Finset.univ.filter (fun i => x i ≠ a i)

lemma card_interval (x a : Colors Z) :
    Nat.card (PrincipalInterval (pointwiseNand a) x) = 2^(flipSet x a).card := by

 classical
 let L := flipSet x a
 let Y := PrincipalInterval (pointwiseNand a) x
 have Q(y : Colors Z) :
     pointwiseNand a (pointwiseNand a x y) (pointwiseNand a x y) = y ↔ ∀ i ∉ L, y i = a i := by
   simp only [funext_iff]
   let e (a x y : Bool) : basedNand a (basedNand a x y) (basedNand a x y)=y ↔ (x=a→y=a) := by cases a <;> cases x <;> cases y <;> simp [basedNand]
   change (∀ z : Z, basedNand (a z) (basedNand (a z) (x z) (y z)) (basedNand (a z) (x z) (y z)) =
       y z) ↔ _
   simp_rw [e]; simp only [L, flipSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
 let f(y : Y) : L→Bool := fun i => y.val i
 have E : Bijective f := by
   constructor
   · intro u v h
     refine Subtype.ext <| funext fun i=>?_
     by_cases t : i ∈ L
     · exact congrFun h ⟨i, t⟩
     exact ((Q _).mp u.prop i t).trans ((Q _).mp v.prop i t).symm
   intro z
   refine ⟨⟨fun i => if t : i ∈ L then z ⟨i, t⟩ else a i, (Q _).mpr ?_⟩,
       funext fun ⟨i, t⟩ => dite_eq_left t⟩
   intro i t; exact dite_eq_right t
 let v := Equiv.ofBijective f E
 rw [Nat.card_congr v, Nat.card_fun]
 simp [L]

lemma relativeSign_eq_pow (x a : Colors Z) :
    SupportParity.relativeSign x a = (-1 : ℂ)^(flipSet x a).card := by
 unfold SupportParity.relativeSign
 rw [← Finset.prod_const]
 unfold flipSet
 rw [Finset.prod_filter]
 apply Finset.prod_congr rfl
 intro i _
 change sign _ * sign _ = ite _ _ _
 by_cases t : x i = a i
 · rw [ite_eq_right (show ¬x i ≠ a i from fun v => v t), t, sign_sq]
 rw [ite_eq_left t, sign_of_ne _ _ t, neg_mul, sign_sq]

end

end OAI.Geometry.Skein.Lee.ExtremalSupport.SupportParity

namespace OAI.Geometry.Skein.Lee.ExtremalSupport.SupportParity.FreeCoordinates

noncomputable section

open Finset
open scoped Matrix Classical
variable {V : Type} [Fintype V]
/-- Test linked coordinates on a minimal injection. -/
private lemma subsetColors {A : Colors V→Prop} (a : Colors V)
   (nand : ∀ x y, A x→A y→A (pointwiseNand a x y)) (α : A a) :
    ∃ s : Finset V, Fintype.card {x//A x} = 2^s.card ∧
    ∃ j : V→V, (∀ i, j i ∈ s) ∧ ∀ x, A x ↔ ∀ i ∈ sᶜ, (x i = a i ↔ x (j i) = a (j i)) := by

  let P (f : V→Bool) := A (fun i => if f i then !(a i) else a i)
  have u : P (fun _ => false) := α
  have v (f g) (h : P f) (i : P g) : P (fun i => !(f i && g i)) := by
     have b := nand _ _ h i
     unfold P
     convert b using 1
     funext i; exact (show ∀ a f g : Bool,
      (if !(f && g) then !a else a) =
      basedNand a (if f then !a else a) (if g then !a else a) by decide) _ _ _

  have ns {g} (h:P g) : P (fun i=> !g i) := by simpa using v _ _ h h
  have t : P (fun _ => true) := ns u

  have all {Z : Type} (s : Finset Z) (p : Z→V→Bool) (h : ∀ z, P (p z)) :
      P (fun i => decide (∀ z ∈ s, p z i)) := by
    classical
    induction s using Finset.induction with
    | empty => simpa
    | @insert z s _ ih =>
         convert ns (v _ _ (h z) ih) using 1; funext i;apply Bool.eq_iff_iff.mpr; simp
  let q (i : V) := (fun x : {g//P g} => x.val i)

  have one (i : V) : P (fun j => decide (q i = q j)) := by
    let m (x : {g//P g}) := if x.val i then x.val else fun j => !x.val j
    have e (x) : P (m x) := by dsimp [m]; split; exact x.prop; exact ns x.prop
    convert all Finset.univ m e using 1
    funext j; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mem_univ, true_implies]
    constructor
    · intro p x
      have z := congrFun p x; dsimp [q] at z
      cases k : x.val j <;> simp [m, z, k]
    intro p; funext x; have w := p x
    by_cases h : x.val i
    · simpa [q, m, h] using (Eq.symm w)
    have t : x.val j=false:=by simpa [m,h] using w
    simp [q, Bool.eq_false_iff.mpr h, t]

  have close (f : V→Bool) : P f ↔ ∀ i j, q i = q j → f i = f j := by
    refine ⟨fun p i j e => congrFun e ⟨f, p⟩, fun w => ?_⟩
    convert all {i | !(f i)} (fun i j=> !(decide (q i=q j)))
      (fun i => ns (one i)) using 1
    funext j; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mem_filter, mem_univ, true_and]
    constructor
    · intro d i t
      simp; intro g; rw [w _ _ g, d] at t; contradiction
    intro d
    by_contra t; specialize d j (by simpa using t); simp at d

  let Z := Set.range q
  let out : Z→ V := fun z => z.prop.choose
  let into (i : V) : Z := ⟨_, i, rfl⟩
  have r (z : Z) : into (out z) = z := Subtype.ext z.prop.choose_spec
  let s := univ.image out
  have e : ∀ z, out z ∈ s := fun z => mem_image_of_mem _ (mem_univ _)
  let j := out ∘ into
  let p (x : Colors V) (i) := Bool.xor (x i) (a i)
  have Pp (x) : P (p x) ↔ A x := by
    unfold P; apply iff_of_eq;congr 1; funext i; exact
      (show ∀ u v : Bool, (if Bool.xor u v then !v else v) = u by decide) _ _

  have rels (x : Colors V) (i k) :
    (x i = a i ↔ x k = a k) ↔ p x i = p x k :=
    (show ∀ a b c d : Bool, (a = b ↔ c = d) ↔ Bool.xor a b = Bool.xor c d by decide) _ _ _ _
  have r' (i : V) : q i = q (j i) := (congrArg Subtype.val (r (into i))).symm
  refine ⟨s, ?_, j, (fun i => e (into i)), fun x => ?_⟩
  · let d : {x//A x} → Z →Bool := fun x k => p x.val (out k)
    have a1 : Function.Injective d := by
      intro x y e
      have f : p x.val = p y.val := funext fun i =>
        ((close _).mp ((Pp _).mpr x.prop) _ _ (r' _)).trans
        ((congrFun e (into i)).trans
           ((close _).mp ((Pp _).mpr y.prop) _ _ (r' _)).symm)
      exact Subtype.ext (funext fun i => (show ∀ a b c : Bool, Bool.xor a c = Bool.xor b c → a =
            b by decide) _ _ _ (congrFun f i))
    have a2 : Function.Surjective d := by
      intro y
      let x i := Bool.xor (a i) (y (into i))
      have h (i) : p x i = y (into i) := by
          exact (show ∀ a b : Bool, Bool.xor (Bool.xor a b) a = b by decide) _ _
      refine ⟨⟨x, (Pp x).mp ((close _).mpr ?_)⟩, funext fun i => (h _).trans (congrArg _ (r i))⟩
      intro i j e; rw [h, h, show into i = into j from Subtype.ext e]
    erw [Fintype.card_congr (Equiv.ofBijective d ⟨a1, a2⟩)]
    simp [s, card_image_of_injective _ (Function.LeftInverse.injective r)]
  rw [← Pp, close]; simp_rw [rels]; constructor
  · exact fun h i _ => h _ _ (r' i)
  intro h
  have t i : p x i = p x (j i) := by
    by_cases y : i ∈ sᶜ
    · exact h _ y
    obtain ⟨z, _, rfl⟩ := mem_image.mp (notMem_compl.mp y)
    simp [j, r]
  intro i k e
  exact (t i).trans ((congrArg (p x) (congrArg out (Subtype.ext e))).trans (t k).symm)

open Function
open Classical
variable {A : Colors V→Prop} {a x y : Colors V}

structure RepresentativePartition (A : Colors V→Prop) (a : Colors V) extends Partition A a where
 representative_mem (i) : representative i ∈ representatives

def partition (α : A a) (h : ∀x y, A x→A y→A (pointwiseNand a x y)) : RepresentativePartition A a :=
 Classical.choice (by
 obtain ⟨s, t, j, p, u⟩ := subsetColors a h α
 exact Nonempty.intro ⟨⟨s,j,fun x=>by simpa using u x,t⟩,p⟩)

def freeSign (p : RepresentativePartition A a) (x : Colors V) :=
  ∏ i ∈ p.representatives, sign (x i)*sign (a i)

def dependentSign (p : RepresentativePartition A a) (x : Colors V) :=
  ∏ i ∈ p.representativesᶜ, sign (x i)*sign (a i)

lemma relativeSign_eq_mul (p : RepresentativePartition A a) (x) :
    SupportParity.relativeSign x a = dependentSign p x * freeSign p x := by
 unfold dependentSign freeSign SupportParity.relativeSign sgn
 rw [mul_comm, Finset.prod_mul_prod_compl]

omit [Fintype V] in
lemma signProd_sq (f : Finset V) (x : Colors V) : (∏ i ∈ f, sign (x i) * sign (a i)) ^2 = 1 := by
 rw [←Finset.prod_pow]; simp_rw [mul_pow]; simp only [pow_two, sign_sq, mul_one, Finset.prod_const_one]

lemma minimalAmplitude_ratio (p : RepresentativePartition A a) (x : Colors V) (h : A x) :
 p.minimalAmplitude x / p.minimalAmplitude a = dependentSign p x *
   (monomial (fun _ : V => false) x / monomial (fun _ : V => false) a) := by
 let f (t u v w : Bool) (a : t = u ↔ v = w) :
     ExtremalSupport.relativeSign t u + ExtremalSupport.relativeSign v w = sign u * sign t *
       (ExtremalSupport.relativeSign t t + ExtremalSupport.relativeSign v v) := by
   rcases t <;> rcases u <;> rcases v <;> rcases w <;> norm_num [ExtremalSupport.relativeSign] at *

 unfold Partition.minimalAmplitude constraintAmplitude
 suffices e :
     ∏ i ∈ p.representativesᶜ, (ExtremalSupport.relativeSign (a i) (x i) +
         ExtremalSupport.relativeSign (a (p.representative i)) (x (p.representative i))) =
       dependentSign p x * ∏ i ∈ p.representativesᶜ, (ExtremalSupport.relativeSign (a i)
         (a i)+ ExtremalSupport.relativeSign (a (p.representative i))
         (a (p.representative i))) from ?_
 · let w(i) :=
     ExtremalSupport.relativeSign (a i) (a i)+ ExtremalSupport.relativeSign (a (p.representative i))
       (a (p.representative i))
   change _ / (monomial _ a * ∏ i ∈ p.representativesᶜ, w i) = _
   have z : ∏ i∈p.representativesᶜ,w i ≠ 0:= by simp [w,ExtremalSupport.relativeSign]
   rw [e]
   change monomial _ _ * (dependentSign p x*(∏ i ∈ p.representativesᶜ, w i)) / _ = _
   rw [←mul_assoc, mul_div_mul_right _ _ z, mul_comm (monomial _ x), mul_div_assoc]
 unfold dependentSign
 rw [←Finset.prod_mul_distrib]
 refine prod_congr rfl (fun i n => f (a i) (x i) (a (p.representative i)) (x (p.representative i))
     (eq_comm.trans (((p.constraints x).mp h i (mem_compl.mp n)).trans eq_comm)))

section

def RestrictedInterval {G} (e : G→G→G) (A : G→Prop) (x : G) :=
  {y : G // A y ∧ e (e x y) (e x y) = y}

lemma card_restrictedInterval_map {G U : Type*} {i : G→G→G} {j : U→U→U} {A : G→Prop} {B : U→Prop}
   (f : G ≃ U) (p : ∀ a b, f (i a b) = j (f a) (f b)) (h : ∀ x, A x ↔ B (f x)) (x : G) :
      Nat.card (RestrictedInterval i A x) = Nat.card (RestrictedInterval j B (f x)) := by
   apply Nat.card_congr
   refine Equiv.subtypeEquiv f fun y => ?_
   exact and_congr (h y) (by rw [←f.injective.eq_iff, p, p])

def restrictFree (p : RepresentativePartition A a) (x : Colors V) : Colors p.representatives :=
  x ∘ Subtype.val

lemma bijective_restrictFree (p : RepresentativePartition A a) :
    Bijective (fun v : {x//A x} => restrictFree p v.val) := by
 apply (Fintype.bijective_iff_injective_and_card _).mpr
 classical
 constructor
 · intro x y h
   refine Subtype.ext <| funext fun i=>?_
   by_cases k : i ∈ p.representatives
   · exact congrFun h ⟨i, k⟩
   have e := congrFun h ⟨p.representative i, p.representative_mem i⟩
   change x.val _ = y.val _ at e
   have q0 := (p.constraints _).mp x.prop i k; have q1 := (p.constraints _).mp y.prop i k
   exact (show ∀a b c : Bool, (a = c ↔ b = c)→a = b by decide) _ _ _ (q0.trans (e ▸ q1.symm))
 rw [p.card_eq]; simp [Colors]

private lemma restrictFree_nand (p : RepresentativePartition A a) (v w : Colors V) (_z : Colors V) :
    restrictFree p (pointwiseNand a v w) = pointwiseNand (restrictFree p a) (restrictFree p v)
      (restrictFree p w) := rfl

lemma card_restrictedInterval (p : RepresentativePartition A a) (x : Colors V) (i : A x)
    (h : ∀x y, A x→A y→A (pointwiseNand a x y)) :
 Nat.card (RestrictedInterval (pointwiseNand a) A x) = 2^(flipSet (restrictFree p x)
     (restrictFree p a)).card := by
 rw [←card_interval (restrictFree p x) (restrictFree p a)]
 apply Nat.card_congr
 let X := RestrictedInterval (pointwiseNand a) A x
 let F (z : X) : PrincipalInterval (pointwiseNand (restrictFree p a)) (restrictFree p x) :=
   ⟨restrictFree p
       z.val, by rw [←restrictFree_nand p _ _ z.val, ←restrictFree_nand p _ _ z.val, z.prop.2]⟩
 refine Equiv.ofBijective F ⟨?_, ?_⟩
 · intro u v e
   apply Subtype.ext
   let x' : {x//A x} := ⟨u.val, u.prop.1⟩; let y' : {x//A x} := ⟨v.val, v.prop.1⟩
   exact congrArg (fun z : {x//A x} => z.val) (show x' =
       y' from (bijective_restrictFree p).injective (congrArg Subtype.val e))
 rintro ⟨w, v⟩
 obtain ⟨⟨y, k⟩, e⟩ := (bijective_restrictFree p).surjective w
 change restrictFree p y = w at e
 refine ⟨⟨y, k, ?_⟩, Subtype.ext e⟩
 let x' : {x//A x} := ⟨_, h _ _ (h _ _ i k) (h _ _ i k)⟩
 let y' : {x//A x} := ⟨_, k⟩
 change x'.val = y
 exact congrArg (fun z : {x//A x} => z.val) (show x' = y' from (bijective_restrictFree p).injective
     (by
    change restrictFree p (pointwiseNand a (pointwiseNand a x y) _) = restrictFree p y
    rw [restrictFree_nand p _ _ y, restrictFree_nand p _ _ y, e]; exact v))

end

lemma freeSign_eq_pow (p : RepresentativePartition A a) (x) :
    freeSign p x = (-1 : ℂ)^(flipSet (restrictFree p x) (restrictFree p a)).card := by
 rw [← relativeSign_eq_pow]; unfold SupportParity.relativeSign sgn freeSign
 rw [←prod_attach]
 simp only [attach_eq_univ]; rfl

lemma dependentSign_eq_mul (p : RepresentativePartition A a) (x) :
    dependentSign p x = freeSign p x * SupportParity.relativeSign x a := by
 rw [relativeSign_eq_mul p x, mul_left_comm, ←_root_.sq, show freeSign p x^2 =
     1 from signProd_sq .., mul_one]

open Complexes Complexes.Matching Complexes.GradedSum Contraction Tangle Tangle.Boundary
  BasedTangle.BasedComplex Complexes.ChainComplex BasedTangle.SupportTransport
variable {I J K D : BasedBoundary} {M N H : BasedComplex I J} {X Y : BasedComplex K D} {Z : Type}
  [Fintype Z] {d n : BasedResolution I J} (B : (d.resolution.pairSystem n.resolution).Coordinates Z)
variable {𝔄 C : d.basedComplex.CompatiblePairs n.basedComplex→Prop}

def supportPartition α (r : SupportDegree d.basedComplex n.basedComplex
      (BasedTangle.BasedResolution.boundaryCard I J) α 𝔄) :
    RepresentativePartition (𝔄 ∘ label B) (BasedTangle.BasedResolution.baseColoring B) :=
 partition (label B |>.apply_symm_apply _ ▸ r.basePair : 𝔄 _) (fun x y a b => by erw [Function.comp_apply, BasedTangle.BasedResolution.nand]; exact r.nand a b)

variable {S T : M.CompatiblePairs N→Prop}

noncomputable def ambientRank (x : M.CompatiblePairs N) :=
  Nat.log 2 (Nat.card (PrincipalInterval (M.nandPair N) x))

noncomputable def supportRank (A : M.CompatiblePairs N→Prop) (x : M.CompatiblePairs N) :=
  Nat.log 2 (Nat.card (RestrictedInterval (M.nandPair N) A x))

end

end OAI.Geometry.Skein.Lee.ExtremalSupport.SupportParity.FreeCoordinates
