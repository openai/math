import OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
import OAI.CategoryTheory.DGCat.BimoduleCone

/-!
Cones and bounded representatives in a two-sided bar complex. Germs of products of modules give a
criterion for reflecting bounds on cofibers.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

section
open OAI.Algebra.Graded.BarMap (layerMap_tmul)
open OAI.Algebra.Graded.BarCone (inrLayer)

variable {D : Semicategory} {R S : BigradedDG.RightModule D} (f : RightModule.Morphism R S)
  (L : BigradedDG.LeftModule D)
local notation "X" => R.barData L
local notation "Y" => S.barData L
local notation "Z" => f.cone.barData L
local notation "W" => f.barMap L
private theorem comparison_tail (n : ℕ) (a : D.Obj) (k : L.T n a) : (W).T n a k = k := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    induction k using L.cons_induction with
    | _zero => exact ((W).T _ a).map_zero
    | _add x y hx hy => exact (((W).T _ a).map_add x y).trans (congrArg₂ (·+·) hx hy)
    | _cons b x k => exact ((W).T_cons n b a x k).trans (congrArg _ (ih b k))

private theorem comparison_layer (n : ℕ) (v : (X).layer n) :
    (W).layer n v = Algebra.Graded.BarCone.layerMap f L n v := by
  induction v using (X).layer_induction with
  | _zero => exact ((W).layer n).map_zero.trans (map_zero _).symm
  | _add x y hx hy => exact (((W).layer n).map_add x y).trans ((congrArg₂ (·+·) hx hy).trans (map_add _ _ _).symm)
  | _box a z k =>
    let emit : L.T n a→ₗ[ℂ](Y).layer n := ((Y).pairLayer n a).e ((f.hom a) z)
    have quoted :=
      Algebra.Graded.BarMap.layerMap_tmul L (R := R) (Q := S) (fun b => (f.hom b).map) n a z k
    exact ((W).layer_box n a z k).trans ((congrArg emit (comparison_tail f L n a k)).trans
        quoted.symm)

private def coneInclusion : S.Morphism f.cone where
  hom i := (f.hom i).coneInclusion
  naturality i j _ y := Prod.ext (map_zero ((R.act i j).e.flip y)).symm rfl

open OAI.Algebra.Graded.BarConeIso

private theorem coneInclusion_apply (x) :
    ((coneInclusion f).barMap L).onBar x = (barConeIso f L).inv ((W).onBar.coneInclusion x) := by
  change _ = Algebra.Graded.BarConeIso.inl f L 0 + Algebra.Graded.BarConeIso.inr f L x
  rw [map_zero, zero_add]
  induction x using (Y).lengthComplex.induction with
  | _zero => exact (CochainMap.map_zero _).trans (map_zero _).symm
  | _add a b ha hb => exact (((coneInclusion f).barMap L).onBar.map_add a b).trans ((congrArg₂ (·+·) ha hb).trans (map_add _ a b).symm)
  | _inc n y =>
    have j := (Y).lengthComplex.caseL_inc (fun n => ((Z).inc n).comp
      (inrLayer f L n)) n y
    exact (((coneInclusion f).barMap L).onBar_inc n y).trans
      ((congrArg ((Z).inc n) (comparison_layer (coneInclusion f) L n y)).trans
        j.symm)

end

namespace BimoduleMap
open DGCat.BimoduleHom.MappingCone
variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {P Q : Morita.Bimodule A B}
variable (f : BimoduleMap P Q) (R : Morita.Bimodule B C) {i : I} {j : J} {k : K} {n : ℤ}

def cone : Morita.Bimodule A B := ⟨bimoduleCone f.underlying, cone_unital _ P.unital Q.unital⟩

def coneInclusion : BimoduleMap Q f.cone where
  underlying := {
    f := fun j i => (f.app i j).coneInclusion
    right_natural := fun j j' i => (Morita.coneInclusion (f.underlying.asRight i)).naturality j j'
    left_natural := fun j i i' x _ => Prod.ext (map_zero
      ((P.pairLeft i i' j).e ((A.homComplex i i').parity x))).symm rfl }

lemma coneInclusion_zero (x : P.cohomology i j) :
    f.coneInclusion.mapCohomology (f.mapCohomology x) = 0 :=
  Cone.inc_map _ _

lemma depth_cone (g : ∀ i j, ConeBound n (f.mapCohomology (i := i) (j := j))) :
    f.cone.VanishesBelow n :=
  fun i j => (Cone.bound_iff (f.app i j)).mp (g i j)

def append := f.barMap (.id R)

lemma append_barPairing (x : P.cohomology i j) (y : R.cohomology j k) :
    (f.append R).mapCohomology (x ⋈ y) = f.mapCohomology x ⋈ y := by
  rw [append, barMap_barPairing, id_h]

def compareCone (i k) :
    Iso ((f.cone ⊚ R).c i k).cx ((f.append R).app i k).cone :=
  Algebra.Graded.BarConeIso.barConeIso (f.underlying.asRight i) (R.underlying.left k)

def compareConeInclusion (i k) :
    CohomologyMap ((f.cone ⊚ R).c i k) (Cone.chain ((f.append R).app i k)) :=
  .ofMap (compareCone f R i k).hom

lemma compare_coneInclusion (x : (Q ⊚ R).cohomology i k) :
    f.compareConeInclusion R i k ((f.coneInclusion.append R).mapCohomology x) =
      Cone.inc ((f.append R).app i k) x := by
  obtain ⟨a, h, rfl⟩ := ((Q ⊚ R).c i k).surj x
  have e : (f.coneInclusion.append R).app i k a =
      (compareCone f R i k).inv (((f.append R).app i k).coneInclusion a) :=
    coneInclusion_apply (f.underlying.asRight i) (R.underlying.left k) a
  have ee := (congrArg (compareCone f R i k).hom e).trans ((compareCone f R i k).hom_inv_apply _)
  exact Cochain.cl_congr _ ee

lemma append_inj (d : (P ⊚ R).VanishesBelow n) {g x}
    (l : totalDegree g < n) (hx : Homogeneous g x) (e : (f.coneInclusion.append R).mapCohomology
        (i := i) (j := k) x = 0) : x = 0 :=
  Cone.inc_inj ((f.append R).app i k) (d i k) l hx (by rw [← compare_coneInclusion, e, map_zero])

lemma append_gap (d : (f.cone ⊚ R).VanishesBelow n) (i k) :
    ConeBound n ((f.append R).mapCohomology (i := i) (j := k)) :=
  (Cone.bound_iff _).mpr (vanishesBelow_iff_lower.mpr
    ((compareCone f R i k).vanishesBelow (vanishesBelow_iff_lower.mp (d i k))))

end BimoduleMap

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Products and restricted sums -/
open Cochain.GradedProduct Filter

variable {K : Type}

namespace Bimodule

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

def pairPi {X Y : Cochain} {Z : K → Cochain} (p : ∀ k, Pairing X Y (Z k)) :
    Pairing X Y (Cochain.GradedProduct.product Z) :=
  (BigradedDG.product X Y).post (collect fun k => Tensor.lift (p k))

def pi (M : K → Morita.Bimodule A B) : Morita.Bimodule A B where
  underlying := {
    C := fun j i => Cochain.GradedProduct.product (fun k => (M k).c i j)
    leftAct := fun j i i' => pairPi fun k => ((M k).pairLeft i i' j).arg₂ (coord _ k)
    rightAct := fun j' j i => pairPi fun k => ((M k).pairRight i j j').arg₁ (coord _ k)
    assocLeft := @fun _ _ _ _ _ _ _ => ext _ fun k => (M k).underlying.assocLeft ..
    assocRight := fun _ _ _ _ => ext _ fun k => (M k).underlying.assocRight ..
    assoc' := fun _ _ _ => ext _ fun k => (M k).underlying.assoc' .. }
  unital := ⟨fun _ _ _ => ext _ fun k => (M k).unital.a .., fun _ _ _ => ext _ fun k => (M k).unital.b ..⟩

def proj (M : K → Morita.Bimodule A B) (k : K) : BimoduleMap (pi M) (M k) where
  underlying := {
    f := fun _ _ => coord _ k
    left_natural := by intros; rfl
    right_natural := by intros; rfl }

def piLift {M : K → Morita.Bimodule A B} {N : Morita.Bimodule A B} (f : ∀ k, BimoduleMap N (M k)) :
    BimoduleMap N (pi M) where
  underlying := {
    f := fun j i => collect fun k => (f k).app i j
    left_natural := fun _ _ _ _ _ => ext _ fun k => (f k).underlying.left_natural ..
    right_natural := fun _ _ _ _ _ => ext _ fun k => (f k).underlying.right_natural .. }

section
variable (X : K → Cochain) (l : Filter K)

def eventuallyZero : Subcomplex (Cochain.GradedProduct.product X) where
  sub := {
    carrier := {x | ∀ᶠ k in l, coord X k x = 0}
    zero_mem' := Eventually.of_forall fun _ => (coord _ _).map_zero
    add_mem' := fun hx hy => (Eventually.and hx hy).mono fun k ⟨h, g⟩ => by
      rw [CochainMap.map_add, h, g, zero_add]
    smul_mem' := fun _ _ h => Eventually.mono h fun k hk => by rw [CochainMap.map_smul, hk, smul_zero] }
  stable := fun d _ h => Eventually.mono h fun k hk =>
    show (X k).cx.proj d _ = 0 from (congrArg ((X k).cx.proj d) hk).trans (map_zero _)
  diff := fun _ h => Eventually.mono h fun k hk => by rw [CochainMap.commute_d, hk, map_zero]

local notation "m" => eventuallyZero X l

lemma eventuallyZero_inj (d) : Function.Injective ((m).inc.cohomologyMap d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (m).c.cx.exists_representative d x
  have e : (m).inc z ∈ (Cochain.GradedProduct.product X).cx.boundaries d :=
    ((Cochain.GradedProduct.product X).cx.cycleClass_eq_zero_iff ((m).inc.maps_cycles hz)).mp hx
  apply ((m).c.cx.cycleClass_eq_zero_iff hz).mpr
  obtain ⟨w, hw, eq⟩ := e
  -- Cut primitive off outside support.
  classical
  let v k := if coord X k ((m).inc z) = 0 then 0 else coord X k w
  have hv k : v k ∈ (X k).G (d-step) := by
    dsimp only [v]
    split
    · exact Submodule.zero_mem _
    · exact (coord X k).preservesDegree hw
  have hm : tuple X _ v hv ∈ (m).sub :=
    Eventually.mono (Subtype.property z) (fun k hk => show v k = 0 from ite_eq_left hk)
  refine ⟨⟨_, hm⟩, (m).graded.mpr (tuple_in X _ v hv), Subtype.ext (ext _ fun k => ?_)⟩
  change (X k).d (v k) = coord X k ((m).inc z)
  dsimp only [v]
  split
  · rw [map_zero]
    exact Eq.symm (by assumption)
  · rw [← CochainMap.commute_d, eq]

lemma eventuallyZero_range (d) (x) :
    (∃ y, ((m).inc.cohomologyMap d) y = x) ↔ ∀ᶠ k in l, (coord X k).cohomologyMap d x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (m).c.cx.exists_representative d y
    exact Eventually.mono (Subtype.property z) fun k e =>
      ((X k).cx.cycleClass_eq_zero_iff ((coord X k).maps_cycles ((m).inc.maps_cycles hz))).mpr
        (e.symm ▸ Submodule.zero_mem _)
  · intro h
    have rep k :
        ∃ v, ∃ hv : v ∈ (X k).cx.cycles d, (X k).cx.cycleClass v hv =
          (coord X k).cohomologyMap d x ∧
        ((coord X k).cohomologyMap d x = 0 → v = 0) := by
      by_cases e : (coord X k).cohomologyMap d x = 0
      · rw [e]
        exact ⟨0, Submodule.zero_mem _, ((X k).cx.cycleClass_eq_zero_iff _).mpr
            (Submodule.zero_mem _), fun _ => rfl⟩
      obtain ⟨v, hv, eq⟩ := (X k).cx.exists_representative d ((coord X k).cohomologyMap d x)
      exact ⟨v, hv, eq, fun h => (e h).elim⟩
    choose v hv eq n using rep
    let z : (m).c := ⟨tuple X d v (fun k => (hv k).1), h.mono n⟩
    have hz : z ∈ (m).c.cx.cycles d :=
      ⟨(m).graded.mpr (tuple_in X d v (fun k => (hv k).1)),
        Subtype.ext (ext _ fun k => (hv k).2)⟩
    exact ⟨(m).c.cx.cycleClass _ hz, (cohomologyEquiv X d).injective (funext eq)⟩

end

variable (M : K → Morita.Bimodule A B) (l : Filter K)

def eventuallyZeroSub : Subbimodule (pi M) where
  entry i j := eventuallyZero (fun k => (M k).c i j) l
  left i i' j a _ h := Eventually.mono h fun k hk =>
    (congrArg (((M k).pairLeft i i' j).e a) hk).trans (map_zero _)
  right i j j' _ b h := Eventually.mono h fun k hk =>
    (congrArg (((M k).pairRight i j j').e.flip b) hk).trans (map_zero _)

variable {i : I} {j : J}

lemma pi_exists {d} (x : ∀ k, (M k).cohomology i j) (g : ∀ k, Homogeneous d (x k)) :
    ∃ y : (pi M).cohomology i j, Homogeneous d y ∧ ∀ k, (proj M k).mapCohomology y = x k := by
  let X := fun k => (M k).c i j
  obtain ⟨y, hy⟩ := (cohomologyEquiv X d).surjective (fun k => (X k).extract d (x k))
  refine ⟨_, (Cochain.GradedProduct.product X).includeDegree_mem d y, fun k => ?_⟩
  have e : (coord X k).cohomologyMap d y = _ := congrFun hy k
  exact (mapH_degree (coord X k) d y).trans
    ((congrArg ((X k).includeDegree d) e).trans ((X k).includeDegree_extract (g k)))

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.Bimodule

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open Cochain.GradedProduct Filter

variable {K I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
  (M : K → Morita.Bimodule A B) (l : Filter K)

/-- Reduced product modeled by a cone. -/
def germ : Morita.Bimodule A B := (eventuallyZeroSub M l).inc.cone

def toGerm : BimoduleMap (pi M) (germ M l) := (eventuallyZeroSub M l).inc.coneInclusion

variable {i : I} {j : J}

lemma toGerm_zero {d} {x : (pi M).cohomology i j} (g : Homogeneous d x) :
    (toGerm M l).mapCohomology x = 0 ↔ ∀ᶠ k in l, (proj M k).mapCohomology x = 0 := by
  let X := fun k => (M k).c i j
  exact (homogeneous_ofMap_zero ((toGerm M l).app i j) g).trans
    ((((eventuallyZero X l).inc.coneInclusion_ker_eq_range _).trans (eventuallyZero_range X l _ _)).trans
      (eventually_congr (Eventually.of_forall fun k => (homogeneous_ofMap_zero (coord X k) g).symm)))

lemma germ_vanish (h : ∀ d, ∀ᶠ k in l, ∀ x : (M k).cohomology i j, Homogeneous d x → x = 0) :
    Subsingleton ((germ M l).cohomology i j) := by
  let X := fun k => (M k).c i j
  apply (acyclic_iff_subsingleton _).mp
  apply (eventuallyZero X l).inc.quasiIso_iff_acyclic_cone.mp
  intro d
  refine ⟨eventuallyZero_inj X l d, fun y => (eventuallyZero_range X l _ _).mpr
      ((h d).mono fun k z => ?_)⟩
  rw [← (X k).extract_includeDegree d ((coord X k).cohomologyMap d y),
      z _ ((X k).includeDegree_mem _ _), map_zero]

end

end OAI.CategoryTheory.BigradedDG.Morita.Bimodule

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! Ghosts lower bar length. -/

def HasBoundedRepresentative (D : DoubleComplex) (n : ℕ) (x : Cohomology D.tot) :=
  ∃ y, D.filtration.Below n y ∧ ∃ h, D.tot.cl y h = x

namespace HasBoundedRepresentative
variable {D E : DoubleComplex}

lemma exists_bound (D : DoubleComplex) (x : Cohomology D.tot) :
    ∃ n, HasBoundedRepresentative D n x := by
  obtain ⟨y, h, e⟩ := D.tot.surj x
  obtain ⟨n, hy⟩ := D.filtrationFinite y
  exact ⟨n, y, hy, h, e⟩

lemma zero {x} (h : HasBoundedRepresentative D 0 x) : x = 0 := by
  obtain ⟨y, hy, _, rfl⟩ := h
  change y = 0 at hy
  subst y; apply Cochain.cl_zero

variable (p : DoubleComplex.Arrow D E) {n : ℕ}

lemma chain {y} (h : D.filtration.Below n y) : E.filtration.Below n (p.onTot y) := by
  induction n generalizing y with
  | zero => unfold LayerFiltration.Below at *; rw [h,CochainMap.map_zero]
  | succ n ih =>
    obtain ⟨a, b, rfl, h⟩ := h
    exact ⟨_, _, (p.onTot.map_add ..).trans
      (congrArg (p.onTot a + ·) (p.onTot_inc ..)), ih h⟩

lemma lower (z : ∀ x, mapH (p.f n) x = 0) {x}
    (h : HasBoundedRepresentative D (n+1) x) :
    HasBoundedRepresentative E n (mapH p.onTot x) := by
  obtain ⟨y, ⟨a, b, rfl, h⟩, hy, rfl⟩ := h
  have hb := D.filtration.top_closed n a b h hy
  obtain ⟨t, ht⟩ := ((E.lv n).cl_eq0 (map_closed (p.f n) hb)).mp (z ((D.lv n).cl b hb))
  obtain ⟨q, hq, e⟩ := E.filtration.delta n ((-1 : ℂ)^n • t)
  rw [map_smul (E.lv n).d, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul, ht] at e
  let v := E.filtration.put n ((-1 : ℂ)^n • t)
  have short : E.filtration.Below n (p.onTot (a + D.inc n b) - E.tot.d v) := by
    dsimp only [v]
    rw [CochainMap.map_add, p.onTot_inc, e]
    rw [show E.filtration.put = E.inc from rfl, add_sub_add_right_eq_sub]
    exact E.filtration.sub (chain p h) hq
  refine ⟨_, short, by rw [map_sub, E.tot.dd, sub_zero]; exact map_closed p.onTot hy, ?_⟩
  symm
  rw [mapH_cl]
  exact (E.tot.cl_eq ..).mpr ⟨v, (sub_sub_cancel ..).symm⟩

lemma shorten_of_zero_layers {M N} (w : BarMap M N) (z : ∀ i x, mapH (w.rhs i) x = 0)
    {x} (h : HasBoundedRepresentative M.lengthComplex (n+1) x) :
    HasBoundedRepresentative N.lengthComplex n (mapH w.onBar x) := by
  apply h.lower w.arrow
  refine TensorSum.H_induction (A := M.R.C) (B := M.L.T n)
    (fun x => mapH (w.layer n) x = 0) (CochainMap.map_zero _)
    (fun x y a b => ((mapH (w.layer n)).map_add x y).trans
      ((congrArg₂ (·+·) a b).trans (add_zero _))) ?_
  intro i a b
  have e : mapH (w.layer n) ((M.pairLayer n i).H.e a b) =
      (N.pairLayer n _).H.e (mapH (w.rhs i) a) (mapH (w.T n i) b) := by
    obtain ⟨_, _, rfl⟩ := (M.R.C i).surj a
    obtain ⟨_, _, rfl⟩ := (M.L.T n i).surj b
    exact Cochain.cl_congr _ (w.layer_box ..)
  exact e.trans (by rw [z, map_zero, LinearMap.zero_apply])

end HasBoundedRepresentative

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {P Q : Morita.Bimodule A B}
variable {R : Morita.Bimodule B C} {i : I} {k : K} {n : ℕ}

def HasBarLength (n : ℕ) (x : (P ⊚ R).cohomology i k) :=
  HasBoundedRepresentative (R.underlying.barData P.underlying k i).lengthComplex n x

lemma HasBarLength.exists_length (x : (P ⊚ R).cohomology i k) : ∃ n, HasBarLength n x :=
  HasBoundedRepresentative.exists_bound _ x

lemma HasBarLength.zero {x : (P ⊚ R).cohomology i k} (h : HasBarLength 0 x) : x = 0 :=
  HasBoundedRepresentative.zero h

lemma HasBarLength.shorten (f : BimoduleMap P Q) (z : ∀ j (y : P.cohomology i j),
      f.mapCohomology y = 0)
    {x : (P ⊚ R).cohomology i k} (h : HasBarLength (n+1) x) :
    HasBarLength n ((f.append R).mapCohomology x) :=
  HasBoundedRepresentative.shorten_of_zero_layers ((BimoduleMap.id R).underlying.barMap f.underlying
      k i) z h

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

open Function

variable {s r : ℤ}

lemma ConeBound.cancel {X Y Z : Cochain} {f : CohomologyMap X Y} {g : CohomologyMap Y Z}
    (h : ConeBound (s+1) f) (e : Bijective (g.comp f)) :
    ConeBound s g where
  inj := by
    intro _ l _ hy z
    obtain ⟨x, _, rfl⟩ := h.surj (by omega) hy
    rw [e.injective (show g.comp f x = (g.comp f) 0 by rw [map_zero]; exact z),
      map_zero]
  surj := by
    intro _ l _ hy
    obtain ⟨x, hx, p⟩ := (ConeBound.of_bij e).surj l hy
    exact ⟨_, f.map_degree hx, p⟩

variable {A B C : DGAlgebra} {F : AlgebraMorphism A B} {M : Morita.RightModule B}
variable {K : Morita.Bimodule B C}

namespace ModuleCounit
variable (d : ModuleCounit F M)

lemma cone_inclusion_zero (j : Unit) (x : M.cohomology () j) :
    d.counit.coneInclusion.mapCohomology x = 0 := by
  obtain ⟨y, rfl⟩ := (d.adjunct_bij ()).surjective x
  exact d.counit.coneInclusion_zero (d.extend () y)

lemma tensor_lower (h : LeftStrict F) (hm : M.VanishesBelow s) : d.counit.cone.VanishesBelow s :=
  have pay : ConeBound (s+1) (d.extend ()) :=
    (h (d.restriction_lower hm)).comp (ConeBound.of_bij (d.comparison.bijective () ()))
  d.counit.depth_cone (fun _ _ => pay.cancel (d.adjunct_bij ()))

def tensorComparison (K : Morita.Bimodule B C) :
    DerivedEquivalence (d.restriction ⊚ F.bimodule ⊚ K) (d.extension ⊚ K) :=
  (barAssociator ..).trans (d.comparison.append K)

lemma cone_inclusion_injective (hm : M.VanishesBelow s) (p : (F.bimodule ⊚ K).ShiftsBound r)
    {g} (l : totalDegree g < s+r) {x : (M ⊚ K).cohomology () ()} (hx : Homogeneous g x)
    (z : (d.counit.coneInclusion.append K).mapCohomology x = 0) : x = 0 :=
  have dp := (p (d.restriction_lower hm)).equiv (d.tensorComparison K)
  d.counit.append_inj K dp l hx z

end ModuleCounit

variable (input : HasModuleCounits)
include input

theorem LeftStrict.reflect_relativeBound (h : LeftStrict F) (p : (F.bimodule ⊚ K).ShiftsBound r) :
    K.ShiftsBound r := by
  rintro T t ht ⟨⟩ ⟨⟩ g l x hx
  obtain ⟨n, short⟩ := HasBarLength.exists_length x
  induction n generalizing T with
  | zero => exact short.zero
  | succ _ ih =>
    obtain ⟨d⟩ := input F T
    have sn := short.shorten d.counit.coneInclusion d.cone_inclusion_zero
    have xn := (d.counit.coneInclusion.append K).mapCohomology.map_degree hx
    apply d.cone_inclusion_injective ht p l hx
    apply ih (d.tensor_lower h ht)
    · exact xn
    · exact sn

lemma ModuleCounit.extension_coneBound (d : ModuleCounit F M)
    (h : LeftStrict F) (p : (F.bimodule ⊚ K).ShiftsBound r) (hm : M.VanishesBelow s) :
    ConeBound (s+r) ((d.counit.append K).mapCohomology (i := ()) (j := ())) :=
  d.counit.append_gap K (h.reflect_relativeBound input p (d.tensor_lower h hm)) () ()

theorem LeftStrict.reflect_cofiberBound (h : LeftStrict F)
    {k : PointedBimodule B C () ()} (p : ((F.pointedAt ()).comp k).CofiberBound 0) :
    k.CofiberBound 0 := by
  intro T t ht
  obtain ⟨d⟩ := input F T
  have a := p (d.restriction_lower ht)
  have c := d.adjunct_bij ()
  have b := (d.tensorComparison k.bimodule).bijective () ()
  apply (((ConeBound.of_bij ((d.adjunct ()).inv_bijective c)).comp a).comp
      (ConeBound.of_bij b)).post
    (d.extension_coneBound input h p.relativeBound ht)
  intro x
  obtain ⟨y, rfl⟩ := c.surjective x
  rw [CohomologyMap.comp_apply, CohomologyMap.comp_apply, CohomologyMap.inv_apply]
  change (d.counit.append k.bimodule).mapCohomology ((d.tensorComparison k.bimodule).cohomMap
      (y ⋈ F.mark () ⋈ k.point)) = _
  rw [ModuleCounit.tensorComparison, Zigzag.trans_cohomMap, barAssociator_pair,
      Zigzag.append_barPairing, BimoduleMap.append_barPairing]
  rfl

end

end OAI.CategoryTheory.BigradedDG.Morita
