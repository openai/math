import OAI.CategoryTheory.BigradedDG.Morita.Kunneth
import OAI.CategoryTheory.DG.Grassmann.Tensor

/-!
Cohomology classes in the Grassmann envelope are represented coefficientwise. The construction is
compatible with quantum shifts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

abbrev GrassmannH (X : Cochain) := Grassmann X.coh

namespace GrassmannH
open Grassmann
variable {X Y Z : Cochain}

def Represents (x : Grassmann X) (y : GrassmannH X) : Prop :=
  ∀ s, ∃ h, X.cl (coeff s x) h = coeff s y

lemma Represents.unique {x : Grassmann X} {y z : GrassmannH X} (hy : Represents x y)
    (hz : Represents x z) :
    y = z := Grassmann.ext fun s => (hy s).choose_spec.symm.trans (hz s).choose_spec

lemma Represents.add {x y : Grassmann X} {a b} (h : Represents x a) (k : Represents y b) :
    Represents (x+y) (a+b) := by
  intro s
  rw [_root_.map_add, _root_.map_add (coeff s), ← (h s).choose_spec, ← (k s).choose_spec]
  exact ⟨_, X.cl_add _ _⟩

lemma Represents.smul {x : Grassmann X} {a} (h : Represents x a) (b : ℂ) :
    Represents (b • x) (b • a) := by
  intro s
  rw [_root_.map_smul, _root_.map_smul (coeff s), ← (h s).choose_spec]
  exact ⟨_, X.cl_smul _ _⟩

lemma represents_monomial {s} {x : X} {y : X.coh}
    (hx : X.parity x = Grassmann.paritySign s • x)
    (hy : X.coh.parity y = Grassmann.paritySign s • y) (h : ∃ c, X.cl x c = y) :
    Represents (monomial s x) (monomial s y) := by
  intro t
  rw [coeff_monomial, coeff_monomial, parityProj_eq hx, parityProj_eq hy]
  split
  · exact h
  · exact ⟨map_zero _, X.cl_zero _⟩

@[elab_as_elim]
lemma represents_induction {P : Grassmann X → GrassmannH X → Prop}
    (x : Grassmann X) (a : GrassmannH X) (h : Represents x a)
    (gen : ∀ s y b, X.parity y = Grassmann.paritySign s • y → X.coh.parity b =
        Grassmann.paritySign s • b →
      (∃ c, X.cl y c = b) → P (monomial s y) (monomial s b))
    (add : ∀ x y a b, P x a → P y b → P (x+y) (a+b)) :
    P x a := by
  let U := (val x).support ∪ (val a).support
  have expand {Z : Cochain} (z : Grassmann Z) (hz : (val z).support ⊆ U) :
      ∑ s ∈ U, monomial s (coeff s z) = z := by
    refine Eq.trans ?_ (sum_monomial z)
    symm
    apply Finset.sum_subset hz
    intro s _ hs
    rw [show coeff s z = 0 from Finsupp.notMem_support_iff.mp hs, _root_.map_zero]
  rw [← expand x Finset.subset_union_left, ← expand a Finset.subset_union_right]
  suffices ∀ V :
      Finset Support, P (∑ s ∈ V, monomial s (coeff s x)) (∑ s ∈ V,
          monomial s (coeff s a)) from this U
  intro V
  induction V using Finset.induction_on with
  | empty =>
    simpa using gen ∅ 0 0 (by simp) (by simp) ⟨_root_.map_zero _, X.cl_zero _⟩
  | @insert s V hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact add _ _ _ _ (gen _ _ _ (coeff_spec ..) (coeff_spec ..) (h s)) ih

def rep : GrassmannH X → Grassmann X :=
  Grassmann.map X.liftQ

lemma represents_rep (x : GrassmannH X) : Represents (rep x) x :=
  fun s => ⟨_, X.liftQ_cl (coeff s x)⟩

def on (f : Morita.CohomologyMap X Y) : X.coh ⟶ Y.coh :=
  show Hom _ _ from ⟨f.toLinearMap, fun _ _ => f.map_degree, fun _ => _root_.map_zero _⟩

def map (f : Morita.CohomologyMap X Y) : GrassmannH X → GrassmannH Y :=
  Grassmann.map (on f)

@[fun_prop] lemma evenLinear_map (f : Morita.CohomologyMap X Y) : EvenLinear (GrassmannH.map f) :=
  Grassmann.evenLinear_map _

lemma transform_map (t : Symmetry) (f : Morita.CohomologyMap X Y) (x) :
    transform t (GrassmannH.map f x) = GrassmannH.map f (transform t x) :=
  Grassmann.transform_map ..

lemma coeff_map (s) (f : Morita.CohomologyMap X Y) (x) :
    coeff s (GrassmannH.map f x) = f (coeff s x) := rfl

lemma map_monomial (f : Morita.CohomologyMap X Y) (s) (x) :
    GrassmannH.map f (monomial s x) = monomial s (f x) :=
  Grassmann.map_monomial ..

lemma map_comp (g : Morita.CohomologyMap Y Z) (f : Morita.CohomologyMap X Y) (x : GrassmannH X) :
    GrassmannH.map (g.comp f) x = GrassmannH.map g (GrassmannH.map f x) :=
  Grassmann.ext fun _ => rfl

lemma map_id (x : GrassmannH X) : GrassmannH.map (.id _) x = x :=
  Grassmann.ext fun _ => rfl

abbrev arrow (f : X ⟶ Y) := GrassmannH.map (.ofMap f)

lemma Represents.map {x : Grassmann X} {a} (h : Represents x a) (f : X ⟶ Y) :
    Represents (Grassmann.map f x) (arrow f a) := by
  intro s
  rw [Grassmann.coeff_map, arrow, GrassmannH.coeff_map, ← (h s).choose_spec]
  exact ⟨_, (mapH_cl f _).symm⟩

lemma arrow_id (x : GrassmannH X) : arrow (𝟙 X) x = x := by
  apply ((represents_rep x).map _).unique
  rw [Grassmann.map_id]
  exact represents_rep x

lemma arrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    arrow (f ≫ g) x = arrow g (arrow f x) := by
  apply ((represents_rep x).map _).unique
  rw [Grassmann.map_comp]
  exact ((represents_rep x).map f).map g

lemma map_faithful {f g : Morita.CohomologyMap X Y} (h : ∀ x, GrassmannH.map f x =
      GrassmannH.map g x) :
    f = g :=
  DFunLike.ext _ _ fun x => congrArg (fun k : Hom X.coh Y.coh => k x)
    (Grassmann.faithful (f := on f) (g := on g) h)

open Function

lemma map_inj (f : Morita.CohomologyMap X Y) :
    Injective (GrassmannH.map f) ↔ Injective f := by
  constructor
  · intro h x y e
    have k (s) : parityProj s x = parityProj s y := by
      have d : monomial s x = monomial s y :=
        h (by rw [GrassmannH.map_monomial, GrassmannH.map_monomial, e])
      simpa only [coeff_monomial, ite_eq_left] using congrArg (coeff s) d
    have p (z : X.coh) : parityProj ∅ z + parityProj {0} z = z := by
      rw [parityProj_apply, parityProj_apply, paritySign_empty, paritySign_singleton]
      module
    rw [← p x, k, k, p]
  · exact fun h _ _ e => Grassmann.ext fun s => h (congrArg (coeff s) e)

lemma map_surj (f : Morita.CohomologyMap X Y) :
    Surjective (GrassmannH.map f) ↔ Surjective f := by
  constructor
  · intro h x
    induction x using Y.coh.cx.toGrading.induction with
    | A a b A B =>
      obtain ⟨a, rfl⟩ := A
      obtain ⟨b, rfl⟩ := B
      exact ⟨a+b, _root_.map_add ..⟩
    | H i x hx =>
      obtain ⟨s, hs⟩ : ∃ s, sign ℂ i = Grassmann.paritySign s := by
        rcases eps_cases i with h | h
        · exact ⟨∅, h.trans paritySign_empty.symm⟩
        · exact ⟨{0}, h.trans (paritySign_singleton _).symm⟩
      obtain ⟨y, e⟩ := h (monomial s x)
      exact ⟨coeff s y, (congrArg (coeff s) e).trans (coeff_same (matchesParity hx hs))⟩
  · intro h x
    induction x using Grassmann.induction with
    | gen s x hx =>
      obtain ⟨y, rfl⟩ := h x
      exact ⟨_, GrassmannH.map_monomial ..⟩
    | add a b A B =>
      obtain ⟨a, rfl⟩ := A
      obtain ⟨b, rfl⟩ := B
      exact ⟨a+b, (GrassmannH.evenLinear_map _).add ..⟩

lemma map_bij (f : Morita.CohomologyMap X Y) :
    Bijective (GrassmannH.map f) ↔ Bijective f :=
  and_congr (map_inj f) (map_surj f)

lemma arrow_bij (f : X ⟶ Y) : Bijective (arrow f) ↔ (chainHom f).QuasiIso :=
  (map_bij _).trans (quasi_iff_total f).symm

lemma arrow_hom_inv (e : X ≅ Y) (x : GrassmannH X) :
    arrow e.inv (arrow e.hom x) = x := by
  rw [← arrow_comp, e.hom_inv_id, arrow_id]

lemma arrow_inv_hom (e : X ≅ Y) (y : GrassmannH Y) :
    arrow e.hom (arrow e.inv y) = y := by
  rw [← arrow_comp, e.inv_hom_id, arrow_id]

def bundled (f : Hom X Y) (h : Bijective f) : X ≅ Y := by
  let e := LinearEquiv.ofBijective f.map h
  let g : Hom Y X := {
    map := e.symm.toLinearMap
    preservesDegree := by
      intro i y hy
      apply X.cx.mem_component.mpr
      apply h.injective
      refine (X.cx.map_proj Y.cx.toGrading f.map (fun _ _ a => f.preservesDegree a) i _).trans ?_
      change Y.cx.proj _ (e (e.symm y)) = e (e.symm y)
      rw [e.apply_symm_apply, Y.cx.mem_component.mp hy]
    comm := by
      intro y
      apply h.injective
      refine Eq.trans ?_ (f.comm _).symm
      change e (e.symm (Y.d y)) = Y.d (e (e.symm y))
      rw [e.apply_symm_apply, e.apply_symm_apply] }
  exact {
    hom := f
    inv := g
    hom_inv_id := CochainMap.eq_of_apply_eq (fun x => e.symm_apply_apply x)
    inv_hom_id := CochainMap.eq_of_apply_eq (fun y => e.apply_symm_apply y) }

def μ (X Y : Cochain) :
    (X.coh ⊗ Y.coh) ≅ (X ⊗ Y).coh :=
  bundled (Morita.Kunneth.tensorComparison _ _) Morita.Kunneth.tensorComparison_bijective

def η : (𝟙_ Cochain) ≅ (𝟙_ Cochain).coh :=
  bundled ((𝟙_ Cochain).toCohomology (fun _ => rfl)) ((𝟙_ Cochain).toCohomology_bijective _)

def unitVec : GrassmannH (𝟙_ Cochain) := Grassmann.map η.hom Grassmann.unitVec

lemma represents_unitVec : Represents Grassmann.unitVec unitVec := by
  intro s
  exact ⟨_, ((𝟙_ Cochain).toCohomology_cl _ _).symm⟩

def pair (x : GrassmannH X) (y : GrassmannH Y) : GrassmannH (X ⊗ Y) :=
  Grassmann.map (μ _ _).hom (Grassmann.pair x y)

@[fun_prop] lemma evenLinear_pair_left (y : GrassmannH Y) :
    EvenLinear (fun x : GrassmannH X => GrassmannH.pair x y) := by
  unfold GrassmannH.pair; fun_prop

@[fun_prop] lemma evenLinear_pair_right (x : GrassmannH X) :
    EvenLinear (fun y : GrassmannH Y => GrassmannH.pair x y) := by
  unfold GrassmannH.pair; fun_prop

lemma transform_pair (t) (x : GrassmannH X) (y : GrassmannH Y) :
    transform t (GrassmannH.pair x y) = GrassmannH.pair (transform t x) (transform t y) := by
  unfold GrassmannH.pair
  rw [Grassmann.transform_map, Grassmann.transform_pair]

open scoped symmDiff

lemma pair_monomial {x : Morita.Cohomology X} {y : Morita.Cohomology Y} {s t}
    (hx : X.coh.parity x = Grassmann.paritySign s • x)
    (hy : Y.coh.parity y = Grassmann.paritySign t • y) :
    GrassmannH.pair (monomial s x) (monomial t y) =
      wedgeSign s t • monomial (s ∆ t) (Morita.crossProduct x y) := by
  rw [GrassmannH.pair, Grassmann.pair_monomial hx hy, Grassmann.map_smul, Grassmann.map_monomial]; rfl

lemma Represents.pair {x : Grassmann X} {a} {y : Grassmann Y} {b}
    (hx : Represents x a) (hy : Represents y b) :
    Represents (Grassmann.pair x y) (GrassmannH.pair a b) := by
  refine represents_induction (P := fun x a => Represents (Grassmann.pair x y)
      (GrassmannH.pair a b)) x a hx ?_ ?_
  · intro s x a hx ha ex
    refine represents_induction (P := fun y b => Represents (Grassmann.pair (monomial s x) y)
        (GrassmannH.pair (monomial s a) b)) y b hy ?_ ?_
    · intro t y b hy hb ey
      rw [Grassmann.pair_monomial hx hy, GrassmannH.pair_monomial ha hb]
      apply Represents.smul
      apply represents_monomial (Grassmann.paritySign_tensorVec hx hy)
        (Grassmann.paritySign_map (μ _ _).hom (Grassmann.paritySign_tensorVec ha hb))
      obtain ⟨cx, rfl⟩ := ex
      obtain ⟨cy, rfl⟩ := ey
      exact ⟨(product X Y).deriv_closed cx cy, rfl⟩
    · intro y z b c h k
      rw [Grassmann.pair_add, (GrassmannH.evenLinear_pair_right _).add]
      exact h.add k
  · intro x z a c h k
    rw [Grassmann.add_pair, (GrassmannH.evenLinear_pair_left _).add]
    exact h.add k

lemma unitVec_ext {f g : GrassmannH (𝟙_ Cochain) → Grassmann X}
    (hf : EvenLinear f) (hg : EvenLinear g) (h : f GrassmannH.unitVec = g GrassmannH.unitVec) (x) :
    f x = g x := by
  have a :=
    Grassmann.unitVec_ext (hf.comp (Grassmann.evenLinear_map η.hom))
      (hg.comp (Grassmann.evenLinear_map η.hom)) h (Grassmann.map η.inv x)
  rwa [Grassmann.map_inv_hom] at a

lemma pair_ext {f g : GrassmannH (X ⊗ Y) → Grassmann Z}
    (hf : EvenLinear f) (hg : EvenLinear g) (h : ∀ x y, f (GrassmannH.pair x y) =
        g (GrassmannH.pair x y)) (z) :
    f z = g z := by
  have a :=
    Grassmann.pair_ext (hf.comp (Grassmann.evenLinear_map (μ _ _).hom))
      (hg.comp (Grassmann.evenLinear_map (μ _ _).hom)) h
    (Grassmann.map (μ _ _).inv z)
  rwa [Grassmann.map_inv_hom] at a

def post (p : Pairing X Y Z) (x : GrassmannH X) (y : GrassmannH Y) : GrassmannH Z :=
  arrow (Tensor.lift p) (GrassmannH.pair x y)

@[fun_prop] lemma evenLinear_post_left (p : Pairing X Y Z) (y : GrassmannH Y) :
    EvenLinear (fun x => post p x y) :=
  (GrassmannH.evenLinear_map _).comp (GrassmannH.evenLinear_pair_left _)

@[fun_prop] lemma evenLinear_post_right (p : Pairing X Y Z) (x : GrassmannH X) :
    EvenLinear (fun y => post p x y) :=
  (GrassmannH.evenLinear_map _).comp (GrassmannH.evenLinear_pair_right _)

lemma transform_post (p : Pairing X Y Z) (t) (x : GrassmannH X) (y : GrassmannH Y) :
    transform t (post p x y) = post p (transform t x) (transform t y) := by
  unfold post arrow
  rw [GrassmannH.transform_map, GrassmannH.transform_pair]

lemma post_monomial (p : Pairing X Y Z) {x : Morita.Cohomology X} {y : Morita.Cohomology Y} {s t}
    (hx : X.coh.parity x = Grassmann.paritySign s • x)
    (hy : Y.coh.parity y = Grassmann.paritySign t • y) :
    post p (monomial s x) (monomial t y) =
      wedgeSign s t • monomial (s ∆ t) (p.H.e x y) := by
  rw [post, GrassmannH.pair_monomial hx hy, arrow, (GrassmannH.evenLinear_map _).smul,
      GrassmannH.map_monomial]
  congr 2
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := Y.surj y
  rfl

/-! ## Monoidal laws -/

lemma arrow_tensorHom {W : Cochain} (f : X ⟶ Y) (g : Z ⟶ W) (x : GrassmannH X) (z : GrassmannH Z) :
    arrow (f ⊗ₘ g) (GrassmannH.pair x z) = GrassmannH.pair (arrow f x) (arrow g z) := by
  apply (((represents_rep x).pair (represents_rep z)).map _).unique
  rw [Grassmann.map_tensorHom]
  exact ((represents_rep x).map f).pair ((represents_rep z).map g)

lemma arrow_braiding (x : GrassmannH X) (y : GrassmannH Y) :
    arrow (β_ X Y).hom (GrassmannH.pair x y) = GrassmannH.pair y x := by
  apply (((represents_rep x).pair (represents_rep y)).map _).unique
  rw [Grassmann.map_braiding]
  exact (represents_rep y).pair (represents_rep x)

lemma arrow_associator (x : GrassmannH X) (y : GrassmannH Y) (z : GrassmannH Z) :
    arrow (α_ X Y Z).hom (GrassmannH.pair (GrassmannH.pair x y) z) = GrassmannH.pair x
      (GrassmannH.pair y z) := by
  apply ((((represents_rep x).pair (represents_rep y)).pair (represents_rep z)).map _).unique
  rw [Grassmann.map_associator]
  exact (represents_rep x).pair ((represents_rep y).pair (represents_rep z))

lemma arrow_leftUnitor (x : GrassmannH X) :
    arrow (λ_ X).hom (GrassmannH.pair GrassmannH.unitVec x) = x := by
  apply ((represents_unitVec.pair (represents_rep x)).map _).unique
  rw [Grassmann.map_leftUnitor]
  exact represents_rep x

lemma arrow_rightUnitor (x : GrassmannH X) :
    arrow (ρ_ X).hom (GrassmannH.pair x GrassmannH.unitVec) = x := by
  apply (((represents_rep x).pair represents_unitVec).map _).unique
  rw [Grassmann.map_rightUnitor]
  exact represents_rep x

end GrassmannH

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {X Y Z : Cochain}
local notation "τ" => Morita.quantumShift

lemma shiftQ_mem (n : ℤ) {i} {x : X} (hx : x ∈ X.G i) :
    (show τ n X from x) ∈ (τ n X).G (i + (0, n)) := by
  change x ∈ X.G (i+(0, n)-(0, n))
  rwa [add_sub_cancel_right]

lemma shiftQ_parity (n : ℤ) (x : X) :
    (τ n X).parity (show τ n X from x) = X.parity x := by
  induction x using X.cx.toGrading.induction with
  | H i x hx =>
    rw [X.parity_G hx, (τ n X).parity_G (shiftQ_mem n hx)]
    simp [sign]; rfl
  | A x y hx hy =>
    erw [_root_.map_add, _root_.map_add, hx, hy]; rfl

namespace Grassmann
variable (n : ℤ)

def shift (x : Grassmann X) : Grassmann (τ n X) :=
  linearMap (X := X) (Y := τ n X) LinearMap.id (fun z => (shiftQ_parity n z).symm) x

def unshift (x : Grassmann (τ n X)) : Grassmann X :=
  linearMap (X := τ n X) (Y := X) LinearMap.id (shiftQ_parity n (X := X)) x

@[fun_prop] lemma evenLinear_shift : EvenLinear (shift n (X := X)) := evenLinear_linearMap ..

@[fun_prop] lemma evenLinear_unshift : EvenLinear (unshift n (X := X)) := evenLinear_linearMap ..

lemma shift_monomial (s) (x : X) : shift n (monomial s x) = monomial s (show τ n X from x) :=
  linearMap_monomial ..

lemma unshift_monomial (s) (x : τ n X) : unshift n (monomial s x) = monomial s (show X from x) :=
  linearMap_monomial ..

lemma coeff_shift (s) (x : Grassmann X) : coeff s (shift n x) = coeff s x := rfl

@[simp] lemma unshift_shift (x : Grassmann X) : unshift n (shift n x) = x := ext fun _ => rfl

@[simp] lemma shift_unshift (x : Grassmann (τ n X)) : shift n (unshift n x) = x := ext fun _ => rfl

lemma shift_bijective : Function.Bijective (shift n (X := X)) :=
  (show Grassmann X ≃ Grassmann (τ n X) from ⟨_, _, unshift_shift n, shift_unshift n⟩).bijective

lemma unshift_bijective : Function.Bijective (unshift n (X := X)) :=
  (show Grassmann (τ n X) ≃ Grassmann X from ⟨_, _, shift_unshift n, unshift_shift n⟩).bijective

lemma bi_shiftQ₁ (p : Pairing X Y Z) (x y) :
    bi (Morita.shiftPairLeft n p) (shift n x) y = shift n (bi p x y) := by
  induction x using induction with
  | add _ _ ax bx =>
    rw [(evenLinear_shift n).add, (evenLinear_bi_left ..).add, (evenLinear_bi_left ..).add,
        (evenLinear_shift n).add, ax, bx]
  | gen s x hx =>
    induction y using induction with
    | add _ _ ay by' =>
      rw [(evenLinear_bi_right ..).add, (evenLinear_bi_right ..).add,
          (evenLinear_shift n).add,ay,by']
    | gen t y hy =>
      have h : (τ n X).parity x = paritySign s • (show τ n X from x) :=
        (shiftQ_parity n _).trans hx
      rw [bi_monomial p hx hy, shift_monomial, bi_monomial _ h hy, (evenLinear_shift n).smul, shift_monomial]; rfl

lemma bi_shiftQ₂ (p : Pairing X Y Z) (x y) :
    bi (Morita.shiftPairRight n p) x (shift n y) = shift n (bi p x y) := by
  induction x using induction with
  | add _ _ ax bx =>
    rw [(evenLinear_bi_left ..).add, (evenLinear_bi_left ..).add,
        (evenLinear_shift n).add, ax, bx]
  | gen s x hx =>
    induction y using induction with
    | add _ _ ay by' =>
      rw [(evenLinear_shift n).add, (evenLinear_bi_right ..).add, (evenLinear_bi_right ..).add,
          (evenLinear_shift n).add,ay,by']
    | gen t y hy =>
      have h : (τ n Y).parity y = paritySign t • (show τ n Y from y) :=
        (shiftQ_parity n _).trans hy
      rw [bi_monomial p hx hy, shift_monomial, bi_monomial _ hx h, (evenLinear_shift n).smul, shift_monomial]; rfl

end Grassmann

namespace GrassmannH
open Grassmann
variable (n : ℤ)

def shift (x : GrassmannH X) : GrassmannH (τ n X) := Grassmann.shift (X := X.coh) n x

def unshift (x : GrassmannH (τ n X)) : GrassmannH X := Grassmann.unshift (X := X.coh) n x

@[fun_prop] lemma evenLinear_shift : EvenLinear (GrassmannH.shift n (X := X)) :=
  Grassmann.evenLinear_shift (X := X.coh) n

@[fun_prop] lemma evenLinear_unshift : EvenLinear (GrassmannH.unshift n (X := X)) :=
  Grassmann.evenLinear_unshift (X := X.coh) n

lemma shift_monomial (s) (x : Morita.Cohomology X) :
    GrassmannH.shift n (monomial s x) = monomial s (show Morita.Cohomology (τ n X) from x) :=
  Grassmann.shift_monomial (X := X.coh) ..

lemma unshift_monomial (s) (x : Morita.Cohomology (τ n X)) :
    GrassmannH.unshift n (monomial s x) = monomial s (show Morita.Cohomology X from x) :=
  Grassmann.unshift_monomial (X := X.coh) ..

lemma coeff_shift (s) (x : GrassmannH X) : coeff s (GrassmannH.shift n x) = coeff s x := rfl

@[simp] lemma unshift_shift (x : GrassmannH X) : GrassmannH.unshift n (GrassmannH.shift n x) = x :=
  Grassmann.unshift_shift (X := X.coh) ..

@[simp] lemma shift_unshift (x : GrassmannH (τ n X)) :
    GrassmannH.shift n (GrassmannH.unshift n x) = x :=
  Grassmann.shift_unshift (X := X.coh) ..

lemma shift_bijective : Function.Bijective (GrassmannH.shift n (X := X)) :=
  Grassmann.shift_bijective (X := X.coh) n

lemma unshift_bijective : Function.Bijective (GrassmannH.unshift n (X := X)) :=
  Grassmann.unshift_bijective (X := X.coh) n

lemma Represents.shift {x : Grassmann X} {a} (h : Represents x a) :
    Represents (Grassmann.shift n x) (GrassmannH.shift n a) := by
  intro s; rw [Grassmann.coeff_shift, GrassmannH.coeff_shift]; exact h s

end GrassmannH

end

end OAI.CategoryTheory.DG
