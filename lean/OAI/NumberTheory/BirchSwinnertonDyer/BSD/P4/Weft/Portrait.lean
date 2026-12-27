module
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.Opposite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Tape.Tape
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Testing the winding variable by Laurent extension

We do this calculation dually, i.e. mapping to the opposite of abelian groups.
That's good for detecting the second component of the map of complexes:
it will have to have *polynomial* outputs there (on polynomial inputs),
by simple degree considerations. Indeed it will be constant, i.e.
induced by a map in the original category.

Here is the set-up. For applicable winding conclusions we need a category
with small limits and a central invertible endomorphism; take dual abelian
groups with ℤ-action. Given any additive functor to dual abelian groups, we
can extend its output to modules of Laurent polynomials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

universe v

variable {C D : Type*} [Category* C] [Category* D]

/-- Employ a central automorphism as the variable. -/
@[instance_reducible]
def Wheel.turn (u : Wheel D) (T : C ⥤ D) : T ⟶ T where
  app X := (u.atX (T.obj X)).rot 1
  naturality _ _ f := (u.natural 1 (T.map f)).symm

namespace Studio

open Opposite Tape P5.Delta

abbrev Dual := AddCommGrpCat.{v}ᵒᵖ

abbrev Spool := SingleObj (Multiplicative ℤ)

abbrev DeskCat := Spool ⥤ Dual.{v}

abbrev reel : Spool := SingleObj.star _

def pulse (i : ℤ) (j : Spool) : j ⟶ j := i

lemma pulse_natural (i : ℤ) {j k : Spool} (f : j ⟶ k) :
    pulse i j ≫ f = f ≫ pulse i k := add_comm (G := ℤ) f i

def motion (i : ℤ) (X : DeskCat) : X ⟶ X where
  app j := X.map (pulse i j)
  naturality _ _ f := by rw [← X.map_comp, ← X.map_comp, pulse_natural]

/-- The central rotation. -/
def wheel : Wheel DeskCat.{v} where
  atX X :=
    { rot := fun i => motion i X
      rot_zero := NatTrans.ext (by funext j; exact X.map_id j)
      rot_add := fun i j => NatTrans.ext (by
        funext k
        change X.map _ = _ ≫ _
        rw [add_comm]
        exact X.map_comp (pulse i _) (pulse j _)) }
  natural i _ _ f := NatTrans.ext (by funext j; exact f.naturality (pulse i j))

abbrev read : DeskCat ⥤ Dual := (evaluation _ _).obj reel

/-- An arrow as an additive map going the other way. -/
def get {X Y : Dual} (f : X ⟶ Y) : Y.unop →+ X.unop :=
  f.unop.hom

def scan {X Y : DeskCat} (f : X ⟶ Y) : (read.obj Y).unop →+ (read.obj X).unop :=
  get (read.map f)

lemma get_ext {X Y : Dual} {f g : X ⟶ Y} (h : ∀ x, get f x = get g x) : f = g :=
  Quiver.Hom.unop_inj (AddCommGrpCat.hom_ext (AddMonoidHom.ext h))

lemma scan_ext {X Y : DeskCat} {f g : X ⟶ Y} (h : ∀ x, scan f x = scan g x) : f = g := by
  apply NatTrans.ext
  funext j
  cases j
  exact get_ext h

lemma get_comp {X Y Z : Dual} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    get (f ≫ g) x = get f (get g x) := rfl

lemma get_id (X : Dual) (x) : get (𝟙 X) x = x := rfl

lemma get_injective {X Y : Dual} (f : X ⟶ Y) [IsIso f] : Function.Injective (get f) :=
  Function.LeftInverse.injective (g := get (inv f)) (by
    intro x
    rw [← get_comp, IsIso.inv_hom_id, get_id])

lemma scan_comp {X Y Z : DeskCat} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    scan (f ≫ g) x = scan f (scan g x) := rfl

lemma scan_zero {X Y : DeskCat} (x) : scan (0 : X ⟶ Y) x = 0 := rfl

/-- Laurent extension. -/
@[instance_reducible]
def spool (X : Dual) : DeskCat where
  obj _ := op (AddCommGrpCat.of (ℤ →₀ X.unop))
  map i := (AddCommGrpCat.ofHom (slide i)).op
  map_id j := get_ext (by
    intro x
    change slide 0 x = x
    ext n
    simp [slide_at])
  map_comp {j k l} f g := get_ext (by
    intro x
    change slide ((show ℤ from g) + (show ℤ from f)) x = slide f (slide g x)
    ext n
    rw [slide_at, slide_at, slide_at, add_comm, sub_add_eq_sub_sub])

def spoolMap {X Y : Dual} (f : X ⟶ Y) : spool X ⟶ spool Y where
  app _ := (AddCommGrpCat.ofHom (send (get f))).op
  naturality _ _ i := get_ext (by
    intro x
    change slide i (send (get f) x) = send (get f) (slide i x)
    ext
    rfl)

@[instance_reducible]
def record (H : C ⥤ Dual) : C ⥤ DeskCat where
  obj X := spool (H.obj X)
  map f := spoolMap (H.map f)
  map_id _ := by
    rw [H.map_id]
    exact scan_ext fun x => Finsupp.ext fun _ => rfl
  map_comp f g := by
    rw [H.map_comp]
    exact scan_ext fun x => Finsupp.ext fun _ => rfl

lemma scan_record (H : C ⥤ Dual) {X Y : C} (f : X ⟶ Y) :
    scan ((record H).map f) = send (get (H.map f)) := rfl

instance [Preadditive C] (H : C ⥤ Dual) [H.Additive] : (record H).Additive where
  map_add {X Y} f g := scan_ext fun x => by
    rw [scan_record, H.map_add]
    exact Finsupp.ext fun _ => rfl

lemma scan_factor (H : C ⥤ Dual) {X Y : C} (a b : X ⟶ Y) :
    scan (Glide.factor a b (record H) (wheel.turn (record H))) =
      line (get (H.map a)) (get (H.map b)) := rfl

variable [Preadditive C]

/-- Hom into a fixed object. -/
@[instance_reducible]
def watch (Z : C) : C ⥤ Dual where
  obj X := op (AddCommGrpCat.of (X ⟶ Z))
  map f := (AddCommGrpCat.ofHom
    { toFun := fun g => f ≫ g
      map_zero' := comp_zero
      map_add' := fun _ _ => Preadditive.comp_add .. }).op
  map_id _ := get_ext fun _ => Category.id_comp _
  map_comp _ _ := get_ext fun _ => Category.assoc ..

instance (Z : C) : (watch Z).Additive where
  map_add := get_ext fun _ => Preadditive.add_comp ..

lemma watch_get (Z : C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    get ((watch Z).map f) g = f ≫ g := rfl

lemma get_exact {X Y Z : Dual} {f : X ⟶ Y} {g : Y ⟶ Z} (h : ExactPair f g) (x) (hx : get f x = 0) :
    ∃ y, get g y = x :=
  (ShortComplex.ab_exact_iff _).mp h.exact.unop x hx

lemma scan_exact {X Y Z : DeskCat} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactPair f g) (x) (hx : scan f x = 0) :
    ∃ y, scan g y = x :=
  get_exact (h.map read) x hx

/-! ## Specializing an acyclic pencil -/

variable {X : ℤ → C} (P : Ink X)

lemma acyclic_iff [Abelian D] (T : C ⥤ D) [T.Additive] (z : T ⟶ T) :
    (P.complex T z).Acyclic ↔ ∀ i, ExactPair (P.step T z i) (P.step T z (i+1)) := by
  constructor
  · intro h i
    have := h (i+1)
    rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+1+1) (by simp) (by simp)] at this
    rw [← Ink.complex_d, ← Ink.complex_d]
    exact ShortComplex.Exact.pair this
  · intro h j
    obtain ⟨i,rfl⟩ : ∃ i, i+1=j := ⟨j-1,by simp⟩
    rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+1+1) (by simp) (by simp)]
    have := h i
    rw [← Ink.complex_d, ← Ink.complex_d] at this
    exact this.exact

variable (H : C ⥤ Dual) [H.Additive]

abbrev path (i : ℤ) :=
  line (get (H.map (P.d₀ i))) (get (H.map (P.d₁ i)))

lemma path_path (i : ℤ) (p) : path P H i (path P H (i+1) p) = 0 := by
  change scan (P.step _ (wheel.turn (record H)) i)
    (scan (P.step _ (wheel.turn (record H)) (i+1)) p) = 0
  rw [← scan_comp, Ink.step_step, scan_zero]

section
variable (h : (P.complex (record H) (wheel.turn (record H))).Acyclic)
  (h₀ : (P.complex H 0).Acyclic)
include h h₀

lemma path_lift (i : ℤ) (p) (hp : Poly p) (ep : path P H i p = 0) :
    ∃ q, Poly q ∧ path P H (i+1) q = p := by
  obtain ⟨q,eq⟩ := scan_exact ((acyclic_iff ..).mp h i) p ep
  refine peel (path_path P H (i+1)) ?_ p hp q eq
  have := (acyclic_iff ..).mp h₀ (i+1)
  simp only [Ink.step, NatTrans.app_zero, comp_zero, add_zero] at this
  exact get_exact this

lemma lift (z : H ⟶ H) (i : ℤ) (x) (hx : get (P.step H z i) x = 0) :
    ∃ y, get (P.step H z (i+1)) y = x := by
  obtain ⟨j,rfl⟩ : ∃ j, j+1=i := ⟨i-1,by simp⟩
  have sq {A B : C} (f : A ⟶ B) (u) :
      get (H.map f) (get (z.app _) u) = get (z.app _) (get (H.map f) u) := by
    rw [← get_comp, z.naturality, get_comp]
  obtain ⟨p,hp,ep,ev⟩ := cycle_polynomial (path_path P H j)
    (path_lift P H h h₀ j) (sq _) (sq _) (sq _) (sq _) x hx
  obtain ⟨q,hq,rfl⟩ := path_lift P H h h₀ (j+1) p hp ep
  unfold path at ev
  rw [line_eval (sq _) (sq _) hq] at ev
  exact ⟨_,ev⟩
end

lemma playback {E : Type*} [Category.{v} E] [Abelian E]
    (h : ∀ (H : C ⥤ Dual.{v}) [H.Additive],
      (P.complex (record H) (wheel.turn (record H))).Acyclic)
    (h₀ : ∀ (H : C ⥤ Dual.{v}) [H.Additive], (P.complex H 0).Acyclic)
    (T : C ⥤ E) [T.Additive] (z : T ⟶ T) : (P.complex T z).Acyclic := by
  rw [acyclic_iff]
  intro i
  have key (Z : E) (x : T.obj (X (i+1)) ⟶ Z) (hx : P.step T z i ≫ x = 0) :
      ∃ y, P.step T z (i+1) ≫ y = x := by
    have e (j) : (watch Z).map (P.step T z j) =
        P.step (T ⋙ watch Z) (Functor.whiskerRight z (watch Z)) j := by
      rw [Ink.step, Functor.map_add, Functor.map_comp]
      rfl
    rw [← watch_get, e] at hx
    obtain ⟨y,hy⟩ := lift P _ (h _) (h₀ _) (Functor.whiskerRight z (watch Z)) i x hx
    exact ⟨y, by rw [← watch_get, e]; exact hy⟩
  obtain ⟨y,hy⟩ := key _ _ (cokernel.condition _)
  refine ⟨P.step_step .., (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  change kernel.ι (P.step T z (i+1)) ≫ cokernel.π (P.step T z i) = 0
  rw [← hy, kernel.condition_assoc, zero_comp]

end Studio
end BSD.P4.Weft


namespace BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

universe v w u

open P5.Delta Tape Studio

variable {C : Type*} [Category.{v} C] {J : C}

/-- A winding pencil with source two-term model and a prescribed first term. -/
structure Portrait (X : ℤ → C) (φ : J ⟶ J) where
  d₀ (i : ℤ) : X i ⟶ X (i+1)
  d₁ (i : ℤ) : X i ⟶ X (i+1)
  column : J ⟶ X 1

namespace Portrait

variable [Preadditive C] {X : ℤ → C} {φ : J ⟶ J} (P : Portrait X φ)

section
variable {D : Type*} [Category* D] [Abelian D] (T : C ⥤ D) (u : Wheel D)

abbrev charge (φ : J ⟶ J) (T : C ⥤ D) (u : Wheel D) :=
  Glide.factor (𝟙 J) (-φ) T (u.turn T)

abbrev stroke (i : ℤ) :=
  Glide.factor (P.d₀ i) (P.d₁ i) T (u.turn T)

/-- A rendering with invertible winding:
differential squares to zero and there is a quasi-isomorphism
from the two-term model with prescribed first term. -/
def Paints : Prop :=
  ∃ h, ∃ q : Model (charge φ T u) ⟶ CochainComplex.of _ (P.stroke T u) h,
    QuasiIso q ∧ q.f 1 = T.map P.column

end

/-- The required tests: a rendering exists after Laurent extension,
for any additive functor to dual abelian groups. -/
def Poses : Prop :=
  ∀ (H : C ⥤ Dual.{w}) [H.Additive], P.Paints (record H) wheel

/-- The square-zero condition as polynomial identity, by comparing in
dual abelian groups and testing on representables. -/
lemma sq (h : P.Poses.{v,v}) (i : ℤ) :
    (P.d₀ i ≫ P.d₀ (i+1) = 0) ∧
    (P.d₀ i ≫ P.d₁ (i+1) + P.d₁ i ≫ P.d₀ (i+1) = 0) ∧
    (P.d₁ i ≫ P.d₁ (i+1) = 0) := by
  obtain ⟨h,-⟩ := h (watch (X (i+1+1)))
  have hh (x) : scan (P.stroke (record (watch (X (i+1+1)))) wheel i)
      (scan (P.stroke (record (watch (X (i+1+1)))) wheel (i+1)) x) = 0 := by
    rw [← scan_comp, h, scan_zero]
  simp only [stroke, scan_factor] at hh
  have := line_line hh (𝟙 _)
  simp only [watch_get, Category.comp_id] at this
  rw [add_comm (_ ≫ _)]
  exact this

abbrev second := P.column ≫ P.d₀ 1

variable [IsIso φ]

/-- On a Laurent test, evaluate the chain condition on the monomial
`x tⁿ` (in the dual). Thus `1-t φ` applied to `g(x tⁿ)` is supported
in exponents `n, n+1`, forcing `g(x tⁿ)` supported at `n`. Comparing
coefficients now identifies that second map and ensures the linear-coefficient
chain identity for it. -/
lemma monomial (H : C ⥤ Dual)
    (g : (record H).obj J ⟶ (record H).obj (X 2))
    (e : (record H).map P.column ≫ P.stroke (record H) wheel 1 =
      charge φ (record H) wheel ≫ g)
    (x : (H.obj (X 2)).unop) (n : ℤ) :
    scan g (Finsupp.single n x) = Finsupp.single n (Studio.get (H.map P.second) x) ∧
      Studio.get (H.map (P.column ≫ P.d₁ 1)) x =
        Studio.get (H.map ((-φ) ≫ P.second)) x := by
  have key := congrArg
    (fun f : (record H).obj J ⟶ (record H).obj (X 2) => scan f (Finsupp.single n x)) e.symm
  simp only [scan_comp, stroke, charge, scan_factor, scan_record] at key
  erw [line_single, map_add, send_single, send_single,
    ← get_comp, ← H.map_comp, ← get_comp, ← H.map_comp] at key
  have : IsIso (-φ) := ⟨-inv φ, by simp, by simp⟩
  obtain ⟨u,hu,hv,hq⟩ := line_thin (get_injective _) (get_injective _) key
  rw [H.map_id, get_id] at hu
  subst u
  exact ⟨hq, by rw [H.map_comp (-φ), get_comp]; exact hv.symm⟩

omit [IsIso φ] in
lemma chain_step {D : Type*} [Category* D] [Abelian D] {T : C ⥤ D} {u : Wheel D} {h}
    (q : Model (charge φ T u) ⟶ CochainComplex.of _ (P.stroke T u) h)
    (hq : q.f 1 = T.map P.column) :
    T.map P.column ≫ P.stroke T u 1 = charge φ T u ≫ q.f 2 := by
  have := q.comm 1 (1+1)
  have e : (CochainComplex.of _ (P.stroke T u) h).d 1 (1+1) = P.stroke T u 1 :=
    CochainComplex.of_d _ (P.stroke T u) 1
  rw [hq,e] at this
  exact this

lemma linear (h : P.Poses.{v,v}) :
    P.column ≫ P.d₁ 1 = (-φ) ≫ P.second := by
  obtain ⟨_,q,-,hq⟩ := h (watch (X 2))
  let x : ((watch (X 2)).obj (X 2)).unop := 𝟙 (X 2)
  have := (P.monomial _ _ (P.chain_step q hq) x 0).2
  dsimp only [x] at this
  erw [watch_get, watch_get, Category.comp_id, Category.comp_id] at this
  exact this

@[instance_reducible]
def glide (h : P.Poses.{v,v}) : Glide X (𝟙 J) (-φ) where
  d₀ := P.d₀
  d₁ := P.d₁
  sq₀ i := (P.sq h i).1
  cross i := (P.sq h i).2.1
  sq₁ i := (P.sq h i).2.2
  f := P.column
  g := P.second
  comm₀ := (Category.id_comp _).symm
  comm₁ := P.linear h
  cycle₀ := by
    change (P.column ≫ P.d₀ 1) ≫ P.d₀ (1+1) = 0
    rw [Category.assoc, (P.sq h 1).1, comp_zero]
  cycle₁ := by
    change P.second ≫ P.d₁ (1+1) = 0
    have : IsIso (-φ) := ⟨-inv φ, by simp, by simp⟩
    rw [← cancel_epi (-φ), ← Category.assoc, ← P.linear h,
      Category.assoc, (P.sq h 1).2.2, comp_zero, comp_zero]

lemma laurent_quasi (h : P.Poses.{v,v}) (h' : P.Poses.{v,w})
    (H : C ⥤ Dual.{w}) [H.Additive] :
    QuasiIso ((P.glide h).arrow (record H) (wheel.turn (record H))) := by
  obtain ⟨_,q,Q,hq⟩ := h' H
  suffices q = (P.glide h).arrow (record H) (wheel.turn (record H)) by
    rw [← this]
    exact Q
  refine Model.ext hq ?_
  change q.f 2 = (record H).map P.second
  apply scan_ext
  intro p
  rw [scan_record]
  change ℤ →₀ (H.obj (X 2)).unop at p
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p r ih jh => rw [map_add, map_add, ih, jh]
  | single n x =>
    erw [send_single]
    exact (P.monomial _ _ (P.chain_step q hq) x n).1

/-- If we know acyclicity on the zero fiber, then we have quasi-isomorphism
even for any (not necessarily invertible) specialization. -/
theorem flows [HasZeroObject C] [HasBinaryBiproducts C]
    (h : P.Poses.{v,v}) (h' : P.Poses.{v,w})
    (h₀ : ∀ (H : C ⥤ Dual.{w}) [H.Additive], ((P.glide h).complex H 0).Acyclic) :
    (P.glide h).Flows.{w,u} := by
  intro E _ _ T _ z
  rw [← Glide.acyclic_cone]
  refine playback _ ?_ ?_ T z
  · intro H _
    rw [Glide.acyclic_cone]
    exact P.laurent_quasi h h' H
  · intro H _
    rw [Glide.acyclic_cone]
    have a : (Model (Glide.factor (𝟙 J) (-φ) H 0)).Acyclic := by
      rw [Model.acyclic, Glide.factor, NatTrans.app_zero, comp_zero, add_zero, H.map_id]
      infer_instance
    refine ⟨fun i => ?_⟩
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (a i).isZero_homology.isIso (h₀ H i).isZero_homology _

end Portrait
end BSD.P4.Weft

end OAI.NumberTheory.BirchSwinnertonDyer
