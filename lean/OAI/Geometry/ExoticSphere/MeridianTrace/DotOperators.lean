import OAI.CategoryTheory.DG.BalancedTensor
import OAI.CategoryTheory.DG.Massey
import OAI.CategoryTheory.DGCat.PathObject

/-!
Over a base concentrated in degree zero, module endomorphisms act on tensor products and give
annihilation tests on cycles.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

variable {X Y Z : Cochain}

def ConcentratedInZero (X : Cochain) : Prop :=
  ∀ ⦃i : Degree⦄, i.1 ≠ 0 → ∀ ⦃x⦄, x ∈ X.G i → x = 0

def ConcentratedHoms (A : DGCat) : Prop := ∀ a b, ConcentratedInZero (A.homComplex a b)

@[elab_as_elim]
lemma ConcentratedInZero.ind (h : ConcentratedInZero X) {P : X → Prop}
    (gr : ∀ i : Degree, i.1 = 0 → ∀ x ∈ X.G i, P x)
    (add : ∀ x y, P x → P y → P (x+y)) (x) : P x := by
  refine X.cx.toGrading.induction x ?_ add
  intro i x hx
  by_cases g : i.1 = 0
  · exact gr i g x hx
  · rw [h g hx]
    exact gr 0 rfl _ (Submodule.zero_mem _)

lemma ConcentratedInZero.cycle (h : ConcentratedInZero X) (x) : X.d x = 0 := by
  induction x using h.ind with
  | gr i gi x hx => exact h (by simp [gi,step]) (X.cx.d_mem hx)
  | add => simp [*]

lemma ConcentratedInZero.diff (h : ConcentratedInZero X) (p : Pairing X Y Z) (x y) :
    Z.d (p.e x y) = p.e x (Y.d y) := by
  induction x using h.ind with
  | gr i gi x hx => rw [p.diff hx, h.cycle]; simp [sign,gi]
  | add => simp [*]

lemma ConcentratedInZero.turn (h : ConcentratedInZero X) (p : Pairing X Y Z) (x y) :
    p.braided.e y x = p.e x y := by
  induction x using h.ind with
  | gr i gi x hx =>
    induction y using Y.cx.toGrading.induction with
    | H _ _ hy => rw [p.braided_apply hx hy]; simp [gi,koszulSign]
    | A => simp [*]
  | add => simp [*]

open OAI.CategoryTheory.DG.Grassmann (chainHom tensorVec)

variable {A B : DGCat} (R : DGModule (opp.obj A)) (P : DGModule A)

def tensorPairing (a : A.Obj) : Pairing (P.C a) (R.C a) (balancedTensor R P) :=
  Grassmann.asPair (coend.leg (P.externalTensor R) a)

lemma tensorPairing_bi (a) (x y) :
    Grassmann.bi (tensorPairing R P a) x y = Grassmann.balancedPair R P a y x :=
  Grassmann.bi_asPair _ x y

lemma tensorPairing_balance' {a b} (x : A.homComplex a b) (p r) :
    (tensorPairing R P b).e ((P.act a b).braided.e p x) r =
      (tensorPairing R P a).e p ((R.act b a).e x r) := by
  refine (Grassmann.assoc_iff (P.act a b).braided (tensorPairing R P b) (R.act b a)
      (tensorPairing R P a)).mp ?_ p x r
  intro y s z
  rw [Grassmann.bi_transform, tensorPairing_bi, tensorPairing_bi]
  exact (Grassmann.balancedPair_balance R P s z y).symm

lemma tensorPairing_balance (dry : ConcentratedHoms A) {a b} (x : A.homComplex a b) (p r) :
    (tensorPairing R P b).e ((P.act a b).e x p) r =
      (tensorPairing R P a).e p ((R.act b a).e x r) := by
  rw [← tensorPairing_balance', (dry _ _).turn]

lemma tensorPairing_over {S : DGModule (opp.obj B)} {Q : DGModule B} {i : A ⟶ B}
    (u : R ⟶ DGModule.restrict (opp.map i) S) (v : P ⟶ DGModule.restrict i Q) (a p r) :
    chainHom (balancedTensor.over u v) ((tensorPairing R P a).e p r) =
      (tensorPairing S Q (i.obj a)).e (v.app a p) (u.app a r) := by
  refine (Grassmann.pair_naturality_iff _ _ (v.app a) (u.app a) _).mp ?_ p r
  intro x y
  erw [tensorPairing_bi, tensorPairing_bi]
  exact balancedTensor.over_balancedPair u v a _ _

lemma tensorPairing_span {V : Submodule ℂ (balancedTensor R P)}
    (h : ∀ a p r, (tensorPairing R P a).e p r ∈ V) (z : balancedTensor R P) :
    z ∈ V := by
  have e : ModuleCat.ofHom V.mkQ = 0 := by
    refine Limits.Multicofork.IsColimit.hom_ext
      ((CoendDiagram.fork (P.externalTensor R)).isColimitMapOfPreserves Chains.vectors (CoendDiagram.colim _))
      (fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    refine (Submodule.Quotient.mk_eq_zero V).mpr ?_
    change chainHom (coend.leg (P.externalTensor R) a) x ∈ V
    induction x using Tensor.ind with
    | hp => exact h a _ _
    | ha _ _ h k => rw [CochainMap.map_add]; exact Submodule.add_mem _ h k
  exact (Submodule.Quotient.mk_eq_zero V).mp (ConcreteCategory.congr_hom e z)

@[elab_as_elim]
lemma tensorPairing_ind {L : balancedTensor R P → Prop}
    (zero : L 0)
    (add : ∀ x y, L x → L y → L (x+y))
    (gr : ∀ a i j, ∀ p ∈ (P.C a).G i, ∀ r ∈ (R.C a).G j,
      L ((tensorPairing R P a).e p r))
    (x) : L x := by
  let V : Submodule ℂ (balancedTensor R P) :=
    { carrier := {x | ∀ z : ℂ, L (z • x)}
      zero_mem' := fun _ => by rw [smul_zero]; exact zero
      add_mem' := fun {x y} hx hy z => by rw [smul_add]; exact add _ _ (hx z) (hy z)
      smul_mem' := fun c x hx z => by rw [smul_smul]; exact hx _ }
  rw [← one_smul ℂ x]
  refine tensorPairing_span R P (V := V) ?_ x 1
  intro a p r
  induction p using (P.C a).cx.toGrading.induction with
  | H i p hp =>
    induction r using (R.C a).cx.toGrading.induction with
    | H j r hr =>
      intro z
      rw [← _root_.map_smul]
      exact gr a i j p hp _ (Submodule.smul_mem _ z hr)
    | A _ _ h k => rw [_root_.map_add]; exact V.add_mem h k
  | A _ _ h k => rw [_root_.map_add,LinearMap.add_apply]; exact V.add_mem h k

lemma tensorPairing_grade {L : balancedTensor R P → Prop} {g : Degree}
    (zero : L 0) (add : ∀ x y, L x → L y → L (x+y))
    (gr : ∀ a i j, i+j = g → ∀ p ∈ (P.C a).G i, ∀ r ∈ (R.C a).G j,
      L ((tensorPairing R P a).e p r))
    {x} (hx : x ∈ (balancedTensor R P).G g) : L x := by
  obtain ⟨x, rfl⟩ := hx
  induction x using tensorPairing_ind R P with
  | zero => rw [map_zero]; exact zero
  | add _ _ h k => rw [_root_.map_add]; exact add _ _ h k
  | gr a i j p hp r hr =>
    obtain ⟨z, hz⟩ := (tensorPairing R P a).deg hp hr
    rw [← hz]
    by_cases e : i+j = g
    · cases e; rw [Grading.proj_idempotent, hz]
      exact gr a i j rfl p hp r hr
    · rw [Grading.proj_orthogonal _ _ _ z (Ne.symm e)]
      exact zero

open Limits
variable (dry : ConcentratedHoms A)
include dry

private lemma row_box {a b} (x : A.homComplex a b) (p : P.C a) (r : R.C b) :
    (((P.externalTensor R).row a).act b a).e x (tensorVec p r) =
      tensorVec p ((R.act b a).e x r) := by
  erw [← (dry _ _).turn (((P.externalTensor R).row a).act b a), ← (dry _ _).turn (R.act b a)]
  refine (Grassmann.assoc_iff (product (P.C a) (R.C b))
      ((((P.externalTensor R).row a).act b a).braided)
    (R.act b a).braided (product (P.C a) (R.C a))).mp ?_ p r x
  intro p r x
  rw [Grassmann.bi_transform, Grassmann.bi_transform, Grassmann.bi_product, Grassmann.bi_product]
  change Grassmann.act ((P.externalTensor R).row a) x (Grassmann.externalPair P R p r) = _
  rw [Grassmann.act_row, Grassmann.act_externalPair, Grassmann.act_ident]
  rfl

omit dry in
private lemma col_box {a b} (x : A.homComplex a b) (p : P.C a) (r : R.C b) :
    (((P.externalTensor R).column b).act a b).e x (tensorVec p r) =
      tensorVec ((P.act a b).e x p) r := by
  refine ((Grassmann.assoc_iff (P.act a b) (product (P.C b) (R.C b))
    (product (P.C a) (R.C b)) (((P.externalTensor R).column b).act a b)).mp ?_ x p r).symm
  intro x p r
  rw [Grassmann.bi_product, Grassmann.bi_product]
  change _ = Grassmann.act ((P.externalTensor R).column b) x (Grassmann.externalPair P R p r)
  rw [Grassmann.act_column, Grassmann.act_externalPair, Grassmann.act_ident]
  rfl

lemma tensorPairing_lift {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ∀ a, P.C a →ₗ[ℂ] R.C a →ₗ[ℂ] V)
    (h : ∀ {a b} (x : A.homComplex a b) (p r),
      f a p ((R.act b a).e x r) = f b ((P.act a b).e x p) r) :
    ∃ l : balancedTensor R P →ₗ[ℂ] V, ∀ a p r, l ((tensorPairing R P a).e p r) = f a p r := by
  let k a : (P.externalTensor R).C (a, a) →ₗ[ℂ] V := TensorProduct.lift (f a)
  have e {a b} (x : A.homComplex a b) (m : (P.externalTensor R).C (a, b)) :
      k a (((P.externalTensor R).row a).act b a |>.e x m) =
        k b (((P.externalTensor R).column b).act a b |>.e x m) := by
    induction m using Tensor.ind with
    | ha _ _ e₁ e₂ => rw [_root_.map_add,_root_.map_add,_root_.map_add,_root_.map_add,e₁,e₂]
    | hp p r =>
      change k a (((P.externalTensor R).row a).act b a |>.e x (tensorVec p r)) =
        k b (((P.externalTensor R).column b).act a b |>.e x (tensorVec p r))
      rw [row_box R P dry, col_box R P]
      exact h x p r
  let index := (CoendDiagram.index (P.externalTensor R)).map Chains.vectors
  let i a : index.right a ⟶ ModuleCat.of ℂ V := ModuleCat.ofHom (k a)
  have c (u) : index.fst u ≫ i u.1 = index.snd u ≫ i u.2 := by
    obtain ⟨a, b⟩ := u
    refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    induction z using Tensor.ind with
    | hp x m => exact e x m
    | ha _ _ p q => rw [_root_.map_add,_root_.map_add,p,q]
  let HC :=
    (CoendDiagram.fork (P.externalTensor R)).isColimitMapOfPreserves Chains.vectors
      (CoendDiagram.colim _)
  exact ⟨(Multicofork.IsColimit.desc HC i c).hom, fun a p r =>
    ConcreteCategory.congr_hom (Multicofork.IsColimit.fac HC i c a) (tensorVec p r)⟩

omit dry

structure GradedOperator (P : DGModule A) (g : Degree) where
  app (a) : P.C a →ₗ[ℂ] P.C a
  deg {a i p} : p ∈ (P.C a).G i → app a p ∈ (P.C a).G (i+g)
  linear {a b} (x : A.homComplex a b) (p) :
    app b ((P.act a b).e x p) = (P.act a b).e x (app a p)

namespace GradedOperator
variable {P} {g : Degree}

def zero (P : DGModule A) (g : Degree) : GradedOperator P g where
  app _ := 0
  deg _ := Submodule.zero_mem _
  linear _ _ := (map_zero _).symm

def sq (J : GradedOperator P g) : GradedOperator P (g+g) where
  app a := (J.app a).comp (J.app a)
  deg hp := by rw [← add_assoc]; exact J.deg (J.deg hp)
  linear x p := by simp only [LinearMap.coe_comp,Function.comp_apply,J.linear]

private lemma exists_tensorOperator (J : GradedOperator P g) (dry : ConcentratedHoms A) :
    ∃ l : balancedTensor R P →ₗ[ℂ] balancedTensor R P, ∀ a p r, l ((tensorPairing R P a).e p r) =
      (tensorPairing R P a).e (J.app a p) r :=
  tensorPairing_lift R P dry (fun a => (tensorPairing R P a).e.comp (J.app a)) (by
    intro a b x p r
    simp only [LinearMap.coe_comp, Function.comp_apply, J.linear, tensorPairing_balance R P dry])

def tensorOperator (J : GradedOperator P g) (dry : ConcentratedHoms A) :
    balancedTensor R P →ₗ[ℂ] balancedTensor R P :=
  (exists_tensorOperator R J dry).choose

include dry
lemma tensorOperator_tensorPairing (J : GradedOperator P g) (a p r) :
    J.tensorOperator R dry ((tensorPairing R P a).e p r) = (tensorPairing R P a).e (J.app a p) r :=
  (exists_tensorOperator R J dry).choose_spec a p r

lemma tensorOperator_zero (z) : (zero P g).tensorOperator R dry z = 0 := by
  induction z using tensorPairing_ind R P with
  | gr => rw [tensorOperator_tensorPairing]; simp [zero]
  | zero => rw [map_zero]
  | add => simp [*]

lemma tensorOperator_sq (J : GradedOperator P g) (z) :
    J.sq.tensorOperator R dry z = J.tensorOperator R dry (J.tensorOperator R dry z) := by
  induction z using tensorPairing_ind R P with
  | gr => rw [tensorOperator_tensorPairing,tensorOperator_tensorPairing,tensorOperator_tensorPairing]; rfl
  | zero => simp
  | add => simp [*]

lemma tensorOperator_deg (J : GradedOperator P g) {i z} (hz : z ∈ (balancedTensor R P).G i) :
    J.tensorOperator R dry z ∈ (balancedTensor R P).G (g+i) := by
  refine tensorPairing_grade R P (L := fun z => J.tensorOperator R dry z ∈ (balancedTensor R P).G
      (g+i)) ?_ ?_ ?_ hz
  · rw [map_zero]; exact Submodule.zero_mem _
  · intros; rw [_root_.map_add]; exact Submodule.add_mem _ ‹_› ‹_›
  · rintro a i j rfl p hp r hr
    rw [tensorOperator_tensorPairing, ← add_assoc, add_comm g]
    exact (tensorPairing R P a).deg (J.deg hp) hr

/-- Differential prescription on an odd operator. -/
def Bound (J : GradedOperator P g) (E : GradedOperator P (g+step)) : Prop :=
  ∀ a p, (P.C a).d (J.app a p) = E.app a p - J.app a ((P.C a).d p)

lemma tensorOperator_bound {J : GradedOperator P g} {E : GradedOperator P (g+step)}
    (odd : sign ℂ g = -1) (h : J.Bound E) (z) :
    (balancedTensor R P).d (J.tensorOperator R dry z) = E.tensorOperator R dry z -
      J.tensorOperator R dry ((balancedTensor R P).d z) := by
  induction z using tensorPairing_ind R P with
  | zero => simp
  | add _ _ x y => rw [_root_.map_add,_root_.map_add,_root_.map_add,_root_.map_add,_root_.map_add,x,y]; abel
  | gr a _ _ _ hp =>
    rw [tensorOperator_tensorPairing, (tensorPairing R P a).diff (J.deg hp), h, map_sub,
        (tensorPairing R P a).diff hp,
      sign_add, odd, _root_.map_add, _root_.map_smul, tensorOperator_tensorPairing, tensorOperator_tensorPairing, tensorOperator_tensorPairing,
      LinearMap.sub_apply, mul_neg_one, neg_smul]
    abel

def Over {i : A ⟶ B} {Q : DGModule B} (J : GradedOperator P g) (K : GradedOperator Q g)
    (v : P ⟶ DGModule.restrict i Q) : Prop :=
  ∀ a p, v.app a (J.app a p) = K.app (i.obj a) (v.app a p)

lemma tensorOperator_over {i : A ⟶ B} {S : DGModule (opp.obj B)} {Q : DGModule B}
    (dry' : ConcentratedHoms B) {J : GradedOperator P g} {K : GradedOperator Q g}
    (u : R ⟶ DGModule.restrict (opp.map i) S)
    {v : P ⟶ DGModule.restrict i Q} (h : J.Over K v) (z) :
    chainHom (balancedTensor.over u v) (J.tensorOperator R dry z) =
      K.tensorOperator S dry' (chainHom (balancedTensor.over u v) z) := by
  induction z using tensorPairing_ind R P with
  | zero => simp
  | add => simp [*]
  | gr => rw [tensorOperator_tensorPairing, tensorPairing_over, tensorPairing_over, tensorOperator_tensorPairing, h]

end GradedOperator
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

open OAI.CategoryTheory.DG.Massey MonoidalCategory
open OAI.CategoryTheory.DG.Grassmann
open OAI.CategoryTheory.DG.DGModule (restrict)

variable {T : Morita.DGAlgebra} {A B : DGCat}

def Intertwines {X Y : Cochain} (u : ModuleAction T X) (v : ModuleAction T Y) (f : X ⟶ Y) : Prop :=
  ∀ x z, Grassmann.map f (bi u.mul x z) = bi v.mul x (Grassmann.map f z)

lemma intertwines_id {X : Cochain} (u : ModuleAction T X) : Intertwines u u (𝟙 X) := by
  intro x z
  rw [map_id, map_id]

lemma Intertwines.freeCohomology_iff {X Y : Cochain} {u : ModuleAction T X} {v : ModuleAction T Y}
    {f : X ⟶ Y} (h : Intertwines u v f) (we : WeakEq f) :
    u.FreeCohomology ↔ v.FreeCohomology := by
  let k := Morita.CohomologyMap.ofMap (chainHom f)
  have b : Function.Bijective k := (quasi_iff_total _).mp we
  have e (x z) : chainHom f (u.mul.e x z) = v.mul.e x (chainHom f z) :=
    (pair_naturality_iff u.mul v.mul (𝟙 _) f f).mp
      (fun _ _ => by rw [map_id]; exact h _ _) x z
  have iff (z) : Function.Bijective (u.mul.H.e.flip z) ↔
      Function.Bijective (v.mul.H.e.flip (k z)) := by
    have t : ⇑(v.mul.H.e.flip (k z)) = k ∘ (u.mul.H.e.flip z) := by
      funext x
      obtain ⟨_, _, rfl⟩ := X.surj z
      obtain ⟨_, _, rfl⟩ := (complex T).surj x
      exact Cochain.cl_congr _ (e ..).symm
    rw [t]
    exact (b.of_comp_iff' _).symm
  constructor
  · rintro ⟨z, hz, g⟩; exact ⟨k z, k.map_degree hz, (iff z).mp g⟩
  · rintro ⟨z, hz, g⟩
    obtain ⟨t, rfl⟩ := b.surjective z
    exact ⟨t, k.reflects_degree b.injective hz, (iff t).mpr g⟩

def mainWire (T : Morita.DGAlgebra) : ModuleAction T (complex T) :=
  ⟨Massey.product T, fun _ _ _ => (T.assoc ..).symm⟩

lemma main_flicker (T : Morita.DGAlgebra) : (mainWire T).FreeCohomology := by
  refine ⟨T.bundled.one (), T.one_degree (), ?_⟩
  convert Function.bijective_id (α := Morita.Cohomology (complex T)) using 1
  funext x
  obtain ⟨_, _, rfl⟩ := (complex T).surj x
  exact Cochain.cl_congr _ (T.comp_id ..)

structure CommutingRightModule (T : Morita.DGAlgebra) (A : DGCat) where
  R : DGModule (opp.obj A)
  moduleAction (a) : ModuleAction T (R.C a)
  comm {a b} (x) (y : GrassmannHom (opp.obj A) a b) (r) :
    bi (moduleAction b).mul x (act R y r) = act R y (bi (moduleAction a).mul x r)

namespace CommutingRightModule

abbrev pre (c : CommutingRightModule T B) (i : A ⟶ B) : CommutingRightModule T A where
  R := restrict (opp.map i) c.R
  moduleAction a := c.moduleAction (i.obj a)
  comm x y r := by rw [act_restrict,act_restrict]; exact c.comm x _ r

def ofKernel (K : DGModule (T.toCategory ⊗ opp.obj A)) : CommutingRightModule T A where
  R := K.row ()
  moduleAction a := ⟨(K.column a).act () (), fun x y z => ((K.column a).assoc' x y z).symm⟩
  comm x y r := commute K x y r

variable (c : CommutingRightModule T A) (P : DGModule A)

def Carries {i : A ⟶ B} (d : CommutingRightModule T B)
    (f : c.R ⟶ restrict (opp.map i) d.R) : Prop :=
  ∀ a, Intertwines (c.moduleAction a) (d.moduleAction (i.obj a)) (f.app a)

private def gradedOperator (x : Grassmann (complex T)) :
    Grassmann (balancedTensor c.R P) → Grassmann (balancedTensor c.R P) :=
  balancedTensor.desc _ _ (fun a r p => balancedPair c.R P a (bi (c.moduleAction a).mul x r) p)
    (fun _ _ => (evenLinear_balancedPair_left ..).comp (evenLinear_bi_right ..))
    (fun _ _ => evenLinear_balancedPair_right ..)
    (by intro a b y r p; dsimp only; erw [c.comm, balancedPair_balance])

private lemma gradedOperator_stitch (x a r p) :
    gradedOperator c P x (balancedPair c.R P a r p) =
      balancedPair c.R P a (bi (c.moduleAction a).mul x r) p := balancedTensor.desc_balancedPair ..

private lemma soft_gradedOperator (x) : EvenLinear (gradedOperator c P x) :=
  balancedTensor.evenLinear_desc ..

private def tensorAction : Pairing (complex T) (balancedTensor c.R P) (balancedTensor c.R P) :=
  asPair (pairingMap (gradedOperator c P)
    (balancedPair_external _ (soft_gradedOperator c P) (by
      intro a r p
      simp only [gradedOperator_stitch]
      exact (evenLinear_balancedPair_left ..).comp (evenLinear_bi_left ..)))
    (soft_gradedOperator c P)
    (fun t x => balancedPair_transform_ext t (soft_gradedOperator ..) (soft_gradedOperator ..)
      (by intros; rw [gradedOperator_stitch,gradedOperator_stitch,transform_balancedPair,transform_bi])))

private lemma bi_tensorAction (x z) :
    bi (tensorAction c P) x z = gradedOperator c P x z :=
  (bi_asPair ..).trans (map_pairingMap ..)

def onTensor : ModuleAction T (balancedTensor c.R P) where
  mul := tensorAction c P
  assoc := (assoc_iff ..).mp (by
    simp only [bi_tensorAction]
    intro x y
    refine balancedPair_ext (soft_gradedOperator ..) ((soft_gradedOperator ..).comp
        (soft_gradedOperator ..)) ?_
    intro a r m
    rw [gradedOperator_stitch, gradedOperator_stitch, gradedOperator_stitch]
    rw [(assoc_iff ..).mpr (c.moduleAction a).assoc x y r])

lemma onTensor_stitch (x a r p) :
    bi (c.onTensor P).mul x (balancedPair c.R P a r p) =
      balancedPair c.R P a (bi (c.moduleAction a).mul x r) p :=
  (bi_tensorAction ..).trans (gradedOperator_stitch ..)

lemma onTensor_over {P} {Q : DGModule B} {d : CommutingRightModule T B}
    {i : A ⟶ B} {f : c.R ⟶ restrict (opp.map i) d.R}
    (hc : c.Carries d f)
    (v : P ⟶ restrict i Q) :
    Intertwines (c.onTensor P) (d.onTensor Q) (balancedTensor.over f v) := by
  intro x
  refine balancedPair_ext ((evenLinear_map _).comp (evenLinear_bi_right ..))
    ((evenLinear_bi_right ..).comp (evenLinear_map _)) ?_
  intro a r p
  rw [onTensor_stitch, balancedTensor.over_balancedPair, balancedTensor.over_balancedPair,
      onTensor_stitch]
  exact congrArg (fun z => balancedPair _ _ _ z _) (hc a x r)

lemma onTensor_tensorPairing (x a p r) :
    (c.onTensor P).mul.braided.e ((tensorPairing c.R P a).e p r) x =
      (tensorPairing c.R P a).e p ((c.moduleAction a).mul.braided.e r x) :=
  (assoc_iff (tensorPairing c.R P a) (c.onTensor P).mul.braided
    (c.moduleAction a).mul.braided (tensorPairing c.R P a)).mp
    (fun _ _ _ => by rw [bi_transform, bi_transform, tensorPairing_bi, tensorPairing_bi]; exact onTensor_stitch ..) p r x

lemma charge_turn (dry : ConcentratedHoms A) {g} (J : GradedOperator P g) (x z) :
    J.tensorOperator c.R dry ((c.onTensor P).mul.braided.e z x) =
      (c.onTensor P).mul.braided.e (J.tensorOperator c.R dry z) x := by
  induction z using tensorPairing_ind c.R P with
  | zero => simp
  | add => simp [*]
  | gr => rw [onTensor_tensorPairing,GradedOperator.tensorOperator_tensorPairing,GradedOperator.tensorOperator_tensorPairing,onTensor_tensorPairing]

lemma charge (dry : ConcentratedHoms A) {g} (odd : sign ℂ g = -1) (J : GradedOperator P g)
    {i x} (hx : x ∈ (complex T).G i) (z) :
    J.tensorOperator c.R dry ((c.onTensor P).mul.e x z) =
      sign ℂ i • (c.onTensor P).mul.e x (J.tensorOperator c.R dry z) := by
  induction z using (balancedTensor c.R P).cx.toGrading.induction with
  | H j z hz =>
    have h := charge_turn c P dry J x z
    rw [Pairing.braided_apply _ hx hz, Pairing.braided_apply _ hx (J.tensorOperator_deg c.R dry hz),
        _root_.map_smul,
      koszulSign_add, koszulSign_comm i g,
      show koszulSign g i = sign ℂ i by unfold koszulSign; rw [zpow_mul, show (-1 : ℂ)^g.1 = -1 from odd]; rfl,
      mul_comm, ← smul_smul] at h
    exact smul_right_injective _ (by unfold koszulSign; exact zpow_ne_zero _ (by simp)) h
  | A => simp [*,smul_add]

end CommutingRightModule
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

open OAI.CategoryTheory.DG.DGModule (restrict pull TrivialFibration)

variable {A B : DGCat} {P : DGModule A} {Q Y : DGModule B}

def LiftingProperty (i : A ⟶ B) (v : P ⟶ restrict i Q) : Prop :=
  ∀ {X Y : DGModule B} (p : X ⟶ Y), TrivialFibration p →
    ∀ (a : P ⟶ restrict i X) (b : Q ⟶ Y), a ≫ (pull i).map p = v ≫ (pull i).map b →
    ∃ l : Q ⟶ X, v ≫ (pull i).map l = a ∧ l ≫ p = b

structure ShiftedMap (Q Y : DGModule B) (g : Degree) where
  app (a) : Q.C a →ₗ[ℂ] Y.C a
  gr {a i p} : p ∈ (Q.C a).G i → app a p ∈ (Y.C a).G (i+(g+step))
  cycle (a p) : (Y.C a).d (app a p) = app a ((Q.C a).d p)
  linear {a b} (x : B.homComplex a b) (p) :
    app b ((Q.act a b).e x p) = (Y.act a b).e x (app a p)

namespace ShiftedMap

def zeroMap (Q Y : DGModule B) (g : Degree) : ShiftedMap Q Y g where
  app _ := 0
  gr _ := Submodule.zero_mem _
  cycle _ _ := map_zero _
  linear _ _ := (map_zero _).symm

variable {g : Degree} (F : ShiftedMap Q Y g)

def shiftGrading (X : Cochain) (g : Degree) : Grading ℂ X where
  proj i := X.cx.proj (i+g)
  proj_idempotent _ := X.cx.proj_idempotent _
  proj_orthogonal i j x e := X.cx.proj_orthogonal _ _ x (fun h => e (add_right_cancel h))
  spans p add gr x := X.cx.spans p (@add) (fun i x hx =>
    gr (i-g) x (by rw [sub_add_cancel]; exact hx)) x

private def coneCx (a) : Complex ℂ (Q.C a × Y.C a) where
  toGrading := (Q.C a).cx.toGrading.prod (shiftGrading (Y.C a) g)
  d := ((Q.C a).d.comp (LinearMap.fst ..)).prod
    (((F.app a).comp (LinearMap.fst ..)) - (Y.C a).d.comp (LinearMap.snd ..))
  d_sq z := Prod.ext ((Q.C a).cx.d_sq z.1) (by
    change F.app a _ - (Y.C a).d (F.app a z.1 - (Y.C a).d z.2) = 0
    rw [map_sub, F.cycle]
    erw [(Y.C a).cx.d_sq]
    simp)
  d_mem {i z} hz := by
    obtain ⟨h, k⟩ := (Grading.mem_prod ..).mp hz
    refine (Grading.mem_prod ..).mpr ⟨(Q.C a).cx.d_mem h, ?_⟩
    change _ ∈ (Y.C a).G (i+step+g)
    rw [add_right_comm]
    exact Submodule.sub_mem _ ((add_assoc i g step).symm ▸ F.gr h) ((Y.C a).cx.d_mem k)

private abbrev cone (a : B.Obj) : Cochain := Cochain.bundle (F.coneCx a)

private lemma cone_gr {a i} {z : F.cone a} :
    z ∈ (F.cone a).G i ↔ z.1 ∈ (Q.C a).G i ∧ z.2 ∈ (Y.C a).G (i+g) :=
  Grading.mem_prod ..

private lemma cone_d {a} (z : F.cone a) :
    (F.cone a).d z = ((Q.C a).d z.1, F.app a z.1 - (Y.C a).d z.2) := rfl

private def conePairing (a b) :
    B.homComplex a b →ₗ[ℂ] F.cone a →ₗ[ℂ] F.cone b where
  toFun x := ((Q.act a b).e x).prodMap ((Y.act a b).e x)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

private lemma conePairing_pair {a b} (x) (z) :
    F.conePairing a b x z = ((Q.act a b).e x z.1, (Y.act a b).e x z.2) := rfl

private def coneAction (dry : ConcentratedHoms B) (a b) :
    Pairing (B.homComplex a b) (F.cone a) (F.cone b) where
  e := F.conePairing a b
  deg {i j x z} hx hz := by
    obtain ⟨h, k⟩ := F.cone_gr.mp hz
    refine F.cone_gr.mpr ⟨(Q.act _ _).deg hx h, ?_⟩
    rw [add_assoc]
    exact (Y.act _ _).deg hx k
  diff {i x} hx z := by
    by_cases e : i.1 = 0
    · rw [(dry _ _).cycle, map_zero, LinearMap.zero_apply, zero_add,
        show sign ℂ i = 1 by simp [sign,e],one_smul,
        conePairing_pair, cone_d, cone_d, conePairing_pair]
      simp only [(dry a b).diff, F.linear, map_sub]
    · rw [dry a b e hx]
      simp

private def coneModule (dry : ConcentratedHoms B) : DGModule B where
  C := F.cone
  act := F.coneAction dry
  assoc' x y z := Prod.ext (Q.assoc' x y z.1) (Y.assoc' x y z.2)
  unit := fun a z => Prod.ext (Q.unit a z.1) (Y.unit a z.2)

private def inclusion (dry : ConcentratedHoms B) (Q Y : DGModule B) (g : Degree) :
    Q ⟶ (zeroMap Q Y g).coneModule dry where
  app a :=
    { map := LinearMap.inl ..
      preservesDegree := @fun _ _ h => ((zeroMap Q Y g).cone_gr).mpr ⟨h, Submodule.zero_mem _⟩
      comm := by
        intro p; refine Prod.ext rfl ?_
        change 0 = 0 - (Y.C a).d 0
        simp }
  linear x p := Prod.ext rfl (map_zero ((Y.act _ _).e x)).symm

open OAI.CategoryTheory.DGCat.PathObject.AcyclicSurjection

variable {Z : DGModule B} (dry : ConcentratedHoms B)
  (u : Y ⟶ Z) (h : ∀ a p, u.app a (F.app a p) = 0)

private def inducedMap (h : ∀ a p, u.app a (F.app a p) = 0) :
    F.coneModule dry ⟶ (zeroMap Q Z g).coneModule dry where
  app a := {
    map := LinearMap.id.prodMap (u.app a).map
    preservesDegree := @fun _ _ hz => ((zeroMap Q Z g).cone_gr).mpr ⟨(F.cone_gr.mp hz).1, (u.app a).preservesDegree (F.cone_gr.mp hz).2⟩
    comm := fun z => Prod.ext rfl (show u.app a (F.app a z.1 - (Y.C a).d z.2) =
      0 - (Z.C a).d (u.app a z.2) from by rw [CochainMap.map_sub,h,(u.app a).commute_d])
  }
  linear x z := Prod.ext rfl (u.linear x z.2)

private lemma thin_inducedMap (hu : TrivialFibration u) :
    TrivialFibration (F.inducedMap dry u h) := by
  intro a
  apply (boundaryLifting_iff _).mp
  rintro i ⟨p, q⟩ ⟨x, y⟩ ⟨gr, cl⟩ gr' e
  obtain ⟨_, gq⟩ := F.cone_gr.mp gr
  obtain ⟨gx, gy⟩ := (zeroMap Q Z g).cone_gr.mp gr'
  have cp : F.app a p - (Y.C a).d q = 0 := congrArg Prod.snd cl
  have ex : p = (Q.C a).d x := congrArg Prod.fst e
  have ey : u.app a q = 0 - (Z.C a).d y := congrArg Prod.snd e
  subst p
  have gz : F.app a x - q ∈ (Y.C a).cx.cycles (i+g+step) := by
    refine ⟨Submodule.sub_mem _ ?_ ?_, ?_⟩
    · rw [add_assoc]; exact F.gr gx
    · rw [add_right_comm]; exact gq
    · change (Y.C a).d _ = 0
      rw [map_sub, F.cycle]; exact cp
  obtain ⟨w, gw, uw, dw⟩ := (boundaryLifting_iff _).mpr (hu a) _ _ _ gz gy (by rw [CochainMap.map_sub, h, ey]; simp)
  exact ⟨(x, w), F.cone_gr.mpr ⟨gx, gw⟩, Prod.ext rfl uw, Prod.ext rfl
    (show F.app a x - (Y.C a).d w = q from by rw [dw]; abel)⟩

end ShiftedMap

variable {g : Degree}

def GradedOperator.AnnihilatedBy (J : GradedOperator Q g) (u : Q ⟶ Y) : Prop :=
  ∀ a p, u.app a (J.app a p) = 0

def GradedOperator.Cycle (E : GradedOperator Q g) : Prop :=
  ∀ a p, (Q.C a).d (E.app a p) = E.app a ((Q.C a).d p)

lemma LiftingProperty.fire {i : A ⟶ B} {v : P ⟶ restrict i Q} (basin : LiftingProperty i v)
    (dry : ConcentratedHoms B) {u : Q ⟶ Y} (hu : TrivialFibration u)
    {E : GradedOperator Q (g+step)} (cy : E.Cycle) (sn : E.AnnihilatedBy u)
    {E' : GradedOperator P (g+step)} (ee : E'.Over E v)
    {J : GradedOperator P g} (d : J.Bound E') (js : J.AnnihilatedBy (v ≫ (pull i).map u)) :
    ∃ K : GradedOperator Q g, K.Bound E ∧ K.AnnihilatedBy u ∧ J.Over K v := by
  let F : ShiftedMap Q Q g := ⟨E.app, E.deg, cy, E.linear⟩
  let rod : P ⟶ restrict i (F.coneModule dry) := {
    app a := {
      map := (v.app a).map.prod ((v.app a).map.comp (J.app a))
      preservesDegree := @fun _ _ h => F.cone_gr.mpr ⟨(v.app a).preservesDegree h, (v.app a).preservesDegree (J.deg h)⟩
      comm := fun p => Prod.ext ((v.app a).commute_d p) (by
        change v.app a (J.app a ((P.C a).d p)) =
          E.app _ (v.app a p) - ((restrict i Q).C a).d (v.app a (J.app a p))
        erw [← (v.app a).commute_d, d, CochainMap.map_sub, ee]
        abel)
    }
    linear := @fun a b x p => Prod.ext (v.linear x p) (by
      change v.app b (J.app b ((P.act a b).e x p)) =
        ((restrict i Q).act a b).e x (v.app a (J.app a p))
      rw [J.linear, v.linear])
  }
  obtain ⟨l, ls, lt⟩ := basin _ (F.thin_inducedMap dry u sn hu)
    rod (ShiftedMap.inclusion dry Q Y g)
    (DGModule.hom_ext fun a p => Prod.ext rfl (js a p))
  have fst (a p) : (l.app a p).1 = p := congrArg (fun f => (f.app a p).1) lt
  refine ⟨⟨fun a => (LinearMap.snd ..).comp (l.app a).map,
    @fun a _ _ h => (F.cone_gr.mp ((l.app a).preservesDegree h)).2,
    @fun _ _ x p => congrArg Prod.snd (l.linear x p)⟩,
    ?_, fun a p => congrArg (fun f => (f.app a p).2) lt,
    fun a p => congrArg (fun f => (f.app a p).2) ls.symm⟩
  intro a p
  have e : (l.app a ((Q.C a).d p)).2 =
      E.app a (l.app a p).1 - (Q.C a).d (l.app a p).2 :=
    congrArg Prod.snd ((l.app a).commute_d p)
  rw [fst] at e
  change (Q.C a).d (l.app a p).2 = E.app a p - (l.app a ((Q.C a).d p)).2
  rw [e]; abel

end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
