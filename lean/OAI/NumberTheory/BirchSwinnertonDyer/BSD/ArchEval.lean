module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Snap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# Evaluation of exact arch matrices

For coefficient Ban categories, `A.eval i` evaluates any exact arch matrix
at one index. The evaluations are jointly faithful and jointly full with
the expected support and scaled weight conditions. Support is closed in
the cost topology when the coefficient support is.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}
variable {I : Type} (A : Arch W I) (i : I)

/-- Evaluation into raw matrices. -/
abbrev glance : A.exact.Cat ⥤ Raw (End W) := Log.Proj.eval _ i

/-- Evaluation into Ban, with max gauge. -/
abbrev eval : A.exact.Cat ⥤ Ban 𝕜 P := A.glance i ⋙ Ban.evalEnd W

variable {X Y Z : A.exact.Cat}

/-- Return to raw. -/
def read (f : (A.eval i).obj X ⟶ (A.eval i).obj Y) :
    (A.glance i).obj X ⟶ (A.glance i).obj Y :=
  (Ban.evalEnd W).preimage f

lemma map_read (f : (A.eval i).obj X ⟶ (A.eval i).obj Y) :
    (Ban.evalEnd W).map (A.read i f) = f :=
  (Ban.evalEnd W).map_preimage f

@[simp] lemma read_eval (f : X ⟶ Y) :
    A.read i ((A.eval i).map f) = (A.glance i).map f :=
  (Ban.evalEnd W).preimage_map _

lemma eval_ext {f g : X ⟶ Y} (h : ∀ i, (A.eval i).map f = (A.eval i).map g) :
    f = g := by
  refine Proj.Hom.ext (funext fun i => ?_)
  have s := congrArg (A.read i) (h i)
  rw [read_eval,read_eval] at s
  exact congrArg Proj.Hom.matrix s

/-- Entrywise support. -/
def Supported (f : (A.eval i).obj X ⟶ (A.eval i).obj Y) : Prop :=
  (A.read i f).over (A.S i)

lemma supported_eval (f : X ⟶ Y) : A.Supported i ((A.eval i).map f) := by
  rw [Supported, read_eval]; exact f.good.mem i

lemma wt_iff (f : X ⟶ Y) (w : I → ℝ) :
    ScaledWeight A.u A.T w (fun i => (A.eval i).map f) ↔ ScaledMWeight A.u A.T w f.mat :=
  Ban.scaledWeight_evalRaw_iff (F := fun i => (A.glance i).map f)
    (ρ := RingHom.id _) X.size Y.size X.good.wt

lemma wt_eval (f : X ⟶ Y) : ScaledWeight A.u A.T (fun _ => 0) (fun i => (A.eval i).map f) :=
  (A.wt_iff f _).mpr f.good.wt

lemma finite_eval (X : A.exact.Cat) (h : W.Finite) :
    ((A.eval i).obj X).Finite :=
  Ban.finite_evalRaw _ h ((A.glance i).obj X)

lemma toPrec_zero (hs : A.strict = false) (f : X ⟶ Y) :
    A.toPrec.map f = 0 ↔
      ScaledWeight A.u A.T (fun i => -A.prec i) (fun i => (A.eval i).map f) := by
  rw [toPrec_map_zero_iff,wt_iff]
  exact ⟨(·.wt),fun h => ⟨f.good,h,by simp [hs]⟩⟩

lemma eval_full
    (f : ∀ i, (A.eval i).obj X ⟶ (A.eval i).obj Y)
    (hs : ∀ i, A.Supported i (f i))
    (hw : ScaledWeight A.u A.T (fun _ => 0) f) :
    ∃ g : X ⟶ Y, ∀ i, (A.eval i).map g = f i := by
  let a i := A.read i (f i)
  have wt : ScaledMWeight A.u A.T (fun _ => 0) (n:=X.n) (m:=Y.n) (fun i => (a i).matrix) :=
    Ban.scaledEntries_of_evalRaw (F:=a) (ρ:=RingHom.id _) X.size X.good.wt (by
      have z : (fun i => (Ban.evalEnd W).map (a i)) = f := funext (fun i => A.map_read i _)
      rwa [← z] at hw)
  let g : X ⟶ Y := Proj.Hom.mk (fun i => (a i).matrix)
    ⟨Y.size,X.size,hs,wt⟩
    (.of_eq Y.size X.size (funext fun i => (a i).right_matrix))
    (.of_eq Y.size X.size (funext fun i => (a i).left_matrix))
  refine ⟨g,fun i => ?_⟩
  have : (A.glance i).map g = a i := Proj.Hom.ext_matrix rfl
  change (Ban.evalEnd W).map ((A.glance i).map g) = _
  rw [this]
  exact A.map_read i _

abbrev inEval (X : A.exact.Cat) (x : X.n i) :
    W ⟶ (A.eval i).obj X :=
  Ban.evalIncl _ ((A.glance i).obj X) x

abbrev outEval (X : A.exact.Cat) (x : X.n i) :
    (A.eval i).obj X ⟶ W :=
  Ban.evalProj _ ((A.glance i).obj X) x

lemma read_entry (f : (A.eval i).obj X ⟶ (A.eval i).obj Y)
    (y : Y.n i) (x : X.n i) :
    (A.read i f).matrix y x = A.inEval i X x ≫ f ≫ A.outEval i Y y :=
  Ban.matrix_preimage _ _ _

lemma eval_entry (f : X ⟶ Y) (y : Y.n i) (x : X.n i) :
    f.mat i y x = A.inEval i X x ≫ (A.eval i).map f ≫ A.outEval i Y y := by
  have h := A.read_entry i ((A.eval i).map f) y x
  rw [read_eval] at h
  exact h

@[simp] lemma read_comp (f : (A.eval i).obj X ⟶ (A.eval i).obj Y)
    (g : (A.eval i).obj Y ⟶ (A.eval i).obj Z) :
    A.read i (f ≫ g) = A.read i f ≫ A.read i g := by
  apply (Ban.evalEnd W).map_injective
  rw [map_read,Functor.map_comp,map_read,map_read]

lemma supported_iff (f : (A.eval i).obj X ⟶ (A.eval i).obj Y) :
    A.Supported i f ↔
      ∀ (x : X.n i) (y : Y.n i), (A.inEval i X x ≫ f ≫ A.outEval i Y y : End W) ∈ A.S i := by
  simp only [← A.read_entry]
  exact forall_comm

lemma supported_closed (hc : IsClosed (A.S i : Set (End W))) :
    IsClosed {f : (A.eval i).obj X ⟶ (A.eval i).obj Y | A.Supported i f} := by
  simp_rw [supported_iff,_root_.Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    hc.preimage (continuous_cost_comp continuous_const
      (continuous_cost_comp continuous_id continuous_const))

namespace Supported
variable {A i} {f g : (A.eval i).obj X ⟶ (A.eval i).obj Y}
lemma zero : A.Supported i (0 : (A.eval i).obj X ⟶ (A.eval i).obj Y) := by
  simpa only [Functor.map_zero] using A.supported_eval i (0 : X ⟶ Y)

lemma id : A.Supported i (𝟙 ((A.eval i).obj X)) := by
  rw [← (A.eval i).map_id X]
  exact A.supported_eval i _

lemma add (hf : A.Supported i f) (hg : A.Supported i g) : A.Supported i (f + g) := by
  rw [supported_iff] at *
  simp_rw [Preadditive.add_comp,Preadditive.comp_add]
  exact fun x y => (A.S i).add_mem (hf x y) (hg x y)

lemma neg (hf : A.Supported i f) : A.Supported i (-f) := by
  rw [supported_iff] at *
  simp_rw [Preadditive.neg_comp,Preadditive.comp_neg]
  exact fun x y => (A.S i).neg_mem (hf x y)

lemma comp (hf : A.Supported i f) {g : (A.eval i).obj Y ⟶ (A.eval i).obj Z}
    (hg : A.Supported i g) :
    A.Supported i (f ≫ g) := by
  rw [Supported,read_comp]
  exact Proj.Hom.over.comp hf hg

lemma smul (hf : A.Supported i f) (r : 𝕜) (hr : (r • 1 : End W) ∈ A.S i) :
    A.Supported i (r • f) := by
  rw [supported_iff] at *
  intro x y
  rw [Linear.smul_comp,Linear.comp_smul]
  have h := (A.S i).mul_mem (hf x y) hr
  change ((r • 𝟙 W) ≫ _ : End W) ∈ _ at h
  rwa [Linear.smul_comp,Category.id_comp] at h
end Supported

/-- Supported endomorphisms as a subring. -/
def supportedRing (X : A.exact.Cat) : Subring (End ((A.eval i).obj X)) where
  carrier := {f | A.Supported i f}
  zero_mem' := Supported.zero
  add_mem' := Supported.add
  neg_mem' := Supported.neg
  one_mem' := Supported.id
  mul_mem' h k := Supported.comp k h

lemma mem_supportedRing {f : End ((A.eval i).obj X)} :
    f ∈ A.supportedRing i X ↔ A.Supported i f := Iff.rfl

lemma closed_supportedRing (hc : IsClosed (A.S i : Set (End W))) :
    IsClosed (A.supportedRing i X : Set (End ((A.eval i).obj X))) :=
  A.supported_closed i hc

lemma scalar_mem (r : 𝕜) (hr : (r • 1 : End W) ∈ A.S i) :
    r • 1 ∈ A.supportedRing i X :=
  Supported.id.smul _ hr

section budget
variable {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Preadditive (C i)]
  [∀ i, CostCat (C i)] {x y : ∀ i, C i} {f : ∀ i, x i ⟶ y i}
  {b c : Budget I} {w : I → ℝ}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Le.weight (h : b.Le c) (hf : ScaledWeight b.v b.T w f) :
    ScaledWeight c.v c.T w f :=
  hf.rescale h.rel h.scaleRatio' h.scaleRatio

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.weight (b : Budget I) (hf : ScaledWeight b.v b.T w f) :
    Weight b.u w f :=
  b.linLe_basic_u.le.weight hf

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Light.weight_iff (h : b.Light) :
    ScaledWeight b.v b.T w f ↔ Weight b.u w f :=
  ⟨b.weight, h.basic_linLe.le.weight⟩
end budget

lemma weight_eval (f : X ⟶ Y) : Weight A.budget.u (fun _ => 0) (fun i => (A.eval i).map f) :=
  A.budget.weight (A.wt_eval f)

lemma eval_full_light (hl : A.budget.Light)
    (f : ∀ i, (A.eval i).obj X ⟶ (A.eval i).obj Y)
    (hs : ∀ i, A.Supported i (f i))
    (hw : Weight A.budget.u (fun _ => 0) f) :
    ∃ g : X ⟶ Y, ∀ i, (A.eval i).map g = f i :=
  A.eval_full f hs (hl.weight_iff.mpr hw)
lemma toPrec_zero_light (hl : A.budget.Light) (hs : A.strict = false) (f : X ⟶ Y) :
    A.toPrec.map f = 0 ↔
      Weight A.budget.u (fun i => -A.prec i) (fun i => (A.eval i).map f) :=
  (A.toPrec_zero hs f).trans hl.weight_iff

lemma atPrec_zero (hl : A.budget.Light) (N : I → ℝ) (f : X ⟶ Y) :
    (A.atPrec N).toPrec.map f = 0 ↔
      Weight A.budget.u (fun i => -N i) (fun i => (A.eval i).map f) :=
  (A.atPrec N).toPrec_zero_light hl rfl f

lemma atPrec_eq (hl : A.budget.Light) (N : I → ℝ) (f g : X ⟶ Y) :
    (A.atPrec N).toPrec.map f = (A.atPrec N).toPrec.map g ↔
      Weight A.budget.u (fun i => -N i) (fun i => (A.eval i).map f - (A.eval i).map g) := by
  simpa only [Functor.map_sub,sub_eq_zero] using A.atPrec_zero hl N (f-g)

variable {J K : Type} (B : Arch W J)

/-- A local change of coefficient context: new evaluations are
spanned from old evaluations. This is useful for transporting clock
operations even across external products with a spectator. -/
def Illuminates (r : J → I) (F : A.exact.Cat ⥤ B.exact.Cat) : Prop :=
  ∀ (j : J) {X : A.exact.Cat} {T : Ban 𝕜 P} (f g : (B.eval j).obj (F.obj X) ⟶ T),
    (∀ a : A.eval (r j) ⟶ F ⋙ B.eval j,
      a.app X ≫ f = a.app X ≫ g) → f = g

namespace Illuminates
variable {A B} {r : J → I} {F F' : A.exact.Cat ⥤ B.exact.Cat}

lemma trans {C : Arch W K} {s : K → J} {G : B.exact.Cat ⥤ C.exact.Cat}
    (h : A.Illuminates B r F) (k : B.Illuminates C s G) :
    A.Illuminates C (r ∘ s) (F ⋙ G) := by
  intro i X T f g fg
  refine k i f g (fun b => h (s i) _ _ (fun a => ?_))
  simpa only [NatTrans.comp_app,Functor.whiskerLeft_app,Category.assoc] using!
    fg (a ≫ Functor.whiskerLeft F b)

lemma of_iso (h : A.Illuminates B r F) (e : F ≅ F') :
    A.Illuminates B r F' := by
  intro j X T f g fg
  rw [← cancel_epi ((B.eval j).map (e.hom.app X))]
  refine h j _ _ (fun a => ?_)
  simpa only [NatTrans.comp_app,Functor.whiskerRight_app,Category.assoc] using!
    fg (a ≫ Functor.whiskerRight e.hom _)

lemma ext (h : A.Illuminates B r F) {X : A.exact.Cat} {Y : B.exact.Cat}
    (f g : F.obj X ⟶ Y)
    (t : ∀ j (a : A.eval (r j) ⟶ F ⋙ B.eval j),
      a.app X ≫ (B.eval j).map f = a.app X ≫ (B.eval j).map g) :
    f = g :=
  B.eval_ext (fun j => h j _ _ (t j))

lemma reindex (p : Reindex A.exact.ctrl r B.exact.ctrl) :
    A.Illuminates B r p.functor := by
  intro j X T f g fg
  let a : A.eval (r j) ⟶ p.functor ⋙ B.eval j := 𝟙 (A.eval (r j))
  exact (Category.id_comp f).symm.trans ((fg a).trans (Category.id_comp _))

end Illuminates

lemma Pass.illuminates {A : Arch W I} {B} {r : J → I} (p : A.Pass r B) :
    A.Illuminates B r p.e :=
  .reindex _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
