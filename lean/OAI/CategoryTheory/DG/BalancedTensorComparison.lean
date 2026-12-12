import OAI.CategoryTheory.DG.DGModule.DerivedExtension

/-!
Change of base for balanced tensor products gives a comparison map and a criterion for computing the
derived tensor product.
-/

/-! Transport in tensor product across change of DG category. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open _root_.OAI.CategoryTheory.DG.DGCat DGModule Grassmann

namespace DGModule

lemma pushPair_determining {A B : DG.DGCat} (F : A ⟶ B) (M : DGModule A) {b : B.Obj} :
    Determining (fun p : Σ a, GrassmannHom B (F.obj a) b × GrassmannFiber M a =>
      pushPair F M p.1 b p.2.1 p.2.2) :=
  balancedPair_determining ((graph F).row b) M

end DGModule

namespace balancedTensor

variable {A B : DG.DGCat}
  {F : A ⟶ B}
  {N : DGModule (opp.obj A)} {P : DGModule (opp.obj B)}
  {M : DGModule B}

/-- Comparison through a map of right modules over F. -/
def compare (g : N ⟶ restrict (opp.map F) P) (M : DGModule B) :
    balancedTensor N (restrict F M) ⟶ balancedTensor P M :=
  over g (𝟙 _)

lemma compare_balancedPair (g : N ⟶ restrict (opp.map F) P) (a)
    (n : GrassmannFiber N a) (m : GrassmannFiber M (F.obj a)) :
    Grassmann.map (compare g M) (balancedPair N (restrict F M) a n m) =
      balancedPair P M (F.obj a) (send g a n) m :=
  (over_balancedPair g (𝟙 (restrict F M)) a n m).trans (by erw [send_id])

variable (F N M)

private def inversePushPair (b : B.Obj) (m : GrassmannFiber M b) :
    GrassmannFiber ((push (opp.map F)).obj N) b → Grassmann (balancedTensor N (restrict F M)) :=
  desc ((graph (opp.map F)).row b) N
    (fun a k n => balancedPair N (restrict F M) a n
      (act M (unop (a := F.obj a) (b := b) k) m))
    (by point_spine_rw)
    (by point_spine_rw)
    (by
      intro a a' x
      change GrassmannHom (opp.obj A) a a' at x
      obtain ⟨x, rfl⟩ := op_bijective.surjective x
      point_spine_rw [graph_row, via_opp_op, unop_mul, unop_op, act_mul, balancedPair_balance, act_restrict])

private lemma open_pushPair (a b m k n) :
    inversePushPair F N M b m (pushPair (opp.map F) N a b k n) =
      balancedPair N (restrict F M) a n (act M (unop k) m) := by
  unfold inversePushPair pushPair
  erw [desc_balancedPair]

private lemma open_evenLinear (b m) : EvenLinear (inversePushPair F N M b m) := evenLinear_desc ..

private def inversePush :
    balancedTensor ((push (opp.map F)).obj N) M ⟶ balancedTensor N (restrict F M) :=
  liftPairing _ _ (fun b z m => inversePushPair F N M b m z)
    (open_evenLinear F N M)
    (fun b => Determining.external (pushPair_determining _ _) (inversePushPair F N M b)
      (open_evenLinear F N M b) (by
        intro p; simp only [open_pushPair]; point_spine_rw))
    (by
      intro b b' x z m
      revert z
      exact pushPair_ext _ ((open_evenLinear ..).comp (evenLinear_act_right ..))
        (open_evenLinear ..)
        (by point_spine_rw [act_pushPair,open_pushPair,unop_mul,unop_op,act_mul]))
    (fun t b z m =>
      Determining.transform_ext (pushPair_determining (opp.map F) N) t (open_evenLinear ..) (open_evenLinear ..)
        (by point_spine_rw [open_pushPair,transform_pushPair,transform_balancedPair,transform_act,transform_unop]) z)

private lemma inversePush_pushPair (a b) (k : GrassmannHom (opp.obj B) (F.obj a) b)
    (n : GrassmannFiber N a) (m : GrassmannFiber M b) :
    Grassmann.map (inversePush F N M)
      (balancedPair _ _ b (pushPair (opp.map F) N a b k n) m) =
        balancedPair N (restrict F M) a n (act M (unop k) m) := by
  unfold inversePush
  erw [liftPairing_balancedPair, open_pushPair]

/-- Change of variables on one side of tensor. -/
def pushIso :
    balancedTensor N (restrict F M) ≅ balancedTensor ((push (opp.map F)).obj N) M where
  hom := compare ((pushPullAdj (opp.map F)).unit.app N) M
  inv := inversePush F N M
  hom_inv_id := by
    apply balancedTensor.ext
    point_spine_rw [Grassmann.map_comp, Grassmann.map_id, compare_balancedPair, push_unit, inversePush_pushPair,
      unop_ident, act_ident]
  inv_hom_id := by
    apply balancedTensor.ext
    intro b z m
    revert z
    apply pushPair_ext (opp.map F) (by point_spine_rw) (by point_spine_rw)
    point_spine_rw_nf [Grassmann.map_comp, Grassmann.map_id, inversePush_pushPair, compare_balancedPair, push_unit]
    point_spine_rw [← balancedPair_balance, op_unop, act_pushPair, mul_ident]

variable {F N}

lemma compare_factor (g : N ⟶ restrict (opp.map F) P) :
    compare g M = (pushIso F N M).hom ≫
      balancedTensor.map (((pushPullAdj (opp.map F)).homEquiv N P).symm g) (𝟙 M) := by
  apply balancedTensor.ext
  change ∀ a n m, _ = Grassmann.map (compare _ _ ≫ _) _
  point_spine_rw [Grassmann.map_comp, compare_balancedPair, map_balancedPair, push_unit, push_adjunct,
    act_ident, send_id]

lemma isIso_map {P' : DGModule (opp.obj B)} {M' : DGModule B}
    (f : P ⟶ P') (g : M ⟶ M')
    [IsIso f] [IsIso g] : IsIso (balancedTensor.map f g) := by
  refine ⟨balancedTensor.map (inv f) (inv g), ?_, ?_⟩ <;> simp [← balancedTensor.map_comp]

lemma isIso_compare (g : N ⟶ restrict (opp.map F) P)
    (h : IsIso (((pushPullAdj (opp.map F)).homEquiv N P).symm g)) :
    IsIso (compare g M) := by
  rw [compare_factor]
  have := isIso_map M (((pushPullAdj (opp.map F)).homEquiv N P).symm g) (𝟙 M)
  infer_instance

end balancedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

variable {A B : DG.DGCat} {F : A ⟶ B}

namespace DGModule

lemma weakEq_adjunct_of_qff
    (ff : ∀ x y, (F.map x y).QuasiIso)
    (detects : ∀ ⦃P Q : DGModule B⦄ (k : P ⟶ Q), WeakEq ((pull F).map k) → WeakEq k)
    {M : DGModule A} {N : DGModule B} {f : M ⟶ restrict F N}
    (m : ProjectivelyCofibrant M) (wf : WeakEq f) :
    WeakEq (((pushPullAdj F).homEquiv _ _).symm f) := by
  apply detects
  apply (ProjectivelyCofibrant.weakEq_unit F ff m).right.mp
  erw [← Adjunction.homEquiv_unit (pushPullAdj F) M N, Equiv.apply_symm_apply]
  exact wf

end DGModule

namespace balancedTensor

variable {M R : DGModule (opp.obj A)} {N : DGModule A}
    {P : DGModule (opp.obj B)} {Q : DGModule B}
    {f : M ⟶ restrict (opp.map F) P} {g : N ⟶ restrict F Q}

lemma weakEq_in_first (r : ProjectivelyCofibrant R) (mn : ProjectivelyCofibrant M ∨
      ProjectivelyCofibrant N)
    {k : R ⟶ M} (wk : WeakEq k) :
    WeakEq (balancedTensor.map k (𝟙 N)) := by
  rcases mn with m | n
  · exact (preservesTrivialCof_right N).brown ((free_iff _).mpr r) ((free_iff _).mpr m) wk
  · exact weakEq_right n wk

lemma over_criterion
    (src : ProjectivelyCofibrant M ∨ ProjectivelyCofibrant N) (tgt : ProjectivelyCofibrant P ∨
        ProjectivelyCofibrant Q)
    {k : R ⟶ M} (wk : WeakEq k) (r : ProjectivelyCofibrant R)
    (wf : WeakEq (((pushPullAdj (opp.map F)).homEquiv _ _).symm (k ≫ f)))
    (wg : WeakEq g) :
    WeakEq (over f g) := by
  have e : balancedTensor.map k (𝟙 N) ≫ over f g =
      balancedTensor.map (𝟙 R) g ≫ compare (k ≫ f) Q :=
    balancedTensor.ext (by point_spine_rw [Grassmann.map_comp,map_balancedPair,over_balancedPair,
      compare_balancedPair, send_comp, send_id])
  apply (weakEq_in_first r src wk).right.mp
  rw [e, compare_factor Q]
  exact (weakEq_left r wg).comp ((WeakEq.iso _).comp
    (weakEq_in_first (ProjectivelyCofibrant.push _ r) tgt wf))

lemma over_of_ff
    (ff : ∀ x y, (F.map x y).QuasiIso)
    (detects : ∀ ⦃P Q : DGModule (opp.obj B)⦄ (k : P ⟶ Q),
      WeakEq ((pull (opp.map F)).map k) → WeakEq k)
    (src : ProjectivelyCofibrant M ∨ ProjectivelyCofibrant N) (tgt : ProjectivelyCofibrant P ∨
        ProjectivelyCofibrant Q)
    (wf : WeakEq f) (wg : WeakEq g) :
    WeakEq (over f g) := by
  have r : ProjectivelyCofibrant ((cofibrantReplacement _).obj M) := by rw [← free_iff]; exact cofibrant_replacement M
  exact over_criterion src tgt (weakEq_augment M) r
    (weakEq_adjunct_of_qff (F := opp.map F) (fun x y => ff y x) detects r ((weakEq_augment M).comp wf)) wg

end balancedTensor

end

end OAI.CategoryTheory.DG

/-! When an arrow presents a derived tensor product. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace balancedTensor
variable {A : DG.DGCat} {M P : DGModule (opp.obj A)} {N Q : DGModule A}
    {Z : Cochain} (f : balancedTensor M N ⟶ Z)

/-- `f` exhibits the derived tensor product. -/
def IsDerivedTensor : Prop := WeakEq (balancedTensor.map (𝟙 M) (augment.app N) ≫ f)

lemma switch_resolutions {p : P ⟶ M} {q : Q ⟶ N}
    (wp : WeakEq p) (wq : WeakEq q) (hp : ProjectivelyCofibrant P) (hq : ProjectivelyCofibrant Q) :
    WeakEq (balancedTensor.map p (𝟙 N) ≫ f) ↔ WeakEq (balancedTensor.map (𝟙 M) q ≫ f) := by
  rw [← (weakEq_left hp wq).right, ← (weakEq_right hq wp).right (g := _ ≫ f)]
  simp only [← Category.assoc, ← balancedTensor.map_comp, Category.comp_id, Category.id_comp]

lemma isDerivedTensor_iff_map_first {p : P ⟶ M} (wp : WeakEq p) (hp : ProjectivelyCofibrant P) :
    IsDerivedTensor f ↔ WeakEq (balancedTensor.map p (𝟙 N) ≫ f) :=
  (switch_resolutions f wp (weakEq_augment N) hp (projCof_resolve N)).symm

lemma isDerivedTensor_iff_map_second {q : Q ⟶ N} (wq : WeakEq q) (hq : ProjectivelyCofibrant Q) :
    IsDerivedTensor f ↔ WeakEq (balancedTensor.map (𝟙 M) q ≫ f) :=
  (isDerivedTensor_iff_map_first f (weakEq_augment M) (projCof_resolve M)).trans
    (switch_resolutions f (weakEq_augment M) wq (projCof_resolve M) hq)

lemma isDerivedTensor_iff {p : P ⟶ M} {q : Q ⟶ N}
    (wp : WeakEq p) (wq : WeakEq q) (ok : ProjectivelyCofibrant P ∨ ProjectivelyCofibrant Q) :
    IsDerivedTensor f ↔ WeakEq (balancedTensor.map p q ≫ f) := by
  rcases ok with hp | hq
  · rw [isDerivedTensor_iff_map_first f wp hp, ← (weakEq_left hp wq).right]
    rw [← Category.assoc, ← balancedTensor.map_comp, Category.comp_id, Category.id_comp]
  · rw [isDerivedTensor_iff_map_second f wq hq, ← (weakEq_right hq wp).right]
    rw [← Category.assoc, ← balancedTensor.map_comp, Category.id_comp, Category.comp_id]

lemma isDerivedTensor_iff_weakEq (ok : ProjectivelyCofibrant M ∨ ProjectivelyCofibrant N) :
    IsDerivedTensor f ↔ WeakEq f := by
  rw [isDerivedTensor_iff f (WeakEq.id _) (WeakEq.id _) ok, balancedTensor.map_id, Category.id_comp]

lemma isDerivedTensor_map_iff {p : P ⟶ M} {q : Q ⟶ N}
    (wp : WeakEq p) (wq : WeakEq q) :
    IsDerivedTensor (balancedTensor.map p q ≫ f) ↔ IsDerivedTensor f := by
  rw [isDerivedTensor_iff f wp ((weakEq_augment Q).comp wq) (.inr (projCof_resolve Q))]
  unfold IsDerivedTensor
  rw [← Category.assoc, ← balancedTensor.map_comp, Category.id_comp]

lemma isDerivedTensor_post {Z' : Cochain} {g : Z ⟶ Z'} (wg : WeakEq g) :
    IsDerivedTensor (f ≫ g) ↔ IsDerivedTensor f := by
  rw [IsDerivedTensor, IsDerivedTensor, ← Category.assoc, wg.left]

end balancedTensor

end

end OAI.CategoryTheory.DG

/-! Universal extension via derived tensor. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.CategoryTheory.DG.DGCat Grassmann DGModule _root_.CategoryTheory.Limits

namespace DGModule
variable {A B : DG.DGCat} {F : A ⟶ B}

lemma universalArrow_pre_weakEq {M P : DGModule A} {N : DGModule B} {p : P ⟶ M}
    (wp : WeakEq p) (g : M ⟶ restrict F N) :
    UniversalArrow (derivedRestrict F) (ho (p ≫ g)) ↔ UniversalArrow (derivedRestrict F)
      (ho g) := by
  have := wp.isIso
  rw [ho_comp]
  exact ⟨fun h => by simpa using h.pre (inv (ho p)), fun h => h.pre _⟩

variable {M : DGModule A} {N : DGModule B} (g : M ⟶ restrict F N)

def adjunctLeg (b : B.Obj) : balancedTensor ((graph F).row b) M ⟶ N.C b :=
  (ev b).map (((pushPullAdj F).homEquiv _ _).symm g)

lemma adjunctLeg_balancedPair (a b k m) :
    Grassmann.map (adjunctLeg g b) (balancedPair ((graph F).row b) M a k m) =
      act N k (send g a m) :=
  push_adjunct F M g a b k m

lemma adjunctLeg_pre {P : DGModule A} (p : P ⟶ M) (b) :
    adjunctLeg (p ≫ g) b = balancedTensor.map (𝟙 _) p ≫ adjunctLeg g b :=
  balancedTensor.ext
    (by point_spine_rw [Grassmann.map_comp, balancedTensor.map_balancedPair, adjunctLeg_balancedPair, send_id, send_comp])

lemma universalArrow_iff_isDerivedTensor :
    UniversalArrow (derivedRestrict F) (ho g) ↔ ∀ b, balancedTensor.IsDerivedTensor
      (adjunctLeg g b) := by
  rw [← universalArrow_pre_weakEq (weakEq_augment M) g,
      ProjectivelyCofibrant.universalArrow_iff F (projCof_resolve M)]
  change (∀ b, WeakEq (adjunctLeg _ b)) ↔ _
  simp_rw [adjunctLeg_pre, balancedTensor.IsDerivedTensor]

end DGModule

namespace balancedTensor
variable {A B : DG.DGCat} {F : A ⟶ B}
    {M : DGModule (opp.obj A)} {N : DGModule (opp.obj B)}
    (g : M ⟶ restrict (opp.map F) N)

lemma compare_pre {P : DGModule (opp.obj A)} (p : P ⟶ M) (T : DGModule B) :
    compare (p ≫ g) T = balancedTensor.map p (𝟙 _) ≫ compare g T :=
  balancedTensor.ext
    (by point_spine_rw [Grassmann.map_comp, map_balancedPair, compare_balancedPair, send_comp, send_id])

lemma compare_weakEq_of {T : DGModule B}
    (wg : WeakEq (((pushPullAdj (opp.map F)).homEquiv _ _).symm g))
    (t : ProjectivelyCofibrant T) :
    WeakEq (compare g T) := by
  rw [compare_factor]
  exact (WeakEq.iso _).comp (weakEq_right t wg)

lemma weakEq_of_compare (b : B.Obj) :
    WeakEq (compare g (corep b)) ↔
      WeakEq ((ev (A := opp.obj B) b).map (((pushPullAdj (opp.map F)).homEquiv _ _).symm g)) := by
  have e (P : DGModule (opp.obj B)) (f : P ⟶ N) :
      balancedTensor.map f (𝟙 (corep b)) ≫ eval N b = eval P b ≫ (ev (A := opp.obj B) b).map f :=
    balancedTensor.ext (by point_spine_rw [Grassmann.map_comp, map_balancedPair, eval_balancedPair, map_send, send_act, send_id])
  have h (P : DGModule (opp.obj B)) : WeakEq (eval P b) := WeakEq.iso (yonedaRight P b).hom
  rw [compare_factor, (WeakEq.iso _).right, ← (h N).left, e, (h _).right]

lemma isDerivedTensor_compare
    (u : UniversalArrow (derivedRestrict (opp.map F)) (ho g)) {T : DGModule B}
      (t : ProjectivelyCofibrant T) :
    IsDerivedTensor (compare g T) := by
  rw [isDerivedTensor_iff_map_first _ (weakEq_augment M) (projCof_resolve M), ← compare_pre]
  rw [← universalArrow_pre_weakEq (weakEq_augment M) g, ProjectivelyCofibrant.universalArrow_iff _
      (projCof_resolve M)] at u
  exact compare_weakEq_of _ u t

lemma universalArrow_iff_compare :
    UniversalArrow (derivedRestrict (opp.map F)) (ho g) ↔ ∀ b, IsDerivedTensor
      (compare g (corep b)) := by
  constructor
  · exact fun u b => isDerivedTensor_compare g u (projCof_corep b)
  · intro h
    rw [← universalArrow_pre_weakEq (weakEq_augment M) g, ProjectivelyCofibrant.universalArrow_iff _
        (projCof_resolve M)]
    intro b
    have v := h b
    rw [isDerivedTensor_iff_map_first _ (weakEq_augment M) (projCof_resolve M),
        ← compare_pre, weakEq_of_compare] at v
    exact v

def leg (b : B.Obj) :
    balancedTensor M (restrict F (corep b)) ⟶ N.C b :=
  compare g (corep b) ≫ eval N b

lemma leg_balancedPair (a b m k) :
    Grassmann.map (leg g b) (balancedPair M (restrict F (corep b)) a m k) =
      act N (op k) (send g a m) := by
  unfold leg; point_spine_rw [Grassmann.map_comp, compare_balancedPair, eval_balancedPair]

lemma universalArrow_iff_leg :
    UniversalArrow (derivedRestrict (opp.map F)) (ho g) ↔ ∀ b, IsDerivedTensor (leg g b) := by
  rw [universalArrow_iff_compare]
  exact forall_congr' fun b =>
    (isDerivedTensor_post (compare g (corep b)) (WeakEq.iso (yonedaRight N b).hom)).symm

end balancedTensor

end

end OAI.CategoryTheory.DG
