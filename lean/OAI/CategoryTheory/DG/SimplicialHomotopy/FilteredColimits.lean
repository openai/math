import OAI.CategoryTheory.DG.SimplicialSets

/-!
We establish left properness and stability of weak equivalences under filtered colimits.
-/

/-! Use internal hom into a Kan complex to reduce to right properness. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open SSet HomotopicalAlgebra MonoidalCategory
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

namespace SimplicialHomotopy
open OAI.AlgebraicTopology.SimplicialSet.KanTest OAI.AlgebraicTopology.SimplicialSet.Lifting
variable {X Y Z : SSet.{w}}

private theorem weakEq_mono (i : X ⟶ Y) [Mono i] :
    WeakEq i ↔ ∀ (Z : SSet.{w}), KanComplex Z → WeakEq ((MonoidalClosed.pre i).app Z) := by
  change IsWeakEquiv i ↔ _
  rw [← kanLLP_iff_weakEquiv, kanLLP_iff]
  refine forall_congr' fun Z => forall_congr' fun _ => ?_
  change (cofibrations SSet).rlp _ ↔ _
  rw [MorphismProperty.rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)]
  exact ⟨fun h => h.2, fun h => ⟨(fibration_iff _).mp inferInstance, h⟩⟩

private theorem weakEq_pre_tf (p : X ⟶ Y) (h : trivialFibrations SSet p) [KanComplex Z] :
    WeakEq ((MonoidalClosed.pre p).app Z) := by
  obtain ⟨s, hs⟩ := tf_section h
  have : IsSplitMono s := ⟨⟨_, hs⟩⟩
  have w : WeakEq s := (WeakEq.left (g := p) h.2).mp (by rw [hs]; exact WeakEq.id _)
  apply ((weakEq_mono _).mp w Z inferInstance).left.mp
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hs, MonoidalClosed.pre_id]
  exact WeakEq.id _

theorem weakEq_iff_pre (f : X ⟶ Y) :
    WeakEq f ↔ ∀ (Z : SSet.{w}), KanComplex Z → WeakEq ((MonoidalClosed.pre f).app Z) := by
  let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _) f
  have : Mono d.i := d.hi
  have h : WeakEq d.p := d.hp.2
  rw [← d.fac, h.left, weakEq_mono]
  refine forall_congr' fun Z => forall_congr' fun _ => ?_
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, (weakEq_pre_tf d.p d.hp).right]

theorem weakEq_pre (f : X ⟶ Y) (h : WeakEq f) (Z : SSet.{w}) [KanComplex Z] :
    WeakEq ((MonoidalClosed.pre f).app Z) :=
  (weakEq_iff_pre f).mp h Z inferInstance

theorem left_proper {W : SSet.{w}}
    {i : X ⟶ Y} [Mono i] {f : X ⟶ Z} {g : Y ⟶ W} {j : Z ⟶ W}
    (s : IsPushout i f g j) (h : WeakEq f) : WeakEq g := by
  rw [weakEq_iff_pre]
  intro T hT
  apply right_proper (p := (MonoidalClosed.pre i).app T)
    (b := (MonoidalClosed.pre j).app T) _ (weakEq_pre _ h T)
  exact s.op.flip.map (MonoidalClosed.internalHom.flip.obj T)

instance : LeftProper SmallSSet where
  cobase s hi h := by
    have := (cof_iff _).mp hi
    exact left_proper s h

theorem cofibrant_obj (X : SmallSSet) : Cofibrant X :=
  (cof_iff _).mpr inferInstance

instance : CofibrantUnit SmallSSet where
  cofibrant := cofibrant_obj _

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

/-! ## A finite deformation lemma for spaces -/

namespace OAI.CategoryTheory.DG.SimplicialHomotopy

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Category
open SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

set_option backward.isDefEq.respectTransparency false

variable {p q r s : Arrow SmallSSet}

def Lifts (a : q ⟶ p) : Prop :=
  ∃ u : q.right ⟶ p.left, q.hom ≫ u = a.left ∧ u ≫ p.hom = a.right

/-- A square becomes liftable on any cofibrant to fibrant test. -/
def TestedLift (a : r ⟶ s) : Prop :=
  ∀ ⦃i p : Arrow SmallSSet⦄, Mono i.hom → fibrations _ p.hom →
    ∀ (x : i ⟶ r) (y : s ⟶ p), Lifts (x ≫ a ≫ y)

theorem Lifts.testedLift {a : r ⟶ s} (h : Lifts a) : TestedLift a := by
  obtain ⟨u, h₁, h₂⟩ := h
  intro i p _ _ x y
  refine ⟨x.right ≫ u ≫ y.left, ?_, ?_⟩
  · rw [← assoc, ← x.w, assoc, ← assoc _ u, h₁]
    rfl
  · rw [assoc, assoc, y.w, ← assoc u, h₂]
    rfl

theorem TestedLift.pre (x : q ⟶ r) {a : r ⟶ s} (h : TestedLift a) : TestedLift (x ≫ a) := by
  intro i p hi hp t y
  rw [assoc, ← assoc]
  exact h hi hp _ _

theorem TestedLift.post {a : q ⟶ r} (h : TestedLift a) (x : r ⟶ s) : TestedLift (a ≫ x) := by
  intro i p hi hp t y
  rw [assoc a]
  exact h hi hp _ _

open MorphismProperty

theorem Lifts.change (a : r ⟶ p) (hp : fibrations _ p.hom)
    (e : q ⟶ r) (el : WeakEq e.left) (er : WeakEq e.right) (hq : Mono q.hom)
    (w : Lifts (e ≫ a)) (x : s ⟶ r) (hs : Mono s.hom) : Lifts (x ≫ a) := by
  let i := pushout.inl q.hom e.left
  let j := pushout.inr q.hom e.left
  let f : pushout q.hom e.left ⟶ r.right :=
    pushout.desc e.right r.hom e.w.symm
  have hi : WeakEq i := left_proper (IsPushout.of_hasPushout ..) el
  have hf : WeakEq f := hi.right.mp (by dsimp only [i, f]; rw [pushout.inl_desc]; exact er)
  obtain ⟨u, hl, hr⟩ := w
  change u ≫ p.hom = e.right ≫ a.right at hr
  let v := pushout.desc u a.left hl
  have hv : v ≫ p.hom = f ≫ a.right := by
    dsimp only [v, f]
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, hr]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, a.w]
  let d := factorizationData (cofibrations _) (trivialFibrations _) f
  have hd : trivialCofibrations _ d.i := ⟨d.hi,
    (WeakEq.left (g := d.p) d.hp.2).mp (d.fac.symm ▸ hf)⟩
  rw [← llp_eq_of_wfs (trivialCofibrations _) (fibrations _)] at hd
  have := hd p.hom hp
  have hdp := d.hp
  rw (occs := .pos [1]) [← rlp_eq_of_wfs (cofibrations _) (trivialFibrations _)] at hdp
  have := hdp s.hom hs
  have A : CommSq v d.i p.hom (d.p ≫ a.right) :=
    ⟨by rw [hv, ← assoc, d.fac]⟩
  have B : CommSq (x.left ≫ j ≫ d.i) s.hom d.p x.right := by
    constructor
    rw [assoc, assoc, d.fac, ← x.w]
    dsimp only [j, f]
    rw [pushout.inr_desc]
  refine ⟨B.lift ≫ A.lift, ?_, ?_⟩
  · rw [← assoc, B.fac_left, assoc, assoc, A.fac_left]
    dsimp only [j, v]
    rw [pushout.inr_desc]
    rfl
  · rw [assoc, A.fac_right, ← assoc, B.fac_right]
    rfl

/-- Ghosts detected on any equivalent source arrow. -/
theorem testedLift_iff_pre (e : q ⟶ r) (el : WeakEq e.left) (er : WeakEq e.right)
    (a : r ⟶ s) : TestedLift a ↔ TestedLift (e ≫ a) := by
  refine ⟨TestedLift.pre e, ?_⟩
  intro h i p hi hp x y
  let d := factorizationData (cofibrations _) (trivialFibrations _) q.hom
  let f : Arrow.mk d.i ⟶ q :=
    Arrow.homMk (𝟙 _) d.p (by rw [id_comp]; exact d.fac.symm)
  apply Lifts.change (a ≫ y) hp (f ≫ e)
    ((WeakEq.id _).comp el)
    (WeakEq.comp (f := d.p) d.hp.2 er)
    d.hi _ x hi
  simpa only [assoc] using h (i := Arrow.mk d.i) d.hi hp f y

variable {D : Type} [SmallCategory D] {X Y : D ⥤ SmallSSet}
variable {c : Cocone X} {d : Cocone Y}

/-- The inclusion square to the colimit. -/
def incSq (f : X ⟶ Y) (g : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i) (i : D) :
    Arrow.mk (f.app i) ⟶ Arrow.mk g :=
  Arrow.homMk _ _ (w i)

variable [IsFiltered D]

/-- Maps in from a finite arrow factor through a stage. -/
theorem finite_sq (cc : IsColimit c) (cd : IsColimit d)
    (f : X ⟶ Y) (g : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i)
    [IsFinitelyPresentable.{0} q.left] [IsFinitelyPresentable.{0} q.right]
    (a : q ⟶ Arrow.mk g) :
    ∃ i b, b ≫ incSq f g w i = a := by
  obtain ⟨j, x, hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit cc a.left
  obtain ⟨k, y, hy⟩ := IsFinitelyPresentable.exists_hom_of_isColimit cd a.right
  have h : (x ≫ f.app j) ≫ d.ι.app j = (q.hom ≫ y) ≫ d.ι.app k := by
    rw [assoc, ← w, ← assoc, hx, assoc, hy]
    exact a.w
  obtain ⟨i, u, v, huv⟩ := exists_eq_of_preservesColimit_coyoneda cd _ _ h
  refine ⟨i, Arrow.homMk (x ≫ X.map u) (y ≫ Y.map v) ?_, ?_⟩
  · change (_ ≫ _) ≫ f.app i = _
    rw [assoc, f.naturality, ← assoc, huv, assoc]
  · apply Arrow.hom_ext
    · change (x ≫ X.map u) ≫ c.ι.app i = _
      rw [assoc, c.w, hx]
    · change (y ≫ Y.map v) ≫ d.ι.app i = _
      rw [assoc, d.w, hy]

theorem fib_filtered :
    (fibrations SmallSSet).IsStableUnderColimitsOfShape D := by
  rw [fibrations_eq]
  constructor
  intro X Y c d cc cd f hf g w A B i hi
  have h : IsFinitelyPresentable.{0} A ∧ IsFinitelyPresentable.{0} B := by
    simp only [J, iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    constructor <;> infer_instance
  constructor
  intro x y sq
  let a : Arrow.mk i ⟶ Arrow.mk g := Arrow.homMk x y sq.w
  have : IsFinitelyPresentable.{0} (Arrow.mk i).left := h.1
  have : IsFinitelyPresentable.{0} (Arrow.mk i).right := h.2
  obtain ⟨j, b, hb⟩ := finite_sq cc cd f g w a
  have := hf j i hi
  have s : CommSq b.left i (f.app j) b.right := ⟨b.w⟩
  refine .mk' ⟨s.lift ≫ c.ι.app j, ?_, ?_⟩
  · rw [← assoc, s.fac_left]
    exact congrArg Arrow.Hom.left hb
  · rw [assoc, w, ← assoc, s.fac_right]
    exact congrArg Arrow.Hom.right hb

/-- For a filtered diagram of fibrations whose legs are ghosts, the colimit lifts all
boundaries. -/
theorem tf_testedLift_filtered (cc : IsColimit c) (cd : IsColimit d)
    (f : X ⟶ Y) (hf : ∀ i, fibrations _ (f.app i)) (g : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i)
    (ghost : ∀ i, TestedLift (incSq f g w i)) :
    trivialFibrations _ g := by
  have hg : fibrations _ g := fib_filtered.condition X Y c d cc cd f hf g w
  rw [tf_eq]
  rintro _ _ i ⟨n⟩
  constructor
  intro x y sq
  let q := Arrow.mk (boundary.{0} n).ι
  let a : q ⟶ Arrow.mk g := Arrow.homMk x y sq.w
  have : IsFinitelyPresentable.{0} q.left := by change IsFinitelyPresentable (boundary n : SmallSSet); infer_instance
  have : IsFinitelyPresentable.{0} q.right := by change IsFinitelyPresentable (Δ[n] : SmallSSet); infer_instance
  obtain ⟨j, b, hb⟩ := finite_sq cc cd f g w a
  have hm : Mono q.hom := show Mono (boundary n).ι from inferInstance
  have h := ghost j (p := Arrow.mk g) hm hg b (𝟙 _)
  rw [comp_id, hb] at h
  obtain ⟨l, hl, hr⟩ := h
  exact .mk' ⟨l, hl, hr⟩

open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.ProjectiveModel

/-- If all squares towards the colimit arrow are ghosts, the colimit arrow is a weak
equivalence. -/
theorem weakEq_testedLift_filtered (cc : IsColimit c) (cd : IsColimit d)
    (f : X ⟶ Y) (g : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i)
    (ghost : ∀ i, TestedLift (incSq f g w i)) :
    WeakEq g := by
  -- Factor through fibrations. On colimits, the first map is still an equivalence, and the squares
  -- for the second are still ghosts.
  let e := factorizationData (trivialCofibrations _) (_root_.HomotopicalAlgebra.fibrations _) f
  let z := colimit.cocone e.Z
  have cz : IsColimit z := colimit.isColimit _
  let l : c.pt ⟶ z.pt := cc.desc ⟨_, e.i ≫ z.ι⟩
  have wl (i) : c.ι.app i ≫ l = e.i.app i ≫ z.ι.app i :=
    cc.fac _ _
  let r : z.pt ⟶ d.pt := cz.desc ⟨_, e.p ≫ d.ι⟩
  have wr (i) : z.ι.app i ≫ r = e.p.app i ≫ d.ι.app i :=
    cz.fac _ _
  have fac (i) : e.i.app i ≫ e.p.app i = f.app i := NatTrans.congr_app e.fac i
  have eqn : l ≫ r = g := cc.hom_ext fun i => by
    rw [← assoc, wl, assoc, wr, ← assoc, fac, w]
  have hl : WeakEq l := weakEq_filtered.condition X _ c z cc cz e.i e.hi.2 l wl
  rw [← eqn, hl.right]
  refine (tf_testedLift_filtered cz cd e.p e.hp r wr ?_).2
  intro i
  let a : Arrow.mk (f.app i) ⟶ Arrow.mk (e.p.app i) :=
    Arrow.homMk (e.i.app i) (𝟙 _) (by rw [comp_id]; exact fac i)
  let b : Arrow.mk g ⟶ Arrow.mk r :=
    Arrow.homMk l (𝟙 _) (by rw [comp_id]; exact eqn)
  rw [testedLift_iff_pre a (e.hi.2 i) (WeakEq.id _)]
  have : a ≫ incSq e.p r wr i = incSq f g w i ≫ b := by
    apply Arrow.hom_ext
    · exact (wl i).symm
    · change 𝟙 _ ≫ d.ι.app i = d.ι.app i ≫ 𝟙 _
      rw [id_comp, comp_id]
  rw [this]
  exact TestedLift.post (ghost i) _

end

end OAI.CategoryTheory.DG.SimplicialHomotopy
