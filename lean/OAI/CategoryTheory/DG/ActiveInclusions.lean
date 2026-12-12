import OAI.CategoryTheory.DG.ActiveFactorization
import OAI.CategoryTheory.DG.SplitCofibrations

/-!
Active split monomorphisms act by cofibrations under the specified hypotheses on a split diagram.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe u v
variable {J : Type} [SmallCategory J] {x y : J}
variable {C : Type u} [Category.{v} C]

private def Insertion.step : false ⟶ true := homOfLE (by decide)

private lemma Insertion.no_reverse_step (g : true ⟶ false) : False :=
  (by decide : ¬true ≤ false) g.le

private def Insertion.pair {a b : C} (f : a ⟶ b) : Bool ⥤ C where
  obj
    | false => a
    | true => b
  map {i j} g := match i,j,g with
    | false, false, _ => 𝟙 _
    | false, true, _ => f
    | true, false, g => (no_reverse_step g).elim
    | true, true, _ => 𝟙 _
  map_id := by rintro (_|_) <;> rfl
  map_comp := by
    rintro (_|_) (_|_) (_|_) g k
    all_goals
      first
      | exact (no_reverse_step g).elim | exact (no_reverse_step k).elim
      | exact (id_comp _).symm | exact (comp_id _).symm

private def Insertion.pairMap {X Y : Bool ⥤ C} (l : X.obj false ⟶ Y.obj false)
    (r : X.obj true ⟶ Y.obj true)
    (h : l ≫ Y.map step = X.map step ≫ r) : X ⟶ Y where
  app
    | false => l
    | true => r
  naturality := by
    rintro (_|_) (_|_) g
    · rw [Subsingleton.elim g (𝟙 _)]; simp
    · rw [Subsingleton.elim g step]; exact h.symm
    · exact (no_reverse_step g).elim
    · rw [Subsingleton.elim g (𝟙 _)]; simp

private def Insertion.basis (f : x ⟶ y) [Mono f] (j : J) : CorepresentableBasis (pair f) j where
  Slot := (j ⟶ x) ⊕ { g : j ⟶ y // ¬ ∃ r, r ≫ f = g }
  representingObj
    | .inl _ => false
    | .inr _ => true
  leg
    | .inl g => g
    | .inr g => g.1
  basis i := by
    cases i with
    | false =>
      constructor
      · rintro ⟨a|b,u⟩ ⟨c|d,v⟩ e
        · cases (show a = c from by simpa [pair] using e)
          rw [Subsingleton.elim u v]
        · exact (no_reverse_step v).elim
        · exact (no_reverse_step u).elim
        · exact (no_reverse_step u).elim
      · exact fun g => ⟨⟨.inl g, 𝟙 false⟩, comp_id _⟩
    | true =>
      constructor
      · rintro ⟨a|b,u⟩ ⟨c|d,v⟩ e
        · cases (cancel_mono f).mp (show a ≫ f = c ≫ f from e)
          rw [Subsingleton.elim u v]
        · exact (d.2 ⟨a, e.trans (comp_id _)⟩).elim
        · exact (b.2 ⟨c, e.symm.trans (comp_id _)⟩).elim
        · have : b = d := Subtype.ext (by simpa [pair] using e)
          cases this
          rw [Subsingleton.elim u v]
      · intro g
        by_cases p : ∃ a, a ≫ f = g
        · obtain ⟨a, rfl⟩ := p
          exact ⟨⟨.inl a, step⟩, rfl⟩
        · exact ⟨⟨.inr ⟨g, p⟩, 𝟙 true⟩, comp_id _⟩

variable [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C]

private lemma Insertion.pair_cof {X Y : Bool ⥤ C} {i : X ⟶ Y} (hi : cof _ i)
    (hx : cof C (X.map step)) : cof C (Y.map step) := by
  intro a b p hp
  have := hx p hp
  constructor
  intro f g sq
  have sqx : CommSq (i.app false ≫ f) (X.map step) p (i.app true ≫ g) :=
    ⟨by rw [assoc, sq.w, i.naturality_assoc]⟩
  let top := pairMap (Y := pair (𝟙 a)) (X := X) (i.app false ≫ f) sqx.lift
    ((comp_id _).trans sqx.fac_left.symm)
  let bot := pairMap (Y := pair p) (X := Y) f g sq.w
  let right : pair (𝟙 a) ⟶ pair p := pairMap (𝟙 a) p rfl
  have := hi right ((trivialFib_iff_app right).mpr <| by
    rintro (_|_)
    · rw [← (MorphismProperty.IsWeakFactorizationSystem.rlp : (cof C).rlp = trivialFib C)]
      exact (cof C).rlp.id_mem _
    · exact hp)
  have sqi : CommSq top i right bot := by
    constructor
    apply NatTrans.ext; funext t
    cases t
    · exact comp_id _
    · exact sqx.fac_right
  refine ⟨⟨⟨sqi.lift.app true, ?_, ?_⟩⟩⟩
  · rw [sqi.lift.naturality]
    exact NatTrans.congr_app sqi.fac_right false
  · exact NatTrans.congr_app sqi.fac_right true

open MorphismProperty

lemma Insertion.cof_map {X Y : J ⥤ C} {i : X ⟶ Y} (hi : cof _ i)
    (f : x ⟶ y) [Mono f] (hx : cof C (X.map f)) : cof C (Y.map f) :=
  pair_cof ((preservesCof_res (pair f) (fun _ => ⟨basis f _⟩)).map hi) hx

variable [MonoidalCategory C] [SymmetricCategory C] [CofibrantUnit C]
variable [HasProjections J]

open SplitExtension.Initial

lemma Insertion.initial_map {f : x ⟶ y} (hf : Active f) (r : y ⟶ x) (e : f ≫ r = 𝟙 _) :
    cof C ((diagram C J).map hf) := by
  change cof C (map C hf)
  intro a b p hp
  have := CofibrantUnit.cofibrant p hp
  constructor
  intro g h sq
  have k (i : 𝟙_ C ⟶ a) (j : 𝟙_ C ⟶ b) :
      ∃ l : 𝟙_ C ⟶ a, l ≫ p = j ∧ (i ≫ p = j → l = i) := by
    by_cases t : i ≫ p = j
    · exact ⟨i, t, fun _ => rfl⟩
    · have sq' : CommSq (initial.to _) (initial.to _) p j := ⟨initial.hom_ext ..⟩
      exact ⟨sq'.lift, sq'.fac_right, fun u => (t u).elim⟩
  choose l w good using k
  let fill (d : ActiveCat.Nullary J) (q : underlying d ⟶ y) :=
    l (inclusion C d (q ≫ r) ≫ g) (inclusion C d q ≫ h)
  have rel (d d' : ActiveCat.Nullary J) (i : underlying d ⟶ underlying d') (q : underlying d' ⟶ y) :
      fill d' q = fill d (i ≫ q) := by
    unfold fill
    rw [assoc, inclusion_precomp C d d', inclusion_precomp C d d']
  refine ⟨⟨⟨desc C fill rel, ?_, ?_⟩⟩⟩
  · refine hom_ext C fun d q => ?_
    rw [inclusion_map_assoc, inclusion_desc]
    unfold fill
    rw [assoc, e, comp_id]
    apply good
    rw [assoc, sq.w, inclusion_map_assoc]
  · refine hom_ext C fun d q => ?_
    rw [← assoc, inclusion_desc]
    apply w

lemma SplitDiagram.UnderlyingCofibrant.insertion {X : SplitDiagram J C} (h : X.UnderlyingCofibrant)
    {f : x ⟶ y} (hf : Active f) (r : y ⟶ x) (e : f ≫ r = 𝟙 _) :
    cof C (X.map hf) := by
  let i : (diagram C J).activeCat ⟶ X.activeCat :=
    (SplitDiagram.forget J C).map (SplitExtension.Initial.isInitial.to X)
  have hi : cof _ i := h.from SplitExtension.Initial.isInitial _
  let k : (⟨x⟩ : ActiveCat J) ⟶ ⟨y⟩ := ⟨f, hf⟩
  have : Mono k := by
    constructor
    intro z g h p
    apply ActiveCat.Hom.ext
    have p' : g.underlying ≫ f = h.underlying ≫ f := congrArg ActiveCat.Hom.underlying p
    have t := p' =≫ r
    simpa only [assoc, e, comp_id] using t
  exact Insertion.cof_map hi k (Insertion.initial_map hf r e)

/-- Transport insertion from a tight equivalence. -/
lemma PreservesSlots.insertion {K : Type*} [Category* K] [HasProjections K]
    {F : J ⥤ K} [F.IsEquivalence] (t : PreservesSlots F)
    {X : SplitDiagram K C} (h : (t.pullObj X).UnderlyingCofibrant)
    {a b : K} {f : a ⟶ b} (hf : Active f) (r : b ⟶ a) (e : f ≫ r = 𝟙 _) :
    cof C (X.map hf) := by
  let l := F.objObjPreimageIso a
  let m := F.objObjPreimageIso b
  let f' := F.preimage (l.hom ≫ f ≫ m.inv)
  let r' := F.preimage (m.hom ≫ r ≫ l.inv)
  have hl := Active.fromIso l.hom
  have hm := Active.fromIso m.inv
  have hf' : Active f' := by
    intro s
    rw [← mem_live, ← t.mem_live_map, F.map_preimage]
    exact hl.comp (hf.comp hm) _
  have e' : f' ≫ r' = 𝟙 _ := by
    apply F.map_injective
    simp [f', r', reassoc_of% e]
  have hc : cof C (X.map (t.active hf')) := h.insertion hf' r' e'
  have := X.map_iso hl
  have := X.map_iso hm

  rw [← (cof C).cancel_right_of_respectsIso _ (X.map hm),
    ← (cof C).cancel_left_of_respectsIso (X.map hl),
    ← X.map_comp, ← X.map_comp]
  simpa only [f', F.map_preimage] using hc

end

end OAI.CategoryTheory.DG
