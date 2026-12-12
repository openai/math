import OAI.CategoryTheory.DG.ConnectedCovers

/-!
Left Kan extension from representables tensored with simplices realizes a simplicial presheaf in a
relative category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace PresheafRealization

universe y
variable {P : Type y} [Category.{0} P] {R : I ⥤ P} {F : I ⥤ C} {L : P ⥤ C}
variable {a : F ⟶ R ⋙ L}
variable (h : (LeftExtension.mk L a).IsPointwiseLeftKanExtension)
omit [Relative C]

include h in
theorem ext {p : P} {z : C} (f g : L.obj p ⟶ z)
    (hfg : ∀ (i : I) (x : R.obj i ⟶ p),
      a.app i ≫ L.map x ≫ f = a.app i ≫ L.map x ≫ g) :
    f = g := by
  refine IsColimit.hom_ext (h p) ?_
  intro t
  change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [assoc, assoc]
  exact hfg ..

include h in
theorem desc {p : P} {z : C}
    (s : CostructuredArrow.proj R p ⋙ F ⟶ (const _).obj z) :
    ∃ f : L.obj p ⟶ z, ∀ (t : CostructuredArrow R p),
      a.app t.left ≫ L.map t.hom ≫ f = s.app t := by
  let t : Cocone (CostructuredArrow.proj R p ⋙ F) := ⟨z, s⟩
  exact ⟨IsColimit.desc (h p) t, fun _ =>
    (assoc ..).symm.trans (IsColimit.fac (h p) t _)⟩

include h in
theorem preserves [∀ i, PreservesColimitsOfShape J (coyoneda.obj (Opposite.op (R.obj i)))] :
    PreservesColimitsOfShape J L := by
  constructor
  intro K
  constructor
  intro c hc
  have factors (i : I) (x : R.obj i ⟶ c.pt) :
      ∃ (j : J) (y : R.obj i ⟶ K.obj j), y ≫ c.ι.app j = x :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (coyoneda.obj (Opposite.op (R.obj i))) hc) x
  suffices hall : ∀ s : Cocone (K ⋙ L), ∃ d : L.obj c.pt ⟶ s.pt,
      ∀ j, L.map (c.ι.app j) ≫ d = s.ι.app j by
    choose d hd using hall
    refine ⟨⟨d, hd, ?_⟩⟩
    intro s m hm
    change ∀ j, L.map _ ≫ _ = _ at hm
    apply ext h
    intro i x
    obtain ⟨j, y, rfl⟩ := factors i x
    rw [map_comp, assoc, hm, assoc, hd]
  intro s
  have (i : I) : ∃ g : (R.obj i ⟶ c.pt) → (F.obj i ⟶ s.pt),
      ∀ (j : J) (x : R.obj i ⟶ K.obj j),
        g (x ≫ c.ι.app j) = a.app i ≫ L.map x ≫ s.ι.app j := by
    let H := coyoneda.obj (Opposite.op (R.obj i))
    let hc' := isColimitOfPreserves uliftFunctor.{w} (isColimitOfPreserves H hc)

    let t : Cocone ((K ⋙ H) ⋙ uliftFunctor.{w}) :=
      ⟨F.obj i ⟶ s.pt,
        { app := fun j => ↾fun x => a.app i ≫ L.map x.down ≫ s.ι.app j
          naturality := by
            intro j j' f
            apply ConcreteCategory.ext_apply
            intro x
            change _ ≫ L.map (x.down ≫ K.map f) ≫ _ = _ ≫ L.map x.down ≫ _
            rw [map_comp, assoc, show L.map (K.map f) ≫ s.ι.app j' = s.ι.app j from s.w f] }⟩
    exact ⟨fun x => hc'.desc t (ULift.up x), fun j x =>
      let y : ((K ⋙ H) ⋙ uliftFunctor.{w}).obj j := ULift.up x
      ConcreteCategory.congr_hom (hc'.fac t j) y⟩
  choose g hg using this
  have nat {i i' : I} (f : i ⟶ i') (x : R.obj i' ⟶ c.pt) :
      F.map f ≫ g i' x = g i (R.map f ≫ x) := by
    obtain ⟨j, y, rfl⟩ := factors i' x
    rw [hg, ← assoc, a.naturality, assoc, ← assoc (R.map f), hg,
      map_comp, assoc]
    rfl
  let t : CostructuredArrow.proj R c.pt ⋙ F ⟶ (const _).obj s.pt :=
    { app := fun u => g u.left u.hom
      naturality := by
        intro u v f
        change F.map f.left ≫ _ = _ ≫ 𝟙 _
        rw [nat, CostructuredArrow.w, comp_id] }

  obtain ⟨d, hd⟩ := desc h t
  refine ⟨d, fun j => ext h _ _ ?_⟩
  intro i x
  rw [← assoc (L.map x), ← map_comp]
  exact (hd (CostructuredArrow.mk _)).trans (hg i j x)

variable [HasCofFactorization C]

theorem partialLift [HasColimitsOfSize.{0, 0} C] (hF : Cofibrant F)
    {E B : C} {p : E ⟶ B} (hp : trivialFib C p) (U : I → Prop)
    (sieve : ∀ {i j}, (i ⟶ j) → U j → U i)
    (b : F ⟶ (const I).obj B) (e : ∀ i, U i → (F.obj i ⟶ E))
    (w : ∀ i u, e i u ≫ p = b.app i)
    (nat : ∀ {i j} (f : i ⟶ j) u,
      F.map f ≫ e j u = e i (sieve f u)) :
    ∃ t : F ⟶ (const I).obj E, (∀ i, t.app i ≫ p = b.app i) ∧
      ∀ i u, t.app i = e i u := by
  have (i : I) : ∃ (Z : C) (l : E ⟶ Z) (r : Z ⟶ B), l ≫ r = p ∧ trivialFib C l ∧
      (U i → IsIso l) ∧ (¬ U i → IsIso r) := by
    by_cases hi : U i
    · refine ⟨E, 𝟙 E, p, id_comp _, ?_, fun _ => inferInstance, fun hn => (hn hi).elim⟩
      rw [← (cof C).rlp_eq_of_wfs (trivialFib C)]
      exact (cof C).rlp.id_mem _
    · exact ⟨B, p, 𝟙 B, comp_id _, hp, fun h => (hi h).elim, fun _ => inferInstance⟩
  choose Z l r fac thin_l l_iso r_iso using this

  have (i j : I) (f : i ⟶ j) : ∃ m : Z i ⟶ Z j,
      l i ≫ m = l j ∧ m ≫ r j = r i := by
    by_cases hj : U j
    · have := l_iso i (sieve f hj)
      exact ⟨inv (l i) ≫ l j, IsIso.hom_inv_id_assoc .., by
        rw [assoc, fac, ← fac i, IsIso.inv_hom_id_assoc]⟩
    · have := r_iso j hj
      exact ⟨r i ≫ inv (r j), by
        rw [← assoc, fac, ← fac j, assoc, IsIso.hom_inv_id, comp_id],
        by rw [assoc, IsIso.inv_hom_id, comp_id]⟩
  choose m lm mr using this
  have ext {i j : I} (f : i ⟶ j) (g : Z i ⟶ Z j)
      (h : l i ≫ g = l j) (h' : g ≫ r j = r i) : m _ _ f = g := by
    by_cases hj : U j
    · have := l_iso i (sieve f hj)
      rw [← cancel_epi (l i), lm, h]
    · have := r_iso j hj
      rw [← cancel_mono (r j), mr, h']
  let H : I ⥤ C :=
    { obj := Z
      map := m _ _
      map_id := fun i => ext _ _ (comp_id _) (id_comp _)
      map_comp := fun f g => ext _ _ (by rw [← assoc,lm,lm]) (by rw [assoc,mr,mr]) }
  let L : (const I).obj E ⟶ H :=
    { app := l
      naturality := fun i j f => (id_comp _).trans (lm _ _ f).symm }

  have (i : I) : ∃ d : F.obj i ⟶ Z i, d ≫ r i = b.app i ∧
      ∀ u, d = e i u ≫ l i := by
    by_cases hi : U i
    · exact ⟨e i hi ≫ l i, by rw [assoc, fac, w], fun _ => rfl⟩
    · have := r_iso i hi
      exact ⟨b.app i ≫ inv (r i), by rw [assoc,IsIso.inv_hom_id,comp_id],
        fun u => (hi u).elim⟩
  choose d dr el using this
  let D : F ⟶ H :=
    { app := d
      naturality := by
        intro i j f
        change _ = _ ≫ m _ _ f
        by_cases hj : U j
        · rw [el i (sieve f hj), el j hj, ← assoc, nat, assoc, lm]
        · have := r_iso j hj
          rw [← cancel_mono (r j), assoc, assoc, mr, dr, dr]
          exact (b.naturality f).trans (comp_id _) }
  let sq : CommSq (initial.to _) (initial.to _) L D := ⟨initial.hom_ext ..⟩
  have hl : HasLiftingProperty (initial.to F) L := hF L thin_l
  have eq (i : I) : sq.lift.app i ≫ l i = d i :=
    NatTrans.congr_app sq.fac_right i
  exact ⟨sq.lift, fun i => by rw [← fac i, ← assoc, eq, dr], fun i u => by
    have := l_iso i u
    rw [← cancel_mono (l i), eq, el i u]⟩

def basis (u : I ⥤ P) (j : P) (i : I) :
    CorepresentableBasis (CostructuredArrow.proj u j) i where
  Slot := u.obj i ⟶ j
  representingObj s := CostructuredArrow.mk s
  leg _ := 𝟙 i
  basis a := by
    constructor
    · rintro ⟨s, g⟩ ⟨t, k⟩ e
      change 𝟙 i ≫ g.left = 𝟙 i ≫ k.left at e
      rw [id_comp, id_comp] at e
      have h : s = t :=
        (CostructuredArrow.w g).symm.trans
          ((congrArg (fun r => u.map r ≫ a.hom) e).trans (CostructuredArrow.w k))
      subst t
      congr
      exact CostructuredArrow.hom_ext _ _ e
    · intro f
      exact ⟨⟨u.map f ≫ a.hom, CostructuredArrow.homMk f rfl⟩, id_comp _⟩

include h in
theorem cof_map [HasColimitsOfSize.{0, 0} C] (hF : Cofibrant F)
    {k l : P} (g : k ⟶ l) [Mono g] :
    cof C (L.map g) := by
  let G := CostructuredArrow.proj R l ⋙ F
  have hG : Cofibrant G :=
    (preservesCof_res _ (fun i => ⟨basis R l i⟩)).cofibrant hF
  let U (t : CostructuredArrow R l) :=
    ∃ x : R.obj t.left ⟶ k, x ≫ g = t.hom
  choose x hx using (fun t (u : U t) => show ∃ _, _ from u)
  have sieve {s t : CostructuredArrow R l} (f : s ⟶ t) (u : U t) : U s :=
    ⟨R.map f.left ≫ x t u, by rw [assoc, hx, CostructuredArrow.w]⟩
  intro E B p hp
  constructor
  intro e b sq
  let b' : G ⟶ (const _).obj B :=
    { app := fun t => a.app t.left ≫ L.map t.hom ≫ b
      naturality := by
        intro s t f
        change F.map f.left ≫ _ = _ ≫ 𝟙 _
        rw [← assoc, a.naturality, assoc, R.comp_map, ← assoc (L.map _),
          ← map_comp, CostructuredArrow.w, comp_id] }
  let e' (t) (u : U t) : G.obj t ⟶ E :=
    a.app t.left ≫ L.map (x t u) ≫ e

  obtain ⟨d, db, de⟩ := partialLift hG hp U sieve b' e'
    (fun t u => by
      unfold e'; rw [assoc, assoc, sq.w, ← assoc (L.map _), ← map_comp, hx])
    (fun {s t} f u => by
      have eq : R.map f.left ≫ x t u = x s (sieve f u) := by
        rw [← cancel_mono g, assoc, hx, hx, CostructuredArrow.w]
      unfold e'
      change F.map f.left ≫ _ = _
      rw [← assoc, a.naturality, assoc, R.comp_map, ← assoc (L.map _), ← map_comp, eq])
  obtain ⟨m, hm⟩ := desc h d
  refine .mk' ⟨m, ext h _ _ ?_, ext h _ _ ?_⟩
  · intro i y
    rw [← assoc (L.map y), ← map_comp]
    let t := CostructuredArrow.mk (S := R) (y ≫ g)
    have u : U t := ⟨y, rfl⟩
    have eq : x t u = y := (cancel_mono g).mp (hx t u)
    refine (hm t).trans ((de t u).trans ?_)
    unfold e'; rw [eq]; rfl
  · intro i y
    rw [← assoc (L.map y), ← assoc]
    let t := CostructuredArrow.mk (S := R) y
    exact (congrArg (· ≫ p) (hm t)).trans (db t)

end PresheafRealization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace PresheafRealization

open Opposite SimplexCategory

def cell (i : I) (X : SmallSSet) : Iᵒᵖ ⥤ SmallSSet where
  obj j :=
    { obj := fun n => (j.unop ⟶ i) × X.obj n
      map := fun θ => ↾fun t => (t.1, X.map θ t.2)
      map_id := fun _ => by
        apply ConcreteCategory.ext_apply; intro t
        exact Prod.ext rfl (X.map_id_apply _ t.2)
      map_comp := fun θ φ => by
        apply ConcreteCategory.ext_apply; intro t
        exact Prod.ext rfl (X.map_comp_apply θ φ t.2) }
  map g :=
    { app := fun _ => ↾fun t => (g.unop ≫ t.1, t.2)
      naturality := fun _ _ _ => rfl }
  map_id j := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
    exact Prod.ext (id_comp t.1) rfl
  map_comp g k := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
    exact Prod.ext (assoc k.unop g.unop t.1) rfl

def map {i i' : I} {X X' : SmallSSet} (f : i ⟶ i') (a : X ⟶ X') :
    cell i X ⟶ cell i' X' where
  app j :=
    { app := fun n => ↾fun t => (t.1 ≫ f, a.app n t.2)
      naturality := fun _ _ θ => by
        apply ConcreteCategory.ext_apply; intro t
        have h := a.naturality_apply θ t.2
        exact Prod.ext rfl h }
  naturality j j' g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
    exact Prod.ext (assoc g.unop t.1 f) rfl

theorem map_id (i : I) (X : SmallSSet) : map (𝟙 i) (𝟙 X) = 𝟙 _ := by
  apply NatTrans.ext; funext j
  apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
  exact Prod.ext (comp_id t.1) rfl

theorem map_comp {i i' i'' : I} {X X' X'' : SmallSSet}
    (f : i ⟶ i') (f' : i' ⟶ i'') (a : X ⟶ X') (a' : X' ⟶ X'') :
    map (f ≫ f') (a ≫ a') = map f a ≫ map f' a' := by
  apply NatTrans.ext; funext j
  apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
  exact Prod.ext (assoc t.1 f f').symm rfl

def freePresheaf (i : I) : SmallSSet ⥤ Iᵒᵖ ⥤ SmallSSet where
  obj := cell i
  map a := map (𝟙 i) a
  map_id X := map_id i X
  map_comp a a' := by rw [← map_comp, id_comp]

def slot (X : SmallSSet) {i j : I} (f : j ⟶ i) :
    X ⟶ (cell i X).obj (op j) where
  app _ := ↾fun x => (f, x)
  naturality _ _ _ := rfl

def freePresheafEquiv (i : I) (X : SmallSSet) (Y : Iᵒᵖ ⥤ SmallSSet) :
    (cell i X ⟶ Y) ≃ (X ⟶ Y.obj (op i)) where
  toFun a := slot X (𝟙 i) ≫ a.app _
  invFun b :=
    { app := fun j =>
        { app := fun n => ↾fun t => (b ≫ Y.map t.1.op).app n t.2
          naturality := fun _ _ θ => ConcreteCategory.ext_apply fun t =>
            (b ≫ Y.map t.1.op).naturality_apply θ t.2 }
      naturality := by
        intro j j' g
        ext n t
        change (b ≫ Y.map (t.1.op ≫ g)).app n t.2 = _
        rw [Y.map_comp, ← assoc]
        rfl }

  left_inv a := by
    ext j n t
    change ((slot _ (𝟙 i) ≫ a.app _) ≫ Y.map t.1.op).app n t.2 = _
    rw [assoc, ← a.naturality]
    change (a.app j).app n (t.1 ≫ 𝟙 i, t.2) = _
    rw [comp_id]
    rfl
  right_inv b := by
    ext n x
    change (b ≫ Y.map (𝟙 _)).app n x = _
    rw [Y.map_id, comp_id]; rfl

def freePresheafAdj (i : I) : freePresheaf i ⊣ (evaluation _ _).obj (op i) :=
  .mkOfHomEquiv
    { homEquiv := freePresheafEquiv i
      homEquiv_naturality_right := fun _ _ => by rfl
      homEquiv_naturality_left_symm := by
        intro X X' Y a b
        ext j n t
        change ((a ≫ b) ≫ Y.map t.1.op).app n t.2 =
          (b ≫ Y.map (t.1 ≫ 𝟙 i).op).app n (a.app n t.2)
        rw [comp_id]; rfl }

def frame (I : Type) [SmallCategory I] :
    I × SimplexCategory ⥤ Iᵒᵖ ⥤ SmallSSet where
  obj s := cell s.1 (SSet.stdSimplex.obj s.2)
  map f := map f.1 (SSet.stdSimplex.map f.2)
  map_id s := by
    change map (𝟙 _) (SSet.stdSimplex.map (𝟙 _)) = _
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex, map_id]

  map_comp f g := by
    change map (f.1 ≫ g.1) (SSet.stdSimplex.map (f.2 ≫ g.2)) = _
    rw [SSet.stdSimplex.map_comp, map_comp]

def slotEquiv (s : I × SimplexCategory) (Y : Iᵒᵖ ⥤ SmallSSet) :
    ((frame I).obj s ⟶ Y) ≃ (Y.obj (op s.1)).obj (op s.2) :=
  (freePresheafEquiv s.1 (SSet.stdSimplex.obj s.2) Y).trans uliftYonedaEquiv

variable {s t : I × SimplexCategory}

theorem slot_frame (f : s ⟶ t) :
    slotEquiv s _ ((frame I).map f) = (f.1, ULift.up f.2) := by
  change (𝟙 _ ≫ f.1, ULift.up (𝟙 _ ≫ f.2)) = _
  rw [id_comp, id_comp]

instance : (frame I).Full where
  map_surjective {s t} a := by
    let x := slotEquiv s _ a
    refine ⟨(x.1, x.2.down), (slotEquiv s _).injective ?_⟩
    rw [slot_frame]
    rfl

instance : (frame I).Faithful where
  map_injective {s t} f g h := by
    have hh := congrArg (slotEquiv s _) h
    rw [slot_frame, slot_frame] at hh
    exact congrArg (fun p => (p.1, p.2.down)) hh

theorem frame_preserves (s : I × SimplexCategory) :
    PreservesColimitsOfShape J (coyoneda.obj (op ((frame I).obj s))) := by
  let i : coyoneda.obj (op ((frame I).obj s)) ≅
      (evaluation Iᵒᵖ SmallSSet).obj (op s.1) ⋙
        (evaluation SimplexCategoryᵒᵖ (Type)).obj (op s.2) :=
    NatIso.ofComponents (fun _ => (slotEquiv s _).toIso)
      (fun _ => ConcreteCategory.ext_apply fun _ => rfl)
  exact preservesColimitsOfShape_of_natIso i.symm

abbrev zeroSimplexIncl (I : Type) [SmallCategory I] :
    I ⥤ I × SimplexCategory :=
  (𝟭 I).prod' ((const I).obj (SimplexCategory.mk 0))

def zeroSimplexDrop (I : Type) [SmallCategory I] :
    zeroSimplexIncl I ⋙ frame I ⟶ discreteYoneda I where
  app i :=
    { app := fun j =>
        { app := fun _ => ↾fun x => x.1
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => by ext; rfl }
  naturality _ _ _ := by ext; rfl

instance : IsIso (zeroSimplexDrop I) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro i
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro j
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro n
  rw [isIso_iff_bijective]
  change Function.Bijective (Prod.fst :
    (j.unop ⟶ i) × ULift (n.unop ⟶ SimplexCategory.mk 0) → _)
  exact ⟨fun _ _ h => Prod.ext h (Subsingleton.elim _ _),
    fun x => ⟨(x, ULift.up default), rfl⟩⟩

end PresheafRealization

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

variable [HasCofFactorization C] [HasColimitsOfSize.{0, 0} C] [CofCategory C]

namespace PresheafRealization

open SimplicialHomotopy

theorem preservesCof_freePresheaf (i : I) : PreservesCof (freePresheaf i) :=
  fun _ _ f hf _ _ p hp => ((freePresheafAdj i).hasLiftingProperty_iff f p).mpr (hf _ (hp _))

instance (i : I) : (freePresheaf i).IsLeftAdjoint := (freePresheafAdj i).isLeftAdjoint

theorem cofibrant_frame (s : I × SimplexCategory) : Cofibrant ((frame I).obj s) :=
  (preservesCof_freePresheaf s.1).cofibrant ((cof_iff _).mpr inferInstance)

variable (X : I ⥤ C)

def resolvedDiagram : I × SimplexCategory ⥤ C :=
  (cofibrantReplacement _).obj (CategoryTheory.Prod.fst I SimplexCategory ⋙ X)

def realize : (Iᵒᵖ ⥤ SmallSSet) ⥤ C :=
  (frame I).lan.obj (resolvedDiagram X)

def realizeFrame : resolvedDiagram X ⟶ frame I ⋙ realize X :=
  (frame I).lanUnit.app (resolvedDiagram X)

instance : IsIso (realizeFrame X) := by
  unfold realizeFrame; infer_instance

def pointwise :
    (LeftExtension.mk _ (realizeFrame X)).IsPointwiseLeftKanExtension :=
  isPointwiseLeftKanExtensionOfIsLeftKanExtension _
    ((frame I).lanUnit.app (resolvedDiagram X))

instance : PreservesColimitsOfSize.{0, 0} (realize X) where
  preservesColimitsOfShape {J} _ :=
    letI := frame_preserves (I := I) (J := J)
    preserves (pointwise X)

theorem vertical (i : I) {m n : SimplexCategory} (f : m ⟶ n) :
    WeakEq ((freePresheaf i ⋙ realize X).map (SSet.stdSimplex.map f)) := by
  let g : (i, m) ⟶ (i, n) := (𝟙 i, f)
  let a : resolvedDiagram X ⟶ CategoryTheory.Prod.fst I SimplexCategory ⋙ X :=
    augment.app _
  have wa : WeakEq a := weakEq_augment _
  change WeakEq ((frame I ⋙ realize X).map g)
  apply (WeakEq.iso ((realizeFrame X).app _)).right.mp
  rw [← (realizeFrame X).naturality]
  apply (WeakEq.iso ((realizeFrame X).app _)).left.mpr
  apply (WeakEq.left (g := a.app _) (wa _)).mp
  rw [a.naturality]
  change WeakEq (_ ≫ X.map (𝟙 _))
  rw [X.map_id, comp_id]
  exact wa _

omit [Relative C] [CofCategory C] in
theorem preservesCof_realize : PreservesCof (realize X) := by
  intro _ _ f hf
  have : Mono f :=
    (NatTrans.mono_iff_mono_app _).mpr fun _ => (cof_iff _).mp (cof_app hf _)
  exact cof_map (pointwise X) (cofibrant_replacement _) f

theorem preservesTrivialCof_realize : PreservesTrivialCof (realize X) := by
  refine preservesTrivialCof_hoDiagram (PreservesConnectedColimits.of_preserves _) ?_
  intro i
  let e := (freePresheafAdj i.unop).leftAdjointUniq (evaluationAdjunctionRight SmallSSet i)
  exact PreservesTrivialCof.iso (preservesTrivialCof_ss (vertical X i.unop)
    (fun _ _ _ hf => (preservesCof_realize X).map ((preservesCof_freePresheaf _).map hf)))
    (isoWhiskerRight e _)

end PresheafRealization

open PresheafRealization

/-- Resolve the framed extension along Yoneda. -/
instance : HasPresheafModels C where
  factor {I} _ X := by
    let R := zeroSimplexIncl I ⋙ frame I
    let T := cofibrantReplacement _ ⋙ realize X
    let a : zeroSimplexIncl I ⋙ resolvedDiagram X ⟶ X :=
      whiskerLeft (zeroSimplexIncl I)
        (augment.app (CategoryTheory.Prod.fst I SimplexCategory ⋙ X))
    let b : zeroSimplexIncl I ⋙ resolvedDiagram X ⟶ R ⋙ realize X :=
      whiskerLeft (zeroSimplexIncl I) (realizeFrame X)
    let c : R ⋙ T ⟶ R ⋙ realize X :=
      whiskerLeft R (PreservesTrivialCof.comparison (realize X))
    let d : R ⋙ T ⟶ discreteYoneda I ⋙ T :=
      whiskerRight (zeroSimplexDrop I) T
    have : WeakEq a := fun _ => weakEq_augment (CategoryTheory.Prod.fst I SimplexCategory ⋙ X) _
    have : IsIso (ho a) := this.isIso
    have : WeakEq c :=
      fun _ => (preservesTrivialCof_realize X).weakEq_comparison (cofibrant_frame _)
    have : IsIso (ho c) := this.isIso
    have := (WeakEq.iso b).isIso
    have := (WeakEq.iso d).isIso
    exact ⟨T, (preservesTrivialCof_realize X).homotopical_resolved,
      inv (ho a) ≫ ho b ≫ inv (ho c) ≫ ho d,
      (preservesTrivialCof_realize X).keeps_resolved, by infer_instance⟩

instance : HasLocalPresheafModels C := HasPresheafModels.localPresheafModels

end

end OAI.CategoryTheory.DG
