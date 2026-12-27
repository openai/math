module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CechCRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Building from tail squares

All constructions are by limits that exist in the given abelian
category. First extend from the tail (using a pointwise right Kan
extension), then localize. The limits are built from the same
Čech windows used for field recovery; now they're used only
inside the given tail.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.Construction
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}

private lemma tail [IsOrderedAddMonoid W] [IsDirectedOrder W]
    [LinearOrder I] {p : T → Prop} (hp : r.Tail p) (x : Subtype p) (w : Cut W) (c) :
    p (x.val + r.bump c w.val) := by
  let := Fintype.ofFinite I
  rw [r.bump_eq]
  exact Cech.stable_stage (p := p) (fun i b => r.rayCut i b w) (fun _ hx i b => hp.add hx i b w) _ x.property c.entries

variable [IsOrderedAddMonoid W] [IsDirectedOrder W] [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]
variable {p : T → Prop} {V : Subtype p ⥤ C}

private def dia (r : RayData I W T) (d : T) (w : Cut W)
    (hd : ∀ c, p (d + r.bump c w.val)) : Chart I ⥤ Subtype p :=
  Monotone.functor (f := fun c => ⟨_,hd c⟩)
    (fun _ _ h => add_le_add_right (r.bump_mono h w.2) d)

private def tent (hp : r.Tail p) (x : Subtype p) (w : Cut W) :
    Cone (dia r _ w (tail hp x w)) :=
  Cech.lowerCone _ x (fun c => (r.bumpLeg x.val w c).le)

private lemma qi (h : r.Squares V) (hp : r.Tail p) (x : Subtype p) (w : Cut W) :
    QuasiIso (Cech.augObj (V.mapCone (tent hp x w))) := by
  let := Fintype.ofFinite I
  apply Cech.quasiIso_augObj_increments_sub (fun i b => r.rayCut i b w)
    (fun _ hx i b => hp.add hx i b w)
  · intro c
    change x.val + r.bump c w.val = _
    rw [r.bump_eq]
    rfl
  · intro i S hs
    rw [Square.acyclic_iff]
    exact h i w w (hs false ∅ (by decide)) (hs true ∅ (by decide))
      (hs true {false} (by decide)) (S.map _) (S.map _) (S.map _) (S.map _)

private def limTent (h : r.Squares V) (hp : r.Tail p) (w : Cut W) (x : Subtype p) :
    IsLimit (V.mapCone (tent hp x w)) :=
  ((Cech.quasiIso_augObj _).mp (qi h hp x w)).1.some

set_option backward.isDefEq.respectTransparency false in
private lemma rke (h : r.Squares V) (hp : r.Tail p) :
    (includePred p).HasPointwiseRightKanExtension V := by
  intro d
  obtain ⟨w,hd⟩ := (r.bump_eventually hp.high d).exists
  let B := dia r d w hd
  let M := limit (B ⋙ V)
  let π := limit.π (B ⋙ V)
  let J := StructuredArrow d (includePred p)
  let A (x : J) := dia r _ w (tail hp x.right w)
  let a (x : J) := (tent hp x.right w).π.app
  let b (x : J) (c) : B.obj c ⟶ (A x).obj c :=
    homOfLE (add_le_add_left x.hom.le (r.bump c w.val))
  -- Extend the bump-cone legs to every object of J by bumping it in turn.
  let z (x : J) : Cone (A x ⋙ V) := {
    pt := M, π := {
      app := fun c => π c ≫ V.map (b x c)
      naturality := by
        intro c e f
        change 𝟙 _ ≫ (limit.π (B ⋙ V) e ≫ _) = (_ ≫ _) ≫ V.map _
        rw [Category.id_comp, ← limit.w (B ⋙ V) f, Category.assoc, Category.assoc,
          Functor.comp_map, ← V.map_comp, ← V.map_comp]
        rfl } }
  let l (x : J) : M ⟶ V.obj x.right := (limTent h hp w x.right).lift (z x)
  have la (x : J) (c) : l x ≫ V.map (a x c) = π c ≫ V.map (b x c) :=
    (limTent h hp w x.right).fac _ _
  let G := StructuredArrow.proj d (includePred p) ⋙ V
  let s : Cone G := {
    pt := M
    π := {
      app := l
      naturality := by
        intro x y f
        change 𝟙 _ ≫ _ = _ ≫ V.map f.right
        rw [Category.id_comp]
        apply (limTent h hp w y.right).hom_ext
        intro c
        let g : (A x).obj c ⟶ (A y).obj c :=
          homOfLE (add_le_add_left (show x.right.val ≤ y.right.val from f.right.le)
            (r.bump c w.val))
        change _ ≫ V.map (a y c) = (_ ≫ _) ≫ V.map (a y c)
        rw [la, Category.assoc, ← V.map_comp, show f.right ≫ a y c = a x c ≫ g from rfl,
          V.map_comp, ← Category.assoc, la, Category.assoc, ← V.map_comp]
        rfl } }
  -- The extended legs at bumped vertices are the original projections.
  let u : Chart I ⥤ J := {
    obj := fun c => StructuredArrow.mk (Y := B.obj c)
      (r.bumpLeg d w c : d ⟶ (includePred p).obj (B.obj c))
    map := fun f => StructuredArrow.homMk (B.map f) }
  have lu (c) : l (u.obj c) = π c := by
    apply (limTent h hp w (u.obj c).right).hom_ext
    intro e
    change _ ≫ V.map (a (u.obj c) e) = _ ≫ V.map (a (u.obj c) e)
    -- Both legs via the union chart.
    let g : B.obj (e ⊔ c) ⟶ (A (u.obj c)).obj e := homOfLE (by
      change d + r.bump (e ⊔ c) w.val ≤ d + r.bump c w.val + r.bump e w.val
      rw [add_assoc]
      exact add_le_add_right (Recovery.bump_bound _ le_rfl _) d)

    have aux (t : Chart I) (f : t ⟶ e ⊔ c) :
        π t ≫ V.map (B.map f ≫ g) = π (e ⊔ c) ≫ V.map g := by
      rw [V.map_comp,← Category.assoc, show π t ≫ V.map (B.map f) = _ from limit.w (B ⋙ V) f]
    rw [la]
    exact (aux _ (homOfLE le_sup_left)).trans (aux _ (homOfLE le_sup_right)).symm
  refine ⟨s,{ lift := fun t => limit.lift (B ⋙ V) (t.whisker u), fac := ?_, uniq := ?_ }⟩
  · intro t x
    apply (limTent h hp w x.right).hom_ext
    intro c
    change (_ ≫ l x) ≫ V.map (a x c) = _ ≫ V.map (a x c)
    rw [Category.assoc, la, show π c = limit.π (B ⋙ V) c from rfl, limit.lift_π_assoc]
    let y : J := StructuredArrow.mk (x.hom ≫ (includePred p).map (a x c))
    let g : x ⟶ y := StructuredArrow.homMk (a x c)
    let k : u.obj c ⟶ y := StructuredArrow.homMk (b x c)
    exact (t.w k).trans (t.w g).symm
  · intro t m hm
    apply limit.hom_ext
    intro c
    rw [limit.lift_π]
    change _ ≫ π c = _
    rw [← lu]
    exact hm _

private lemma extension (h : r.Squares V) (hp : r.Tail p) :
    ∃ F, Nonempty (includePred p ⋙ F ≅ V) := by
  have := rke h hp
  have : (includePred p).Full := ⟨fun f => ⟨homOfLE f.le,rfl⟩⟩
  have : IsIso ((includePred p).pointwiseRightKanExtensionCounit V) :=
    ((includePred p).pointwiseRightKanExtensionIsPointwiseRightKanExtension V).isIso_hom
  exact ⟨_,⟨asIso ((includePred p).pointwiseRightKanExtensionCounit V)⟩⟩

open _root_.HomologicalComplex HomologicalComplex

theorem exists_outputs [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    (h : r.Squares V) (hp : r.Tail p) :
    ∃ X : Sh I T C, r.IsSheaf X ∧ Outputs V (RΓ X) := by
  obtain ⟨F,⟨e⟩⟩ := extension h hp
  let R := F ⋙ HomologicalComplex.single C (.up ℤ) 0
  let X := r.loc (H0 R)
  have k (d) : InZero (R.obj d) := by
    change InZero ((HomologicalComplex.single ..).obj _)
    exact ⟨inferInstance,inferInstance⟩
  have rel : DQRel (includePred p ⋙ R) (includePred p ⋙ RΓ X) :=
    Recovery.loc_tail_rel r (includePred p) (fun x w =>
      (Cech.quasiIso_augObj_iff_single₀ ..).mp (qi (h.of_iso e.symm) hp x w)) (.of_forall k)
  let a : H0 R ≅ F :=
    NatIso.ofComponents (fun d => singleObjHomologySelfIso _ _ _)
      (fun f => singleObjHomologySelfIso_hom_naturality _ _ (F.map f))

  exact ⟨X, Recovery.isSheaf_loc r _, fun d hd => (k d).rel (rel.app ⟨d,hd⟩),
    ⟨rel.symm.homologyIso 0 ≪≫ Functor.isoWhiskerLeft (includePred p) a ≪≫ e⟩⟩

end BSD.P2.Construction

end OAI.NumberTheory.BirchSwinnertonDyer
