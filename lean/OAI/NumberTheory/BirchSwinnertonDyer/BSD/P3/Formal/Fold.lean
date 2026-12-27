module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.FTag.Outer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Venue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldExact
public import OAI.NumberTheory.BirchSwinnertonDyer.All
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Reading

/-!
# Tagged face limits

Given tags of the system and chosen pro face limits of
actual and children, assemble tags of the faces. This uses
regularity of the k-system, to preserve SES.

For `ba`, target the image of the actual limit under outer
embedding; this is indeed the limit of the postcomposed
system because the embedding preserves limits. For
compatibility between two such folds we use projections
instead of manipulating limit maps; the compatibility is
detected even on a narrower domain, so changes of node are
easy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

open Stars
universe v

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    {E : C ⥤ D} {live : Set ℝ} {n : Node}


/-- Tagging the face fold: input data. -/
structure FoldTag (E : C ⥤ D) (X : n.Site live ⥤ C) where
  system : Tags E X
  fold : Fold Pro.const X
  child (c) : Fold Pro.const (system.child c)
  regular : Regular system.k (n.base live)

namespace FoldTag

variable {X : n.Site live ⥤ C} (t : FoldTag E X)

/-- At stars we have the induced ba map over Pro. -/
abbrev baLow : t.system.b ⋙ Pro.const ⟶ (X ⋙ Pro.const) ⋙ Pro.map E where
  app a := (t.system.app a).outer.ba
  naturality _ _ f := (FTag.Relates.outer (f := X.map f) (t.system.relates_map f)).ba

variable [E.Additive] [PreservesFiniteLimits E]

def ba : (t.child .b).faces ⟶ t.fold.faces ⋙ Pro.map E :=
  (t.child .b).limit.map (t.fold.limit.post _) t.baLow

theorem ba_proj {s} (a) (ha : s ⊆ a.val.face) :
    t.ba.app s ≫ (Pro.map E).map (t.fold.proj a ha) =
      (t.child .b).proj a ha ≫ t.baLow.app a :=
  (t.child .b).limit.map_app_proj (t.fold.limit.post _) t.baLow _ _ _

private theorem cancelSquare {A : Type*} [Category* A] {x y z w i : A}
    {p : x ⟶ y} {q : y ⟶ w} {r : x ⟶ z} {s : z ⟶ w}
    (h : p ≫ q = r ≫ s) {a b : i ⟶ x} (hs : Mono s) (e : a ≫ p = b ≫ p) : a ≫ r = b ≫ r := by
  rw [← cancel_mono s, Category.assoc, Category.assoc, ← h, ← Category.assoc, e, Category.assoc]

theorem mono : Mono t.ba := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun s =>
    ⟨fun _ _ e => (t.child .b).hom_ext fun a ha => ?_⟩
  exact cancelSquare (t.ba_proj a ha.ge) (t.system.app a).outer.mono e

/-- Fold from stars to formal faces. -/
abbrev faces : Tags (Pro.map E) t.fold.faces where
  child c := (t.child c).faces
  kb := (t.child .k).map (t.child .b) le_rfl t.system.kb
  ba := t.ba
  bf := (t.child .b).map (t.child .f) le_rfl t.system.bf
  ses := (t.child .k).isSES (t.child .b) (t.child .f) t.regular t.system.ses
  mono := t.mono

theorem proj_relates {s} (a) (ha : s ⊆ a.val.face) :
    (t.faces.app s).Relates (t.system.app a).outer
      ((Pro.map E).map (t.fold.proj a ha)) (fun c => (t.child c).proj a ha) :=
  ⟨(t.child .k).map_proj (t.child .b) le_rfl t.system.kb s a ha, (t.ba_proj a ha).symm,
    (t.child .b).map_proj (t.child .f) le_rfl t.system.bf s a ha⟩

theorem faces_ba (h : IsIso t.system.ba) : IsIso t.faces.ba :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun s =>
    (t.child .b).limit.map_isIso_face (t.fold.limit.post _) t.baLow s (fun a _ =>
      inferInstanceAs (IsIso (Pro.const.map (t.system.ba.app a) ≫
        (Pro.mapConstIso E (X.obj a)).inv)))

theorem faces_zero (c) (h : IsZero (t.system.child c)) : IsZero (t.faces.child c) := by
  refine Functor.isZero _ fun s => (IsZero.iff_id_eq_zero _).mpr ?_
  exact (t.child c).hom_ext fun a _ =>
    (Pro.const.map_isZero ((Functor.isZero_iff _).mp h a)).eq_of_tgt _ _

variable {k : Node}

/-- Test by projecting to stars of `k` (possibly narrower than `n`). -/
theorem test {s} {x : Pro C} {u : FTag ((Pro.map E).obj x)}
    (hk : k ≤ n) {f : x ⟶ t.fold.faces.obj s}
    {g : ∀ c, u.child c ⟶ (t.child c).faces.obj s}
    (h : ∀ a : k.Site live, ∀ ha : s ⊆ a.val.face,
      u.Relates (t.system.app (upSite hk a)).outer
        ((Pro.map E).map (f ≫ t.fold.proj (upSite hk a) ha))
        (fun c => g c ≫ (t.child c).proj (upSite hk a) ha)) :
    u.Relates (t.faces.app s) ((Pro.map E).map f) g :=
  .of_test _ _ _ (fun a : {a : k.Site live // s ⊆ a.val.face} =>
      t.proj_relates (upSite hk a) a.property)
    (fun e => ((t.fold.narrowTo hk).limit.post (Pro.map E)).hom_ext (fun a ha => e ⟨a,ha.ge⟩))
    (fun c _ _ _ e => (t.child c).hom_ext_narrow hk (fun a ha => e ⟨a,ha.ge⟩))
    (fun a => (h a a.property).congr ((Pro.map E).map_comp _ _) (fun _ => rfl))

variable {m : Node} {Y : m.Site live ⥤ C} (u : FoldTag E Y)

/-- Enough for maps of folds across node changes in either direction:
test any candidate after projecting to stars narrow enough for both. -/
theorem map_of_proj (i : k ≤ n) (j : k ≤ m)
    (f : t.fold.faces ⟶ u.fold.faces)
    (g : ∀ c, (t.child c).faces ⟶ (u.child c).faces)
    (L : (narrow i).obj X ⟶ (narrow j).obj Y)
    (R : ∀ c, (narrow i).obj (t.system.child c) ⟶ (narrow j).obj (u.system.child c))
    (hf : ∀ s (a : k.Site live) (ha : s ⊆ a.val.face),
      f.app s ≫ u.fold.proj (upSite j a) ha =
        t.fold.proj (upSite i a) ha ≫ Pro.const.map (L.app a))
    (hg : ∀ c s (a : k.Site live) (ha : s ⊆ a.val.face),
      (g c).app s ≫ (u.child c).proj (upSite j a) ha =
        (t.child c).proj (upSite i a) ha ≫ Pro.const.map ((R c).app a))
    (h : ∀ a, (t.system.app (upSite i a)).Relates (u.system.app (upSite j a))
      (E.map (L.app a)) (fun c => (R c).app a)) :
    t.faces.Relates u.faces (Functor.whiskerRight f (Pro.map E)) g := by
  refine .of_app fun s => u.test (f := f.app s) j fun a ha => ?_
  exact ((t.proj_relates (upSite i a) ha).compMap (FTag.Relates.outer (h a))).congr
    (congrArg _ (hf s a ha).symm) (fun c => (hg c s a ha).symm)

theorem map_relates (i : n ≤ m) (f : X ⟶ (narrow i).obj Y)
    (g : ∀ c, t.system.child c ⟶ (narrow i).obj (u.system.child c))
    (h : ∀ a, (t.system.app a).Relates (u.system.app (upSite i a))
      (E.map (f.app a)) (fun c => (g c).app a)) :
    t.faces.Relates u.faces
      (Functor.whiskerRight (t.fold.map u.fold i f) (Pro.map E))
      (fun c => (t.child c).map (u.child c) i (g c)) :=
  t.map_of_proj u le_rfl i _ _ f g
    (t.fold.map_proj u.fold i f)
    (fun c => (t.child c).map_proj (u.child c) i (g c)) h

end FoldTag
end BSD.P3.Formal

/-!
# Flags along face cochains

Applying `faceCochain` to child diagrams gives a tag of
`faceCochain` on the original. The only subtlety is the
base-change by the exact functor embedding the original
category; the resulting flags respect projections to faces.
-/

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

namespace FTag

variable {ι : Type*} [LinearOrder ι]
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasFiniteBiproducts A] [HasFiniteBiproducts B]
    {E : A ⥤ B} [E.Additive] [PreservesFiniteLimits E]
    {X Y : Finset ι ⥤ A} (t : Tags E X)
    (d : ℤ) (J : Finset ι)
    [PreservesFiniteLimits (faceCochain (C := B) d J)]
    [PreservesFiniteColimits (faceCochain (C := B) d J)]

abbrev faces : CTags E ((faceCochain d J).obj X) :=
  (t.push (faceCochain d J)).onward
    (((simplex J).offset d).cochainIso E (faceIncl J ⋙ X)).inv

theorem faces_π (i : ℤ) (s : Faces J) :
    ((t.faces d J).term i).Relates (t.app s.val)
      (E.map (faceCochain.π d J X i s))
      (fun c => faceCochain.π d J (t.child c) i s) where
  kb := faceCochain.map_π d J t.kb i s
  ba := by
    refine (faceCochain.map_π d J t.ba i s).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (((simplex J).offset d).cochainIso_inv_π E (faceIncl J ⋙ X) i s).symm
  bf := faceCochain.map_π d J t.bf i s

theorem faces_test {Z : CochainComplex A ℤ} {v : CTags E Z}
    {f : Z ⟶ (faceCochain d J).obj X}
    {g : ∀ c, v.child c ⟶ (faceCochain d J).obj (t.child c)}
    (h : ∀ i (s : Faces J), (s.val.card : ℤ) + d = i →
      (v.term i).Relates (t.app s.val)
        (E.map (f.f i ≫ faceCochain.π d J X i s))
        (fun c => (g c).f i ≫ faceCochain.π d J (t.child c) i s)) :
    v.Relates (t.faces d J) ((E.mapHomologicalComplex _).map f) g := by
  refine .of_term fun i => .of_test _ _ _
    (fun s : {s : Faces J // (s.val.card : ℤ) + d = i} => t.faces_π d J i s.val)
    (fun e => ((simplex J).offset d).map_π_ext E (faceIncl J ⋙ X)
      (fun s hs => e ⟨s,hs⟩))
    (fun c _ _ _ e => faceCochain.π_ext d J (t.child c) (fun s hs => e ⟨s,hs⟩))
    (fun s => (h i s.val s.property).congr (E.map_comp _ _) (fun _ => rfl))

theorem faces_ba (h : IsIso t.ba) : IsIso (t.faces d J).ba := by
  change IsIso ((faceCochain d J).map t.ba ≫
    (((simplex J).offset d).cochainIso E (faceIncl J ⋙ X)).inv)
  infer_instance

theorem faces_res {I : Finset ι} (h : I ⊆ J)
    [PreservesFiniteLimits (faceCochain (C := B) d I)]
    [PreservesFiniteColimits (faceCochain (C := B) d I)] :
    (t.faces d J).Relates (t.faces d I)
      ((E.mapHomologicalComplex _).map ((faceRes d h).app X))
      (fun c => (faceRes d h).app (t.child c)) :=
  t.faces_test d I fun i s _ => (t.faces_π d J i (simplexFaceMap h s)).congr
    (congrArg E.map (faceCochain.faceRes_π d X h i s).symm)
    (fun c => (faceCochain.faceRes_π d (t.child c) h i s).symm)

theorem Relates.faces {t : Tags E X} {u : Tags E Y} {f : X ⟶ Y} {g}
    (r : t.Relates u (Functor.whiskerRight f E) g) :
    (t.faces d J).Relates (u.faces d J)
      ((E.mapHomologicalComplex _).map ((faceCochain d J).map f))
      (fun c => (faceCochain d J).map (g c)) := by
  refine u.faces_test d J fun i s _ => ?_
  exact ((t.faces_π d J i s).compMap (g := f.app s.val) (r.app s.val)).congr
    (congrArg E.map (faceCochain.map_π d J f i s).symm)
    (fun c => (faceCochain.map_π d J (g c) i s).symm)

end FTag
end BSD.P3.Formal

/-!
# Tagged readings

If every star reading respects flags, we get new readings
in each child. Hence also the resulting evaluations respect
flags (here given for projection to each face, to be used via
`faces_test`).
-/

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

private theorem relates_smul {A : Type*} [Category* A] [Abelian A] {x y : A}
    {t : FTag x} {u : FTag y} {f : x ⟶ y} {d}
    (h : t.Relates u f d) (z : ℤ) :
    t.Relates u (z • f) (fun c => z • d c) :=
  ⟨by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, h.kb],
   by rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h.ba],
   by rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, h.bf]⟩

universe v

variable {K C D : Type*} [Category* K] [Preadditive K]
    [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    {E : C ⥤ D}
    {n : Node} {live : Set ℝ} {W : K ⥤ C} {A : CochainComplex K ℤ}
    {X : n.Site live ⥤ C}

def ReadMaps (w : Tags E W) (s : Tags E X) (r : Reading W A X) : Prop :=
  ∀ a {j : ℕ} (u : Fin (j+1) → ℝ) hu,
    (w.app (A.X j)).Maps (s.app a) (E.map (r.read a u hu))

namespace ReadMaps

variable [E.Additive]
    {w : Tags E W} {s : Tags E X} {r : Reading W A X}

abbrev child (h : ReadMaps w s r) (c : Child) : Reading (w.child c) A (s.child c) where
  neg := r.neg
  read a _ u hu := (h a u hu).child c
  natural {a b} f _ u hu :=
    ((h a u hu).relates.compMap (g := X.map f) (s.relates_map f)).uniqueMap
      (h b u (fun k => (leOfHom f).1 (hu k))).relates (r.natural f u hu) c
  d a j u hu := by
    let z (k : Fin (j+2)) := (-1 : ℤ) ^ k.val
    let v (k : Fin (j+2)) := u ∘ k.succAbove
    have hv (k) : ∀ i, v k i ∈ a.val.face := fun _ => hu _
    let pk (k) := h a (v k) (hv k)
    refine ((w.relates_map (A.d j ↑(j+1))).comp (h a u hu).relates).unique
      (.sum Finset.univ
        (fun k => z k • E.map (r.read a (v k) (hv k)))
        (fun k c => z k • (pk k).child c)
        (fun k _ => relates_smul (pk k).relates (z k))) ?_ c
    change E.map (W.map _) ≫ E.map (r.read a u hu) = ∑ k, z k • E.map (r.read a (v k) (hv k))
    rw [← E.map_comp, r.d, E.map_sum]
    exact Finset.sum_congr rfl fun _ _ => E.map_zsmul

variable {j : ℕ}

theorem read_relates (h : ReadMaps w s r) (a) (u : Fin (j+1) → ℝ) hu :
    (w.app (A.X j)).Relates (s.app a) (E.map (r.read a u hu))
      (fun c => (h.child c).read a u hu) :=
  (h a u hu).relates

variable [PreservesFiniteLimits E]
    (t : FoldTag E X) (h : ReadMaps w t.system r)

theorem face (S) (u : Fin (j+1) → ℝ) hu :
    (w.app (A.X j)).outer.Relates (t.faces.app S)
      ((Pro.map E).map (r.face t.fold S u hu))
      (fun c => (h.child c).face (t.child c) S u hu) :=
  t.test le_rfl fun a ha =>
    (FTag.Relates.outer (h.read_relates a u (fun i => ha (hu i)))).congr
      (congrArg _ (r.face_proj t.fold S u hu a ha).symm)
      (fun c => ((h.child c).face_proj (t.child c) S u hu a ha).symm)

variable [W.Additive] [HasFiniteBiproducts (Pro C)] [HasFiniteBiproducts (Pro D)]

theorem eval_π (J) (i : ℤ) (S : Faces J) (hS : (S.val.card : ℤ) + (-1) = i) :
    (w.app (A.X i)).outer.Relates (t.faces.app S.val)
      ((Pro.map E).map ((r.eval t.fold J).f i ≫
        faceCochain.π (-1) J t.fold.faces i S))
      (fun c => ((h.child c).eval (t.child c) J).f i ≫
        faceCochain.π (-1) J (t.child c).faces i S) := by
  have : 0 < S.val.card := Finset.card_pos.mpr S.property.2
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
  have e : S.val.card = j + 1 := by omega
  exact (h.face t S.val (FaceRead.vertices S.val e) (FaceRead.mem _ _)).congr
    (congrArg _ (r.eval_π t.fold J S e).symm)
    (fun c => ((h.child c).eval_π (t.child c) J S e).symm)

end ReadMaps
end BSD.P3.Formal

end OAI.NumberTheory.BirchSwinnertonDyer
