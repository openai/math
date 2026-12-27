module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Excision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Vanish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Alpha
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
import OAI.NumberTheory.BirchSwinnertonDyer.Range
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Realizing the bounded version

Transfers formal local comparison to actual.

Fix a nonempty finite set of live axes `K` and a degree `i < K.card - 1`.
If the formal local comparison induces an isomorphism in degree `i`,
vanishing of the kernel child's cohomology gives the same conclusion
for the bounded comparison.

On the disc the bounded and actual complexes are already isomorphic.
For Laurent sections, `crush` inverts the map from bounded to actual
cohomology and reflects isomorphisms on the actual side. The resulting
transfers are `Night.actual_disc` and `Night.actual_laur`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits SharedCat Raw _root_.HomologicalComplex HomologicalComplex

namespace Realize

variable (C : P4.Context)

abbrev shelves : Ind (Curr C) ⥤ IP C := Ind.map Pro.const
abbrev rack : Pro (Ind (Curr C)) ⥤ PIP C := Pro.map (shelves C)

abbrev read : IP C ⥤ Curr C := Ind.extension (Pro.extension (𝟭 _))
abbrev crush : PIP C ⥤ Book C := Pro.map (read C)

open Functor

def readIso : incl C ⋙ read C ≅ 𝟭 _ :=
  associator .. ≪≫ isoWhiskerLeft _ (Ind.yonedaCompExtensionIso _) ≪≫
    Pro.constCompExtensionIso _

def crushIso : castOut C ⋙ crush C ≅ 𝟭 _ :=
  (Pro.mapCompIso _ _).symm ≪≫ Pro.mapNatIso (readIso C) ≪≫ Pro.mapIdIso _

/-- Objects coming from PI. -/
abbrev Dry := (rack C).essImage

lemma dry_cast (X) : Dry C ((castOut C).obj X) :=
  ⟨(Pro.map Ind.yoneda).obj X, ⟨((Pro.mapCompIso Ind.yoneda (shelves C)).symm ≪≫
    Pro.mapNatIso (Ind.yonedaCompMapIso Pro.const)).app X⟩⟩

private lemma exact :
    PreservesFiniteColimits (rack C ⋙ crush C) :=
  have t : Ind.yoneda ⋙ (shelves C ⋙ read C) ≅ 𝟭 _ :=
    (associator ..).symm ≪≫ isoWhiskerRight (Ind.yonedaCompMapIso _) _ ≪≫ readIso C
  have := preservesFiniteColimits_of_natIso t.symm
  have := Ind.preservesFiniteColimits_of_yoneda_comp (shelves C ⋙ read C)
  preservesFiniteColimits_of_natIso (Pro.mapCompIso ..)

private lemma preserves_pair (S : ShortComplex (PIP C)) (h₁ : Dry C S.X₁)
    (h₂ : Dry C S.X₂) : (crush C).PreservesRightHomologyOf S := by
  refine ⟨fun h => ⟨?_, inferInstance⟩⟩
  let D := parallelPair S.f 0
  have p (i) : Dry C (D.obj i) := by cases i; exact h₁; exact h₂
  let D' := essImage.liftFunctor D (rack C) p
  have : PreservesColimit (D' ⋙ rack C) (crush C) :=
    have := exact C
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves (rack C) (colimit.isColimit D'))
      (isColimitOfPreserves (rack C ⋙ crush C) (colimit.isColimit D'))
  exact preservesColimit_of_iso_diagram (crush C) (essImage.liftFunctorCompIso D _ p)

/-- Termwise success for a bounded-to-actual arrow. -/
structure Works {X Y : PIP C} (f : X ⟶ Y) : Prop where
  dry : Dry C X
  isIso : IsIso ((crush C).map f)

variable {C}

/-- Here the crush is an exact realization.
Hence it turns even the induced map on cohomology into an iso. -/
lemma works_complex {X : CochainComplex (PIP C) ℤ} {A : CochainComplex (Book C) ℤ}
    (f : X ⟶ ((castOut C).mapHomologicalComplex _).obj A)
    (h : ∀ i, Works C (f.f i)) (i : ℤ) :
    IsIso ((crush C).map (homologyMap f i)) := by
  let Y := ((castOut C).mapHomologicalComplex _).obj A
  let t : X.sc i ⟶ Y.sc i := (shortComplexFunctor _ _ i).map f
  have := preserves_pair C (X.sc i) (h _).dry (h _).dry
  have := preserves_pair C (Y.sc i) (dry_cast ..) (dry_cast ..)
  have : IsIso ((crush C).mapShortComplex.map t) :=
    @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (h _).isIso (h _).isIso (h _).isIso
  change IsIso ((crush C).map (ShortComplex.homologyMap t))
  rw [← isIso_comp_left_iff ((X.sc i).mapHomologyIso' (crush C)).hom,
    ← ShortComplex.mapHomologyIso'_hom_naturality]
  have : IsIso (ShortComplex.homologyMap ((crush C).mapShortComplex.map t)) :=
    inferInstanceAs (IsIso ((ShortComplex.homologyFunctor _).map _))
  exact (isIso_comp_right_iff ..).mpr this

lemma works_limit {J : Type} [SmallCategory J] {F G : J ⥤ PIP C}
    {s : Cone F} {t : Cone G} (h : IsLimit s) (k : IsLimit t)
    (τ : F ⟶ G) (p : ∀ i, Works C (τ.app i))
    (f : s.pt ⟶ t.pt) (hf : ∀ i, f ≫ t.π.app i = s.π.app i ≫ τ.app i) : Works C f where
  dry := (rack C).essImage.prop_of_isLimit h fun i => (p i).dry
  isIso := by
    let σ := whiskerRight τ (crush C)
    have : IsIso σ := (NatTrans.isIso_iff_isIso_app _).mpr fun i => (p i).isIso
    let lim₁ := isLimitOfPreserves (crush C) h
    let lim₂ := isLimitOfPreserves (crush C) k
    have e : (crush C).map f = (lim₁.conePointsIsoOfNatIso lim₂ (asIso σ)).hom := by
      refine lim₂.hom_ext fun i => ?_
      refine Eq.trans ?_ (lim₁.conePointsIsoOfNatIso_hom_comp lim₂ (asIso σ) i).symm
      exact ((crush C).map_comp _ _).symm.trans (((crush C).congr_map (hf i)).trans
        ((crush C).map_comp _ _))
    rw [e]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma works_family {L : Curr C} (t : FTag ((incl C).obj L))
    {J : ℝ → Curr C} (st : ∀ d, J d ⟶ L)
    (ext : ∀ {Z} {f g : L ⟶ Z}, (∀ d, st d ≫ f = st d ≫ g) → f = g)
    (b : ∀ d, Feeds t.ba ((incl C).map (st d)))
    (fill : ∀ {U} (x : Ind.yoneda.obj U ⟶ t.b), ∃ d, Feeds ((incl C).map (st d)) (x ≫ t.ba)) :
    Works C (t.outer (E := incl C)).ba where
  dry := by
    have : (shelves C).essImage t.b := by
      refine (Ind.essImage_map_iff ..).mpr fun x => ?_
      obtain ⟨d,i,hi⟩ := fill x
      obtain ⟨r,hr⟩ := b d
      exact ⟨J d,i,r,(cancel_mono t.ba).mp ((Category.assoc ..).trans
        ((congrArg (i ≫ ·) hr).trans hi))⟩
    obtain ⟨U,⟨e⟩⟩ := this
    exact ⟨Pro.const.obj U, ⟨Pro.mapConstIso .. ≪≫ Pro.const.mapIso e⟩⟩
  isIso := by
    have : Epi ((read C).map t.ba) := by
      refine ⟨fun f g h => (cancel_epi ((readIso C).inv.app L)).mp (ext fun d => ?_)⟩
      have eq : st d ≫ (readIso C).inv.app L =
          (readIso C).inv.app _ ≫ (read C).map ((incl C).map (st d)) :=
        (readIso C).inv.naturality (st d)
      obtain ⟨u,hu⟩ := b d
      rw [← Category.assoc, ← Category.assoc, eq, ← hu, Functor.map_comp]
      simp only [Category.assoc, h]
    have : IsIso ((read C).map t.ba) := isIso_of_mono_of_epi _
    change IsIso ((crush C).map (Pro.const.map t.ba ≫ (Pro.mapConstIso (incl C) L).inv))
    rw [Functor.map_comp, isIso_comp_right_iff]
    rw [← isIso_comp_right_iff _ (Pro.mapConstIso (read C) _).hom,
      Pro.mapConstIso_hom_naturality]
    infer_instance

open Common

variable {v : Place ℚ} (X : Station (.laur v)) (D : Sheet C)

private lemma works_sector (H : P4.Wide.Band (Curr C))
    {e : H.L ⟶ H.L} (s : IdemSplit e)
    (t : FTag ((incl C).obj s.obj)) (u : FTag ((incl C).obj H.L))
    (p : u.Maps t ((incl C).map s.π)) (r : t.Maps u ((incl C).map s.ι))
    (laur : ∀ {U} (x : Ind.yoneda.obj U ⟶ (incl C).obj H.L),
      Feeds u.ba x ↔ ∃ d, Feeds ((incl C).map (H.jetι d)) x) :
    Works C (t.outer (E := incl C)).ba := by
  refine works_family (L := s.obj) t (fun d => H.jetι d ≫ s.π) ?_ ?_ ?_
  · refine fun e => (cancel_epi s.π).mp (H.laur_ext fun d => ?_)
    rw [← Category.assoc, ← Category.assoc]
    exact e d
  · intro d
    have : Feeds u.ba ((incl C).map (H.jetι d)) := (laur _).mpr ⟨d,_, Category.id_comp _⟩
    obtain ⟨m,hm⟩ := this
    refine ⟨m ≫ p.b, ?_⟩
    rw [Category.assoc,p.ba, ← Category.assoc, hm, Functor.map_comp]
  · intro U x
    obtain ⟨d,y,hy⟩ := (laur (x ≫ t.ba ≫ (incl C).map s.ι)).mp ⟨x ≫ r.b, by
      rw [Category.assoc,r.ba]⟩
    refine ⟨d,y,?_⟩
    rw [Functor.map_comp, ← Category.assoc, hy, Category.assoc, Category.assoc,
      ← Functor.map_comp, s.ι_π, (incl C).map_id, Category.comp_id]

private lemma works_slot (a : Wheel C (.laur v)) : Works C ((X.foldTag D).baLow.app a) :=
  works_sector ((D.wide a.val X.A).band v) (X.transport.split (D.venue _) a)
    ((X.systemTag D).app a) (D.tag a X.A)
    (X.split_π_relates D a).maps (X.split_ι_relates D a).maps
    (((desk C).per (D.wide a.val X.A)).laur_b v)

private lemma works_face (s) : Works C ((X.facesTag D).ba.app s) := by
  let t := X.foldTag D
  exact works_limit (((t.child .b).limit.complete.here s).isLimit)
    (((t.fold.limit.post (castOut C)).complete.here s).isLimit)
    { app := fun a => t.baLow.app a.val
      naturality := fun _ _ f => t.baLow.naturality (homOfLE (leOfHom f)) }
    (fun a => works_slot X D a.val) _ (fun a => t.ba_proj a.val a.property.ge)

private lemma works_cell {I : Type} [Preorder I] (c : Cell I) {X Y : I ⥤ PIP C}
    (g : X ⟶ Y) (h : ∀ i, Works C (g.app i)) (n : ℤ) :
    Works C ((c.cochainMap g).f n) := by
  let d (Z : I ⥤ PIP C) := Discrete.functor (fun i : { i // c.deg i = n } => Z.obj i.val)
  refine works_limit (limit.isLimit (d X)) (limit.isLimit (d Y))
    (Discrete.natTrans (fun i => g.app i.as.val)) (fun i => h i.as.val) _ fun i => ?_
  have e := c.cochainMap_π g n i.as.val
  unfold Cell.π Cell.proj at e
  rw [dite_eq_left i.as.property, dite_eq_left i.as.property] at e
  exact e

private lemma Works.post {X Y Z : PIP C} {f : X ⟶ Y} (h : Works C f) (g : Z ≅ Y) :
    Works C (f ≫ g.inv) :=
  ⟨h.dry, by have := h.isIso; rw [Functor.map_comp]; infer_instance⟩

lemma crush_laur (J) (i : ℤ) :
    IsIso ((crush C).map (homologyMap (X.complexTag D J).ba i)) := by
  refine works_complex _ (fun n => ?_) i
  let c := (simplex J).offset (-1)
  exact (works_cell c (whiskerLeft (faceIncl J) (X.facesTag D).ba)
    (fun s => works_face X D s.val) n).post
    ((HomologicalComplex.eval _ _ n).mapIso
      (c.cochainIso (castOut C) (faceIncl J ⋙ X.faces D)))

end Realize
end BSD.P3.Formal

public section

/-! ### k vanishing on the two sides

-/

namespace BSD.P3.Night

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open Common Formal Raw

variable {C : P4.Context} {p : Nat.Primes}
variable {T : Type} [Group T] [TopologicalSpace T]

theorem ba_disc (X : Station (.disc p)) (D : Sheet C) (J) : IsIso (X.complexTag D J).ba :=
  have sys : IsIso (X.systemTag D).ba :=
    (D.venueTag _).system_ba X.transport fun a =>
      ((desk C).per (D.wide a.val X.A)).jet_b (.finite (ratPlace p)) 0
  (X.facesTag D).faces_ba (-1) J ((X.foldTag D).faces_ba sys)

/-! On either disc or corresponding Laurent panel, k means the
formal intersection of depth images (disc: inside depth 0). -/

private lemma jet (X : P4.Wide (Place ℚ) (Curr C)) (v : Place ℚ) (d : ℝ)
    (t : PanelTags X) (f : (t.tag (.jet v d)).k ⟶ (t.tag (.laur v)).k)
    (h : f ≫ (t.tag (.laur v)).ka =
      (t.tag (.jet v d)).ka ≫ (incl C).map ((X.band v).jetι d)) :
    IsIso f := by
  have : Mono f := mono_of_mono_fac h
  obtain ⟨g,hg⟩ := (t.laur_k v (t.tag (.laur v)).ka).mp ⟨_, Category.id_comp _⟩ d
  obtain ⟨k,hk⟩ := (t.jet_k v d g).mpr (by rw [hg]; exact ⟨_, Category.id_comp _⟩)
  have e : k ≫ f = 𝟙 _ := by
    rw [← cancel_mono (t.tag (.laur v)).ka, Category.assoc, h, ← Category.assoc, hk, hg,
      Category.id_comp]
  exact ⟨k, by rw [← cancel_mono f, Category.assoc, e, Category.comp_id, Category.id_comp], e⟩

open Raw.rational

variable {v : Place ℚ} (δ : Dial v.loc T)
variable (γ : Dial (discι p) T) (M : FRep T) (D : Sheet C)

private lemma ka_force {n : Node} (X : Station n) (hx : X.seat.full = true)
    (a : Wheel C n) :
    (((X.force hx).systemTag D).app a).ka = (D.tag a X.A).ka := by
  have h : 𝟙 _ ≫ (D.tag a X.A).ka = (((X.force hx).systemTag D).app a).ka ≫
      (incl C).map (𝟙 _) := ((X.force hx).split_ι_relates D a).ka
  erw [Category.id_comp, (incl C).map_id, Category.comp_id] at h
  exact h.symm

private lemma slot (a : Wheel C (.disc p)) :
    IsIso (((discInfl γ M).systemMapC .k D).app a) := by
  let X := (ratDisc p).station γ M
  let Y := (ratLaur (.finite (ratPlace p))).station (discInflDial γ) M
  let b := a.up (Node.incl p)
  have e := discInfl_systemMap γ M D a
  refine jet (D.wide a.val M.ab) (.finite (ratPlace p)) 0 ((desk C).per _) _ ?_
  rw [← Node.jump_incl]
  change ((discInfl γ M).systemMapC .k D).app a ≫ (D.tag b Y.A).ka = (D.tag a X.A).ka ≫
    (incl C).map (Node.jump (D.wide a.val M.ab) (Node.incl p))
  rw [← ka_force D X rfl a, ← ka_force D Y rfl b, ← e]
  exact ((discInfl γ M).systemMap_relates D a).ka

/-- Disc→Laurent is even an isomorphism of complexes on the k-part. -/
theorem discInfl_k (J) : IsIso ((discInfl γ M).complexMapC .k D J) := by
  have h (s) : IsIso (((discInfl γ M).faceMapC .k D).app s) :=
    Fold.map_isIso _ _ _ _ s (fun a _ => slot γ M D a)
  have := NatIso.isIso_of_isIso_app ((discInfl γ M).faceMapC .k D)
  unfold Route.complexMapC
  infer_instance

variable {K : Finset ℝ}

/-- No k cohomology below top, Laurent. -/
theorem tiny_laur (live : (K : Set ℝ) ⊆ C.model.axes) (ne : K.Nonempty)
    (i : ℤ) (hi : i < K.card-1) :
    IsZero ((((ratLaur v).station δ M).complexC .k D K).homology i) := by
  let f := (ratLaur v).toStd δ ((Ref.canon ℚ).loc_injective v) M
  let g := (ratLaur v).ofStd δ ((Ref.canon ℚ).loc_injective v) M
  have : IsIso (f.complexMapC .k D K) :=
    ⟨g.complexMapC .k D K,
      (f.trans_complexMapC g ..).symm.trans (Route.refl_complexMapC ..),
      (g.trans_complexMapC f ..).symm.trans (Route.refl_complexMapC ..)⟩
  exact IsZero.of_mono (homologyMap (f.complexMapC .k D K) i) <|
    vanish_rational (S := ∅) D K live ne v
      (M.res δ.hom) i hi

/-- Same for disc. -/
theorem tiny_disc (live : (K : Set ℝ) ⊆ C.model.axes) (ne : K.Nonempty)
    (i : ℤ) (hi : i < K.card-1) :
    IsZero ((((ratDisc p).station γ M).complexC .k D K).homology i) :=
  have := discInfl_k γ M D K
  IsZero.of_mono (homologyMap ((discInfl γ M).complexMapC .k D K) i)
    (tiny_laur _ M D live ne i hi)

/-! ### Transferring -/

open Realize

section

variable {A B : CochainComplex (Book C) ℤ} {g : A ⟶ B}
    {t : CTags (castOut C) A} {u : CTags (castOut C) B}
    {d : ∀ c, t.child c ⟶ u.child c}
    (r : t.Relates u (((castOut C).mapHomologicalComplex _).map g) d)
    (i : ℤ) (tiny : IsZero (u.k.homology i))

include r tiny

private lemma epi_b (wb : IsIso t.bf) (h : Epi (homologyMap (d .f) i)) :
    Epi (homologyMap (d .b) i) := by
  have : Epi (homologyMap (d .b) i ≫ homologyMap u.bf i) := by
    rw [← homologyMap_comp, ← r.bf, homologyMap_comp]
    infer_instance
  have := epi_of_epi (homologyMap (d .b) i) (homologyMap u.bf i)
  have := u.ses.les.mono_g i tiny
  have := isIso_of_mono_of_epi (homologyMap u.bf i)
  exact (epi_comp_iff_of_isIso ..).mp ‹_›

private lemma realize (wb : IsIso t.bf) (wa : IsIso (homologyMap t.ba i))
    (ok : IsIso ((crush C).map (homologyMap u.ba i))) (hf : QuasiIsoAt (d .f) i) :
    QuasiIsoAt g i := by
  have := epi_b r i tiny wb (by infer_instance)
  have : Mono (homologyMap (d .b) i) := by
    have : Mono (homologyMap (d .b) i ≫ homologyMap u.bf i) := by
      rw [← homologyMap_comp, ← r.bf, homologyMap_comp]
      infer_instance
    exact mono_of_mono _ (homologyMap u.bf i)
  have := isIso_of_mono_of_epi (homologyMap (d .b) i)
  let e := castOut C
  let c := crush C
  have : IsIso (c.map (homologyMap ((e.mapHomologicalComplex _).map g) i)) := by
    rw [← isIso_comp_left_iff (c.map (homologyMap t.ba i)),
      ← Functor.map_comp, ← homologyMap_comp, ← r.ba, homologyMap_comp, Functor.map_comp]
    infer_instance
  have : IsIso ((e ⋙ c).map (homologyMap g i)) := by
    change IsIso (c.map (e.map (homologyMap g i)))
    rw [← isIso_comp_left_iff (c.map (A.mapHomologyIso e i).hom),
      ← Functor.map_comp, ← mapHomologyIso_hom_naturality, Functor.map_comp]
    infer_instance
  apply (quasiIsoAt_iff_isIso_homologyMap ..).mpr
  change IsIso ((𝟭 (Book C)).map (homologyMap g i))
  rw [← isIso_comp_left_iff ((crushIso C).hom.app _), ← NatTrans.naturality]
  infer_instance

end

/-- Laurent f epic → b epic, below top. -/
theorem epi_b_laur (live : (K : Set ℝ) ⊆ C.model.axes) (ne : K.Nonempty)
    (i : ℤ) (hi : i < K.card-1)
    (hf : Epi (homologyMap (((ratLaur v).station δ M).evalC .f D K) i)) :
    Epi (homologyMap (((ratLaur v).station δ M).evalC .b D K) i) :=
  epi_b (((ratLaur v).station δ M).eval_relates D K) i
    (tiny_laur δ M D live ne i hi) inferInstance hf

/-- Laurent f iso → actual iso, below top. -/
theorem actual_laur (live : (K : Set ℝ) ⊆ C.model.axes) (ne : K.Nonempty)
    (i : ℤ) (hi : i < K.card-1)
    (hf : QuasiIsoAt (((ratLaur v).station δ M).evalC .f D K) i) :
    QuasiIsoAt (((ratLaur v).station δ M).eval D K) i :=
  let X := (ratLaur v).station δ M
  have := X.quasiIso_res ((Ref.canon ℚ).loc_injective v)
  have := CRep.finite_H_place v X.M.obj i
  have : Finite (X.ambient.homology i) :=
    Finite.of_equiv _ (asIso (homologyMap X.res i)).symm.toLinearEquiv.toEquiv
  realize (X.eval_relates D K) i (tiny_laur δ M D live ne i hi)
    inferInstance (D.cwTag_ba X.ambient i) (crush_laur X D K i) hf

/-- Disc f iso → actual iso, below top. -/
theorem actual_disc (live : (K : Set ℝ) ⊆ C.model.axes) (ne : K.Nonempty)
    (i : ℤ) (hi : i < K.card-1)
    (hf : QuasiIsoAt (((ratDisc p).station γ M).evalC .f D K) i) :
    QuasiIsoAt (((ratDisc p).station γ M).eval D K) i :=
  let X := (ratDisc p).station γ M
  have := X.quasiIso_res (discEmb_injective ..)
  have := CRep.finite_H_zhat X.M.obj i
  have : Finite (X.ambient.homology i) :=
    Finite.of_equiv _ (asIso (homologyMap X.res i)).symm.toLinearEquiv.toEquiv
  realize (X.eval_relates D K) i (tiny_disc γ M D live ne i hi)
    inferInstance (D.cwTag_ba X.ambient i) (by have := ba_disc X D K; infer_instance) hf

end BSD.P3.Night

end
end OAI.NumberTheory.BirchSwinnertonDyer
