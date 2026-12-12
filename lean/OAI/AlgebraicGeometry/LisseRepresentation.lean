module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import OAI.NumberTheory.Transcendence.Deep.Et.EtO
import OAI.NumberTheory.Transcendence.Geo.Topos.OverSlice
import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Finite étale representatives of lisse sheaves

Over an irreducible scheme, a finite étale cover gives a lisse sheaf. Conversely
a lisse sheaf is represented by a finite étale cover. Affine representatives
glue using the compatibility of sections with pullback on the étale site.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.LisseRepresentation

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open EtSite OverPoint

variable {X Y Z : Scheme.{0}}
variable {M : (EtSite X).pt → Type*} {a : Sheets M} {x : X.GeomPt}

section Slice

variable (i : Y ⟶ X) [Etale i] (V : Y.EtChart)

abbrev composeChart : X.EtChart := .of (V.hom ≫ i)

lemma composeChart_square : CommSq (𝟙 _) V.hom (composeChart i V).hom i := ⟨Category.id_comp _⟩

lemma exists_section_on_composedChart (s : ((map i).pullSheets a).Sec V) :
    ∃ t : a.Sec (composeChart i V), ∀ (y : Y.GeomPt) (v : y.Lift V.hom),
      t (y.push i) (v.map (composeChart_square i V)) = s y v := by
  have h := OverSite.isSlice_squarePiece_of_iso EtField.sp (U := composeChart i V) (composeChart_square i V)
  obtain ⟨t, e⟩ := (h.bijective_actHom (a := a) (.id _) (fun _ _ => Function.bijective_id)).2 s
  exact ⟨t, fun y v => congrArg (fun u => u.app y v) e⟩

lemma nonempty_frame_on_composedChart {I : Type*} (s : ((map i).pullSheets a).Frame V I) :
    Nonempty (a.Frame (composeChart i V) I) := by
  choose t e using fun j => exists_section_on_composedChart i V (Sheets.mkSec _ _ (s.good j))
  let u (x : X.GeomPt) (v : x.Lift (composeChart i V).hom) (j) := t j x v
  have b : ∀ x v, Function.Bijective (u x v) := by
    refine Sh.Piece.total_surj_forall
      (OverSite.isSlice_squarePiece_of_iso EtField.sp (composeChart_square i V)).bijective.2 ?_
    intro y v
    exact (show u (y.push i) (v.map (composeChart_square i V)) = s y v from
      funext fun j => e j y v).symm ▸ (s y v).bijective
  exact ⟨⟨fun x v => Equiv.ofBijective _ (b x v), fun j => (t j).good⟩⟩

lemma finite_and_nonempty_frame_of_pull (v : x.Lift i) (h : ((map i).pullSheets a).Lisse) :
    Finite (M x) ∧ ∃ (U : X.EtChart) (_ : x.Lift U.hom), Nonempty (a.Frame U (M x)) := by
  induction x, v using Lift.induction with
  | taut y =>
    obtain ⟨V, v, s, -⟩ := h.isLocal.frame y
    exact ⟨h.finite y, _, v.map (composeChart_square i V), nonempty_frame_on_composedChart i V s⟩

end Slice

section Affine

variable {R : Type} [CommRing R]

lemma isFinite_specMap_iff_moduleFinite {A : Type} [CommRing A] [Algebra R A] :
    IsFinite (Sp.map (algebraMap R A)) ↔ Module.Finite R A :=
  (IsFinite.SpecMap_iff _).trans RingHom.finite_algebraMap

lemma isLisse_finiteEtale_affine [ConnectedSpace (PrimeSpectrum R)]
    (V : (Sp R).EtChart) [IsFinite V.hom] :
    ((EtSite (Sp R)).chart V).Lisse := by
  have := isAffine_of_isAffineHom V.hom
  let A : Type := Γ(V.left, ⊤)
  let e : V.left ≅ Sp A := V.left.isoSpec
  let := (Sp.pre (e.inv ≫ V.hom)).toAlgebra
  have h : Sp.map (algebraMap R A) = e.inv ≫ V.hom := Sp.map_pre _
  have : Module.Finite R A := isFinite_specMap_iff_moduleFinite.mp (by rw [h]; infer_instance)
  have : Algebra.Etale R A := EtSite.etale_iff.mp (by rw [h]; infer_instance)
  have k : ((EtSite (Sp R)).chart (affine R A)).Lisse :=
    lisse_sol.of_map (fun x => x.liftSol.symm) (Sheets.map_reindex_symm ..)
  let f : affine R A ⟶ V := ⟨e.inv, h.symm⟩
  refine k.of_map (fun x => Equiv.ofBijective ((EtSite _).map f x) ?_) ((EtSite _).yonMap f).map
  refine ⟨fun _ _ q => Lift.ext ((cancel_mono e.inv).mp (congrArg Lift.hom q)),
    fun y => ⟨⟨y.hom ≫ e.hom, ?_⟩, Lift.ext ?_⟩⟩
  · change _ ≫ Sp.map (algebraMap R A) = _
    rw [h, Category.assoc, e.hom_inv_id_assoc, y.fac]
  · change (y.hom ≫ e.hom) ≫ e.inv = _; simp

end Affine

public lemma isFinite_pull (i : Y ⟶ X) (V : X.EtChart) [IsFinite V.hom] :
    IsFinite (V.pull i).hom :=
  MorphismProperty.of_isPullback (V.isPullback i) inferInstance

public lemma isLisse_finiteEtale [IrreducibleSpace X] (V : X.EtChart) [IsFinite V.hom] :
    ((EtSite X).chart V).Lisse := by
  have h (x : X.GeomPt) : ∃ (D : Scheme) (i : D ⟶ X) (_ : Etale i) (_ : x.Lift i),
      ((map i).pullSheets ((EtSite X).chart V)).Lisse := by
    obtain ⟨R, _, i, hi, hi'⟩ : ∃ (R : Type) (_ : CommRing R) (i : Sp R ⟶ X),
        IsOpenImmersion i ∧ x.center ∈ Set.range i := by
      obtain ⟨j, hj⟩ := X.affineCover.exists_eq x.center
      exact ⟨_, _, X.affineCover.f j, X.affineCover.map_prop j, hj⟩
    have : Nonempty (Sp R) := ⟨hi'.choose⟩
    have := i.isOpenEmbedding.irreducibleSpace
    have : ConnectedSpace (PrimeSpectrum R) := inferInstanceAs (ConnectedSpace (Sp R))
    have := isFinite_pull i V
    exact ⟨_, i, inferInstance, ((x.nonempty_lift_iff i).mpr hi').some,
      (isLisse_finiteEtale_affine (V.pull i)).of_map (fun y => Lift.equiv y (V.isPullback i))
        (OverSite.squarePiece _ (V.isPullback i).toCommSq).map⟩
  choose D i _ t k using h
  exact ⟨.of_frames (fun x => by
    obtain ⟨U, v, s⟩ := (finite_and_nonempty_frame_of_pull _ (t x) (k x)).2
    exact ⟨U, v, _, s⟩), fun x => (finite_and_nonempty_frame_of_pull _ (t x) (k x)).1⟩

/-! ### Gluing the representing charts -/

variable {U V W : X.EtChart}

lemma res_comp (u : x.Lift U.hom) (f : U ⟶ V) (g : V ⟶ W) :
    u.res (f ≫ g) = (u.res f).res g :=
  (EtSite X).map_comp ..

lemma res_id (u : x.Lift U.hom) :
    u.res (𝟙 U) = u :=
  (EtSite X).map_id ..

/-- Partial model over an open: stalkwise bijective on that open. Viewed as an
étale chart of the ambient scheme. -/
structure LocalFiniteEtaleModel (a : Sheets M) (i : Y ⟶ X) where
  C : X.EtChart
  π : C.left ⟶ Y
  w : π ≫ i = C.hom
  etale : Etale π
  finite : IsFinite π
  s : a.Sec C
  bij (x : X.GeomPt) (_ : x.Lift i) : Function.Bijective (s x)

namespace LocalFiniteEtaleModel

variable {i : Y ⟶ X} {j : Z ⟶ X}

def base (p : LocalFiniteEtaleModel a i) (u : x.Lift p.C.hom) : x.Lift i :=
  u.post _ p.w

lemma inj (p : LocalFiniteEtaleModel a i) (x : X.GeomPt) :
    Function.Injective (p.s x) :=
  fun u _ h => (p.bij x (p.base u)).1 h

lemma lift (p : LocalFiniteEtaleModel a i) (g : U.left ⟶ Y) (hg : g ≫ i = U.hom)
    (t : ∀ x : X.GeomPt, x.Lift U.hom → M x) (ht : a.Good (U := U) t) :
    ∃ f : U ⟶ p.C, ∀ (x : X.GeomPt) (u : x.Lift U.hom), p.s x (u.res f) = t x u := by
  choose v e using fun x u => (p.bij x (Lift.post u g hg)).2 (t x u)
  obtain ⟨f, rfl⟩ := (chart_good_iff v).mp (p.s.map.reflect p.inj
    (ht.congr fun x u => (e x u).symm))
  exact ⟨f, e⟩

lemma unique (p : LocalFiniteEtaleModel a i) (f g : U ⟶ p.C)
    (h : ∀ (x : X.GeomPt) (u : x.Lift U.hom), p.s x (u.res f) = p.s x (u.res g)) :
    f.left = g.left :=
  congrArg (fun k => k.left) (chart_inj fun x u => p.inj x (h x u))

lemma transition (p : LocalFiniteEtaleModel a i) (q : LocalFiniteEtaleModel a j) (g : Y ⟶ Z) (hg : g ≫ j = i) :
    ∃ f : p.C ⟶ q.C, ∀ (x : X.GeomPt) (u : x.Lift p.C.hom),
      q.s x (u.res f) = p.s x u :=
  q.lift (p.π ≫ g) (by rw [Category.assoc, hg, p.w]) _ p.s.good

/-- Between nested opens any compatible transition is cartesian: the
pullback gives a chart over the smaller open and the section on it lifts,
yielding an inverse to the comparison morphism. -/
lemma cart (p : LocalFiniteEtaleModel a i) (q : LocalFiniteEtaleModel a j)
    (g : Y ⟶ Z) [IsOpenImmersion g] [Mono j] (hg : g ≫ j = i)
    (f : p.C ⟶ q.C)
    (hf : ∀ (x : X.GeomPt) (u : x.Lift p.C.hom), q.s x (u.res f) = p.s x u) :
    IsPullback f.left p.π q.π g := by
  have comm : f.left ≫ q.π = p.π ≫ g := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hg, p.w, q.w, f.w]
  let D : X.EtChart := .of (pullback.fst q.π g ≫ q.C.hom)
  let k : D ⟶ q.C := ⟨pullback.fst _ _, rfl⟩
  let l : p.C ⟶ D := ⟨pullback.lift _ _ comm, (pullback.lift_fst_assoc ..).trans f.w⟩
  have lk : l ≫ k = f := OverChart.ext _ _ (pullback.lift_fst ..)
  obtain ⟨m, hm⟩ := p.lift (U := D) (pullback.snd q.π g) (by
    change _ = _ ≫ q.C.hom
    rw [← hg, ← Category.assoc, ← pullback.condition, Category.assoc, q.w]) _
    (q.s.good.res k)
  change ∀ (x : X.GeomPt) (u : x.Lift D.hom), p.s x (u.res m) = q.s x (u.res k) at hm
  refine IsPullback.of_iso_pullback ⟨comm⟩ ⟨l.left, m.left, ?_, ?_⟩
    (pullback.lift_fst ..) (pullback.lift_snd ..)
  · exact p.unique (l ≫ m) (𝟙 _) (fun x u => by
      rw [res_comp, hm, ← res_comp, lk, hf, res_id])
  · rw [← cancel_mono (pullback.fst q.π g), Category.id_comp, Category.assoc]
    exact q.unique (m ≫ l ≫ k) k (fun x u => by rw [lk, res_comp, hf, hm])

lemma of_section (i : Y ⟶ X) [IsOpenImmersion i] (U : Y.EtChart) [IsFinite U.hom]
    (t : ((map i).pullSheets a).Sec U)
    (ht : ∀ y, Function.Bijective (t y)) :
    Nonempty (LocalFiniteEtaleModel a i) := by
  obtain ⟨s, e⟩ := exists_section_on_composedChart i U t
  refine ⟨⟨composeChart i U, U.hom, rfl, inferInstance, inferInstance, s, fun x v => ?_⟩⟩
  induction x, v using Lift.induction with
  | taut y =>
    rw [← (Lift.map_bijective (x := y)
      (IsPullback.of_horiz_isIso_mono (composeChart_square i U))).of_comp_iff]
    exact (congrArg Function.Bijective (funext (e y))).mpr (ht y)

lemma spec [IrreducibleSpace X] (ha : a.Lisse)
    {R : Type} [CommRing R] (i : Sp R ⟶ X) [IsOpenImmersion i] :
    Nonempty (LocalFiniteEtaleModel a i) := by
  rcases isEmpty_or_nonempty (Sp R) with e|ne
  · exact of_section i (.of (𝟙 _)) ⟨fun y => isEmptyElim y.center, fun _ _ _ =>
        Sheets.locality _ (fun y => isEmptyElim y.center)⟩ (fun y => isEmptyElim y.center)
  have := i.isOpenEmbedding.irreducibleSpace
  have : ConnectedSpace (PrimeSpectrum R) := inferInstanceAs (ConnectedSpace (Sp R))
  obtain ⟨B, _, _, _, _, e, he⟩ := (ha.pull (map i)).represent
  have : IsFinite (affine R B).hom := isFinite_specMap_iff_moduleFinite.mpr inferInstance
  refine of_section i (affine R B)
    (Sheets.mkSec _ (fun y u => (e y).symm (y.liftSol u)) ?_)
    (fun y => (e y).symm.bijective.comp y.liftSol.bijective)
  exact he.reflect (fun y => (e y).injective) ((Sheets.map_reindex ..).good.congr
    (fun y _ => ((e y).apply_symm_apply _).symm))

lemma affine_open [IrreducibleSpace X] (ha : a.Lisse)
    (i : Y ⟶ X) [IsAffine Y] [IsOpenImmersion i] :
    Nonempty (LocalFiniteEtaleModel a i) := by
  let e : Sp Γ(Y, ⊤) ≅ Y := Y.isoSpec.symm
  obtain ⟨p⟩ := spec ha (e.hom ≫ i)
  have := p.etale
  have := p.finite
  exact ⟨⟨p.C, p.π ≫ e.hom, by rw [Category.assoc, p.w],
    inferInstance, inferInstance, p.s,
    fun x v => p.bij x ⟨v.hom ≫ e.inv, by simp⟩⟩⟩

end LocalFiniteEtaleModel

section Glue

variable {u : Scheme.OpenCover.{0,0} X} [Preorder u.I₀] [u.LocallyDirected]
    (p : ∀ i, LocalFiniteEtaleModel a (u.f i))

def transitionMap {i j : u.I₀} (g : i ⟶ j) : (p i).C ⟶ (p j).C :=
  ((p i).transition (p j) (u.trans g) (u.trans_map g)).choose

lemma transition_respects_section {i j : u.I₀} (g : i ⟶ j) (v : x.Lift (p i).C.hom) :
    (p j).s x (v.res (transitionMap p g)) = (p i).s x v :=
  ((p i).transition (p j) (u.trans g) (u.trans_map g)).choose_spec _ _

lemma isPullback_transition {i j : u.I₀} (g : i ⟶ j) :
    IsPullback (transitionMap p g).left (p i).π (p j).π (u.trans g) :=
  (p i).cart (p j) _ (u.trans_map g) _ (fun _ => transition_respects_section p g)

def relativeGluingData : u.RelativeGluingData where
  functor := {
    obj := fun i => (p i).C.left
    map := fun g => (transitionMap p g).left
    map_id := fun i => (p i).unique _ (𝟙 _) (by intros; rw [transition_respects_section, res_id])
    map_comp := fun {i j k} f g => (p k).unique _ (transitionMap p f ≫ transitionMap p g) (by
      intros; rw [transition_respects_section, res_comp, transition_respects_section, transition_respects_section])
  }
  natTrans := {
    app := fun i => (p i).π
    naturality := fun _ _ g => (isPullback_transition p g).w
  }
  equifibered := fun _ _ => isPullback_transition p

lemma property_of_local_models (P : MorphismProperty Scheme.{0}) [IsZariskiLocalAtTarget P]
    (h : ∀ i, P (p i).π) : P (relativeGluingData p).toBase := by
  apply IsZariskiLocalAtTarget.of_openCover u
  intro i
  have pb := ((relativeGluingData p).isPullback_natTrans_ι_toBase i).flip
  refine (P.cancel_left_of_respectsIso pb.isoPullback.hom _).mp ?_
  change P (_ ≫ pullback.snd _ _)
  erw [pb.isoPullback_hom_snd]
  exact h i

/-- The properties we use of the gluing. -/
structure GluedFiniteEtaleModel where
  C : X.EtChart
  fin : IsFinite C.hom
  link (i : u.I₀) : (p i).C ⟶ C
  pb (i : u.I₀) : IsPullback (link i).left (p i).π C.hom (u.f i)
  compat {i j : u.I₀} (g : i ⟶ j) : transitionMap p g ≫ link j = link i

lemma nonempty_gluedFiniteEtaleModel : Nonempty (GluedFiniteEtaleModel p) := by
  have : IsZariskiLocalAtTarget (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale.{0}) (Q := RingHom.Etale)
  have : IsZariskiLocalAtTarget (@IsFinite.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  have : Etale (relativeGluingData p).toBase := property_of_local_models p (@_root_.AlgebraicGeometry.Etale.{0}) (fun i => (p i).etale)
  exact ⟨⟨.of (relativeGluingData p).toBase, property_of_local_models p (@_root_.AlgebraicGeometry.IsFinite.{0}) (fun i => (p i).finite),
    fun i => ⟨_, ((relativeGluingData p).ι_toBase i).trans (p i).w⟩,
    fun i => ((relativeGluingData p).isPullback_natTrans_ι_toBase i).flip,
    fun g => OverChart.ext _ _ (colimit.w (relativeGluingData p).functor g)⟩⟩

namespace GluedFiniteEtaleModel

variable {p} (h : GluedFiniteEtaleModel p)

omit [Preorder u.I₀] [Scheme.Cover.LocallyDirected u] in
lemma exists_lift_openCover (x : X.GeomPt) : ∃ i : u.I₀, Nonempty (x.Lift (u.f i)) := by
  obtain ⟨i, e⟩ := u.exists_eq x.center
  exact ⟨i, (x.nonempty_lift_iff _).mpr e⟩

lemma exists_lift_commonOpen {i j : u.I₀} (v : x.Lift (u.f i)) (w : x.Lift (u.f j)) :
    ∃ (k : u.I₀) (_ : k ⟶ i) (_ : k ⟶ j), Nonempty (x.Lift (u.f k)) := by
  obtain ⟨k, f, g, y, e, -⟩ := u.exists_of_f_eq_f _ _
    (v.apply_center_up.trans w.apply_center_up.symm)
  exact ⟨k, f, g, (x.nonempty_lift_iff _).mpr ⟨y, by
    rw [← u.trans_map f, Scheme.Hom.comp_apply, e, Lift.apply_center_up]⟩⟩

lemma bij {i : u.I₀} (v : x.Lift (u.f i)) :
    Function.Bijective (fun w : x.Lift (p i).C.hom => w.res (h.link i)) := by
  have := (h.pb i).mono_fst_of_mono
  refine ⟨fun _ _ e => Lift.ext ((cancel_mono _).mp (congrArg Lift.hom e)),
    fun w => ⟨⟨(h.pb i).lift _ _ (w.fac.trans v.fac.symm), ?_⟩,
      Lift.ext ((h.pb i).lift_fst ..)⟩⟩
  rw [← (h.link i).w, ← Category.assoc, IsPullback.lift_fst, w.fac]

lemma exists_fiberEquiv (x : X.GeomPt) :
    ∃ e : x.Lift h.C.hom ≃ M x, ∀ i v, e (Lift.res v (h.link i)) = (p i).s x v := by
  obtain ⟨i, ⟨v⟩⟩ := exists_lift_openCover (u := u) x
  let f := Equiv.ofBijective _ (h.bij v)
  refine ⟨f.symm.trans (Equiv.ofBijective _ ((p i).bij x v)), fun j w => ?_⟩
  obtain ⟨k, g, l, ⟨t⟩⟩ := exists_lift_commonOpen v ((p j).base w)
  obtain ⟨z, e⟩ := (h.bij t).2 (w.res (h.link j))
  have ej : z.res (transitionMap p l) = w := (h.bij ((p j).base w)).1 (by
    dsimp only; rw [← res_comp, compat]; exact e)
  have ei : f.symm (w.res (h.link j)) = z.res (transitionMap p g) := f.symm_apply_eq.mpr (by
    change _ = Lift.res _ (h.link i)
    rw [← res_comp, compat]; exact e.symm)
  change (p i).s x (f.symm _) = _
  rw [ei, ← ej, transition_respects_section, transition_respects_section]

lemma exists_fiberRepresentation :
    ∃ e : ∀ x : X.GeomPt, x.Lift h.C.hom ≃ M x,
      a.Good (U := h.C) (fun x => e x) := by
  choose e he using h.exists_fiberEquiv
  refine ⟨e, a.locality (fun x w => ?_)⟩
  obtain ⟨i, ⟨v⟩⟩ := exists_lift_openCover (u := u) x
  obtain ⟨z, hz⟩ := (h.bij v).2 w
  exact ⟨_, z, h.link i, hz, (p i).s.good.congr fun y t => (he y i t).symm⟩

end GluedFiniteEtaleModel
end Glue

/-- Every finite locally constant sheaf is represented by a finite étale cover. -/
public theorem exists_finiteEtale_representation [IrreducibleSpace X] (ha : a.Lisse) :
    ∃ (U : X.EtChart) (_ : IsFinite U.hom)
      (e : ∀ x : X.GeomPt, x.Lift U.hom ≃ M x),
      a.Good (U := U) (fun x => e x) := by
  obtain ⟨h⟩ := nonempty_gluedFiniteEtaleModel (u := X.directedAffineCover) (a := a) (fun i => by
    have : IsAffine (X.directedAffineCover.X i) := (show X.affineOpens from i).property
    exact (LocalFiniteEtaleModel.affine_open ha _).some)
  exact ⟨_, h.fin, h.exists_fiberRepresentation⟩

end OAI.AlgebraicGeometry.LisseRepresentation
