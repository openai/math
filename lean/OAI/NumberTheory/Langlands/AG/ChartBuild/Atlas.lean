module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.Permanence
public import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Permanence properties of charted perfect spaces -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Langlands

open Space

variable (k : Type) [Field k]

class Covers : Prop where
  surj {X Y : Space k} {f : X ⟶ Y} (h : Etale f) (s : Function.Surjective (ptMap f)) :
    FpqcSurj f
  root (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y} (h : Etale f) :
    IsPullback (f.baseChange (rootTwist p)) (X.rootProjHom p) (Y.rootProjHom p) f
  bc (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Y : Space k) [FpqcSheaf Y] : FpqcSheaf (Y.baseChange (rootTwist p))
  red {X : Space k} (hx : Charted X) {S : Set X.Pt} (h : IsLocallyClosed S) :
    Immersion (X.red S).ι
  redBase {X Y : Space k} {f : X ⟶ Y} (hf : Etale f) (S : Set Y.Pt) :
    ∃ a, IsPullback (X.red (ptMap f ⁻¹' S)).ι a f (Y.red S).ι

variable {k} {X Y Z W : Space k}

lemma surj_base {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) (s : Function.Surjective (ptMap f)) :
    Function.Surjective (ptMap b) := by
  rw [← Set.range_eq_univ, sq.flip.range_ptMap, s.range_eq]; rfl

lemma of_rep {f : X ⟶ Y} (h : PQPRep f) (hy : Charted Y)
    (hs : Separated f) (hx : FpqcSheaf X) : Charted X := by
  obtain ⟨_, u, hu, s⟩ := hy.atlas
  exact ⟨hx, Diag.comp Immersion hs.diagonal.immersion hy.diagonal, _, pb.fst f u,
    ⟨h (pb.isPullback ..) hu.domain, hu.etale.base (pb.isPullback ..).flip⟩,
    surj_base (pb.isPullback ..).flip s⟩

lemma of_iso (e : X ≅ Y) (hy : Charted Y) : Charted X :=
  have := hy.fpqcSheaf
  of_rep (.of_isIso e.hom) hy (.of_mono _)
    (OpenImm.of_isIso e.hom).relFpqc.dom

lemma pqpp_isIso (f : X ⟶ Y) [IsIso f] : PQPProper f :=
  ⟨.of_isIso f, .of_mono f, (ClosedImm.of_isIso f).universallyClosed⟩

lemma pqpp_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : PQPProper f) (hg : PQPProper g) :
    PQPProper (f ≫ g) :=
  ⟨hf.rep.comp hg.rep, hf.separated.comp hg.separated,
    hf.universallyClosed.comp hg.universallyClosed⟩

lemma pqpp_base {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : PQPProper f) (sq : IsPullback a b f g) : PQPProper b :=
  ⟨hf.rep.base sq, hf.separated.base sq, hf.universallyClosed.base sq⟩

lemma pull_immersion {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (sq : IsPullback a b f g) (hz : Charted Z) :
    ∃ i : W ⟶ pb (toPt X) (toPt Y), Immersion i :=
  let e := sq.isoIsPullback _ _ (pb.isPullback ..)
  ⟨e.hom ≫ pb.compareBase f g (toPt _),
    (Immersion.of_isIso e.hom).comp (Diag.compareBase Immersion hz.diagonal)⟩

lemma perfectC [Covers k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (hx : Charted X) : IsPerfect p X := by
  have := hx.fpqcSheaf
  have := Covers.bc p X
  obtain ⟨_, f, hf, s⟩ := hx.atlas
  have := perfect p hf.domain
  have h : IsIso (X.rootProjHom p) :=
    FpqcLocal.of_surj IsIso (relFpqc _) (Covers.surj hf.etale s)
      (BaseStable.factor IsIso (Covers.root p hf.etale) inferInstance
        (pb.isPullback ..) _ (Category.id_comp f))
  exact ⟨(Space.isIso_iff_bijective _).mp h⟩

variable [AmpleAPI] [Basics k]

lemma charted (hx : PerfectQP X) : Charted X :=
  have := scheme hx
  ⟨inferInstance, QcSepScheme.separated.diagonal.immersion, X, 𝟙 X,
    ⟨hx, (OpenImm.of_isIso _).etale⟩, fun x => ⟨x, ptMap_id _⟩⟩

variable [Covers k]

lemma reducedC (hx : Charted X) : Reduced X := by
  obtain ⟨_, f, hf, s⟩ := hx.atlas
  intro A x
  refine red_saturated ((Covers.surj hf.etale s x).mono ?_)
  rintro _ _ ⟨y, hy⟩
  rw [← hy]
  exact map_mem_red f (by intro _ _; trivial) (reducedP hf.domain y)

lemma rep_immersion' (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {f : X ⟶ Y} [IsPerfect p X] (hy : Charted Y) (hf : Immersion f) : PQPRep f := by
  intro _ _ _ _ _ sq h
  have := perfectC p hy
  have := perfect p h
  have := sq.isPerfect p
  exact of_immersion p h (hf.base sq)

lemma rep_immersion {f : X ⟶ Y} (hx : Charted X)
    (hy : Charted Y) (hf : Immersion f) : PQPRep f :=
  let ⟨p, _, _, _⟩ := charC hy
  have := perfectC p hx
  rep_immersion' p hy hf

lemma pqpp_closed {f : X ⟶ Y} (hx : Charted X) (hy : Charted Y)
    (hf : ClosedImm f) : PQPProper f :=
  ⟨rep_immersion hx hy hf.immersion, hf.immersion.separated, hf.universallyClosed⟩

lemma rep (hx : PerfectQP X) (hy : Charted Y) (f : X ⟶ Y) : PQPRep f := by
  intro _ _ _ _ _ sq h
  obtain ⟨p, _, _, _⟩ := char hx
  have := perfect p hx
  have := perfectC p hy
  have := perfect p h
  have := sq.isPerfect p
  obtain ⟨_, hi⟩ := pull_immersion sq hy
  exact of_immersion p (prodPB hx h (pb.isPullback ..)) hi

lemma openC {f : X ⟶ Y} (hy : Charted Y) (hf : OpenImm f) : Charted X :=
  let ⟨p, _, _, _⟩ := charC hy
  have := perfectC p hy
  have := hf.isPerfect p
  have := hy.fpqcSheaf
  of_rep (rep_immersion' p hy hf.immersion) hy hf.immersion.separated hf.relFpqc.dom

lemma redC (hx : Charted X) {S : Set X.Pt} (h : IsLocallyClosed S) :
    Charted (X.red S).space := by
  have := hx.fpqcSheaf
  refine ⟨inferInstance,
    Diag.comp Immersion (Covers.red hx h).separated.diagonal.immersion hx.diagonal, ?_⟩
  obtain ⟨_, f, hf, s⟩ := hx.atlas
  obtain ⟨a, sq⟩ := Covers.redBase hf.etale S
  exact ⟨_, a, ⟨redP hf.domain (h.preimage (continuous_ptMap _)), hf.etale.base sq⟩,
    surj_base sq s⟩

lemma pullC {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (sq : IsPullback a b f g) : Charted W := by
  have := hx.fpqcSheaf
  have := hy.fpqcSheaf
  have := hz.fpqcSheaf
  have df : Immersion (diagonal f) := Diag.of_comp Immersion hx.diagonal (g := toPt Z)
  refine ⟨.of_isPullback sq, Diag.comp Immersion (Diag.base Immersion df sq) hy.diagonal, ?_⟩
  obtain ⟨_, i, hi, si⟩ := hx.atlas
  obtain ⟨_, j, hj, sj⟩ := hy.atlas
  have s := pb.isPullback i a
  have t := pb.isPullback (pb.snd i a ≫ b) j
  have ha := rep hi.domain hz (i ≫ f) (t.paste_horiz (s.paste_vert sq)) hj.domain
  refine ⟨_, _, ⟨ha, (hj.etale.base t.flip).comp (hi.etale.base s)⟩, ?_⟩
  rw [ptMap_comp']
  exact (surj_base s si).comp (surj_base t.flip sj)

lemma prodC (hx : Charted X) (hy : Charted Y) : Charted (X ×ₛ Y) :=
  let ⟨p, _, _, _⟩ := charC hx
  pullC hx hy (charted (ptP p)) (prod.isPullback ..)

end OAI.NumberTheory.Langlands.AG.ChartBuild
