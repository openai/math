module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.ProjFamily
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PsExtend

/-! # Projective space classifies line quotients of free bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

universe v u v' u'

namespace BSD.P6.PathMark
variable {I J : Type} [Finite I] [Finite J]

namespace VB
variable {X Y : QP ℚ} {E : VB X}

@[instance_reducible]
def psHyper (I : Type) [Finite I] : VB (QP.ps ℚ I) :=
  line (PS.hyperplane ℚ I)

def psQuot (I : Type) [Finite I] : free _ I ⟶ psHyper I :=
  write fun i => lineSect (PS.coord ℚ i)

theorem gen_ps (i : I) : gen _ i ≫ psQuot I = lineSect (PS.coord ℚ i) :=
  gen_write _ _

theorem ps_coord (v : X ⟶ QP.ps ℚ I) (x : X.space.All) (i) :
    (gen X i ≫ (psQuot I).pull v).value x = PS.Point.coord (v.hom.app x.r x.pt) i := by
  change (gen _ i ≫ psQuot I).value (v.hom.allApp x) = _
  rw [gen_ps,lineSect_value]
  rfl

theorem ps_rank (I : Type) [Finite I] : (psHyper I).Rank 1 :=
  line_rank _

theorem ps_surj (I : Type) [Finite I] : Surj (psQuot I) :=
  (surj_line _).mpr fun x => LineBundle.Generated.field (PS.generated ℚ I) x.pt

def PsShows (q : free X I ⟶ E) (v : X ⟶ QP.ps ℚ I) : Prop :=
  Carries q (𝟙 _) ((psQuot I).pull v)

theorem ps_ext {v v' : X ⟶ QP.ps ℚ I}
    (h : PsShows ((psQuot I).pull v) v') : v = v' := by
  obtain ⟨e,k⟩ := h
  rw [Category.id_comp] at k
  refine QP.ext_test fun r x => PS.Point.Rep.unique ?_ (PS.Point.rep_coord _)
  let y : X.space.All := ⟨r,x⟩
  refine ⟨evalIso e y,fun i => ?_⟩
  change e.hom.atPt y (PS.Point.coord (v.hom.app y.r y.pt) i) =
    PS.Point.coord (v'.hom.app y.r y.pt) i
  rw [← ps_coord, ← comp_value,Category.assoc,k,ps_coord]

namespace PsShows
variable {q : free X I ⟶ E} {v v' : X ⟶ QP.ps ℚ I}

theorem pull (h : PsShows q v) (u : Y ⟶ X) :
    PsShows (q.pull u) (u ≫ v) :=
  Carries.pull h u

theorem unique (h : PsShows q v) (h' : PsShows q v') : v = v' :=
  ps_ext (Carries.cancel h h')

theorem ofIso {F : VB X} (e : E ≅ F) (h : PsShows (q ≫ e.hom) v) : PsShows q v :=
  Carries.trans (a := 𝟙 _) (b := 𝟙 _) ⟨e,rfl⟩ h

def iso (h : PsShows q v) : E ≅ (psHyper I).pull v :=
  Carries.iso h

theorem iso_comm (h : PsShows q v) :
    q ≫ h.iso.hom = (psQuot I).pull v :=
  Carries.iso_comm h

theorem coord (h : PsShows q v) (x : X.space.All) (i) :
    h.iso.hom.atPt x ((gen X i ≫ q).value x) = PS.Point.coord (v.hom.app x.r x.pt) i := by
  rw [← comp_value,Category.assoc,iso_comm,ps_coord]

theorem coords (h : PsShows q v) (x : X.space.All)
    (e : E.fiber x ≃ₗ[ℂ] ℂ) :
    PS.Point.Coords (v.hom.app x.r x.pt) (fun i => e ((gen X i ≫ q).value x)) := by
  refine ⟨(evalIso h.iso x).symm.trans e,fun i => ?_⟩
  rw [← h.coord x i]
  exact congrArg e ((evalIso h.iso x).symm_apply_apply _)

end PsShows

theorem lineSect_iso {L M : LineBundle X.space} (e : L.Iso M) (s : L.Section) :
    lineSect s ≫ (lineIso e).hom = lineSect (e.sections s) :=
  sect_ext fun x => by rw [comp_value,lineSect_value,lineSect_value]; rfl

theorem ps_generated {L : LineBundle X.space} {s : I → L.Section}
    (g : LineBundle.Generated s) :
    PsShows (write (fun i => lineSect (s i))) ⟨g.toPS⟩ := by
  refine Carries.symm (a := 𝟙 _) ⟨lineIso g.iso, ?_⟩ rfl
  rw [Category.id_comp]
  apply gen_ext
  intro i
  let u : X ⟶ QP.ps ℚ I := ⟨g.toPS⟩
  rw [gen_write,← Category.assoc]
  change ((gen _ i ≫ psQuot I).pull u) ≫ _ = _
  erw [gen_ps,lineSect_pull,lineSect_iso,g.iso_coord]

theorem ps_trivial (e : E ≅ one X) {q : free X I ⟶ E} (surj : Surj q) :
    ∃ v, PsShows q v := by
  let f := e ≪≫ (lineOne X).symm
  choose s hs using fun i => line_one_surj (gen X i ≫ q ≫ f.hom)
  have k : q ≫ f.hom = write (fun i => lineSect (s i)) :=
    gen_ext fun i => by rw [gen_write,hs]
  have b := (surj_line _).mp (k ▸ surj.comp (VB.surj _))
  have g : LineBundle.Generated s := LineBundle.Generated.test s fun r x => b ⟨r,x⟩
  exact ⟨_,PsShows.ofIso f (k.symm ▸ ps_generated g)⟩

theorem ps_glue {K : Type v} {U : K → QP ℚ} {u : ∀ i, U i ⟶ X}
    (C : Sch.IsCover (fun i => (u i).hom))
    {q : free X I ⟶ E} (surj : Surj q)
    (v : ∀ i, U i ⟶ QP.ps ℚ I) (hv : ∀ i, PsShows (q.pull (u i)) (v i)) :
    ∃ a, PsShows q a := by
  have k i {T} (s : T ⟶ U i) : PsShows (q.pull (s ≫ u i)) (s ≫ v i) := (hv i).pull s
  obtain ⟨a,ha⟩ := QP.glue_cover C v fun i j _ s t w =>
    (k i s).unique (w.symm ▸ k j t)
  have P : Surj (𝟙 _ ≫ (psQuot I).pull a) := by
    rw [Category.id_comp]
    exact (ps_surj I).pull a
  refine ⟨a, carries_cover C surj P ?_⟩
  intro i
  change PsShows _ (u i ≫ a)
  rw [ha]
  exact hv _

theorem ps_lift (l : E.Rank 1) {q : free X I ⟶ E} (surj : Surj q) :
    ∃ v, PsShows q v := by
  choose c hc he using l.trivialize
  have C := QP.cover_charts (c := c) fun x => ⟨x,hc x⟩
  choose v hv using fun x => ps_trivial (he x).some (surj.pull (X.chartι (c x)))
  exact ps_glue C surj v hv

theorem ps_test (l : E.Rank 1) {q : free X I ⟶ E} (surj : Surj q)
    {v : X ⟶ QP.ps ℚ I}
    (h : ∀ x : X.space.All, ∃ e : E.fiber x ≃ₗ[ℂ] ℂ,
      PS.Point.Coords (v.hom.app x.r x.pt) (fun i => e ((gen X i ≫ q).value x))) :
    PsShows q v := by
  obtain ⟨u,k⟩ := ps_lift l surj
  have eq : u = v := QP.ext_test fun r x => by
    obtain ⟨e,he⟩ := h ⟨r,x⟩
    exact PS.Point.Rep.unique (k.coords _ e) he
  exact eq ▸ k

theorem ps_classifies (I : Type) [Finite I] :
    Classifies (free (QP.trivial ℚ) I) (QP.ps ℚ I).toTrivial (psQuot I) where
  line := ps_rank _
  surj := ps_surj _
  lift _ _ l s := by
    obtain ⟨v,h⟩ := ps_lift l s
    exact ⟨v,rfl,h⟩
  ext _ := ps_ext

/-! ### Existence of a Segre map -/
open scoped TensorProduct

theorem tmul_ne_zero {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] {x : U} {y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  intro h
  have := congrArg (fun t => TensorProduct.lid ℂ V (TensorProduct.map f LinearMap.id t)) h
  exact hy (by simpa [hf] using this)

theorem tensor_toPS {F : VB X} (l : E.Rank 1) (m : F.Rank 1)
    {a : free X I ⟶ E} {b : free X J ⟶ F} (ha : Surj a) (hb : Surj b) :
    ∃ (k : ℕ) (v : X ⟶ QP.ps ℚ (Fin k)), Nonempty (E.tensor F ≅ (psHyper (Fin k)).pull v) := by
  let s i := gen X i ≫ a
  let t j := gen X j ≫ b
  let u (p : I × J) : (E.tensor F).Sect :=
    sectionOf _ fun x => valid_simple ((s p.1).valid_value x) ((t p.2).valid_value x)
  let e := Finite.equivFin (I × J)
  have h : Surj (write (fun k => u (e.symm k))) := by
    refine (surj_write (l.tensor m) _).mpr fun x => ?_
    obtain ⟨i,h⟩ := (surj_free l _).mp ha x
    obtain ⟨j,g⟩ := (surj_free m _).mp hb x
    refine ⟨e (i,j),?_⟩
    rw [e.symm_apply_apply]
    unfold u
    rw [value_sectionOf]
    exact tmul_ne_zero h g
  obtain ⟨v,e',-⟩ := ps_lift (l.tensor m) h
  exact ⟨_,v,⟨e'⟩⟩

theorem exists_segre (v : X ⟶ QP.ps ℚ I) (w : X ⟶ QP.ps ℚ J) :
    ∃ (k : ℕ) (u : X ⟶ QP.ps ℚ (Fin k)),
      Nonempty (((psHyper I).pull v).tensor ((psHyper J).pull w) ≅
        (psHyper (Fin k)).pull u) :=
  tensor_toPS ((ps_rank _).pull v) ((ps_rank _).pull w)
    ((ps_surj _).pull v) ((ps_surj _).pull w)

/-! ### Relative -/

open QP

theorem prod_square (X Y : QP ℚ) :
    IsPullback (prodFst X Y) (prodSnd X Y) X.toTrivial Y.toTrivial :=
  .mk' rfl (fun _ _ _ => QP.prod_ext) (fun _ a b _ => ⟨QP.prodLift a b,rfl,rfl⟩)

theorem classifies_free {π : Y ⟶ X} {H : VB Y} {q : free Y I ⟶ H}
    (v : Y ⟶ ps ℚ I)
    (sq : IsPullback π v X.toTrivial (ps ℚ I).toTrivial)
    (h : PsShows q v) :
    Classifies (free X I) π q :=
  (ps_classifies I).changeBase (u := X.toTrivial) (v := v) (𝟙 (free X I)) ⟨rfl,h⟩ sq

theorem classifies_prod (X : QP ℚ) (I : Type) [Finite I] :
    Classifies (free X I) (prodFst X (ps ℚ I)) ((psQuot I).pull (prodSnd _ _)) :=
  classifies_free _ (prod_square _ _) (Carries.refl _)

def psExtendIso (e : I ↪ J) :
    (psHyper J).pull (QP.psExtend ℚ e) ≅ psHyper I :=
  lineIso (QP.psExtendIso _ e)
end VB

/-! ### Families -/
namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y : C ⥤ QP ℚ} {E : VRep X}

open QP Functor

abbrev psBase (C : Type u) [Category.{v} C] (I : Type) [Finite I] :=
  (const C).obj (ps ℚ I)

variable (C)

@[instance_reducible]
def psHyper (I : Type) [Finite I] : VRep (psBase C I) :=
  fixed C (VB.psHyper I)

def psQuot (I : Type) [Finite I] : free (psBase C I) I ⟶ psHyper C I :=
  mkHom (fun _ => VB.psQuot I) (fun _ => rfl)

theorem ps_rank (I : Type) [Finite I] : (psHyper C I).Rank 1 :=
  fun _ => VB.ps_rank _

theorem ps_surj (I : Type) [Finite I] : Surj (psQuot C I) :=
  fun _ => VB.ps_surj _

def finish {C : Type u} [Category.{v} C] (X : C ⥤ QP ℚ) :
    X ⟶ (const C).obj (QP.trivial ℚ) :=
  ⟨fun _ => toTrivial _, fun _ _ _ => rfl⟩

theorem ps_classifies (I : Type) [Finite I] :
    Classifies (free _ I) (finish (psBase C I)) (psQuot C I) :=
  fun _ => VB.ps_classifies _

variable {C}

def PsShows (q : free X I ⟶ E) (v : X ⟶ psBase C I) : Prop :=
  ∀ i, VB.PsShows (q.app i) (v.app i)

namespace PsShows
variable {q : free X I ⟶ E} {v v' : X ⟶ psBase C I}

theorem unique (h : PsShows q v) (k : PsShows q v') : v = v' :=
  NatTrans.ext (funext fun i => (h i).unique (k i))

theorem pull (h : PsShows q v) (u : Y ⟶ X) : PsShows (q.pull u) (u ≫ v) :=
  fun i => (h i).pull _

theorem ofIso (e : E ≅ (psHyper C I).pull v) (k : q ≫ e.hom = (psQuot C I).pull v) :
    PsShows q v :=
  fun i => ⟨appIso e i,congrArg (fun t => t.app i) k⟩

def iso (h : PsShows q v) (s : Surj q) :
    E ≅ (psHyper C I).pull v :=
  ofSurj q ((psQuot C I).pull v) s (fun i => VB.Carries.iso (h i))
    (fun i => VB.Carries.iso_comm (h i))

theorem iso_comm (h : PsShows q v) (s : Surj q) :
    q ≫ (h.iso s).hom = (psQuot C I).pull v :=
  hom_ext fun _ => VB.Carries.iso_comm (h _)

end PsShows

theorem ps_lift (l : E.Rank 1) {q : free X I ⟶ E} (s : Surj q) :
    ∃ v, PsShows q v := by
  obtain ⟨v,h⟩ := (ps_classifies C I).lift (finish X) q l s
  exact ⟨v,fun i => (h i).carries⟩

/-- Lift, strict with pre. -/
def psLift (l : E.Rank 1) {q : free X I ⟶ E} (s : Surj q) :
    X ⟶ psBase C I where
  app i := (VB.ps_lift (l i) (s i)).choose
  naturality := by
    obtain ⟨v,h⟩ := ps_lift l s
    have this (i) := (VB.ps_lift (l i) (s i)).choose_spec.unique (h i)
    intro i j f
    rw [this,this]
    exact v.naturality f

theorem psLift_shows (l : E.Rank 1) {q : free X I ⟶ E} (s : Surj q) :
    PsShows q (psLift l s) :=
  fun i => (VB.ps_lift (l i) (s i)).choose_spec

theorem psLift_pre (l : E.Rank 1) {q : free X I ⟶ E} (s : Surj q) (K : D ⥤ C) :
    psLift (l.pre K) (s.pre K) = whiskerLeft K (psLift l s) := rfl

def psExtendIso (e : I ↪ J) :
    (psHyper C J).pull ((const C).map (QP.psExtend ℚ e)) ≅ psHyper C I :=
  (fixedPull _ _).symm ≪≫ (fixedF C _).mapIso (VB.psExtendIso e)

theorem classifies_free {π : Y ⟶ X} {H : VRep Y} {q : free Y I ⟶ H}
    (v : Y ⟶ psBase C I)
    (sq : ∀ i, IsPullback (π.app i) (v.app i)
      (X.obj i).toTrivial (ps ℚ I).toTrivial)
    (h : PsShows q v) :
    Classifies (free X I) π q :=
  fun i => VB.classifies_free _ (sq i) (h i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
