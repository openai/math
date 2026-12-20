module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cocy
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Org
import OAI.NumberTheory.Transcendence.Geo.QC.Affine

/-! # Additive torsors and H¹

We identify torsor cocycles modulo trivializations with H¹(O).
The explicit correspondence via compatible choices of primitives
ensures pullback compatibility and linearity.
-/

public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Cocy

variable {X Y : Scheme.{0}} {R S K : Type} [CommRing R] [CommRing S] [CommRing K]

private abbrev d (X : Scheme.{0}) : X.org.E 0 →+ X.org.E 1 := X.org.d rfl

/-- Compatibility with a Godement cohomology class: sections in the torsor
correspond to primitives (subtract a section from u to get a natural primitive). -/
private structure Wit (c : X.Cocy) where
  z : X.org.E 1
  cyc : X.org.Cycle z
  u {R : Type} [CommRing R] (x : X.pt R) : (Sp R).org.E 0
  du {R : Type} [CommRing R] (x : X.pt R) : d _ (u x) = x.hom.opull.f 1 z
  nat {R S : Type} [CommRing R] [CommRing S] (x : X.pt R) (φ : R →+* S) :
    u (x.map φ) = (Sp.map φ).opull.f 0 (u x) + spAug (c.val x φ)

private def raw (c : X.Cocy) (x : X.pt R) : (Sp R).Raw := fun y =>
  c.val (X.ptOs _) (x.hom.mapOs y) - c.val x ((Sp R).ptOs y).toRingHom

private lemma raw_nat (c : X.Cocy) (x : X.pt R) (φ : R →+* S) :
    raw c (x.map φ) = (Sp.map φ).rawMap (raw c x) + Sp.raw (c.val x φ) := by
  funext y
  have e := congrArg pt.toRingHom (pt_ptOs (Sp.map φ) y)
  rw [Sp.map_pt,Sp.toRingHom_pt,Sp.toRingHom_map] at e
  have e' : (X.ptOs _).map (x.hom.mapOs (Sp.map φ y)) =
      x.map ((Sp R).ptOs (Sp.map φ y)).toRingHom := by
    rw [← pt_ptOs]
    exact congrArg (fun g => (⟨g ≫ x.hom⟩ : X.pt _)) (Sp.map_pre _).symm
  have h := c.comp x φ ((Sp S).ptOs y).toRingHom
  rw [e,c.comp] at h
  rw [Pi.add_apply,Hom.rawMap_apply,Sp.raw_apply]
  unfold raw
  rw [show (x.map φ).hom = Sp.map φ ≫ x.hom from rfl, Hom.comp_mapOs]
  change c.val (X.ptOs _) ((Hom.mapOs (Sp.map φ) y).comp (Hom.mapOs x.hom ((Sp.map φ) y))) - _ = _
  rw [comp,e',
      map_sub]
  rw [eq_sub_of_add_eq h]
  abel

private lemma nonempty (c : X.Cocy) : Nonempty (Wit c) := by
  let u {R : Type} [CommRing R] (x : X.pt R) := (Sp R).orgLow.symm (raw c x)
  have nat {R S : Type} [CommRing R] [CommRing S] (x : X.pt R) (φ : R →+* S) :
      u (x.map φ) = (Sp.map φ).opull.f 0 (u x) + spAug (c.val x φ) := by
    apply (Sp S).orgLow.injective
    unfold u
    rw [map_add,orgLow_pull,orgLow_spAug]
    simpa using raw_nat c x φ
  obtain ⟨z,hz⟩ := org_glue (fun x => d _ (u x)) (by
    intros
    unfold d
    rw [nat,map_add,Cx.Hom.comm]
    rw [add_eq_left]
    exact cycle_spAug _)
  refine ⟨⟨z,?_,u,fun x => (hz x).symm,nat⟩⟩
  apply org_ext
  intro R _ x
  rw [map_zero, ← Cx.Hom.comm,hz]
  exact Cx.cycle_d ..

private lemma unique {c : X.Cocy} (w w' : Wit c) :
    X.org.cl w.z = X.org.cl w'.z := by
  obtain ⟨u,h⟩ := org_glue (fun x => w.u x - w'.u x) (by
    intros
    rw [w.nat,w'.nat,map_sub,add_sub_add_right_eq_sub])
  rw [Cx.cl_eq_cl w.cyc w'.cyc,Cx.bdry_iff (show (0 : ℤ) + 1 = 1 from rfl)]
  refine ⟨u,org_ext ?_⟩
  intro R _ x
  rw [← Cx.Hom.comm,h,map_sub,map_sub]
  exact congrArg₂ (· - ·) (w.du x) (w'.du x)

private def classFn (c : X.Cocy) : X.OH 1 :=
  X.org.cl (nonempty c).some.z

/-- Cohomology class of an additive torsor. -/
def cl : X.Cocy →+ X.OH 1 := AddMonoidHom.mk' classFn (by
  intro c c'
  let w := (nonempty c).some
  let w' := (nonempty c').some
  unfold classFn
  rw [← Cx.cl_add w.cyc w'.cyc]
  exact unique _ ⟨_,w.cyc.add w'.cyc, fun x => w.u x + w'.u x, fun x => by
    rw [map_add,map_add,w.du,w'.du], fun x φ => by
    rw [add_val,w.nat,w'.nat,map_add,map_add]; abel⟩)

private lemma cl_wit {c : X.Cocy} (w : Wit c) : cl c = X.org.cl w.z :=
  unique _ w

lemma cl_pull (c : X.Cocy) (f : Y ⟶ X) :
    cl (c.pull f) = f.pullO 1 (cl c) := by
  obtain ⟨w⟩ := nonempty c
  rw [cl_wit w,Hom.pullO,Cx.Hom.H_cl _ w.cyc]
  exact cl_wit ⟨_,w.cyc.map _,fun x => w.u (f.pt x),fun x => by
    rw [w.du, ← opull_comp_apply]; rfl,
    fun x φ => by rw [pt.pt_map,pull_val,w.nat]⟩

lemma cl_scale (c : X.Cocy) (f : X ⟶ Sp K) (k : K) :
    letI := f.osc
    cl (c.scale f k) = k • cl c := by
  let := f.osc
  obtain ⟨w⟩ := nonempty c
  rw [cl_wit w, ← Cx.cl_smul _ w.cyc]
  refine cl_wit ⟨_,w.cyc.smul _,fun x => letI := (x.hom ≫ f).osc; k • w.u x, ?_, ?_⟩
  · intro R _ x
    let := (x.hom ≫ f).osc
    rw [d,Cx.d_smul]
    erw [(Hom.opull_linear (f := x.hom) (g := f) rfl)]
    erw [w.du]
  · intro R S _ _ x φ
    let := (x.hom ≫ f).osc
    let := ((x.map φ).hom ≫ f).osc
    have e : Sp.map φ ≫ x.hom ≫ f = (x.map φ).hom ≫ f := (Category.assoc ..).symm
    rw [w.nat,smul_add,Hom.opull_linear e,spAug_smul,scale_val]
    rw [show Sp.pre ((x.map φ).hom ≫ f) = (f.pt (x.map φ)).toRingHom from rfl,pt.pt_map,Sp.toRingHom_map]
    rfl

lemma cl_eq_zero (c : X.Cocy) : cl c = 0 ↔ Nonempty c.Triv := by
  constructor
  · obtain ⟨w⟩ := nonempty c
    rw [cl_wit w, Cx.cl_eq_zero w.cyc, Cx.bdry_iff (show (0:ℤ) + 1 = 1 from rfl)]
    rintro ⟨a,ha⟩
    have h {R : Type} [CommRing R] (x : X.pt R) :
        ∃ r, spAug r = w.u x - x.hom.opull.f 0 a := by
      apply spAug_surj
      unfold Cx.Cycle
      erw [map_sub,Cx.Hom.comm,ha,w.du,sub_self]
    choose t ht using @h
    refine ⟨⟨t,fun x φ => spAug_inj ?_⟩⟩
    rw [map_add, ← spAug_pull,ht,ht,map_sub, ← opull_comp_apply,w.nat,
        show Sp.map φ ≫ x.hom = (x.map φ).hom from rfl]
    abel
  · rintro ⟨t⟩
    refine (cl_wit ⟨0,Cx.cycle_zero,fun x => spAug (t.val x), fun x => ?_,fun x φ => ?_⟩).trans
      Cx.cl_zero
    · rw [map_zero]; exact cycle_spAug _
    · rw [t.nat,map_add,spAug_pull]

private lemma vanishes (X : Scheme.{0}) [IsAffine X] : Subsingleton (X.OH 1) :=
  X.𝒪.vb_self.fp.qc.acyclic.subsingleton (by decide)

lemma triv_of_affine [IsAffine X] (c : X.Cocy) : Nonempty c.Triv :=
  (cl_eq_zero c).mp ((vanishes X).allEq ..)

lemma cl_surjective : Function.Surjective (cl (X := X)) := by
  intro a
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj a
  have h {R : Type} [CommRing R] (x : X.pt R) :
      ∃ u, d _ u = x.hom.opull.f 1 z :=
    (Cx.bdry_iff _ _).mp (Cx.exact_iff.mp (vanishes _) _ (hz.map _))
  choose u hu using @h
  have hc {R S : Type} [CommRing R] [CommRing S] (x : X.pt R) (φ : R →+* S) :
      ∃ c, spAug c = u (x.map φ) - (Sp.map φ).opull.f 0 (u x) := by
    apply spAug_surj
    unfold Cx.Cycle
    erw [map_sub,Cx.Hom.comm,hu,hu, ← opull_comp_apply]
    exact sub_self _
  choose c hc using @hc
  refine ⟨⟨c,?_⟩,cl_wit ⟨z,hz,u,hu,fun x φ => ?_⟩⟩
  · intros
    apply spAug_inj
    rw [map_add, ← spAug_pull,hc,hc,hc,map_sub, ← opull_comp_apply,Sp.map_comp,pt.map_map]
    abel
  · rw [hc, add_sub_cancel]

end AlgebraicGeometry.Scheme.Cocy
