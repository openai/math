module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Relation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Discrepancy
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Noetherian
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Algebraicity via GAGA

Transfer of `ChartGAGA.algebraize` to the probe over a dagger-finite base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe

open CategoryTheory _root_.AlgebraicGeometry AGp.UVBase

variable {K R T S : Type} [CommRing K] [CommRing R] [CommRing T] [CommRing S]
    {A : AGp (Sp K)}

open Limits ChartGAGA

private lemma sections {ι : Type} [Finite ι] {X Y : Scheme.{0}}
    (π : X ⟶ Sp R) (g : X ⟶ PSpace ι) (hg : IsClosedImmersion (prod.lift π g))
    (u : Y ⟶ X)
    (lift : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ X), ∃ y, y ≫ u = x) :
    Nonempty (Sections u g) := by
  let U i := g ⁻¹ᵁ PSpace.chart i
  have aff (i) : IsAffineOpen (U i) := by
    dsimp only [U]
    rw [← prod.lift_snd π g]
    exact (PSpace.isAffineOpen_relChart (Sp R) i).preimage (prod.lift π g)
  have split (i) : ∃ y, y ≫ u = (U i).ι := by
    have : IsAffine (U i) := aff i
    obtain ⟨y,hy⟩ := lift (T := Γ((U i).toScheme, ⊤)) ((U i).toScheme.isoSpec.inv ≫ (U i).ι)
    exact ⟨(U i).toScheme.isoSpec.hom ≫ y, by erw [Category.assoc,hy,Iso.hom_inv_id_assoc]⟩
  choose y hy using split
  let openLift {T : Type} [CommRing T] (x : Sp T ⟶ X) (i : ι) (hi : In g x i) :=
    (U i).liftHom x (fun _ _ => hi _)
  have openLift_ι {T : Type} [CommRing T] (x : Sp T ⟶ X) (i : ι) (hi : In g x i) :
      openLift x i hi ≫ (U i).ι = x := (U i).liftHom_ι x (fun _ _ => hi _)
  refine ⟨⟨fun x i hi => openLift x i hi ≫ y i, ?_, ?_⟩⟩
  · intro T _ x i hi
    rw [Category.assoc, hy, openLift_ι]
  · intro T S _ _ x z i hi ki φ e
    rewrite [← Category.assoc]
    apply congrArg (· ≫ y i)
    rw [← cancel_mono (U i).ι, Category.assoc, openLift_ι, openLift_ι, e]

namespace Transfer

variable {p : ℕ} {P : Probe A} {s : K →+* R}
    (F : Tester p s P.base)

private def u : Sp F.Alg ⟶ pullback A.alg.π (Sp.map s) :=
  pullback.lift (P.proj F.point) (Sp.map F.base)
    (by rw [P.proj_base,F.push.eq,Sp.map_comp])

private def pt (z : Sp T ⟶ Sp F.Alg) : P.B →+* T := (Sp.pre z).comp F.point

private def par (z : Sp T ⟶ Sp F.Alg) : R →+* T := (Sp.pre z).comp F.base

private lemma pair_ok (z : Sp T ⟶ Sp F.Alg) :
    (pt F z).comp P.base = (par F z).comp s :=
  over_comp F.push.eq _

private lemma map_pt (φ : T →+* S) {z : Sp T ⟶ Sp F.Alg} {w : Sp S ⟶ Sp F.Alg}
    (e : Sp.map φ ≫ z = w) : φ.comp (pt F z) = pt F w := by
  rw [pt,← RingHom.comp_assoc,pre_post _ _ φ e]; rfl

private lemma map_par (φ : T →+* S) {z : Sp T ⟶ Sp F.Alg} {w : Sp S ⟶ Sp F.Alg}
    (e : Sp.map φ ≫ z = w) : φ.comp (par F z) = par F w := by
  rw [par,← RingHom.comp_assoc,pre_post _ _ φ e]; rfl

private lemma ext {y z : Sp T ⟶ Sp F.Alg} (hx : pt F y = pt F z)
    (hi : par F y = par F z) : y = z :=
  (Function.LeftInverse.injective Sp.map_pre) (F.push.uniq hx hi)

private lemma pair_exists (i : R →+* T) (x : P.B →+* T) (h : x.comp P.base = i.comp s) :
    ∃ z, pt F z = x ∧ par F z = i := by
  obtain ⟨g,rfl,rfl⟩ := F.push.liftExists x i h
  exact ⟨Sp.map g,by rw [pt,Sp.pre_map],by rw [par,Sp.pre_map]⟩

section
variable (i : R →+* T) (x : P.B →+* T) (h : x.comp P.base = i.comp s)

private def pair : Sp T ⟶ Sp F.Alg := (pair_exists F i x h).choose

private lemma pt_pair : pt F (pair F i x h) = x := (pair_exists F i x h).choose_spec.1

private lemma par_pair : par F (pair F i x h) = i := (pair_exists F i x h).choose_spec.2

private lemma pair_nat (φ : T →+* S) {k} :
    Sp.map φ ≫ pair F i x h = pair F (φ.comp i) (φ.comp x) k := by
  apply ext F
  · rw [← map_pt F φ rfl,pt_pair,pt_pair]
  · rw [← map_par F φ rfl,par_pair,par_pair]

end

private lemma fst (z : Sp T ⟶ Sp F.Alg) :
    (z ≫ u F) ≫ pullback.fst _ _ = P.proj (pt F z) := by
  rw [Category.assoc,u,pullback.lift_fst,pt,proj_comp,Sp.map_pre]

private lemma snd (z : Sp T ⟶ Sp F.Alg) :
    (z ≫ u F) ≫ pullback.snd _ _ = Sp.map (par F z) := by
  rw [Category.assoc,u,pullback.lift_snd,par,Sp.map_comp,Sp.map_pre]

private lemma par_eq {y z : Sp T ⟶ Sp F.Alg} (h : y ≫ u F = z ≫ u F) :
    par F y = par F z :=
  (Function.LeftInverse.injective Sp.pre_map) (by rw [← snd,h,snd])

private lemma matched {y z : Sp T ⟶ Sp F.Alg} (h : y ≫ u F = z ≫ u F) :
    Match P s (par F y) (pt F y) (pt F z) :=
  ⟨pair_ok F y,by rw [← fst,h,fst]⟩

private lemma pair_eq {i : R →+* T} {x y : P.B →+* T} (h : Match P s i x y) :
    pair F i x h.left ≫ u F = pair F i y h.right ≫ u F :=
  pullback.hom_ext (by rw [fst,fst,pt_pair,pt_pair,h.proj])
    (by rw [snd,snd,par_pair,par_pair])

private lemma lift (z : Sp T ⟶ pullback A.alg.π (Sp.map s)) :
    ∃ w, w ≫ u F = z := by
  obtain ⟨x,hx⟩ := P.proj_surjective (z ≫ pullback.fst ..)
  let i := Sp.pre (z ≫ pullback.snd ..)
  have h : x.comp P.base = i.comp s := by
    apply P.base_eq
    rw [hx,Category.assoc,pullback.condition,Sp.map_comp,Sp.map_pre,Category.assoc]
  exact ⟨pair F i x h,pullback.hom_ext (by rw [fst,pt_pair,hx])
    (by rw [snd,par_pair,Sp.map_pre])⟩

variable {test : Test}

private lemma val_congr (c : Transition P test s) (t : test T)
    {i j : R →+* T} {x y z w : P.B →+* T} {h k}
    (e : i = j) (ex : x = z) (ey : y = w) : c.val t i x y h = c.val t j z w k := by
  subst j z w; rfl

private def discrepancy (c : Transition P test s) (hc : c.Cocycle) :
    Discrepancy (u F) test where
  val t _ _ e := c.val t _ _ _ (matched F e)
  nat φ ey ez := c.natural' φ (map_par F φ ey) (map_pt F φ ey) (map_pt F φ ez)
  trans t x y z e f := by
    have k : Match P s (par F x) (pt F y) (pt F z) :=
      ⟨(matched F e).right,(matched F f).proj⟩
    rw [hc t _ _ _ _ (matched F e) k]
    exact congrArg _ (val_congr c t (par_eq F e) rfl rfl)

private def back (d : Discrepancy (u F) test) : Transition P test s where
  val t _ _ _ h := d.val t _ _ (pair_eq F h)
  natural _ _ φ _ _ _ _ := d.nat φ (pair_nat ..) (pair_nat ..)

private lemma cocycle (d : Discrepancy (u F) test) : (back F d).Cocycle := by
  intro T _ t i x y z h k
  exact d.trans t _ _ _ (pair_eq F h) (pair_eq F k)

end Transfer

open Transfer in
lemma h1 (H : ChartGAGA.Theorem) {p : ℕ}
    (P : Probe A) (hR : DagFinite p R) (s : K →+* R) : P.H1Surj (WC p) s := by
  intro c hc
  obtain ⟨F⟩ : Nonempty (Tester p s P.base) := inferInstance
  have fin : DagFinite p (DaggerRing p F.Alg) := by
    let := F.base.toAlgebra
    have : Algebra.Smooth R F.Alg :=
      RingPushout.stable F.push RingHom.Smooth.isStableUnderBaseChange P.good.smooth
    exact hR.daggerRing_of_ft _
  have := P.av.projective
  let π := pullback.snd A.alg.π (Sp.map s)
  obtain ⟨ι,_,g,hg⟩ := IsProjective.embedding (f := π)
  obtain ⟨σ⟩ := sections π g hg (u F) (fun x => Transfer.lift F x)
  obtain ⟨d,b,eq⟩ := ChartGAGA.algebraize H (H.projective hR _ g hg) fin σ (discrepancy F c hc)
  refine ⟨back F d,⟨fun t i x h => b.val t (pair F i x h),
    fun _ _ φ _ _ _ => b.nat φ (pair_nat ..)⟩,cocycle F d,?_⟩
  intro T _ t i x y h
  exact Eq.trans (val_congr c t (par_pair ..).symm (pt_pair ..).symm (pt_pair ..).symm)
    (eq t _ _ (pair_eq F h))

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Probe
