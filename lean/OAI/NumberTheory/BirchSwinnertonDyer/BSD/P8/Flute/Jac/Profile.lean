module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Divisor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QuotientCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Divisorial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections.ZeroSections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Control.ControlEtale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac

open Common CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Sch.proper_curve Sch.integral_curve Sch.smooth_dim_curve

section DiagonalPart

open Sch LineBundle VII.ZeroSections

variable {K : Type} [Field K] {X : Sch K} [X.IsCurve]

lemma diag_closed : ClosedCondition (X := X.prod X) (fun p => p.1 = p.2) := by
  have := diagonal_isClosedImmersion X
  intro S _ a p
  obtain ⟨I, hI⟩ := X.diagonal.exists_ideal p
  refine ⟨I, ?_⟩
  intro T _ i
  rw [← hI i rfl]
  generalize (X.prod X).map i rfl p = q
  exact ⟨fun h => ⟨q.1, Prod.ext rfl h⟩, by rintro ⟨_, rfl⟩; rfl⟩

lemma diag_pr {S : Type} [CommRing S] [IsLocalRing S] {a : K →+* S}
    (p : (X.prod X).pt a) : (ideal (@diag_closed _ _ X _) p).IsPrincipal := by
  by_cases h : ideal (@diag_closed _ _ X _) p = ⊤
  · rw [h]; infer_instance
  let ρ := IsLocalRing.residue S
  have e : X.map ρ rfl p.1 = X.map ρ rfl p.2 :=
    (test (@diag_closed _ _ X _) p ρ rfl).mpr (by
      rw [IsLocalRing.ker_residue]; exact IsLocalRing.le_maximalIdeal h)
  rcases p with ⟨x,y⟩
  change X.map ρ rfl x = X.map ρ rfl y at e
  obtain ⟨c, q, hx, hq⟩ := X.exists_ga_chart x
  have hy : c.contains y :=
    (c.contains_map_local_iff _ ρ rfl).mp (e ▸ c.contains_map hx ρ rfl)
  obtain ⟨u,rfl⟩ := (c.contains_iff_range _).mp hx
  obtain ⟨v,rfl⟩ := (c.contains_iff_range _).mp hy
  let W := spec c.a
  rw [← c.hom.naturality, ← c.hom.naturality,
    (c.hom.app_injective_of_mono _).eq_iff] at e
  obtain ⟨U, hU⟩ := P4.Slicing.Control.exists_eq_open q (prodFst W W) (prodSnd W W)
  have hu : U.contains (a := a) (u,v) :=
    (U.contains_map_local_iff _ ρ rfl).mp ((hU _ (congrArg _ e)).mpr e)
  refine ⟨⟨(q.app a u : S) - q.app a v, eq_of_forall_ge_iff fun I => ?_⟩⟩
  change _ ↔ Ideal.span {_} ≤ (I : Ideal S)
  rw [← test_quot (@diag_closed _ _ X _), Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq]
  let i := Ideal.Quotient.mk (I : Ideal S)
  change X.map i rfl _ = X.map i rfl _ ↔
    (GS.Ga K).space.map i rfl (q.app a u) = (GS.Ga K).space.map i rfl (q.app a v)
  rw [← c.hom.naturality, ← c.hom.naturality,
    (c.hom.app_injective_of_mono _).eq_iff, ← q.naturality, ← q.naturality]
  exact ⟨congrArg _, fun he => (hU _ he).mp (U.contains_map hu i rfl)⟩

open LineBundle.Section

variable [IsAlgClosed K]

lemma recognize (x : X.pts K) {L : LineBundle X} (s : L.Section)
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] {a : K →+* R} (y : X.pt a),
      s.app y = 0 ↔ y = X.map a rfl x) :
    L.cl = (pointLine x).cl := by
  have hk (y : X.pts K) : s.app y = 0 ↔ y = x := by
    rw [h]; exact eq_iff_eq_cancel_left.mpr (X.map_id x)
  have hs : s ≠ 0 := by
    have := infinite_points_smooth (X := X)
    obtain ⟨y,hy⟩ := exists_ne x
    exact fun e => hy ((hk y).mp (by rw [e]; rfl))
  refine LineBundle.cl_eq.mpr ((Cartier.iso_line_iff _).mpr ⟨s.rframe hs, ?_⟩)
  apply le_antisymm _ (point_le_cDiv hs ((hk x).mpr rfl))
  rw [← pointSection_cDiv]
  intro p
  obtain ⟨f, df, hf⟩ := exists_cDiv_local hs p Classical.ofNonempty
  obtain ⟨g, dg, hg⟩ := exists_cDiv_local (pointSection_ne_zero x) p Classical.ofNonempty
  rw [← hf, ← hg, eqn_le df dg]
  apply le_of_forall_ge
  intro I hi
  by_cases he : I = ⊤
  · exact he.symm ▸ le_top
  have := local_quot he
  rw [← Ideal.mk_ker (I := I)] at hi ⊢
  rw [← frame_test _ _ _ rfl, h] at hi
  have hx : (pointSection x).app x = 0 := (pointSection_zero x x).mpr (X.map_id x).symm
  rw [← frame_test _ _ _ rfl, ← (pointSection x).naturality _ _ hi.symm, hx]
  simp

public lemma exists_diag (X : Sch K) [X.IsCurve] :
    ∃ D : (X.prod X).Pics,
      ∀ {F : Type} [Field F] [IsAlgClosed F] (i : K →+* F) (x : X.pt i),
        X.sliceCls x D = (pointLine (X := X.bc i) x).cl := by
  let p := (X.prodFst X).scheme.left
  have : Smooth p := prodFst_prop _ (SmoothOfRelativeDimension.smooth 1 _)
  have : GeometricallyIntegral p := prodFst_prop _ (geomIntegral_curve X)
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p
  have : LocallyOfFiniteType (X.prod X).scheme.hom := by
    rw [← Over.w (X.prodFst X).scheme]
    change LocallyOfFiniteType (p ≫ _)
    infer_instance
  have h : (X.prod X).eta.1 ≠ (X.prod X).eta.2 := by
    have := infinite_points_smooth (X := X)
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (X.pts K)
    intro e
    have he : X.prodFst X = X.prodSnd X := hom_ext_eta e
    exact hxy (congrArg (fun u => u.app (.id K) (x,y)) he)
  obtain ⟨L,s,hs⟩ := exists_line (@diag_closed _ _ X _) h (fun _ => diag_pr _)
  refine ⟨L.cl, ?_⟩
  intro F _ _ i x
  erw [sliceCls, AddMonoidHom.comp_apply, ← cl_bc, ← cl_pull]
  refine recognize (X := X.bc i) x ((s.bc i).pull _) ?_
  intro R _ _ a y
  exact hs (a := a.comp i) (y, X.map a rfl x)

end DiagonalPart

@[expose] public section ProfilePart

open Sch VII.Profiles

variable {K : Type} [Field K] {X : Sch K} [X.IsCurve] (o : X.pts K)
variable {S : Type} [CommRing S] {a : K →+* S}

include o in
lemma seeSaw : X.SeeSaw :=
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  ⟨inferInstance, geomIntegral_curve X, X.onlyScalars_of_point o,
    divisorial_of_smooth, fun L => L.finite_sections⟩

variable {F : Type} [Field F] {b : K →+* F}

def along (X : Sch K) (i : S →+* F) (h : i.comp a = b) :
    (X.bc a).Pics →+ (X.bc b).Pics :=
  h ▸ (show _ →+ (X.bc (i.comp a)).Pics from (X.bc a).bcCls i)

include o in
lemma along_inj [IsLocalRing S] {i : S →+* F} (hi : Function.Injective i)
    (h : i.comp a = b) : Function.Injective (along X i h) := by
  subst b
  apply (injective_iff_map_eq_zero _).mpr
  intro p e
  induction p using Pics.induction with
  | _ L =>
    obtain ⟨I,hI⟩ := LineBundle.trivial_iff_closed (seeSaw o)
      (M := L) ⟨X.map a rfl o, Classical.ofNonempty⟩
    exact (hI (.id S)).mpr (((hI i).mp e).trans (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le))

def send (x : X.pt b) : pic0 (X.bc b) :=
  jac (X := X.bc b) (X.map b rfl o) x

@[simp] lemma send_o : send o (X.map b rfl o) = 0 := jac_self _

theorem tuples [IsAlgClosed F] (z : pic0 (X.bc b)) :
    ∃ p : Fin X.genus → X.pt b, ∑ i, send o (p i) = z :=
  onto _ (genus_bc b).symm z

variable [IsAlgClosed K]

def diag (X : Sch K) [X.IsCurve] : (X.prod X).Pics := (exists_diag X).choose

lemma diag_send [IsAlgClosed F] (x : X.pt b) :
    X.sliceCls x (diag X) - X.sliceCls (X.map b rfl o) (diag X) = (send o x).val := by
  simp only [diag, (exists_diag X).choose_spec]
  rfl

def fromDiag (x : X.pt a) : (X.bc a).Pics :=
  X.sliceCls x (diag X) - X.sliceCls (X.map a rfl o) (diag X)

lemma along_fromDiag [IsAlgClosed F] (i : S →+* F) (h : i.comp a = b) (x : X.pt a) :
    along X i h (fromDiag o x) = (send o (X.map i h x)).val := by
  subst b
  show (X.bc a).bcCls i _ = _
  erw [fromDiag, map_sub, bc_sliceCls, bc_sliceCls, map_map]
  exact diag_send ..

lemma transport [IsLocalRing S] {s t : Spark K}
    (i : S →+* s.K) (hi : Function.Injective i) (u : i.comp a = s.ι)
    (h : Function.Surjective (X.map i u))
    (j : S →+* t.K) (v : j.comp a = t.ι) :
    ∃ f : pic0 (X.bc s.ι) →+ pic0 (X.bc t.ι),
      (Function.Injective j → Function.Injective f) ∧
      ∀ x, f (send o (X.map i u x)) = send o (X.map j v x) := by
  have span (z : pic0 (X.bc s.ι)) : ∃ (p : (X.bc a).Pics) (w : pic0 (X.bc t.ι)),
      along X i u p = z.val ∧ along X j v p = w.val := by
    obtain ⟨p, rfl⟩ := tuples o z
    choose x hx using fun l => h (p l)
    refine ⟨∑ l, fromDiag o (x l), ∑ l, send o (X.map j v (x l)), ?_⟩
    simp [along_fromDiag, hx]
  choose p w hp hw using span
  have hadd (z z') : w (z + z') = w z + w z' := by
    have e : p (z + z') = p z + p z' :=
      along_inj o hi u (by rw [map_add, hp, hp, hp]; rfl)
    exact Subtype.ext ((hw _).symm.trans (by rw [e, map_add, hw, hw]; rfl))
  refine ⟨.mk' w hadd, fun hj y z he => ?_, fun x => Subtype.ext ?_⟩
  · have e : p y = p z := along_inj o hj v (by rw [hw, hw]; exact congrArg Subtype.val he)
    exact Subtype.ext (by rw [← hp, ← hp, e])
  · have e : p (send o (X.map i u x)) = fromDiag o x :=
      along_inj o hi u (by rw [hp, along_fromDiag])
    exact (hw _).symm.trans (by rw [e, along_fromDiag])

lemma extn {s t : Spark K} (j : s.K →+* t.K) (v : j.comp s.ι = t.ι) :
    ∃ f : pic0 (X.bc s.ι) →+ pic0 (X.bc t.ι),
      Function.Injective f ∧ ∀ x, send o (X.map j v x) = f (send o x) := by
  obtain ⟨f,hf,e⟩ := transport o (s := s) (t := t) (.id s.K) (RingHom.id _).injective
    rfl (fun x => ⟨x, X.map_id x⟩) j v
  exact ⟨f,hf j.injective, fun x => by rw [← e, map_id]⟩

omit [IsAlgClosed K] in
lemma valSurj (X : Sch K) [IsProper X.scheme.hom] (pl : Place K) :
    Function.Surjective (X.map _ pl.generic) :=
  (X.map_bijective_valuation pl.generic).2

lemma specn (pl : Place K) :
    ∃ f : pic0 (X.bc pl.gen.ι) →+ pic0 (X.bc pl.special.ι),
      ∀ x, f (send o (X.map _ pl.generic x)) = send o (X.map _ pl.residue x) := by
  obtain ⟨f,-,h⟩ := transport o (s := pl.gen) (t := pl.special) _ Subtype.val_injective
    pl.generic (valSurj X pl) _ pl.residue
  exact ⟨f,h⟩

def prof : Profile K where
  pt s := pic0 (X.bc s.ι)
  map {s t} i h := (extn o (s := s) (t := t) i h).choose
  injective {s t} i h := (extn o (s := s) (t := t) i h).choose_spec.1
  sp pl := (specn o pl).choose

def mark : Mark (prof o) X where
  app _ := send o
  natural {s t} i h := (extn o (s := s) (t := t) i h).choose_spec.2
  specialize pl := (specn o pl).choose_spec

end ProfilePart

@[expose] public section RelationPart

open Sch VII.Profiles

variable {K : Type} [Field K] [IsAlgClosed K] {X : Sch K} [X.IsCurve] (o : X.pts K)
variable {m n : ℕ}

def label (n : ℕ) : Mark (prof o) (X.powTuple n) where
  app s p := ∑ i, (mark o).app s (p i)
  natural j h p := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (mark o).natural j h (p i)
  specialize pl p := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (mark o).specialize pl (p i)

def item (n : ℕ) : (X.prod (X.powTuple n)).Pics :=
  ∑ i : Fin n, ((cross (𝟙 X) (piπ _ i)).pullCls (diag X) -
    (cross (𝟙 X) ((Const.of o).hom _)).pullCls (diag X))

def pack (n : ℕ) : (X.prod (X.powTuple n)).Pics :=
  item o n - (prodSnd _ _).pullCls (((Const.of o).left _).pullCls (item o n))

lemma norm_pack (n : ℕ) : Normalized (Const.of o) (pack o n) := by
  rw [Normalized, pack, map_sub, pullCls_pullCls,
    show (Const.of o).left _ ≫ prodSnd X (X.powTuple n) = 𝟙 _ from rfl,
    id_pullCls, sub_self]

private lemma slice_snd {R : Type} [CommRing R] (A : Sch R) {B : Sch R}
    {F : Type} [Field F] {f : R →+* F} (x : B.pt f) (q : B.Pics) :
    A.sliceCls x ((prodSnd A B).pullCls q) = 0 := by
  induction q using Pics.induction with
  | _ M =>
    -- As in Var.const_pullCls.
    let u : A.bc f ⟶ Sch.spec (.id F) :=
      ⟨fun a _ => ⟨a,rfl⟩, fun _ h _ => Subtype.ext h.symm⟩
    exact (((M.bc f).trivializeOfPt (f := .id F) x Classical.ofNonempty).pull u).cl

lemma slice_pack (s : Spark K) (p : (X.powTuple n).pt s.ι) :
    X.sliceCls p (pack o n) = ((label o n).app s p).val := by
  rw [pack, map_sub, slice_snd, sub_zero, item, map_sum]
  refine Eq.trans (b := ∑ i, (send o (p i)).val)
    (Finset.sum_congr rfl fun i _ => ?_)
    (map_sum (pic0 (X.bc s.ι)).subtype (fun i => send o (p i)) Finset.univ).symm
  rw [map_sub, sliceCls_cross, sliceCls_cross]
  exact diag_send o _

def matchPair (m n : ℕ) : ((X.powTuple m).prod (X.powTuple n)).PtPred :=
  fun p => X.sliceCls p.1 (pack o m) = X.sliceCls p.2 (pack o n)

lemma matchPair_label (s : Spark K) (p : (X.powTuple m).pt s.ι) (q : (X.powTuple n).pt s.ι) :
    matchPair o m n (a := s.ι) (p,q) ↔ (label o m).app s p = (label o n).app s q := by
  rw [matchPair, slice_pack, slice_pack, Subtype.val_inj]

lemma closed (m n : ℕ) : ClosedCondition (matchPair o m n) :=
  (seeSaw o).closed_eq_pull (norm_pack o m) (norm_pack o n) (prodFst _ _) (prodSnd _ _)

def equivalence {U : Sch K} (i : U ⟶ X.powTuple n) : ClosedEquiv U where
  rel x y := matchPair o n n (i.app _ x, i.app _ y)
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  closed x y := by
    obtain ⟨I,hI⟩ := closed o n n (i.app _ x, i.app _ y)
    refine ⟨I, ?_⟩
    rintro _ _ _ j rfl
    rw [i.naturality, i.naturality]
    exact hI j

end RelationPart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac
