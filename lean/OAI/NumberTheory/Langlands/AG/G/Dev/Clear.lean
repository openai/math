module

public import OAI.NumberTheory.Langlands.AG.G.Dev.BeadFr
public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
import OAI.NumberTheory.Langlands.AG.AffineLocus
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.StalkBasic
import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.G.Dev.Lens
import OAI.NumberTheory.Langlands.AG.QC.DenseTest
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Boundary representatives via clearing scalar ratios. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

open Space

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

open QC Filter

variable {A : CommAlgCat.{0} k} {L : QC.Line X}

section
variable [QP X]

lemma germ (y : X A) (hy : IsChart y) (p : PrimeSpectrum A)
    (u : stalk (point y p)) :
    ∃ (φ : A ⟶ stalk (point y p)) (a b : A), X.map φ y = stalkPoint _ ∧
      φ a = u * φ b ∧ IsUnit (φ b) := by
  let e := hy.stalkIso p
  let φ := toAt p ≫ e.inv
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (M := p.asIdeal.primeCompl)
    (S := Localization.AtPrime p.asIdeal) (e.hom u)
  refine ⟨φ,a,b,?_,?_,?_⟩
  · unfold φ
    rw [X.map_comp, ← hy.map_stalkIso_hom p, ← X.map_comp, Iso.hom_inv_id, X.map_id]
  · change e.hom u * toAt p b = toAt p a at h
    change e.inv.hom (toAt p a) = u * e.inv.hom (toAt p b)
    rw [← h,map_mul]
    have : e.inv.hom (e.hom u) = u :=
      (CommAlgCat.algEquivOfIso e).symm_apply_apply _
    rw [this]
  · have : IsUnit (toAt p b) :=
      IsLocalization.map_units (S := Localization.AtPrime p.asIdeal) b
    exact this.map e.inv.hom

omit [QP X] in
lemma nv (s : L.sheaf.Sec) (e : L.Frame (stalkPoint x)) :
    x ∈ s.nonvanishing ↔ IsUnit (e.coeff (s.eval (stalkPoint x))) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  simpa only [point_stalkPoint_closed] using!
    s.point_mem_nonvanishing_frame e (IsLocalRing.closedPoint _)

variable [ExtensionAPI]

lemma as_value (y : X A) (hy : IsChart y) (s : L.sheaf.Sec)
    (hs : Set.range (ptMap (ofPoint y)) = s.nonvanishing) (φ : A ⟶ stalk x)
    (he : X.map φ y = stalkPoint x) (a : A) :
    ∀ᶠ n : ℕ in atTop, ∃ t : (L.pow n).sheaf.Sec,
      t.eval (stalkPoint x) = φ a • (L.powSec s n).eval (stalkPoint x) := by
  filter_upwards [ExtensionAPI.extend (M := unit X) s hy hs (specSec a)]
    with n ⟨v,hv⟩
  refine ⟨v.map (tensorLid _).hom, ?_⟩
  rw [← he]
  change (tensorLid _).hom.app (X.map φ y) ((v.pull (ofPoint y)).eval φ) = _
  rw [hv]
  rfl

lemma ratio (x : X.Pt) (u : (stalk x)ˣ) :
    ∃ (L : QC.Line X) (r t : L.sheaf.Sec),
      x ∈ r.nonvanishing ∧ x ∈ t.nonvanishing ∧
      r.eval (stalkPoint x) = (u : stalk x) • t.eval (stalkPoint x) := by
  obtain ⟨N,hN⟩ := QP.exists_ample X
  obtain ⟨m,s,_,hx,ha⟩ := hN.cover x
  let L := N.pow m
  obtain ⟨c,hc⟩ := AffineLocus.exists_chart
    ⟨s.isOpen_nonvanishing L.isLine.isBundle,ha⟩
  obtain ⟨p,rfl⟩ := hc.ge hx
  obtain ⟨φ,a,b,he,w,v⟩ := germ c.x c.isChart p u
  have hs : Set.range (ptMap (ofPoint c.x)) = s.nonvanishing := by
    rwa [range_ptMap_ofPoint]
  have h := as_value c.x c.isChart s hs φ he
  obtain ⟨n,hn,⟨r,hr⟩,⟨t,ht⟩⟩ :=
    ((eventually_gt_atTop 0).and ((h a).and (h b))).exists
  obtain ⟨e⟩ := Line.Frame.nonempty (L.pow n) (stalkPoint (point c.x p))
  have he := (nv (L.powSec s n) e).mp ((L.nonvanishing_powSec s hn).ge hx)
  refine ⟨_,r,t,?_,?_,by rw [hr,ht,w,mul_smul]⟩
  · rw [nv _ e, hr,w,e.coeff_smul]
    exact (u.isUnit.mul v).mul he
  · rw [nv _ e, ht,e.coeff_smul]
    exact v.mul he

end

public lemma iso_section (s : L.sheaf.Sec) (h : x ∈ s.nonvanishing) :
    IsIso ((St x).map s.hom) := by
  obtain ⟨e⟩ := Line.Frame.nonempty L (stalkPoint x)
  have u := (nv s e).mp h
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (fun a : stalk x => a • s.eval (stalkPoint x))
  constructor
  · intro a b hab
    exact u.mul_right_cancel (by rw [← e.coeff_smul, ← e.coeff_smul]; exact congrArg _ hab)
  · intro y
    refine ⟨e.coeff y * ↑u.unit⁻¹, e.coeffL.injective ?_⟩
    change e.coeff (_ • _) = e.coeff y
    rw [e.coeff_smul, mul_assoc, u.val_inv_mul, mul_one]

public lemma mono_section (s : L.sheaf.Sec) (h : x ∈ s.nonvanishing)
    (hx : ∀ y, x ≤ y) (red : Reduced X) : Mono s.hom := by
  have := iso_section s h
  constructor
  intro W a b eq
  have e : (St x).map a = (St x).map b := by
    rw [← cancel_mono ((St x).map s.hom), ← Functor.map_comp, ← Functor.map_comp, eq]
  apply hom_ext_dense red
  · exact (Line.one X).isLine.isBundle
  · intro y
    refine closure_mono (Set.singleton_subset_iff.mpr ?_) (pt_le_iff.mp (hx y))
    exact ⟨_,_,_,point_stalkPoint_closed x,fun _ => ConcreteCategory.congr_hom e _⟩

variable [QP X]
local notation "j" => Subsp.ι (redPt x)

local instance : HasPush j := (red_closed x).affine.hasPush
local instance : FTSep (redPt x).space := (red_closed x).ftSep

abbrev cuff (x : X.Pt) (L : QC.Line X) :=
  (push (redPt x).ι).obj (L.pull (redPt x).ι).sheaf

def stitch (x : X.Pt) (s : L.sheaf.Sec) : pointSheaf x ⟶ cuff x L :=
  (push (redPt x).ι).map ((QC.pull (redPt x).ι).map s.hom)

lemma finite_line {Y : Space k} (N : Line Y) : N.sheaf.IsFinite := by
  intro B y
  exact (N.isLine.isBundle y).1

lemma focus_cuff (hd : iDim x = i) (L : Line X) : Focus i x (cuff x L) := by
  refine ⟨(finite_line _).push (red_closed x).finiteMap, ?_⟩
  rw [cuff, support_closed (red_closed x)]
  refine Set.image_subset_range .. |>.trans ?_
  have := t0 X
  rw [red_range]
  intro y hy
  by_cases e : x = y
  · simp [e]
  · right
    exact Int.le_sub_one_of_lt
      ((iDim_lt (dim_finite X) ((pt_le_iff.mpr hy).lt_of_ne e)).trans_eq hd)

lemma eta_epi (M : QC X) : Epi ((St x).map ((pullPushAdj j).unit.app M)) :=
  (ModuleCat.epi_iff_surjective _).mpr (surjective_pushUnit (red_closed x) _ _)

def warp (x : X.Pt) : unit X ⟶ pointSheaf x :=
  (pullPushAdj (redPt x).ι).unit.app _

def weft (x : X.Pt) (L : Line X) : L.sheaf ⟶ cuff x L :=
  (pullPushAdj (redPt x).ι).unit.app _

lemma stitch_nat (s : L.sheaf.Sec) :
    (St x).map (warp x) ≫ (St x).map (stitch x s) =
    (St x).map s.hom ≫ (St x).map (weft x L) := by
  simp only [← Functor.map_comp]
  exact congrArg _ ((pullPushAdj j).unit.naturality s.hom).symm

variable [SkyAPI k] [GLengthAPI k] [GBasic k]

lemma sew (hd : iDim x = i) (s : L.sheaf.Sec) (h : x ∈ s.nonvanishing) :
    IsIso ((St x).map (stitch x s)) ∧
    ∃ C, IsBoundaryTerm x i (L.pull j) C ∧
      K0.index (Low i) (stitch x s) = cl _ ((push j).obj C) := by
  let t : (L.pull j).sheaf.Sec := s.pull j
  obtain ⟨z,e,hz⟩ := red_gen x
  have hv : z ∈ t.nonvanishing := by
    change z ∈ (s.pull j).nonvanishing
    rw [s.nonvanishing_pull L.isLine.isBundle,
      Set.mem_preimage, e]
    exact h
  have := mono_section t hv hz (reduced_red _)
  have hl : PreservesFiniteLimits (push j) := by infer_instance
  have := (red_closed x).affine.preservesFiniteColimits_push
  have hs : SEPair (stitch x s) ((push j).map (cokernel.π t.hom)) :=
    (SEPair.cokernel t.hom).map _
  have := hs.mono_f
  have := SkyAPI.left x
  have : Epi ((St x).map (weft x L)) := eta_epi (x := x) L.sheaf
  have := iso_section s h
  have : Epi ((St x).map (stitch x s)) := epi_of_epi_fac (stitch_nat s)
  have hi := isIso_of_mono_of_epi ((St x).map (stitch x s))
  have low := (small (pearl_point hd).focus (focus_cuff hd L) _ hi).coker
  let f := (cokernelIsCokernel _).coconePointUniqueUpToIso hs.shortExact.gIsCokernel
  have clow : Low i ((push j).obj (cokernel t.hom)) := ((sq _).iso f).mp low
  refine ⟨hi, _, ⟨⟨_, _, SEPair.cokernel t.hom⟩, ?_, clow⟩, ?_⟩
  · have fin : (L.pull j).sheaf.CohOn Set.univ := ⟨finite_line _, Set.subset_univ _⟩
    have cf := (sq _).epi (cokernel.π t.hom) inferInstance fin
    refine ⟨cf.finite, fun y hy => ?_⟩
    change iDim y ≤ _
    rw [← iDim_eq_of_dimCl (dimCl_of_closedEmbedding (red_closed x).pt y)]
    exact clow.support (by rw [support_closed (red_closed x)]; exact ⟨y,hy,rfl⟩)
  · rw [K0.index_mono]
    exact cl_iso _ f

open SimpleStalk

lemma is_boundary [ExtensionAPI] (hd : iDim x = i) (u : (stalk x)ˣ) :
    bead i x u ∈ boundaries X i := by
  obtain ⟨L, r,t, hr,ht,w⟩ := ratio x u
  obtain ⟨ir, A,ar,eqr⟩ := sew hd r hr
  obtain ⟨it, B,at',eqt⟩ := sew hd t ht
  refine ⟨x, L.pull j, B,A,hd,at',ar, ?_⟩
  have ratio' : (St x).map r.hom = (scale _ u).hom ≫ (St x).map t.hom := by
    apply ConcreteCategory.hom_ext
    intro c
    change stalk x at c
    change c • r.eval (stalkPoint x) = ((u:stalk x)*c) • t.eval (stalkPoint x)
    rw [w,smul_smul,mul_comm]
  have : Epi ((St x).map (warp x)) := eta_epi _
  have e : asIso ((St x).map (stitch x r)) =
      scale _ u ≪≫ asIso ((St x).map (stitch x t)) := by
    apply Iso.ext
    rw [Iso.trans_hom, asIso_hom, asIso_hom, ← cancel_epi ((St x).map (warp x)),
      stitch_nat, ← Category.assoc, ← scale_nat, Category.assoc, stitch_nat,
      ratio', Category.assoc]
  have hp := (pearl_point hd).focus
  have hf := focus_cuff hd L
  have d := congrArg (delta i) e
  rw [delta_trans hp hp hf, delta_map hp hf _ (stitch x r) rfl,
    delta_map hp hf _ (stitch x t) rfl, eqr, eqt] at d
  unfold bead dscale
  rw [← sub_eq_add_neg] at d
  rw [sub_eq_add_neg (cl _ _)]
  exact (eq_sub_iff_add_eq'.mp d).symm

public theorem beadBoundary [ExtensionAPI] : BeadBoundary k where
  boundary := is_boundary

end OAI.NumberTheory.Langlands.AG.G.Dev
