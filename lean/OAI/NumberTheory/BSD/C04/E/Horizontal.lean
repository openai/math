module
public import OAI.NumberTheory.BSD.C04.E.Probes
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.BSD.C04.RLim.Surj
import OAI.NumberTheory.HeckeWeil.AR.Height
import OAI.NumberTheory.HeckeWeil.AR.Ind

/-!
# Horizontal probes — generic rules and local comparison supports

For the shape height inequality we also give a general lemma calculating
an upper cost bound on a flag from the costs of its levels.
-/

public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04

private lemma sup_as_cadd {X : Type*} [Flags X] {g : X} (hg : 0 ≤ g)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hgs : g ≤ anchor s)
    (U : Obj X) (hu : U ≤ cut g s) :
    g ⊔ dil t (ind U) = cadd g (dil (t-s) (ind U)) := by
  have hle : dil s (ind U) ≤ g := by
    rcases hs.eq_or_lt with rfl|h
    · simpa
    exact (dil_ind_le h hg).mpr hu
  have hd := sub_nonneg.mpr hst
  have ha : dil t (ind U) = cadd (dil s (ind U)) (dil (t-s) (ind U)) := by
    rw [← dil_add hs hd, add_sub_cancel]
  refine eq_of_len (sup_le ?_ (ha.trans_le (cadd_mono hle le_rfl))) ?_
  · simpa using cadd_mono (le_refl g) (dil_mono (t-s) (ind_nonneg U))
  have hm := len_mono (inf_le_inf hgs (le_refl (dil t (ind U))))
  rw [inf_comm (anchor s), dil_ind_inf U hs hst] at hm
  rw [len_cadd, ← add_le_add_iff_left (len (g ⊓ dil t (ind U))), len_val]
  rw [add_left_comm, ha, len_cadd]
  exact add_le_add_right (add_le_add_left (by rwa [← ha]) _) _

/-- Upper flag height bound from strict levels. -/
lemma CA.height_le_levels {K : C02.NF} (A : CA K) {M : ℝ} (hM : 0 ≤ M)
    {f : F A.L} (hf : InCap 0 M f) (c : ℝ)
    (h : ∀ t, 0 < t → A.ht (scut f t) ≤ ↑(len (scut f t) * c)) :
    A.h f ≤ ↑(len f * c) := by
  let P (g : F A.L) := A.h g ≤ ↑(len g * c)
  have hc : IsClosed {g | P g} := A.arith.lsc.isClosed_epigraph.preimage
    (continuous_id.prodMk (WithTop.continuous_coe.comp (continuous_len.mul_const c)))
  refine closure_minimal (fun _ h ↦ h.2.2) hc
    (closure_by_layers (P := P) hM (by simpa using hf.1) hf.2 ?_ ?_)
  · simp [P, A.arith.toGoodHeight.zero]
  intro s t hs hst _ g hg _ hgs hcut hp
  let U : Obj (F A.L) := scut f t
  change A.h (g ⊔ dil t (ind U)) ≤ ↑(len (g ⊔ dil t (ind U)) * c)
  rw [sup_as_cadd hg hs hst.le hgs U ((antitone_scut f hst.le).trans hcut),
    len_cadd, add_mul, WithTop.coe_add]
  refine (A.arith.toGoodHeight.cadd_le ..).trans (add_le_add hp ?_)
  have hd := sub_nonneg.mpr hst.le
  rw [A.arith.homog hd, len_dil hd, len_ind, mul_assoc, WithTop.coe_mul]
  exact WT.mul_le hd (h _ (hs.trans_lt hst))

section Shape
variable {ι : Type} [Fintype ι] {a s : ι → ℝ} {h : ℝ}

namespace DownRep
variable {L : Type*} [RankLat L] (D : DownRep h a L)
  (hh : 0 < h) (hs : ∀ i, 0 ≤ s i)
include hh hs

lemma shape_eq :
    D.flag (shapeScore h s) = dil h⁻¹ (D.profile h (fun i ↦ h * s i)) := by
  rw [profile, D.dil_flag (profileScore_antitone ..) (inv_pos.mpr hh).le]
  refine congrArg D.flag (funext fun x ↦ ?_)
  simp_rw [profileScore, fun i ↦ max_eq_left (mul_nonneg hh.le (hs i)), mul_assoc h,
    ← Finset.mul_sum]
  rw [mul_max_of_nonneg _ _ (inv_pos.mpr hh).le, mul_zero, mul_sub,
    inv_mul_cancel_left₀ hh.ne', mul_sub, inv_mul_cancel₀ hh.ne', inv_mul_eq_div]
  rfl

lemma shape_cap : InCap 0 1 (D.flag (shapeScore h s)) := by
  rw [D.shape_eq hh hs]
  simpa only [mul_zero, max_eq_left hh.le, inv_mul_cancel₀ hh.ne'] using
    (D.profile_cap h (fun i ↦ h * s i)).dil (inv_pos.mpr hh).le

lemma cut_shape {t : ℝ} (ht : 0 < t) :
    Flags.cut (D.flag (shapeScore h s)) t =
      D.cut (profileSupport (h - t*h) (fun i ↦ h * s i)) := by
  rw [D.shape_eq hh hs, cut_dil (inv_pos.mpr hh), div_inv_eq_mul,
    D.cut_profile _ _ (mul_pos ht hh)]

lemma scut_shape {t : ℝ} (ht : 0 ≤ t) :
    scut (D.flag (shapeScore h s)) t =
      D.cut (profileSupport (h - t*h) (fun i ↦ h * s i)) := by
  rw [D.shape_eq hh hs, scut_dil (inv_pos.mpr hh), div_inv_eq_mul,
    D.scut_profile _ _ (mul_nonneg ht hh.le)]

end DownRep

private lemma ap_mem {R s : ℝ} (hr : 0 < R) (hs : 0 ≤ s) : apWidth R s ∈ Set.Ioc 0 R := by
  unfold apWidth
  split
  · exact ⟨hr, le_rfl⟩
  · exact ⟨lt_min hr (inv_pos.mpr (hs.lt_of_ne (Ne.symm ‹_›))), min_le_left ..⟩

private lemma ap_bound (hh : 0 < h) (hs : ∀ i, 0 ≤ s i) {t : ℝ} (ht : 0 ≤ t)
    {x : Age ι} (hx : x ∈ profileSupport (h - t*h) (fun i ↦ h * s i))
    (hy : x ∈ ageBox h a) (i : ι) : x.2 i < apWidth (a i) (s i) := by
  rcases mem_ageBox.mp hy with ⟨hu,hy'⟩
  unfold apWidth
  split
  · exact (hy' i).2
  rw [lt_min_iff, ← one_div, lt_div_iff₀' ((hs i).lt_of_ne (Ne.symm ‹_›))]
  refine ⟨(hy' i).2, ?_⟩
  rw [← mul_lt_mul_iff_right₀ hh, mul_one, ← mul_assoc]
  simp_rw [mem_profileSupport, fun i ↦ max_eq_left (mul_nonneg hh.le (hs i))] at hx
  exact lt_of_le_of_lt
    ((Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg hh.le (hs j)) (hy' j).1.le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hu.1.le))
    (hx.trans_le (sub_le_self _ (mul_nonneg ht hh.le)))

end Shape

private lemma sel_card {K : C02.NF} {c : Selector} (hc : c.Ok K) :
    ((c.colors hc).card : ℝ) = (K.deg : ℝ) / c.deg := by
  cases c with
  | all => simp [Selector.colors, Selector.deg, C02.NF.card_gal]
  | tint c => exact c.card_colors hc

private lemma mass_split {K : C02.NF} {c : Selector} (hc : c.Ok K) (b : GRW) (B : Box) :
    ∑ g : c.colors hc, (b.coord K).mass K B ⟨K,g⟩ =
      B.m / (b.W * (c.deg : ℝ)) := by
  simp only [C02.Coord.mass, GRW.vol_coord, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, sel_card]
  rw [← mul_assoc, div_mul_div_comm, mul_comm _ (K.deg : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr K.deg_pos.ne')]
  ring

end OAI.NumberTheory.BSD.C04

namespace OAI.NumberTheory.BSD.C02

lemma Pages.cost_iSup_pace {s : HeckeWeil.Ent.Scale} {ι : Type} {ν : ι → ℝ}
    (P : Pages s ν) {A : HeckeWeil.Ent.Reg s}
    {κ : Type} [Fintype κ] {U : κ → P.G.Cut A} (hi : iSupIndep U) {b : ℝ}
    (hc : ∀ i, P.cost (U i) ≤ ↑(len (U i) * b)) :
    P.cost (⨆ i, U i) ≤ ↑(len (⨆ i, U i) * b) := by
  classical
  rw [hi.len_iSup, Finset.sum_mul, ← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset κ) = t
  induction t using Finset.induction with
  | empty => simp [P.cost_bot]
  | @insert i t h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h, WithTop.coe_add]
    exact (P.cost_sup_le ..).trans (add_le_add (hc i) ih)

namespace Hub
open C04

variable {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)
  {w : ℝ} {B : Box} {c : Selector} {E : Geo} {P : Fin b.g → Pt}

abbrev colorLabel (g : K.Gal) (E : Geo) (P : Fin b.g → Pt) (i : Fin b.g) :=
  (Tint.mk K g).vert E (P i)

abbrev colorProbe (E : Geo) (w : ℝ) (B : Box) (P : Fin b.g → Pt) (g : K.Gal) :=
  H.vdown E (b.layout K) w B ⟨K,g⟩ (colorLabel g E P)

lemma colorLabel_defd (hP : ∀ i, P i ∈ Defined E K.field) (g : K.Gal) :
    ∀ i, colorLabel g E P i ∈ Defined E K.field :=
  fun i ↦ (Tint.mk K g).vert_defined (hP i)

section Horizontal

variable [CellAPI] [VDownAPI] (hw : B.m ≤ w) (hc : c.Ok K)
    (hP : ∀ i, P i ∈ Defined E K.field)
include hw hP

omit [CellAPI] in
lemma colorProbe_top (g : K.Gal) :
    (H.colorProbe E w B P g).cut ⊤ = H.cell (b.coord K) w B ⟨K,g⟩ :=
  H.vdown_top _ hw le_rfl (colorLabel_defd hP g)

omit [CellAPI] in
lemma colorProbe_le (g : K.Gal) (d) :
    (H.colorProbe E w B P g).cut d ≤ H.cell (b.coord K) w B ⟨K,g⟩ :=
  ((H.colorProbe ..).cut_mono le_top).trans_eq (H.colorProbe_top hw hP g)

lemma colorProbe_indep (d) :
    iSupIndep (fun g : c.colors hc ↦ (H.colorProbe E w B P g).cut d) :=
  ((H.color_indep _ le_rfl hw).comp Subtype.val_injective).mono
    fun _ ↦ H.colorProbe_le hw hP _ _

lemma hdown_cut (d) :
    (H.hdown E w B c P).cut d = ⨆ g : c.colors hc, (H.colorProbe E w B P g).cut d := by
  have h i : (⨆ g : c.colors hc, (H.colorProbe E w B P g).cut i) =
      ⨆ g ∈ c.colors hc, (H.colorProbe E w B P g).cut i := iSup_subtype
  refine Eq.trans ?_ (h d).symm
  unfold hdown
  exact Classical.epsilon_spec
    (p := fun D : DownRep B.h b.spans (H.T (b.coord K) w).Cut ↦
      ∀ (hc : c.Ok K) (d), D.cut d = ⨆ g ∈ c.colors hc, (H.colorProbe E w B P g).cut d)
    ⟨DownRep.iSum (fun g : c.colors hc ↦ H.colorProbe E w B P g)
      (H.colorProbe_indep hw hc hP ⊤), fun _ i ↦ h i⟩ hc d

lemma hdown_top :
    (H.hdown E w B c P).cut ⊤ = ⨆ g : c.colors hc, H.cell (b.coord K) w B ⟨K,g⟩ := by
  simp_rw [H.hdown_cut hw hc hP, H.colorProbe_top hw hP]

lemma hdown_top_all :
    (H.hdown E w B .all P).cut ⊤ = H.box (b.coord K) w B := by
  rw [H.hdown_top (c := .all) hw trivial hP, H.box_split _ _ _ le_rfl]
  simp [Selector.colors, iSup_subtype]

include hc

lemma hdown_le_box (d) :
    (H.hdown E w B c P).cut d ≤ H.box (b.coord K) w B := by
  refine ((H.hdown ..).cut_mono le_top).trans ?_
  rw [H.hdown_top hw hc hP]
  exact iSup_le fun _ ↦ H.cell_le_box _ _ _ le_rfl

lemma len_hdown :
    len ((H.hdown E w B c P).cut ⊤) = B.m / (b.W * (c.deg : ℝ)) := by
  rw [H.hdown_cut hw hc hP, (H.colorProbe_indep hw hc hP ⊤).len_iSup, ← mass_split hc]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [H.colorProbe_top hw hP, H.len_cell _ le_rfl hw]

lemma hdown_congr {Q : Fin b.g → Pt} (hQ : ∀ i, Q i ∈ Defined E K.field)
    (d : LowerSet (Age (Fin b.g)))
    (hd : ∀ u (y y' : Fin b.g → ℝ), (∀ i, P i = Q i → y i = y' i) →
      (u, y) ∈ d → (u, y') ∈ d) :
    (H.hdown E w B c P).cut d = (H.hdown E w B c Q).cut d := by
  rw [H.hdown_cut hw hc hP, H.hdown_cut hw hc hQ]
  refine iSup_congr fun g ↦ H.vdown_congr _ hw le_rfl (colorLabel_defd hP _)
    (colorLabel_defd hQ _) (S := {i | P i = Q i})
    (fun _ hi ↦ congrArg ((Tint.mk K g).vert E) hi) ?_
  rintro ⟨u,y⟩ ⟨u',y'⟩ e
  change u = u' at e
  subst u'
  exact hd u y y'

variable [RepAPI]

lemma hdown_mono {A : Box} {c' : Selector} (hc' : c'.Ok K) (hb : A ≤ B)
    (hsub : c'.colors hc' ⊆ c.colors hc) (d) :
    (H.hdown E w A c' P).cut d ≤ (H.hdown E w B c P).cut d := by
  rw [H.hdown_cut ((Box.m_mono hb).trans hw) hc' hP, H.hdown_cut hw hc hP]
  exact iSup_mono' fun g ↦ ⟨⟨g,hsub g.property⟩,
    H.vdown_mono _ hw le_rfl le_rfl hb le_rfl (colorLabel_defd hP _) _⟩

lemma hdown_extend {A : Box} (hb : A.band = B.band) (hh : A.h ≤ B.h) (d) :
    (H.hdown E w A c P).cut d = (H.hdown E w B c P).cut (d ⊓ Age.uPrefix A.h) := by
  have hw' : A.m ≤ w := (Box.m_mono ⟨hb.le,hh⟩).trans hw
  rw [H.hdown_cut hw' hc hP, H.hdown_cut hw hc hP]
  exact iSup_congr fun _ ↦ H.vdown_extend _ hw le_rfl hb hh (colorLabel_defd hP _) _

lemma rad_hdown (q : Nat.Primes) {W : ℝ} (hle : w ≤ W) (d) :
    (H.rad _ W w q).map ((H.hdown E W B c P).cut d) = (H.hdown E w B c P).cut d := by
  rw [H.hdown_cut (hw.trans hle) hc hP, H.hdown_cut hw hc hP, (H.rad ..).gc.l_iSup]
  exact iSup_congr fun g ↦
    ((H.vdown_repr _ (hw.trans hle) (c := ⟨K,g⟩) le_rfl
      (colorLabel_defd hP g) d).rad q hw hle).eq (H.vdown_repr _ hw le_rfl (colorLabel_defd hP g) d)

omit hc hP in
lemma hdown_tint {c : Tint} (hc : c.F ≤ K) (hp : ∀ i, P i ∈ Defined E c.F.field) :
    H.hdown E w B (.tint c) P =
      H.vdown E (b.layout K) w B c (fun i ↦ c.vert E (P i)) := by
  have hpk i := Defined.mono hc (hp i)
  refine DownRep.ext (funext fun d ↦ ?_)
  rw [H.hdown_cut (c := .tint c) hw hc hpk, iSup_subtype,
    H.vdown_split _ hw hc le_rfl (fun i ↦ c.vert_defined (hpk i))]
  refine iSup_congr fun g ↦ iSup_congr fun hg ↦ ?_
  have he : colorLabel g E P = (fun i ↦ c.vert E (P i)) :=
    funext fun i ↦ Tint.vert_color hc hg (hp i)
  rw [colorProbe, he]

end Horizontal

variable [CellAPI] [VDownAPI] {ι : Type} [Fintype ι]

lemma hdown_prefix_indep (hw : B.m ≤ w) (hc : c.Ok K)
    (P : ι → Fin b.g → Pt) (d : ι → ℝ) (j : Fin b.g)
    (hP : ∀ i j, P i j ∈ Defined E K.field)
    (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i ≤ b.R)
    (hinj : Function.Injective (fun i ↦ P i j)) :
    iSupIndep (fun i ↦ (H.hdown E w B c (P i)).cut (Age.yPrefix j (d i))) := by
  simp_rw [fun i ↦ H.hdown_cut hw hc (hP i)]
  let f (p : Σ _ : c.colors hc, ι) :=
    (H.colorProbe E w B (P p.2) p.1).cut (Age.yPrefix j (d p.2))
  have hj : iSupIndep f :=
    (iSupIndep_sigma_iff f).mpr
      ⟨((H.color_indep _ le_rfl hw).comp Subtype.val_injective).mono
        (fun _ ↦ iSup_le fun i ↦ H.colorProbe_le hw (hP i) _ _),
       fun g ↦ H.vdown_indep (b.layout K) hw (c := ⟨K,g⟩) le_rfl _ d j
        (fun i ↦ colorLabel_defd (hP i) g) hd hsum
        (((Tint.mk K g).vert E).injective.comp hinj)⟩
  exact ((iSupIndep_prod_iff (fun p : c.colors hc × ι ↦ f ⟨p.1,p.2⟩)).mp
    (hj.comp (Equiv.sigmaEquivProd _ _).symm.injective)).2

lemma hdown_indep (B : ι → Box) (c : ι → Selector) (P : ι → Fin b.g → Pt)
    (hm : ∀ i, (B i).m ≤ b.W) (hc : ∀ i, (c i).Ok K)
    (hP : ∀ i j, P i j ∈ Defined E K.field)
    (hdis : Pairwise fun i j ↦ (B i).Apart (B j) ∨
      Disjoint ((c i).colors (hc i)) ((c j).colors (hc j)))
    (hsum : ∑ i, (B i).m / (b.W * ((c i).deg : ℝ)) ≤ 1) :
    iSupIndep (fun i ↦ (H.hdown E b.W (B i) (c i) (P i)).cut ⊤) := by
  simp_rw [fun i ↦ H.hdown_top (hm i) (hc i) (hP i)]
  refine ((iSupIndep_sigma_iff (fun j : Σ i, (c i).colors (hc i) ↦
    H.cell (b.coord K) b.W (B j.1) ⟨K,j.2⟩)).mp
    (H.cell_indep _ _ _ le_rfl ?_ ?_)).1
  · rintro ⟨i,g⟩ ⟨i',g'⟩ ne (e : (g : K.Gal) = g')
    have hne : i ≠ i' := by
      rintro rfl
      obtain rfl := Subtype.ext e
      exact ne rfl
    exact (hdis hne).resolve_right fun h ↦
      Finset.disjoint_left.mp h g.property (e.symm ▸ g'.property)
  · simp_rw [fun i ↦ (mass_split (hc i) b (B i)).symm, Coord.mass, b.vol_coord] at hsum
    simp only [← Finset.mul_sum] at hsum
    have hp : (0:ℝ) < b.W * K.deg :=
      mul_pos (Nat.cast_pos.mpr b.W_pos) (Nat.cast_pos.mpr K.deg_pos)
    rw [div_eq_mul_inv, ← mul_inv, inv_mul_le_iff₀ hp, mul_one] at hsum
    rw [Fintype.sum_sigma]
    exact hsum

lemma hdown_cost (hC : 0 ≤ C)
    (hw : B.m ≤ w) (hc : c.Ok K) (hP : ∀ i, P i ∈ Defined E K.field) :
    (H.hdown E w B c P).CostBound H.cost
      (fun u ↦ ageBound E (jetBound C E) w B.band u K.field b.spans P) := by
  intro u d hu hd s hs
  rw [H.hdown_cut hw hc hP]
  refine H.cost_iSup_pace (H.colorProbe_indep hw hc hP s) fun g ↦ ?_
  have h := H.vdown_cost (b.layout K) hw (c := ⟨K,g⟩) le_rfl (colorLabel_defd hP g) hC
    u d hu hd s hs
  simp_rw [ageBound, colorLabel, fun i ↦
    (Tint.mk K g).height_vert (Defined.algebraic _ (hP i))] at h
  exact h

lemma probe_shape_height (hC : 0 ≤ C)
    {s : Fin b.g → ℝ}
    (hw : B.m ≤ b.W) (hc : c.Ok K)
    (hP : ∀ i, P i ∈ Defined E K.field) (hs : ∀ i, 0 ≤ s i) :
    H.firstTape.h ((H.probes E).shape B c P s) ≤
      ↑(len ((H.probes E).shape B c P s) *
        ageBound E (jetBound C E) b.W B.band B.h K.field b.spans P
          (fun i ↦ apWidth b.R (s i))) := by
  refine H.firstTape.height_le_levels zero_le_one
    ((H.hdown E b.W B c P).shape_cap B.pos hs) _ ?_
  intro t ht
  rw [DownRep.scut_shape _ B.pos hs ht.le, H.ht_ca]
  exact H.hdown_cost hC hw hc hP B.h _ ⟨B.pos,le_rfl⟩
    (fun i ↦ ap_mem ((b.layout K).pos i) (hs i)) _
    (fun _ hx hy ↦ ⟨(mem_ageBox.mp hy).1.2, ap_bound B.pos hs ht.le hx hy⟩)

end Hub
end OAI.NumberTheory.BSD.C02

namespace OAI.NumberTheory.BSD.C02.Hub
open C04

/-! ## Active-width comparison supports -/

variable {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)
  {w : ℝ} {B : Box} {c : Selector} {E : Geo} {P : Fin b.g → Pt} {v : K.Pl}

/-- Containment test through durations at any active width. Used with
B,B' same height. -/
@[expose] def ThroughHigh (E : Geo) (v : K.Pl) (β : Fin b.g → ℝ) (α : ℝ)
    (B : Box) (c : Selector) (P : Fin b.g → Pt)
    (B' : Box) (c' : Selector) (Q : Fin b.g → Pt) : Prop :=
  ∀ w, B.m ≤ w → B.h * logp v.1 ≤ w →
    ∀ q q', q ≤ B.h → q' ≤ B.h →
    ∀ d, d ≤ α / B.h * (q' - q) →
    H.spec v d ((H.hdown E w B c P).cut (profileSupport q β)) ≤
      H.spec v d ((H.hdown E w B' c' Q).cut (profileSupport q' β))

lemma sel_deg_act (hc : c.Ok K) (g : K.Gal) : (c.act hc g).deg = c.deg := by
  cases c <;> rfl

lemma sel_ok_act (hc : c.Ok K) (g : K.Gal) : (c.act hc g).Ok K := by
  cases c <;> exact hc

set_option backward.isDefEq.respectTransparency false in
private lemma sel_mem_act (hc : c.Ok K) (g : K.Gal) {a : K.Gal} (ha : a ∈ c.colors hc) :
    g * a ∈ (c.act hc g).colors (sel_ok_act hc g) := by
  cases c with
  | all => exact Finset.mem_univ _
  | tint c =>
    change a ∈ c.colors hc at ha
    change _ ∈ (Tint.mk c.F (NF.res hc g * c.g)).colors hc
    rw [Tint.mem_colors] at ha ⊢
    change NF.res hc _ = NF.res hc g * c.g
    rw [map_mul,ha]

variable [CellAPI] [VDownAPI] (hc : c.Ok K) (hP : ∀ i, P i ∈ Defined E K.field)
  (hu : Unram K v.1)
include hc hP hu

lemma spec_hdown (hw : B.m ≤ w) (ha : B.h * logp v.1 ≤ w) (d) (s) :
    H.spec v d ((H.hdown E w B c P).cut s) =
      ⨆ g : c.colors hc, H.spec v d ((H.colorProbe E w B P g).cut s) := by
  rw [H.hdown_cut hw hc hP]
  refine iSupIndep.image_iSup ?_ (H.spec_mono v d) (le_max_right ..) (H.len_spec v d)
  exact ((H.spec_color_indep _ le_rfl hu ha d).comp Subtype.val_injective).mono
    fun _ ↦ H.spec_mono v d (H.colorProbe_le hw hP ..)

lemma throughHigh_cross (β : Fin b.g → ℝ) :
    let g := (frobeniusAt v.2)⁻¹
    H.ThroughHigh E v β (B.h * B.band.lower * logp v.1) B c P
      (B.shift (logp v.1)) (c.act hc g) (fun i ↦ E.auto (Spec.above g) (P i)) := by
  intro g w hw ha q q' hq hq' d hd
  let B' := B.shift (logp v.1)
  let Q i := E.auto (Spec.above g) (P i)
  have hQ : ∀ i, Q i ∈ Defined E K.field := fun i ↦ (Tint.auto_defined ..).mpr (hP i)
  have hw' : B'.m ≤ w := (B.shift_m _).trans_le hw
  rw [H.spec_hdown hc hP hu hw ha, H.spec_hdown (sel_ok_act hc g) hQ hu hw' ha]
  refine iSup_mono' fun a ↦ ⟨⟨g * a.val, sel_mem_act hc g a.property⟩, ?_⟩
  have he : colorLabel (K := K) (g * a.val) E Q = colorLabel a.val E P :=
    funext fun i ↦ Tint.vert_act g a.val (hP i)
  have hl : B.band.lower ≤ B'.band.lower :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (logp_pos _).le)
  have hd' : d ≤ logp v.1 * min B.band.lower B'.band.lower * (q'-q) := by
    rw [mul_assoc B.h, mul_div_cancel_left₀ _ B.pos.ne'] at hd
    rwa [min_eq_left hl, mul_comm (logp _)]
  have h := H.vdown_cross (b.layout K) (B := B) (B' := B') (c := ⟨K,a⟩)
    le_rfl ha ha hu 1 (by simp [B']) (colorLabel_defd hP a) β hq hq' hd'
  rw [zpow_neg, zpow_one] at h
  dsimp only [colorProbe]
  rw [he]
  exact h

lemma throughHigh_contact (hg : E.Good v.1)
    {Q : Fin b.g → Pt} (hQ : ∀ i, Q i ∈ Defined E K.field)
    (s : Fin b.g → ℝ) (j : Fin b.g) (hsj : B.h ≤ (s j)⁻¹)
    (he : ∀ i, i ≠ j → P i = Q i)
    (hb : 0 < contact E (liftWorld (.fin v)) (Q j) (P j)) :
    let α := (s j)⁻¹ * B.band.lower * contact E (liftWorld (.fin v)) (Q j) (P j)
    B.h * B.band.lower * logp v.1 ≤ α ∧
    H.ThroughHigh E v (fun i ↦ B.h * s i) α B c P B c Q := by
  let r := contact E (liftWorld (.fin v)) (Q j) (P j)
  have hr : logp v.1 ≤ r := by
    obtain ⟨n,hn⟩ := contact_unram v.lift hg hu (hQ j) (hP j)
    have hne : r = n * logp v.1 := (Tint.contact_liftWorld v (hQ j) (hP j)).trans hn
    have hn' : 0 < n :=
      Nat.cast_pos.mp (pos_of_mul_pos_left (hb.trans_eq hne) (logp_pos _).le)
    exact (le_mul_of_one_le_left (logp_pos _).le
      (show (1:ℝ) ≤ n by exact_mod_cast hn')).trans_eq hne.symm
  have hj := B.pos.trans_le hsj
  have hb₁ : B.h * s j ≤ 1 :=
    (le_div_iff₀ (inv_pos.mp hj)).mp (by rwa [one_div])
  have hb₂ : B.h * s j * logp v.1 ≤ r :=
    (mul_le_of_le_one_left (logp_pos _).le hb₁).trans hr
  refine ⟨mul_le_mul (mul_le_mul_of_nonneg_right hsj B.band.lower_pos.le) hr
    (logp_pos _).le (mul_nonneg hj.le B.band.lower_pos.le), ?_⟩
  intro w hw ha q q' _ hq' d hd
  rw [H.spec_hdown hc hP hu hw ha, H.spec_hdown hc hQ hu hw ha]
  refine iSup_mono fun a ↦ H.vdown_contact _ le_rfl ha hg
    (colorLabel_defd hP a) (colorLabel_defd hQ a) _ j
    (mul_pos B.pos (inv_pos.mp hj)) ?_ hb₂ ?_ hq' ?_
  · exact fun i hi ↦ congrArg ((Tint.mk K a).vert E) (he i hi)
  · intro g hg'
    have e : g = a := by
      rwa [Tint.colors_refl, Finset.mem_singleton] at hg'
    rw [e, contact_comm]
    exact (Tint.contact_vert_liftWorld v a (hQ j) (hP j)).ge
  · have e : (s j)⁻¹ * B.band.lower * r / B.h = (r / (B.h * s j)) * B.band.lower := by ring
    rwa [← e]

end OAI.NumberTheory.BSD.C02.Hub
