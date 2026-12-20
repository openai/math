module
public import OAI.NumberTheory.BSD.C04.E.Horizontal
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.ShaFiniteness.Green.Height
import OAI.NumberTheory.BSD.C02.Entropy.FullOps
import OAI.NumberTheory.BSD.C02.Entropy.PageOps
import OAI.NumberTheory.HeckeWeil.AR.Generation
import OAI.NumberTheory.HeckeWeil.AR.Angle

/-!
# Through-level comparison for solar images

A containment of level specializations only through the *difference* of
levels still yields containment of the solar images of the flags. We use
generation twice: both registers are bounded in each suffix by the target
flag's level there, so their join has length at most the target's.

We also give the estimate needed to project a common solar image through a
map at bounded loss.
-/

public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.CA

private lemma left_bound (f g : ℝ → ℝ) (hf : Antitone f) {D : ℝ} (hD : 0 ≤ D)
    (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D → g b - g a ≤ (b - a) * f a) :
    g D - g 0 ≤ ∫ t in (0 : ℝ)..D, f t := by
  have h := right_bound (fun t ↦ -f (D-t)) (fun t ↦ g (D-t))
    (fun _ _ h ↦ neg_le_neg (hf (sub_le_sub_left h D))) hD
    (fun a b ha hab hb ↦ by
      rw [mul_neg, neg_le, neg_sub, ← sub_sub_sub_cancel_left a b D]
      exact inc _ _ (sub_nonneg.mpr hb) (sub_le_sub_left hab D) (sub_le_self _ ha))
  rwa [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
    sub_self, sub_zero, neg_le, neg_sub] at h

variable {K : C02.NF} (A : CA K) (v : K.Pl) {f g : F A.L} {D : ℝ}

private lemma specData : IsSpec (A.spec v) :=
  A.ar.isSpec v

lemma image_len (f : F A.L) : len (A.R v f) = len f :=
  (A.arith.solar v).len f

lemma image_cap (hD : 0 ≤ D) (hf : InCap 0 D f) : InCap 0 D (A.R v f) :=
  specialize_cap (A.arith.mono v) (A.specData v) hD hf

lemma image_le_iff (hD : 0 ≤ D) (hf : InCap 0 D f) (z : A.Y v) :
    A.R v f ≤ z ↔ ∀ t, 0 ≤ t → t ≤ D → A.spec v (cut f t) t ≤ z := by
  have h := generation (A.arith.mono v) (A.specData v) hD hf (A.image_len v f).le
  exact ⟨fun he t ht htd ↦ (h.1 ⟨t, ⟨ht,htd⟩, rfl⟩).trans he,
    fun hb ↦ h.2 (by rintro _ ⟨t,ht,rfl⟩; exact hb t ht.1 ht.2)⟩

private lemma through_bound (hD : 0 ≤ D) (hf : InCap 0 D f)
    {a : ℝ} (ha : 0 ≤ a) (U : A.L)
    (h : ∀ s, a < s → s ≤ D → A.spec v (cut f s) (s-a) ≤ A.spec v U (s-a)) :
    A.R v f ≤ shift (A.spec v U (D-a)) a := by
  have q := A.specData v
  refine (A.image_le_iff v hD hf _).mpr fun s hs hsd ↦ ?_
  rcases le_or_gt s a with he|he
  · exact ((q.cap _ hs).2.trans (anchor_mono he)).trans
      (shift_mono a (q.nonneg U (D-a)))
  · refine le_sup_left.trans ((q.sup_anchor _ ha he.le).trans_le ?_)
    exact shift_mono _ ((h s he hsd).trans (q.mono_time _ (sub_le_sub_right hsd _)))

private lemma upper_len (hD : 0 ≤ D) (hg : InCap 0 D g) (z : A.Y v) (hz : InCap 0 D z)
    (h : ∀ a, 0 ≤ a → a ≤ D → z ≤ shift (A.spec v (cut g a) (D-a)) a) :
    len z ≤ len g := by
  have q := A.specData v
  rw [len_capped hD hg]
  refine le_trans ?_ (left_bound _ (fun t ↦ len (z ⊓ anchor t))
    (fun _ _ h ↦ len_mono (antitone_cut g h)) hD ?_)
  · rw [inf_eq_left.mpr hz.2, inf_eq_right.mpr hz.1, anchor_zero, len_zero_eq, sub_zero]
  intro a b ha hab hb
  have hd := sub_nonneg.mpr hab
  have hm : z ⊓ anchor b ≤ shift (A.spec v (cut g a) (b-a)) a := by
    rw [← q.inf_anchor _ hd (sub_le_sub_right hb a), shift_inf,
      shift_anchor, sub_add_cancel]
    exact inf_le_inf (h a ha (hab.trans hb)) le_rfl
  have hl := gap_mono_left hm (shift 0 a)
  rw [gap_shift, gap_eq, gap_eq, inf_eq_right.mpr (q.nonneg _ _),
    len_zero_eq, sub_zero, q.len _ hd, ← anchor, inf_assoc,
    inf_eq_right.mpr (anchor_mono hab)] at hl
  exact hl

lemma image_le_through (hD : 0 ≤ D) (hf : InCap 0 D f) (hg : InCap 0 D g)
    (h : ∀ s t, 0 < t → t < s → s ≤ D →
      A.spec v (cut f s) (s-t) ≤ A.spec v (cut g t) (s-t)) :
    A.R v f ≤ A.R v g := by
  have hg' := A.image_cap v hD hg
  have hz := (A.image_cap v hD hf).sup hg'
  refine sup_eq_right.mp (hg'.capped.tight.eq_of_len hz.capped.tight le_sup_right ?_).symm
  rw [A.image_len v g]
  refine A.upper_len v hD hg _ hz fun a ha _ ↦ sup_le (A.through_bound v hD hf ha _ ?_)
    (A.through_bound v hD hg ha _ (fun s has _ ↦ (A.specData v).mono (antitone_cut g has.le) _))
  intro s has hs
  rcases ha.eq_or_lt with rfl | ha
  · rw [hg.cut_top le_rfl]; exact (A.specData v).mono le_top _
  exact h s a ha has hs

end OAI.NumberTheory.BSD.C04.CA

namespace OAI.NumberTheory.BSD.C02.FullPages
open C04 HeckeWeil.Ent

variable {s : HeckeWeil.Ent.Scale} {K : NF} (P : FullPages s K) (v : K.Pl)
  {A B : Reg s} {f g : F (P.G.Cut A)} {D : ℝ}

lemma image_eq_through (hD : 0 ≤ D) (hf : InCap 0 D f) (hg : InCap 0 D g)
    (he : len f = len g)
    (h : ∀ s t, 0 < t → t < s → s ≤ D →
      P.spec v (s-t) (cut f s) ≤ P.spec v (s-t) (cut g t)) :
    P.R v f = P.R v g := by
  let Q := P.ca A
  refine (Q.image_cap v hD hf).capped.tight.eq_of_len (Q.image_cap v hD hg).capped.tight
    (Q.image_le_through v hD hf hg ?_) ?_
  · intro s t ht hts hs
    exact (P.loc_spec ..).symm.trans_le ((P.loc_mono (h s t ht hts hs)).trans_eq (P.loc_spec ..))
  · rw [Q.image_len, Q.image_len, he]

private lemma exists_loc_image (hD : 0 ≤ D) (hf : InCap 0 D f) :
    ∃ X : (P.L v D).Cut A, P.loc X = P.R v f := by
  refine P.exists_loc D _ ?_
  rw [max_eq_left hD]
  exact (P.ca A).image_cap v hD hf

private lemma loc_image_le (hD : 0 ≤ D) (hf : InCap 0 D f)
    {X Y : (P.L v D).Cut A} (hx : P.loc X = P.R v f)
    (h : ∀ t, 0 < t → t ≤ D → (P.ca A).spec v (cut f t) t ≤ P.loc Y) :
    X ≤ Y := by
  refine P.loc_le_loc.mp (hx.trans_le (((P.ca A).image_le_iff v hD hf _).mpr ?_))
  intro t ht htd
  rcases ht.eq_or_lt with rfl|ht
  · rw [((P.ca A).specData v).nonpos _ le_rfl, ← anchor_zero]
    exact (P.cap_loc Y).1
  exact h t ht htd

private lemma loc_image_support (hD : 0 ≤ D) (hf : InCap 0 D f)
    {X : (P.L v D).Cut A} (hx : P.loc X = P.R v f)
    (U : P.G.Cut A) (hu : ∀ t, 0 < t → t ≤ D → cut f t ≤ U) :
    X ≤ P.spec v D U := by
  have q := (P.ca A).specData v
  refine P.loc_image_le v hD hf hx fun t ht htd ↦ ?_
  rw [P.loc_spec]
  exact (q.mono (hu t ht htd) t).trans (q.mono_time _ htd)

lemma loc_image_map (hD : 0 ≤ D) (hf : InCap 0 D f)
    {f' : F (P.G.Cut B)} (hf' : InCap 0 D f')
    {X : (P.L v D).Cut A} (hx : P.loc X = P.R v f) (m : Value B A)
    (h : ∀ t, 0 < t → t ≤ D → (P.G.map m).map (cut f t) ≤ cut f' t) :
    P.loc (((P.L v D).map m).map X) ≤ P.R v f' := by
  obtain ⟨Y,hy⟩ := P.exists_loc_image v hD hf'
  refine le_trans ?_ hy.le
  rw [P.loc_le_loc, Stage.Obj.Hom.gc]
  refine P.loc_image_le v hD hf hx fun t ht htd ↦ ?_
  rw [← P.loc_spec]
  let W := P.spec v t (cut f t)
  have hcap := P.cap_loc W
  rw [max_eq_left ht.le] at hcap
  obtain ⟨Z,hz⟩ := P.exists_loc D (P.loc W)
    ⟨hcap.1, hcap.2.trans (anchor_mono (htd.trans (le_max_left ..)))⟩
  change P.loc W ≤ _
  rw [← hz, P.loc_le_loc, ← Stage.Obj.Hom.gc, ← P.loc_le_loc, P.loc_map_congr m hz]
  refine (P.loc_mono (P.spec_map_le v t m (h t ht htd))).trans ?_
  rw [P.loc_spec]
  exact ((P.ca B).image_le_iff v hD hf' _).mp hy.ge t ht.le htd

private lemma sq_le_via_meet {Y : Type*} [WBT Y] {x y : Y} (hD : 0 ≤ D)
    (hx : InCap 0 D x) (hy : InCap 0 D y) (z : Y) (hz : z ≤ x ⊓ y) :
    dist x y ^ 2 ≤ D * (len x + len y - 2 * len z) := by
  rw [← dist_inf_sup]
  have hu : x ⊔ y ≤ shift (x ⊓ y) D :=
    (sup_le hx.2 hy.2).trans (shift_mono D (by
      rw [← anchor_zero]; exact le_inf hx.1 hy.1))
  refine (dist_sq_le_of_le (inf_le_left.trans le_sup_left) hu).trans
    (mul_le_mul_of_nonneg_left ?_ hD)
  rw [← len_val x y, add_comm, two_mul, sub_add_eq_sub_sub]
  exact sub_le_sub (le_sub_iff_add_le.mpr (add_le_add_right (len_mono hz) _)) (len_mono hz)

lemma dist_image_project {f' g' : F (P.G.Cut B)}
    (hD : 0 ≤ D) (hf : InCap 0 D f) (hg : InCap 0 D g)
    (hf' : InCap 0 D f') (hg' : InCap 0 D g')
    (he : P.R v f = P.R v g)
    (hl : len f' = len f) (hl' : len g' = len f)
    (m : Value B A)
    (hmf : ∀ t, 0 < t → t ≤ D → (P.G.map m).map (cut f t) ≤ cut f' t)
    (hmg : ∀ t, 0 < t → t ≤ D → (P.G.map m).map (cut g t) ≤ cut g' t)
    (U : P.G.Cut A) (hu : ∀ t, 0 < t → t ≤ D → cut f t ≤ U)
    {b : ℝ} (hb : len (P.spec v D U ⊓ ((P.L v D).map m).ker) ≤ b) :
    dist (P.R v f') (P.R v g') ^ 2 ≤ D * (2*b) := by
  obtain ⟨X,hx⟩ := P.exists_loc_image v hD hf
  have hloss : len (X ⊓ ((P.L v D).map m).ker) ≤ b :=
    (len_mono (inf_le_inf (P.loc_image_support v hD hf hx U hu) le_rfl)).trans hb
  have hx' : len X = len f := (P.len_loc X).symm.trans
    ((congrArg len hx).trans ((P.ca A).image_len v f))
  let Q := P.ca B
  refine (sq_le_via_meet hD (Q.image_cap v hD hf') (Q.image_cap v hD hg') _
    (le_inf (P.loc_image_map v hD hf hf' hx m hmf)
      (P.loc_image_map v hD hg hg' (hx.trans he) m hmg))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [Q.image_len, Q.image_len, hl, hl', P.len_loc, Stage.Obj.Hom.len_map,
    gap_eq, hx', ← two_mul, ← mul_sub, sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left hloss (by norm_num)

end OAI.NumberTheory.BSD.C02.FullPages

namespace OAI.NumberTheory.BSD.C02.Hub
open C04 RankCircuits RankCircuits.EC Filter

/-! ## Horizontal comparison at initial width -/

variable {C : ℝ} {b : GRW} {K : NF} (H : Hub C (b.scale K) K)
    {E : Geo} {w : ℝ} {B B' : Box} {c c' : Selector} {P Q : Fin b.g → Pt}
    {s : Fin b.g → ℝ} {v : K.Pl}

private def scaledShape (E : Geo) (w : ℝ) (B : Box) (c : Selector) (P : Fin b.g → Pt)
    (s : Fin b.g → ℝ) (α : ℝ) : F (H.T (b.coord K) w).Cut :=
  dil α ((H.hdown E w B c P).flag (shapeScore B.h s))

variable (hw : B.m ≤ w) (hc : c.Ok K) (hP : ∀ i, P i ∈ Defined E K.field)
  (hs : ∀ i, 0 ≤ s i) {α : ℝ} (ha : 0 < α)

section Scaled
include hs ha

private lemma scaled_cap : InCap 0 α (H.scaledShape E w B c P s α) := by
  simpa only [scaledShape,mul_zero, mul_one] using ((H.hdown E w B c P).shape_cap B.pos hs).dil ha.le

private lemma scaled_cut {t : ℝ} (ht : 0 < t) :
    cut (H.scaledShape E w B c P s α) t =
      (H.hdown E w B c P).cut
        (profileSupport (B.h - t / α * B.h) (fun i ↦ B.h * s i)) := by
  rw [scaledShape, cut_dil ha, DownRep.cut_shape _ B.pos hs (div_pos ht ha)]

variable [CellAPI] [VDownAPI]
include hw hc hP

private lemma scaled_project [RepAPI] (q : Nat.Primes) {W} (hle : w ≤ W)
    (t) (ht : 0 < t) (_ : t ≤ α) :
    (H.rad (b.coord K) W w q).map (cut (H.scaledShape E W B c P s α) t)
      ≤ cut (H.scaledShape E w B c P s α) t := by
  rw [H.scaled_cut hs ha ht, H.scaled_cut hs ha ht, H.rad_hdown hw hc hP q hle]

variable (hc' : c'.Ok K) (hQ : ∀ i, Q i ∈ Defined E K.field)
    (hh : B'.h = B.h) (hm : B'.m = B.m) (hd : c'.deg = c.deg)
include hc' hQ hh hm hd

private lemma scaled_len {W} (hw' : B'.m ≤ W) :
    len (H.scaledShape E W B' c' Q s α) = len (H.scaledShape E w B c P s α) := by
  simp only [scaledShape,
    DownRep.shape_eq _ B'.pos hs, DownRep.shape_eq _ B.pos hs,
    len_dil ha.le, len_dil (inv_pos.mpr B'.pos).le, len_dil (inv_pos.mpr B.pos).le,
    DownRep.len_profile,
    H.len_hdown hw hc hP, H.len_hdown hw' hc' hQ]
  rw [hh,hm,hd]

private lemma scaled_compare
    (h : H.ThroughHigh E v (fun i ↦ B.h * s i) α B c P B' c' Q)
    (hactive : B.h * logp v.1 ≤ w) :
    H.R v (H.scaledShape E w B c P s α) =
      H.R v (H.scaledShape E w B' c' Q s α) := by
  refine H.image_eq_through v ha.le (H.scaled_cap hs ha) (H.scaled_cap hs ha)
    (H.scaled_len hw hc hP hs ha hc' hQ hh hm hd (hm.trans_le hw)).symm ?_
  intro t u hu hut _
  rw [H.scaled_cut hs ha (hu.trans hut), H.scaled_cut hs ha hu]
  have hβ : (fun i ↦ B'.h * s i) = (fun i ↦ B.h * s i) := by rw [hh]
  have hq : B'.h - u / α * B'.h = B.h - u / α * B.h := by rw [hh]
  rw [hβ,hq]
  have hs' {x : ℝ} (hx : 0 < x) : B.h - x / α * B.h ≤ B.h :=
    sub_le_self _ (mul_nonneg (div_pos hx ha).le B.pos.le)
  refine h w hw hactive _ _ (hs' (hu.trans hut)) (hs' hu) _ ?_
  apply le_of_eq
  field_simp [ha.ne', B.pos.ne']
  ring

private lemma scaled_descend [RepAPI]
    (h : H.ThroughHigh E v (fun i ↦ B.h * s i) α B c P B' c' Q)
    {W} (hle : w ≤ W) (hactive : B.h * logp v.1 ≤ W)
    (q : Nat.Primes) {r : ℝ}
    (hr : len (H.spec v α (H.box (b.coord K) W B) ⊓
      (H.radL v α (b.coord K) W w q).ker) ≤ r) :
    dist (H.R v (H.scaledShape E w B c P s α))
      (H.R v (H.scaledShape E w B' c' Q s α)) ^ 2 ≤ α * (2*r) := by
  have ht := hw.trans hle
  let X := b.coord K
  let m := (Tbl.radix X ℂ q (W-w)).write K W w
  refine H.dist_image_project v ha.le (H.scaled_cap hs ha) (H.scaled_cap hs ha)
    (H.scaled_cap hs ha) (H.scaled_cap hs ha)
    (H.scaled_compare ht hc hP hs ha hc' hQ hh hm hd h hactive)
    (H.scaled_len ht hc hP hs ha hc hP rfl rfl rfl hw)
    (H.scaled_len ht hc hP hs ha hc' hQ hh hm hd (hm.trans_le hw))
    m (H.scaled_project hw hc hP hs ha q hle)
    (H.scaled_project (hm.trans_le hw) hc' hQ hs ha q hle)
    (H.box X W B) ?_ hr
  intro t ht' _
  rw [H.scaled_cut hs ha ht']
  exact H.hdown_le_box ht hc hP _

end Scaled

variable [CellAPI] [VDownAPI] [RepAPI]
include hc hP hs

private lemma eventually_compare (hm : B.m ≤ b.W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : K.Pl in cofinite, E.Good v.1 ∧ Unram K v.1 ∧
      ∀ (B' : Box) (c' : Selector) (Q : Fin b.g → Pt),
        c'.Ok K → (∀ i, Q i ∈ Defined E K.field) →
        B'.h = B.h → B'.m = B.m → c'.deg = c.deg →
        ∀ α, B.h * B.band.lower * logp v.1 ≤ α →
        H.ThroughHigh E v (fun i ↦ B.h * s i) α B c P B' c' Q →
        dist (H.firstTape.R v (dil α ((H.probes E).shape B c P s)))
          (H.firstTape.R v (dil α ((H.probes E).shape B' c' Q s))) ≤ α * ε := by
  obtain ⟨q,hq⟩ := (cofinite_unram K).exists
  obtain ⟨r,hr⟩ := H.rad_kernel_bound (b.coord K) hm q hq
  have hb := mul_pos B.pos B.band.lower_pos
  have hl : Tendsto (fun p ↦ B.h * B.band.lower * logp p) cofinite atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (by rw [← Nat.cofinite_eq_atTop]; exact Subtype.val_injective.tendsto_cofinite))).const_mul_atTop hb
  apply (cofinite_finPlace _).mpr
  filter_upwards [cofinite_good E, cofinite_unram K, eventually_cofinite_ne q,
    hl.eventually (eventually_ge_atTop (2*r / ε^2))] with p hg hu ne hbound σ
  refine ⟨hg,hu,?_⟩
  intro B' c' Q hc' hQ hh hm' hd α hα h
  have ha := (mul_pos hb (logp_pos _)).trans_le hα
  let W := max (b.W : ℝ) (max (B.h * logp p) (B.h * logp q))
  have hle : (b.W : ℝ) ≤ W := le_max_left ..
  refine le_of_sq_le_sq ((H.scaled_descend hm hc hP hs ha hc' hQ hh hm' hd h hle
    ((le_max_left ..).trans (le_max_right ..)) q
    (hr W hle ((le_max_right ..).trans (le_max_right ..)) _ ne _)).trans ?_)
    (mul_pos ha hε).le
  rw [mul_pow, sq α, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (pow_pos hε _)).mp (hbound.trans hα)) ha.le

lemma probe_cross (hm : B.m ≤ b.W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : K.Pl in cofinite,
      let α := B.h * B.band.lower * logp v.1
      let g := (frobeniusAt v.2)⁻¹
      let Q := fun i ↦ E.auto (Spec.above g) (P i)
      dist (H.firstTape.R v (dil α ((H.probes E).shape B c P s)))
        (H.firstTape.R v (dil α ((H.probes E).shape (B.shift (logp v.1))
          (c.act hc g) Q s))) ≤ α * ε := by
  filter_upwards [H.eventually_compare hc hP hs hm hε] with v hv
  intro α g Q
  exact hv.2.2 (B.shift (logp v.1)) _ Q (sel_ok_act hc g) (fun i ↦ (Tint.auto_defined ..).mpr (hP i))
    rfl (B.shift_m _) (sel_deg_act hc g) α le_rfl (H.throughHigh_cross hc hP hv.2.1 _)

lemma probe_change_pt (hm : B.m ≤ b.W)
    (j : Fin b.g) (hsj : B.h ≤ (s j)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : K.Pl in cofinite, ∀ Q : Fin b.g → Pt, (∀ i, Q i ∈ Defined E K.field) →
      (∀ i, i ≠ j → P i = Q i) →
      0 < contact E (liftWorld (.fin v)) (Q j) (P j) →
      let α := (s j)⁻¹ * B.band.lower * contact E (liftWorld (.fin v)) (Q j) (P j)
      dist (H.firstTape.R v (dil α ((H.probes E).shape B c P s)))
        (H.firstTape.R v (dil α ((H.probes E).shape B c Q s))) ≤ α * ε := by
  filter_upwards [H.eventually_compare hc hP hs hm hε] with v hv Q hQ he hb α
  obtain ⟨ha,h⟩ := H.throughHigh_contact hc hP hv.2.1 hv.1 hQ s j hsj he hb
  exact hv.2.2 B c Q hc hQ rfl rfl rfl α ha h

end OAI.NumberTheory.BSD.C02.Hub
