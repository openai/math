module

public import OAI.NumberTheory.BSD.C04.Cells.API
public import OAI.NumberTheory.BSD.C04.Cells.OutDim
import OAI.NumberTheory.BSD.C04.Cells.MinorNF
import OAI.NumberTheory.BSD.C04.Cells.Minor
import OAI.NumberTheory.BSD.C04.Cells.Basic
import OAI.NumberTheory.BSD.C04.Cells.Loss
import OAI.NumberTheory.BSD.C02.Tape.HubOps
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.RankCircuits.Place.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter Matrix ShaFiniteness ShaFiniteness.Stage.Obj HeckeWeil.AR RankCircuits
open scoped Classical Topology

namespace Rank

variable {s : Scale} {K : NF} {X Y Z : Coord s} {r : ℝ}

abbrev dim (a : Tbl X Y ℂ) := Y.outDim fun n x => a n *ᵥ x = 0

/-! ## Lift minor estimates to tables -/

abbrev ι (K : NF) : K →+* ℂ := K.field.val.toRingHom

def lift (K : NF) (x : ℂ) : K := if h : x ∈ K.field then ⟨x,h⟩ else 0

lemma of_lift {x : ℂ} (hx : x ∈ K.field) : ι K (lift K x) = x := by
  rw [lift, dite_eq_left hx]; rfl

lemma ge_minor {k : Type} [Field k] {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n k) {z : ℕ} {i : Fin z → m} {j : Fin z → n}
    (h : (A.submatrix i j).det ≠ 0) : z ≤ A.rank := by
  have t := A.rank_submatrix_le i j
  rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)),
    Fintype.card_fin] at t

lemma rank_coe {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K) :
    (A.map (ι K)).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨i,j,h⟩ := C04.Minor.exists_minor (A.map (ι K))
    refine ge_minor A (i := i) (j := j) ?_
    rw [← map_ne_zero (ι K), (ι K).map_det]
    exact h
  · obtain ⟨i,j,h⟩ := C04.Minor.exists_minor A
    refine ge_minor _ (i := i) (j := j) ?_
    rw [← map_ne_zero (ι K), (ι K).map_det] at h
    exact h

variable {a : Tbl X Y ℂ}

lemma lift_price (hp : a.Price K r) :
    ∃ A : Tbl X Y K, ∀ᶠ n in divF,
      (A n).map (ι K) = a n ∧
      (∀ (v : K.Pl) i j, ‖v.2 (A n i j)‖ ≤ 1) ∧
      (∀ (σ : Arch K) i j, ‖σ (A n i j)‖ ≤ Real.exp ((r+1)*n)) := by
  refine ⟨fun n => (a n).map (lift K), ?_⟩
  filter_upwards [hp.intg.based, hp.intg.isIntegral, hp.bound 1 one_pos] with n hb hi hr
  refine ⟨?_, fun v i j => ?_, fun σ i j => ?_⟩
  · ext i j; exact of_lift (hb i j)
  · rw [← NF.Pl.lift_coe]
    change ‖v.lift (ι K (lift K _))‖ ≤ _
    rw [of_lift (hb i j)]
    exact finEmb_norm_le_one v.lift.toRingHom ⟨_,hi i j⟩
  · have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    obtain ⟨g,hg⟩ := EC.extend_pair (ι K) σ
    rw [Matrix.map_apply, ← hg, of_lift (hb i j)]
    exact hr i j g

lemma local_cast {v : K.Pl} {A : Tbl X Y K}
    (h : ∀ᶠ n in divF, ∀ i j, ‖v.2 (A n i j)‖ ≤ 1) :
    Tbl.Local v (fun n => (A n).map (ι K)) :=
  ⟨.of_forall (fun n i j => (A n i j).2),
    h.mono fun n hn i j => (congrArg norm (v.lift_coe (A n i j))).le.trans (hn i j)⟩

lemma evChoose {Y : ℕ+ → Type} [∀ n, Nonempty (Y n)]
    {P : ∀ n, Y n → Prop} (h : ∀ᶠ n in divF, ∃ y, P n y) :
    ∃ f : ∀ n, Y n, ∀ᶠ n in divF, P n (f n) :=
  ⟨fun n => Classical.epsilon (P n), h.mono fun _ hn => Classical.epsilon_spec hn⟩

@[implicit_reducible] def coord (Y : Coord s) (k : ℕ+ → ℕ)
    (h : ∀ᶠ n in divF, k n ≤ Fintype.card (Y n)) : Coord s where
  ix n := Fin (k n)
  bound := by
    simp only [Fintype.card_fin]
    refine Asymptotics.IsBigO.trans ?_ Y.bound
    exact Asymptotics.isBigO_iff.mpr ⟨1, h.mono fun n hn => by simpa using hn⟩

lemma tendsto_coord (Y : Coord s) (k : ℕ+ → ℕ)
    (h : ∀ᶠ n in divF, k n ≤ Fintype.card (Y n)) :
    Tendsto (fun n => (k n : ℝ)/ s.M n) divF (𝓝 (coord Y k h).mult) := by
  simpa only [coord, Fintype.card_fin] using (coord Y k h).tendsto_mult

lemma factor (hp : a.Price K r) (v : K.Pl) :
    ∃ (Z : Coord s) (b : Tbl X Z ℂ) (c : Tbl Z Y ℂ),
      Z.mult = dim a ∧ b.Local v ∧ c.Local v ∧
      ∀ᶠ n in divF, b.mul c n = a n := by
  obtain ⟨A,hA⟩ := lift_price hp
  obtain ⟨b,hb⟩ := evChoose (hA.mono fun n hn =>
    C04.Minor.factor_fin (A n) v (hn.2.1 v))
  obtain ⟨c,hc⟩ := evChoose hb
  let k := fun n => (A n).rank
  let Z := coord Y k (.of_forall fun _ => rank_le_card_width _)
  refine ⟨Z, fun n => (b n).map (ι K), fun n => (c n).map (ι K), ?_,
    local_cast (hc.mono fun _ hn => hn.2.1), local_cast (hc.mono fun _ hn => hn.2.2), ?_⟩
  · refine tendsto_nhds_unique (tendsto_coord Y k _) ((Y.tendsto_outDim_rank a).congr'
      (hA.mono fun n hn => ?_))
    rw [← hn.1, rank_coe]
  · filter_upwards [hc,hA] with n hn hn'
    change (b n).map (ι K) * (c n).map (ι K) = _
    rw [← Matrix.map_mul, hn.1, hn'.1]

open Real

lemma neg_log_radix (v : K.Pl) (t : ℝ) (n : ℕ+) :
    -log ‖v.2 ((Modulus.radix v.1 t).val n)‖ =
      log ((Modulus.radix v.1 t).val n) := by
  rw [map_natCast, Modulus.radix_val, Nat.cast_pow, norm_pow, cp_norm_p,
    log_pow, log_inv, Nat.cast_pow, log_pow, mul_neg, neg_neg]

lemma map_scalar {z : ℕ} (m : ℕ) :
    ((m : K) • (1 : Matrix (Fin z) (Fin z) K)).map (ι K) =
      diagonal (fun _ => (m : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [one_apply, h]

lemma arith {m n a b ℓ d r : ℝ} (hm : 0 < m) (hn : 0 < n)
    (h : (a-b)*ℓ ≤ d * (a * (1*n + (r+1)*n))) :
    (a/m - b/m)*(ℓ/n) ≤ d * (a/m) * (r+2) := by
  rw [← sub_div, div_mul_div_comm, div_le_iff₀ (mul_pos hm hn)]
  refine h.trans_eq ?_
  field_simp
  ring

lemma thin (hp : a.Price K r) (v : K.Pl) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (Z : Coord s) (b : Tbl Z X ℂ) (c : Tbl Y Z ℂ),
      (dim a - Z.mult) * t ≤ K.deg * dim a * (r+2) ∧
      b.Local v ∧ c.Local v ∧
      ∀ᶠ n in divF, (b.mul a).mul c n = Tbl.radix Z ℂ v.1 t n := by
  obtain ⟨A,hA⟩ := lift_price hp
  let M := Modulus.radix v.1 t
  obtain ⟨k,hk⟩ := evChoose ((hA.and (Y.eventually_card one_pos)).mono fun n hn =>
    C04.Minor.thin_fin (A n) v _ _
      ((Nat.cast_le.mpr (rank_le_card_width _)).trans hn.2)
      hn.1.2.1 hn.1.2.2 (M.val n))
  obtain ⟨b,hb⟩ := evChoose (hk.mono fun _ hn => hn.2.2)
  obtain ⟨c,hc⟩ := evChoose hb

  let Z := coord Y k (hk.mono fun _ hn => hn.1.trans (rank_le_card_width _))
  refine ⟨Z, fun n => (b n).map (ι K), fun n => (c n).map (ι K), ?_,
    local_cast (hc.mono fun _ hn => hn.2.1), local_cast (hc.mono fun _ hn => hn.2.2), ?_⟩
  · have wm : M.w = t := max_eq_left ht
    have hd := Y.tendsto_outDim_rank a
    rw [← wm]
    refine le_of_tendsto_of_tendsto
      ((hd.sub (tendsto_coord Y k _)).mul M.tendsto)
      ((hd.const_mul _).mul_const _) ?_
    filter_upwards [hA,hk] with n hn hn'
    rw [← hn.1, rank_coe, ← neg_log_radix v t n]
    exact arith (by positivity) (by positivity) hn'.2.1
  · filter_upwards [hA,hc] with n hn hn'
    let : DecidableEq (Z n) := show DecidableEq (Fin (k n)) from inferInstance
    rw [Tbl.radix_apply]
    change (b n).map (ι K) * a n * (c n).map (ι K) = _
    rw [← hn.1, ← Matrix.map_mul, ← Matrix.map_mul, hn'.1, map_scalar]
    rfl

/-! ## Images of a slot for a K-color -/

variable {C : ℝ} (H : Hub C s K) {v : K.Pl} {B : Box} {g : K.Gal}
  {d : ℝ} {k : ℕ}

abbrev localLen (v : K.Pl) (B : Box) (g : K.Gal)
    (d : ℝ) (k : ℕ) (a : Tbl X Y ℂ) :=
  len ((H.onD v d k a).map (H.slot v d k X B {g}))

lemma imageMul {b : Tbl Y Z ℂ} (ha : a.Local (v.twist g)) (hb : b.Local (v.twist g))
    (he : Enough v.1 k B d) :
    localLen H v B g d k (a.mul b) ≤ localLen H v B g d k a ∧
    localLen H v B g d k (a.mul b) ≤ localLen H v B g d k b := by
  have h : (H.onD v d k (a.mul b)).map (H.slot v d k X B {g}) ≤
      (H.onD v d k b).map ((H.onD v d k a).map (H.slot v d k X B {g})) := by
    have ha' : a.DefinedAt v {g} := by simpa [Tbl.DefinedAt]
    have hb' : b.DefinedAt v {g} := by simpa [Tbl.DefinedAt]
    rw [← Hom.comp_map]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(H.onD_mul_slot he ha' hb' hx).symm⟩
  exact ⟨(len_mono h).trans (Hom.len_map_le ..),
    len_mono (h.trans (Hom.map_mono _ (H.maps_slot _ _ he)))⟩

lemma locCongr {a' : Tbl X Y ℂ} (h : ∀ᶠ n in divF, a n = a' n) :
    localLen H v B g d k a = localLen H v B g d k a' := by
  rw [localLen, localLen, H.onD_congr v d k h]

lemma locUpper (g : K.Gal) (he : Enough v.1 k B d) (hp : a.Price K r) :
    localLen H v B g d k a ≤ max d 0 * (dim a * B.m) := by
  obtain ⟨Z,b,c,hZ,hb,hc,h⟩ := factor hp (v.twist g)
  rw [← locCongr H h]
  refine (imageMul H hb hc he).2.trans ((Hom.len_map_le ..).trans ?_)
  rw [H.len_slot Z _ he, hZ, Finset.card_singleton, Nat.cast_one, mul_one]

lemma locRadix (g : K.Gal) (he : Enough v.1 k B d) (X : Coord s)
    {t : ℝ} (ht : 0 ≤ t)
    (hd : (t + B.h * logp v.1) * B.band.upper < d) :
    localLen H v B g d k (Tbl.radix X ℂ v.1 t) =
      max d 0 * (X.mult * B.m) - X.mult * B.M * t := by
  rw [localLen, Hom.len_map, gap_eq, H.len_slot_radix_loss X _ he ht hd,
    H.len_slot X _ he, Finset.card_singleton, Nat.cast_one, mul_one]

variable {w w' : ℝ}

lemma spec_len (g : K.Gal) (hp : a.Price K (w - w'))
    (ha : B.h * logp v.1 ≤ w') (he : Enough v.1 k B d) :
    len ((H.actL v d w w' a).map (H.spec v d (H.cell X w B ⟨K,g⟩))) =
      localLen H v B g d k a := by
  rw [← H.send_slot_eq_aux X le_rfl he (ha.trans (sub_nonneg.mp hp.nonneg)),
    Tint.colors_refl, ← Hom.comp_map, ← H.send_comp_onD v d k hp, Hom.comp_map]
  exact Hom.len_map_eq_of_le (H.len_send_inj Y _ he ha) (H.maps_slot _ _ he)

lemma actLower (g : K.Gal) (hp : a.Price K (w - w'))
    (ha : B.h * logp v.1 ≤ w') {t : ℝ} (ht : 0 ≤ t) :
    (dim a * B.m - len ((H.act w w' a).map (H.cell X w B ⟨K,g⟩))) * t ≤
      K.deg * dim a * (w-w'+2) * B.m := by
  obtain ⟨Z,b,c,hZ,hb,hc,h⟩ := thin hp (v.twist g) ht
  have ha' := hp.intg.localAt (v.twist g)
  suffices Z.mult * B.m ≤ len ((H.act w w' a).map (H.cell X w B ⟨K,g⟩)) by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hZ B.m_pos.le)
    rw [mul_right_comm _ t B.m, sub_mul (dim a)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left this _) ht
  refine H.reflect_len_map_lower v _ _ (Z.mult * B.M * t) ?_

  filter_upwards [eventually_gt_atTop ((t + B.h * logp v.1) * B.band.upper),
    eventually_ge_atTop 0] with d hd hd'
  obtain ⟨k,he⟩ := (eventually_enough v.1 B d).exists
  rw [← sub_le_iff_le_add]
  change d * _ - _ ≤ len ((H.actL v d w w' a).map _)
  have hrad := locRadix H g he Z ht hd
  rw [max_eq_left hd'] at hrad
  rw [← hrad, spec_len H g hp ha he]
  exact (locCongr H h).ge.trans
    ((imageMul H (hb.mul ha') hc he).1.trans (imageMul H hb ha' he).2)

lemma flat {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → (a-b)*t ≤ c) : a ≤ b := by
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (c / (a-b)))).exists
  exact (h t ht.le).not_gt ((div_lt_iff₀' (sub_pos.mpr hn)).mp ht')

lemma actActive (g : K.Gal) (hp : a.Price K (w - w'))
    (ha : B.h * logp v.1 ≤ w') :
    len ((H.act w w' a).map (H.cell X w B ⟨K,g⟩)) = dim a * B.m := by
  apply le_antisymm _ (flat fun _ ht => actLower H g hp ha ht)
  refine H.reflect_len_map_upper v _ (H.cell_finite X _ _ le_rfl) ?_
  filter_upwards [eventually_ge_atTop 0] with d hd
  obtain ⟨k,he⟩ := (eventually_enough v.1 B d).exists
  exact (spec_len H g hp ha he).le.trans
    ((locUpper H g he hp).trans_eq (by rw [max_eq_left hd]))

variable [CellAPI]

lemma actColor (g : K.Gal) (hp : a.Price K (w - w')) (hw : B.m ≤ w') :
    len ((H.act w w' a).map (H.cell X w B ⟨K,g⟩)) = dim a * B.m := by
  let v : K.Pl := ⟨cellTwo, Classical.ofNonempty⟩
  let u' := max w' (B.h * logp v.1)
  let u := w - w' + u'
  have hu' : w' ≤ u' := le_max_left ..
  have hu : w ≤ u := sub_add_cancel w w' ▸ add_le_add_right hu' (w-w')
  have hp' : a.Price K (u - u') := by simpa [u]
  have hpI := (Tbl.price_ident K Y).mono (sub_nonneg.mpr hu')
  have he : (H.act w w' a).comp (H.act u w (Tbl.ident X ℂ)) =
      (H.act u' w' (Tbl.ident Y ℂ)).comp (H.act u u' a) := by
    rw [← H.act_mul u (Tbl.price_ident _ _).intg hp,
      ← H.act_mul u hp'.intg hpI, Tbl.ident_mul, Tbl.mul_ident]
  rw [← H.cell_ident_aux X B le_rfl hu, ← Hom.comp_map, he, Hom.comp_map,
    ← actActive H (v := v) g hp' (le_max_right ..)]
  refine Hom.len_map_eq_of_le ?_ (H.cell_map_aux B le_rfl hp')
  rw [H.cell_ident_aux Y B le_rfl hu', H.len_cell Y le_rfl hw,
    H.len_cell Y le_rfl (hw.trans hu')]

lemma actTint {c : Tint} (hc : c.F ≤ K) (hp : a.Price K (w - w')) (hw : B.m ≤ w') :
    len ((H.act w w' a).map (H.cell X w B c)) =
      (K.deg : ℝ) / c.F.deg * B.m * dim a := by
  have hindep : iSupIndep (fun g : c.colors hc =>
      (H.act w w' a).map (H.cell X w B ⟨K,g⟩)) :=
    ((H.color_indep Y le_rfl hw).comp Subtype.val_injective).mono
      fun _ => H.cell_map_aux B le_rfl hp
  rw [H.cell_split X w B hc le_rfl, iSup_subtype', (H.act w w' a).gc.l_iSup, hindep.len_iSup]
  simp only [actColor H _ hp hw, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, Tint.card_colors]
  ring

omit [CellAPI] in
lemma columns (K : NF) (a : Tbl X Y ℂ) :
    ∃ (Z : Coord s) (b : Tbl Y Z ℂ),
      Z.mult = dim a ∧ b.Price K 0 ∧ dim (a.mul b) = dim a := by
  choose i j h using fun n => C04.Minor.exists_minor (a n)
  let Z := coord Y (fun n => (a n).rank) (.of_forall fun _ => rank_le_card_width _)
  refine ⟨Z, (Tbl.ident Y ℂ).submatrix (fun _ => id) j,
    tendsto_nhds_unique (tendsto_coord ..) (Y.tendsto_outDim_rank a),
    (Tbl.price_ident K Y).submatrix _ _, ?_⟩
  refine tendsto_nhds_unique (Z.tendsto_outDim_rank _)
    ((Y.tendsto_outDim_rank a).congr (fun n => ?_))
  have hr : ((a n).submatrix id (j n)).rank = (a n).rank :=
    (rank_submatrix_le ..).antisymm (ge_minor _ (i := i n) (j := id) (h n))
  rw [Tbl.mul_apply, Tbl.submatrix_apply, Tbl.ident_apply]
  erw [Matrix.mul_submatrix_one (Equiv.refl _)]
  rw [← hr]
  rfl

public lemma image_inf {c : Tint} (hc : c.F ≤ K)
    (hp : a.Price K (w - w')) (hw : B.m ≤ w') {T : Box} (ht : T ≤ B) :
    (H.act w w' a).map (H.cell X w T c) =
      (H.act w w' a).map (H.cell X w B c) ⊓ H.cell Y w' T c := by
  refine eq_of_len (le_inf (Hom.map_mono _ (H.cell_mono X w hc ht)) (H.cell_map_aux T hc hp)) ?_
  obtain ⟨Z,b,hZ,hb,hd⟩ := columns K a
  have hp' := hp.mul hb
  rw [add_zero] at hp'
  rw [← sub_self w'] at hb
  have hl : len ((H.act w' w' b).map ((H.act w w' a).map (H.cell X w B c))) =
      len ((H.act w w' a).map (H.cell X w B c)) := by
    rw [← Hom.comp_map, ← H.act_mul w hp.intg hb, actTint H hc hp' hw, actTint H hc hp hw, hd]
  rw [← Hom.len_map_eq_of_le hl inf_le_left]
  refine (len_mono ((Hom.map_mono _ inf_le_right).trans (H.cell_map_aux T hc hb))).trans ?_
  have hw' := (Box.m_mono ht).trans hw
  rw [H.len_cell Z hc hw', actTint H hc hp hw', Coord.mass, Coord.vol, hZ]
  exact le_of_eq (by ring)

end Rank

/-! ## Constant row spaces -/

variable {C : ℝ} {s : Scale} {K : NF} {H : Hub C s K}
  {X Y Z : Coord s} {B T : Box} {c c' : Tint} {w w' : ℝ}
  {U V : (H.T X w).Cut} {P Q : Ann X}

lemma enlarge (H : Hub C s K) (B : Box) (hc : c.F ≤ K)
    {a : Tbl Y X ℂ} {u v : ℝ} (hp : a.Price K (u-w)) (hw : u ≤ v) :
    (H.act u w a).map (H.cell Y u B c) =
      (H.act v w a).map (H.cell Y v B c) := by
  rw [← H.cell_ident_aux Y B hc hw, ← Hom.comp_map,
    ← H.act_mul v (Tbl.price_ident K Y).intg hp, Tbl.ident_mul]

lemma post (H : Hub C s K) (B : Box) (hc : c.F ≤ K)
    {a : Tbl Z Y ℂ} {b : Tbl Y X ℂ} {u : ℝ}
    (ha : a.Price K 0) (hb : b.Price K (u-w)) :
    (H.act u w (a.mul b)).map (H.cell Z u B c) ≤
      (H.act u w b).map (H.cell Y u B c) := by
  rw [H.act_mul u ha.intg hb, Hom.comp_map]
  exact Hom.map_mono _ (H.cell_map_aux B hc (by simpa using ha))

lemma stack (H : Hub C s K) (B : Box) (hc : c.F ≤ K)
    {a : Tbl Y X ℂ} {b : Tbl Z X ℂ} {u : ℝ}
    (ha : a.Price K (u-w)) (hb : b.Price K (u-w)) :
    (H.act u w a).map (H.cell Y u B c) ⊔
      (H.act u w b).map (H.cell Z u B c) =
      (H.act u w (a.fromRows b)).map (H.cell (Y.sum Z) u B c) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · simpa using H.post B hc (Tbl.price_inl K Y Z) (ha.fromRows hb)
  · simpa using H.post B hc (Tbl.price_inr K Y Z) (ha.fromRows hb)
  · have h : (Tbl.fst Y Z ℂ).mul a + (Tbl.snd Y Z ℂ).mul b = a.fromRows b := by
      rw [← Tbl.fromCols_mul_fromRows, Tbl.fromCols_ident, Tbl.ident_mul]
    rw [← h, H.act_add u w ((Tbl.price_fst K Y Z).intg.mul ha.intg)
      ((Tbl.price_snd K Y Z).intg.mul hb.intg)]
    exact Hom.add_map_le
      ((H.post B hc (Tbl.price_fst K Y Z) ha).trans le_sup_left)
      ((H.post B hc (Tbl.price_snd K Y Z) hb).trans le_sup_right)

lemma elim_zero {ι κ : Type} (f : ι → ℂ) (g : κ → ℂ) :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  refine ⟨fun h => ⟨funext fun i => congrFun h (.inl i),
    funext fun i => congrFun h (.inr i)⟩, ?_⟩
  rintro ⟨rfl,rfl⟩
  funext i; cases i <;> rfl

namespace Rows
public section

lemma cell (H : Hub C s K) (X : Coord s) (w : ℝ) (B : Box) (c : Tint) :
    H.Rows B c (H.cell X w B c) (fun _ x => x = 0) :=
  ⟨X,w,Tbl.ident X ℂ, by simpa using Tbl.price_ident K X,
    by simp [H.act_ident], by simp⟩

lemma bot (H : Hub C s K) (X : Coord s) (w : ℝ) (B : Box) (c : Tint) :
    H.Rows B c (⊥ : (H.T X w).Cut) (fun _ _ => True) :=
  ⟨X,w,0, by simpa using Tbl.price_zero K X X,
    by simp [H.act_zero], by simp⟩

lemma le_cell (r : H.Rows B c U P) (hc : c.F ≤ K) : U ≤ H.cell X w B c := by
  obtain ⟨_,_,_,ha,rfl,-⟩ := r
  exact H.cell_map_aux B hc ha

lemma shift (r : H.Rows B c U P) (T : Box) (c' : Tint) :
    ∃ V : (H.T X w).Cut, H.Rows T c' V P := by
  obtain ⟨Y,u,a,ha,-,h⟩ := r
  exact ⟨_,Y,u,a,ha,rfl,h⟩

lemma congr (r : H.Rows B c U P) (h : ∀ᶠ n in divF, ∀ x, P n x ↔ Q n x) :
    H.Rows B c U Q := by
  obtain ⟨Y,u,a,ha,hU,hP⟩ := r
  exact ⟨Y,u,a,ha,hU,(h.and hP).mono fun _ hh x => (hh.1 x).symm.trans (hh.2 x)⟩

lemma sup (r : H.Rows B c U P) (r' : H.Rows B c V Q) (hc : c.F ≤ K) :
    H.Rows B c (U ⊔ V) (fun n x => P n x ∧ Q n x) := by
  obtain ⟨Y,u,a,ha,rfl,hP⟩ := r
  obtain ⟨Z,v,b,hb,rfl,hQ⟩ := r'
  have ha' := ha.mono (sub_le_sub_right (le_max_left u v) w)
  have hb' := hb.mono (sub_le_sub_right (le_max_right u v) w)
  rw [H.enlarge B hc ha (le_max_left u v), H.enlarge B hc hb (le_max_right u v)]
  refine ⟨_,_,_,ha'.fromRows hb', H.stack B hc ha' hb', (hP.and hQ).mono fun n h x => ?_⟩
  dsimp only
  rw [h.1 x, h.2 x, Tbl.fromRows_apply, Matrix.fromRows_mulVec, elim_zero]

lemma map (r : H.Rows B c U P)
    {b : Tbl X Z ℂ} (hb : b.Price K (w-w')) :
    H.Rows B c ((H.act w w' b).map U) (fun n x => P n (b n *ᵥ x)) := by
  obtain ⟨Y,u,a,ha,rfl,hP⟩ := r
  rw [← Hom.comp_map, ← H.act_mul u ha.intg hb]
  exact ⟨Y,u,a.mul b, by simpa using ha.mul hb, rfl,
    hP.mono fun n hn x => by dsimp only; rw [hn _, Tbl.mul_apply, mulVec_mulVec]⟩

lemma rad (r : H.Rows B c U P) (p : Nat.Primes) (hw : w' ≤ w) :
    H.Rows B c ((H.rad X w w' p).map U) P := by
  refine (r.map (Tbl.price_radix K X p (sub_nonneg.mpr hw))).congr ?_
  obtain ⟨Y,u,a,-,-,hP⟩ := r
  refine hP.mono fun n hn x => ?_
  let z : ℂ := (Modulus.radix p (w-w')).val n
  have hz : z ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hx : Tbl.radix X ℂ p (w-w') n *ᵥ x = z • x := by
    rw [Tbl.radix_apply]
    ext i
    rw [mulVec_diagonal]
    rfl
  rw [hx, hn _, hn x, mulVec_smul, smul_eq_zero, or_iff_right hz]

variable [CellAPI]

lemma length (r : H.Rows B c U P) (hc : c.F ≤ K) (hw : B.m ≤ w) :
    len U = (K.deg : ℝ) / c.F.deg * B.m * X.outDim P := by
  obtain ⟨Y,u,a,ha,rfl,hP⟩ := r
  rw [X.outDim_congr hP]
  exact Rank.actTint H hc ha hw

lemma restrict (r : H.Rows B c U P) (hc : c.F ≤ K) (hw : B.m ≤ w)
    (ht : T ≤ B) :
    H.Rows T c (U ⊓ H.cell X w T c) P := by
  obtain ⟨Y,u,a,ha,rfl,hP⟩ := r
  exact ⟨Y,u,a,ha,(Rank.image_inf H hc ha hw ht).symm,hP⟩

lemma le (r : H.Rows B c U P) (r' : H.Rows B c V Q)
    (hc : c.F ≤ K) (hw : B.m ≤ w)
    (h : ∀ᶠ n in divF, ∀ x, Q n x → P n x) : U ≤ V := by
  have rr : H.Rows B c (U ⊔ V) Q :=
    (r.sup r' hc).congr (h.mono fun _ hn x => and_iff_right_of_imp (hn x))
  exact sup_eq_right.mp (eq_of_len_eq le_sup_right
    ((r'.length hc hw).trans (rr.length hc hw).symm)).symm

lemma eq (r : H.Rows B c U P) (r' : H.Rows B c V P)
    (hc : c.F ≤ K) (hw : B.m ≤ w) : U = V :=
  (r.le r' hc hw (.of_forall fun _ _ => id)).antisymm
    (r'.le r hc hw (.of_forall fun _ _ => id))

lemma le_of (r : H.Rows T c U P) (r' : H.Rows B c' V Q)
    (hc : c.F ≤ K) (hc' : c'.F ≤ K) (hw : T.m ≤ w)
    (ht : T ≤ B) (hs : c.colors hc ⊆ c'.colors hc')
    (h : ∀ᶠ n in divF, ∀ x, Q n x → P n x) : U ≤ V := by
  obtain ⟨Y,u,a,ha,rfl,hQ⟩ := r'
  exact (r.le ⟨Y,u,a,ha,rfl,hQ⟩ hc hw h).trans
    (Hom.map_mono _ (H.cell_mono' Y u hc hc' ht hs))

end
end Rows
end OAI.NumberTheory.BSD.C02.Hub
