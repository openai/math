module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.RealImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Net.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.Probe.Stone.Privacy

open RAb P3.Zoom P3.Vol

variable {P : Probe.{0}} {B : P.Stone} (S q : B.Privacy)

/-! ## The cubical ball filtration on integer labels -/

section

def cub : Net (q.W ℤ) where
  cut r := S.ibox q ⌊r⌋₊
  mono := (S.ibox_mono q).comp Nat.floor_mono
  zero := by simp
  neg r := neg_ibox ..
  add h k := by
    rw [← ibox_add]
    apply ibox_mono
    apply Nat.le_floor
    push_cast
    exact add_le_add (Nat.floor_le h) (Nat.floor_le k)

lemma cut_cub (r : ℝ) : (S.cub q).cut r = S.ibox q ⌊r⌋₊ := rfl

lemma iSup_cub :
    ⨆ r, (S.cub q).cut r = (S.group q ℤ).part := by
  rw [part_group,← iSup_ibox]
  simp_rw [cut_cub]
  exact le_antisymm (iSup_le fun _ => le_iSup ..) (iSup_le fun n =>
    le_iSup_of_le (n:ℝ) (by rw [Nat.floor_natCast]))

variable {n : ℕ} {r : ℝ}

lemma div_bound (hn : 0 < n) (hr : 0 ≤ r) {x : ℤ}
    (hx : x ∈ Set.Icc 0 (⌊r*n⌋₊ : ℤ)) :
    x / n ∈ Set.Icc 0 (⌊r⌋₊ : ℤ) := by
  refine ⟨Int.ediv_nonneg hx.1 (by positivity), Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by positivity) (hx.2.trans_lt ?_))⟩
  have np : (0:ℝ) < n := by exact_mod_cast hn
  exact_mod_cast (Nat.floor_le (mul_nonneg hr np.le)).trans_lt
    (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one r) np)

lemma cub_homog : (S.cub q).Homog := by
  intro n hn r hr
  refine le_antisymm ?_ (Part.image_le_iff.mp ((S.cub q).cut_image_nsmul hr.le n))
  apply part_le_of_cls
  intro U x hx
  rw [Part.preimage_apply,cut_cub,box_apply (Set.nonempty_Icc.mpr (by positivity))] at hx
  apply Part.of_loc
  apply hx.mono
  rintro V a ⟨y,hy,bd,ey⟩
  rw [cut_cub,res_cls]
  have e : q.read (y - n • B.pull a x) := (q.cls_eq_cls ..).mp (by rw [map_nsmul]; simp [ey])
  let z := LocallyConstant.map (· / (n : ℤ)) y
  suffices q.cls z = q.cls (B.pull a x) by
    rw [← this]
    exact q.cls_box (hy.map _) fun u => div_bound hn hr.le (bd u)
  rw [cls_eq_cls]
  convert e.map (· / (n : ℤ)) using 1
  ext u
  change y u / n - _ = (y u - n • B.pull a x u) / n
  rw [nsmul_eq_mul,sub_eq_add_neg,sub_eq_add_neg,← mul_neg,Int.add_mul_ediv_left _ _ (by positivity)]

lemma cub_bin (hn : 0 < n) (hr : 0 ≤ r) :
    let N := S.cub q
    N.cut (r*n) ≤ (N.cut r).image (n • 𝟙 _) + S.ibox q (n-1) := by
  simp only [cut_cub]
  apply box_le
  intro U x hx bd
  let y := LocallyConstant.map (· / (n:ℤ)) x
  let z := LocallyConstant.map (· % (n:ℤ)) x
  have e : x = n • y + z := by
    ext u
    change x u = n • (x u / (n:ℤ)) + _
    rw [add_comm, nsmul_eq_mul]
    exact (Int.emod_add_mul_ediv ..).symm
  rw [e,map_add,map_nsmul]
  have hy : S.ibox q ⌊r⌋₊ (q.cls y) := q.cls_box (hx.map _) fun u => div_bound hn hr (bd u)
  have hz : S.ibox q (n-1) (q.cls z) := q.cls_box (hx.map _) fun u =>
    ⟨Int.emod_nonneg _ (by positivity), by
      change x u % (n:ℤ) ≤ _
      have : x u % (n:ℤ) < n := Int.emod_lt_of_pos _ (by positivity)
      omega⟩
  exact Part.mem_add (Part.mem_image (n • 𝟙 _) hy) hz

lemma cub_round (hn : 0 < n) (hr : 0 ≤ r) :
    let N := S.cub q
    N.cut (r*n) ≤ (N.cut r).image (n • 𝟙 _) + N.cut n := by
  refine (S.cub_bin q hn hr).trans (add_le_add le_rfl ?_)
  rw [cut_cub,Nat.floor_natCast]
  exact ibox_mono _ _ (Nat.sub_le ..)

end

/-! ## Bounded discrete group and bounded part -/

section

abbrev lens (a : Scale) := (S.cub q).zoom a

abbrev Z := (S.up.group q.up ℤ : P.up.RAb)

lemma up_cut (r) :
    ((S.up.cub q.up).cut r).image (q.intoUp ℤ) = (S.lens q 1).cut r := by
  rw [Net.cut_one]
  exact box_image_intoStar _ _ _ _ (Set.finite_Icc ..)

lemma hull_discrete :
    Subobject.mk ((S.up.group q.up ℤ).arrow ≫ q.intoUp ℤ) = (S.lens q 1).hull := by
  apply Subobject.part_injective
  rw [Subobject.part_mk,Part.image_comp,← Subobject.part,← iSup_cub,Part.image_iSup,
    Net.hull_part]
  exact iSup_congr fun r => up_cut ..

def discIso : S.Z q ≅ (S.lens q 1).D :=
  (Subobject.underlyingIso _).symm ≪≫ Subobject.isoOfEq _ _ (S.hull_discrete q)

@[reassoc] lemma disc_inc :
    (S.discIso q).hom ≫ (S.lens q 1).inc = (S.up.group q.up ℤ).arrow ≫ q.intoUp ℤ := by
  simp [discIso,Net.inc]

def root (a : Scale) : S.Z q ⟶ (S.lens q a).X :=
  (S.discIso q).hom ≫ (S.cub q).iota a

lemma pre_root (a : Scale) {r : ℝ} (hr : 0 ≤ r) :
    ((S.lens q a).balls.ball r).preimage (S.root q a) =
      (S.up.ibox q.up ⌊r⌋₊).preimage (S.up.group q.up ℤ).arrow := by
  rw [root,Part.preimage_comp,(S.cub_homog q).pre_iota a hr]
  obtain ⟨s,hs,hs'⟩ := exists_between (Nat.lt_floor_add_one r)
  simp only [Net.slice,Part.preimage_iInf,← Part.preimage_comp,disc_inc,← up_cut]
  simp only [Part.preimage_comp,Part.preimage_image_of_mono,cut_cub]
  have e := Nat.floor_eq_on_Ico _ _ (show s ∈ Set.Ico (⌊r⌋₊ : ℝ) (⌊r⌋₊+1) from
    ⟨(Nat.floor_le hr).trans hs.le,hs'⟩)
  exact le_antisymm ((iInf₂_le _ hs).trans_eq (by rw [e]))
    (le_iInf₂ fun _ k => Part.preimage_mono _ (ibox_mono _ _ (Nat.floor_mono k.le)))

variable {S} {T : B.Privacy}

lemma sends_incl (k : S ≤ T) : Net.Sends (S.cub q) (T.cub q) (𝟙 _) :=
  fun _ _ => (box_mono k (Set.Subset.refl _)).trans_eq (Part.preimage_id _).symm

abbrev intoZ (k : S ≤ T) : S.Z q ⟶ T.Z q :=
  Subobject.ofLE _ _ (group_mono (up_mono k))

@[reassoc] lemma root_incl (a : Scale) (k : S ≤ T) :
    S.root q a ≫ ((sends_incl q k).zoom a).xMap = intoZ q k ≫ T.root q a := by
  unfold root
  rw [Category.assoc,(sends_incl q k).iota]
  rw [← Category.assoc,← Category.assoc]
  congr 1
  rw [← cancel_mono (T.lens q 1).inc,Category.assoc,Net.Sends.left,disc_inc_assoc,
    Category.assoc,disc_inc]
  simp [transferMap,intoZ]

end

/-! ## Sharp balls in the relative-radius quotient -/

section

variable {a : Scale} {r : ℝ}

lemma lens_shave (ha : a.Large) :
    (S.cub q).tight a r ≤ (S.lens q a).cut r + (S.cub q).tight a 0 := by
  rw [Net.tight_diagonal, Net.tight_diagonal]
  refine iSup_le fun t => iSup_le fun ht => ?_
  let s i := max (t i - r) 0 + (a i : ℝ)⁻¹
  have hs : Tendsto s F (𝓝 0) := by
    simpa using (((ht.sub_const r).max (tendsto_const_nhds (x := 0))).add
      (tendsto_inv_atTop_zero.comp ha))
  refine le_trans ?_ (add_le_add le_rfl (le_iSup₂_of_le s hs le_rfl))
  rw [Net.cut_zoom]
  unfold P3.Zoom.transfer
  rw [← Part.star_add]
  apply Part.star_mono
  intro i
  simp only [cut_cub,← ibox_add]
  apply ibox_mono
  have pos := a.cast_pos i
  have le : t i * a i ≤ r*a i + s i*a i - 1 := by
    unfold s
    rw [add_mul,inv_mul_cancel₀ pos.ne']
    linarith [mul_le_mul_of_nonneg_right (le_max_left (t i-r) 0) pos.le]
  by_cases h : t i * a i < 1
  · rw [Nat.floor_eq_zero.mpr h]
    exact Nat.zero_le _
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by linarith)).mpr
  push_cast
  linarith [Nat.lt_floor_add_one (r*a i), Nat.lt_floor_add_one (s i*a i)]

/-- In fact all our balls have exact representatives even before
adding an infinitesimal allowance. -/
lemma lens_sharp (ha : a.Large) (hr : 0 ≤ r) :
    let M := S.lens q a
    (M.slice r).image M.π = M.balls.ball r := by
  intro M
  refine le_antisymm (M.image_le_ball _) ?_
  suffices (M.balls.ball r).preimage M.π ≤ M.slice r + (Part.preimage ⊥ M.π) by
    simpa [Part.image_add] using Part.image_mono M.π this
  rw [← Part.image_le_image_iff M.inc,Part.image_add,Net.image_slice]
  have h := lens_shave S q ha (r := r)
  rw [Net.tight_zoom _ _ hr, Net.tight_zoom _ _ le_rfl] at h
  simpa using h

lemma lens_round_slice (a : Scale) (hr : 0 ≤ r) :
    (S.lens q a).slice r ≤ ((S.lens q 1).slice r).image ((S.cub q).inflate a)
      + (S.lens q a).slice 1 := by
  rw [← Part.image_le_image_iff (S.lens q a).inc,Part.image_add,← Part.image_comp,
    Net.inflate_inc,Part.image_comp]
  simp only [Net.image_slice]
  rw [Net.cut_one,Net.cut_zoom,Net.cut_zoom]
  unfold P3.Zoom.transfer stretch transferMap
  rw [← Part.star_image,← Part.star_add]
  apply Part.star_mono
  intro i
  rw [one_mul]
  exact cub_round S q (a.pos i) hr

lemma lens_round (a : Scale) :
    ⊤ ≤ Part.image ⊤ (S.root q a) + (S.lens q a).balls.ball 1 := by
  let M := S.lens q a
  rw [root,Part.image_comp,Part.image_top,← Part.image_top M.π,
    ← M.exhaust, Part.image_iSup]
  refine iSup_le fun r => ?_
  rcases le_total r 0 with hr|hr
  · rw [M.slice_nonpos hr,Part.image_bot]; exact bot_le
  refine (Part.image_mono _ (lens_round_slice S q a hr)).trans ?_
  rw [Part.image_add,← Part.image_comp]
  exact add_le_add (Part.image_mono _ le_top) (M.image_le_ball _)

lemma lens_div_slice (ha : a.Large) {n : ℕ} (hn : 0 < n) (hr : 0 ≤ r) :
    let M := S.lens q a
    M.slice (r*n) ≤ (M.slice r).image (n • 𝟙 _) + Part.preimage ⊥ M.π := by
  intro M
  rw [← Part.image_le_image_iff M.inc,Part.image_add,← Part.image_comp]
  rw [show (n • 𝟙 _) ≫ M.inc = M.inc ≫ (n • 𝟙 _) by simp,Part.image_comp,
    M.image_slice,M.image_slice]
  have small : P3.Zoom.transfer (fun _ => (S.cub q).cut n) ≤
      (Part.preimage ⊥ M.π).image M.inc := by
    suffices P3.Zoom.transfer (fun _ => (S.cub q).cut n) ≤ (S.cub q).tight a 0 by
      rw [Net.tight_zoom _ _ le_rfl] at this
      simpa using this
    refine le_iInf₂ fun t ht => Part.star_mono_eventually ?_
    filter_upwards [ha.eventually (eventually_ge_atTop ((n:ℝ)/t))] with _ h
    exact Net.mono _ ((div_le_iff₀' ht).mp h)
  refine le_trans ?_ (add_le_add le_rfl small)
  rw [Net.cut_zoom,Net.cut_zoom,← constant_nat]
  unfold P3.Zoom.transfer transferMap
  rw [← Part.star_image,← Part.star_add]
  refine Part.star_mono fun i => ?_
  rw [mul_right_comm]
  exact cub_round S q hn (mul_nonneg hr (a.cast_pos i).le)

lemma lens_div (ha : a.Large) {n : ℕ} (hn : 0 < n) :
    Epi (n • 𝟙 (S.lens q a).X) := by
  let M := S.lens q a
  rw [epi_iff_image_top]
  apply top_unique
  conv_lhs => rw [← Part.image_top M.π,← M.exhaust, Part.image_iSup]
  refine iSup_le fun r => ?_
  rcases le_total r 0 with hr|hr
  · rw [M.slice_nonpos hr,Part.image_bot]; exact bot_le
  have gt : r ≤ r*n := le_mul_of_one_le_right hr (by exact_mod_cast hn)
  refine (Part.image_mono _ ((M.slice_mono gt).trans (lens_div_slice S q ha hn hr))).trans ?_
  rw [Part.image_add,← Part.image_comp,
    show (n • 𝟙 _) ≫ M.π = M.π ≫ (n • 𝟙 _) by simp,Part.image_comp]
  simpa [M] using Part.image_mono (n • 𝟙 M.X) (show (M.slice r).image M.π ≤ ⊤ from le_top)

lemma lens_trail (ha : a.Large) :
    Trail ((S.cub q).gauge a) (S.root q a) where
  right := Net.right _
  mult _ hn _ hr := ((S.cub_homog q).zoom _).mult hn hr
  divide _ := lens_div S q ha
  round := ⟨_,one_pos,lens_round S q a⟩

end

/-! ## Comparison with continuous labels -/

section

lemma real_trail {X Z : P.RAb} (G : Banach ℝ X) (i : Z ⟶ X)
    (round : ⊤ ≤ Part.image ⊤ i + G.ball 2) :
    Trail G.toGauge i := by
  have iso {n : ℕ} (hn : 0 < n) := G.scalar.isIso (r := n) (isUnit_iff_ne_zero.mpr (by positivity))
  refine ⟨G.rightCont,?_,?_,_,by norm_num,round⟩
  · intro n hn r hr
    have := iso hn
    rw [← G.scalar.natCast]
    have h := G.image_ball_scalar n r
    simp only [Real.norm_natCast] at h
    rw [mul_comm,← h,Part.preimage_image_of_mono]
  · intro n hn
    rw [← G.scalar.natCast]
    have := iso hn
    infer_instance

abbrev RR := (S.up.RGroup q.up : P.up.RAb)

def Rcut (r : ℝ) : (S.RR q).Part :=
  (q.up.Rball r).preimage (S.up.RGroup q.up).arrow

variable {S q} (h : q ≤ S) {a : Scale} (ha : a.Large)

include h ha

lemma lens_compare :
    ∃ e : (S.lens q a).X ≅ S.RR q, S.root q a ≫ e.hom = S.up.incl q.up ∧
      ∀ r, 0 ≤ r → (S.Rcut q r).preimage e.hom = (S.lens q a).balls.ball r := by
  let Y := fieldBan (up_mono h)
  have tr := real_trail Y.gauge (S.up.incl q.up) (incl_approx _ _ (by norm_num))
  exact (lens_trail S q ha).compare tr (fun r hr => by
    refine (pre_root _ _ _ hr).trans ?_
    rw [← incl_box (up_mono h),Part.preimage_image_of_mono]
    rfl)

def compare : (S.lens q a).X ≅ S.RR q := (lens_compare h ha).choose

@[reassoc] lemma root_compare :
    S.root q a ≫ (compare h ha).hom = S.up.incl q.up :=
  (lens_compare h ha).choose_spec.1

lemma compare_cut {r} (hr : 0 ≤ r) :
    (S.Rcut q r).preimage (compare h ha).hom = (S.lens q a).balls.ball r :=
  (lens_compare h ha).choose_spec.2 _ hr

lemma compare_ball {r} (hr : 0 ≤ r) :
    ((S.lens q a).balls.ball r).image (compare h ha).hom = S.Rcut q r := by
  rw [← compare_cut h ha hr]
  simp

def asReal : (S.lens q a).X ⟶ q.up.WR :=
  (compare h ha).hom ≫ (S.up.RGroup q.up).arrow

lemma asReal_pre {r} (hr : 0 ≤ r) :
    (q.up.Rball r).preimage (asReal h ha) = (S.lens q a).balls.ball r :=
  (Part.preimage_comp ..).trans (compare_cut h ha hr)

@[reassoc] lemma root_asReal :
    S.root q a ≫ asReal h ha = (S.up.group q.up ℤ).arrow ≫ q.up.Wι := by
  rw [asReal,root_compare_assoc,incl_arrow]

@[reassoc] lemma naturality {T : B.Privacy} (k : S ≤ T) :
    ((sends_incl q k).zoom a).xMap ≫ asReal (h.trans k) ha = asReal h ha := by
  let G := q.up.WRBan.gauge
  refine (lens_trail S q ha).ext (C := G.toGauge) ?_ ?_ (fun _ hr =>
    (asReal_pre h ha hr.le).ge) ?_
  · rw [root_incl_assoc q a k,root_asReal,root_asReal,intoZ,Subobject.ofLE_arrow_assoc]
  · intro r hr
    refine le_trans ?_ (Part.preimage_comp ..).ge
    refine (((sends_incl q k).zoom a).onBall hr.le).trans ?_
    exact Part.preimage_mono _ (asReal_pre (h.trans k) ha hr.le).ge
  · intro n hn
    rw [← G.scalar.natCast]
    have := G.scalar.isIso (r := n) (isUnit_iff_ne_zero.mpr (by positivity))
    infer_instance

omit ha

lemma compare_round :
    ⊤ ≤ Part.image ⊤ (S.up.incl q.up) + S.Rcut q 1 := by
  have H := Part.image_mono (compare h large).hom (lens_round S q τ)
  rwa [Part.image_top,Part.image_add,compare_ball h large zero_le_one,
    ← Part.image_comp,root_compare] at H

end

end BSD.Probe.Stone.Privacy

/-! ## Growth and bounded-part transfer of direct sums -/

namespace BSD.Probe.Stone.Privacy
open RAb P3.Zoom Real

variable {P : Probe.{0}} {B : P.Stone} {S q : B.Privacy} {d : ℝ}

lemma Width.cub_finite (g : S.Width q d) (r : ℝ) : h ((S.cub q).cut r) 0 ≠ ⊤ := by
  rw [cut_cub,← Part.bot_eq_zero,g.h_ibox]
  finiteness

lemma Width.cub_growth (g : S.Width q d) :
    Tendsto (fun t => (h ((S.cub q).cut t) 0).toReal - d*log t) atTop (𝓝 0) := by
  have v : Tendsto (fun t : ℝ => (⌊t⌋₊+1) / t) atTop (𝓝 1) := by
    simpa [add_div,one_div] using tendsto_nat_floor_div_atTop.add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have w := (v.log one_ne_zero).const_mul d
  rw [log_one,mul_zero] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [log_div (by positivity) ht.ne',mul_sub,cut_cub,← Part.bot_eq_zero,g.h_ibox,
    ENNReal.toReal_ofReal (mul_nonneg g.nonneg (log_nonneg (by simp)))]

def Width.profile (g : S.Width q d) : (S.cub q).Profile :=
  ⟨d, 0, g.nonneg, S.cub_homog q, g.cub_finite, g.cub_growth⟩

lemma Width.cub_slow (g : S.Width q d) : (S.cub q).Slow :=
  g.profile.slow

lemma cub_band (S q : B.Privacy) :
    (S.cub q).band.part = (S.up.group q.up ℤ).part.image (q.intoUp ℤ) := by
  change (S.lens q 1).hull.part = _
  rw [← hull_discrete,Subobject.part_mk,Part.image_comp]
  rfl

lemma Width.up_add_int {T U : B.Privacy} {t u : ℝ}
    (g : S.Width q d) (g₁ : T.Width q t) (g₂ : U.Width q u)
    (e : T.group q ℤ ⊔ U.group q ℤ = S.group q ℤ) :
    T.up.group q.up ℤ ⊔ U.up.group q.up ℤ = S.up.group q.up ℤ := by
  have w := g.cub_slow.band_add g₁.cub_slow g₂.cub_slow
    (by simp only [Net.hull_part,iSup_cub,← Subobject.part_sup,e])
  rw [cub_band,cub_band,cub_band,← Part.image_add,← Subobject.part_sup] at w
  apply Subobject.part_injective
  simpa only [Part.preimage_image_of_mono] using congrArg (Part.preimage · (q.intoUp ℤ)) w

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
