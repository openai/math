module

public import OAI.ArithmeticGeometry.Langlands.SharpChart.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.PoleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MotionActual
public import OAI.NumberTheory.Langlands.BLine.Sample
public import Mathlib.Analysis.Convex.Slope
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.BLine.Convex

@[expose] public section

noncomputable section

open OAI.ArithmeticGeometry.Langlands

/-!
# High sampling: the width test
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

open BLine Filter Topology Set

variable {p : ℕ} [Fact p.Prime]

def scale (p : ℕ) [Fact p.Prime] : Scale where
  c := (Real.log p)⁻¹
  pos := inv_pos.mpr (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt))

lemma scale_rad (p : ℕ) [Fact p.Prime] (d : ℝ) : (scale p).rad d = pRad p d := by
  rw [Scale.rad, pRad, Real.rpow_def_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)]
  congr 1
  simp [scale, div_eq_mul_inv, mul_comm]

lemma scale_lt {x : BLine (Tilt p (Cp p))} {d : ℝ}
    (hx : x ∈ (scale p).band d) : x 0 < pRad p d := by
  rw [← scale_rad]
  by_contra! h
  exact hx.2.not_ge (((scale p).dep_le ((scale p).rad_pos d) h).trans_eq ((scale p).dep_rad d))

variable {F : GField} {r : Request F} {ι : F →+* Cp p}
variable {c h : ℝ} {δ : ℚ} {f : AinfC p → ℝ → ℝ} {y : AinfC p}

lemma Comparing.convex (hf : r.Comparing ι c δ h f) (hy : Thick δ y) :
    ConvexOn ℝ (Ico 0 h) (f y) := by
  obtain ⟨C,hC⟩ := hf.bounded hy
  have cv : ConvexOn ℝ (Ioo 0 h) (f y) :=
    convexOn_of_wpsh (convex_Ioo _ _) ⟨C,fun _ ht ↦
      le_trans (le_abs_self _) (hC _ (Ioo_subset_Icc_self ht))⟩ (hf.fixed hy)
  refine convexOn_of_slope_mono_adjacent (convex_Ico _ _) ?_
  intro s t u hs hu hst htu
  have hu' : u ∈ Ioo 0 h := ⟨hs.1.trans_lt (hst.trans htu),hu.2⟩
  rcases hs.1.eq_or_lt with rfl|hs'
  · have hi : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hi' := (hf.cont_zero hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hi, (Icc_mem_nhdsGT (hu'.1.trans hu'.2))⟩)

    refine le_of_tendsto ((tendsto_const_nhds.sub hi').div (tendsto_const_nhds.sub hi)
      (sub_ne_zero.mpr hst.ne')) ?_
    filter_upwards [Ioo_mem_nhdsGT hst] with x hx
    exact cv.slope_mono_adjacent ⟨hx.1,hx.2.trans (htu.trans hu.2)⟩ hu' hx.2 htu
  · exact cv.slope_mono_adjacent ⟨hs',hs.2⟩ hu' hst htu

lemma Comparing.le (hf : r.Comparing ι c δ h f) (hy : Thick δ y)
    {T t C : ℝ} (hT : T < h) (ha : f y 0 ≤ C) (hb : f y T ≤ C) (ht : t ∈ Icc 0 T) :
    f y t ≤ C :=
  (((hf.convex hy).convex_le C).ordConnected.out ⟨⟨le_rfl, ht.1.trans_lt (ht.2.trans_lt hT)⟩, ha⟩
    ⟨⟨ht.1.trans ht.2,hT⟩, hb⟩ ht).2

lemma Comparing.common (hf : r.Comparing ι c δ h f) (pos : 0 < δ) (hy : Thick δ y)
    {y'} (hy' : Thick δ y') {t} (ht : t ∈ Icc 0 h) (ht' : t < c * δ) :
    f y t = f y' t :=
  hf.close hy hy' pos (r.close_of_thick ι hy hy') ht ht'

lemma Comparing.test (hf : r.Comparing ι c δ h f) (hc : 0 < c) (pos : 0 < δ)
    {b T : ℝ} (hb : δ < b) (hT : T ∈ Ioo 0 h) (C : ℝ) :
    WidthTest ((scale p).band b) T (fun z t ↦ f (cpTeich z) t - C) := by
  have hrad := pRad_strictAnti p hb
  refine ⟨?_,fun x hx w hw ht ↦
    (hf.moving x ((scale_lt hx).trans hrad) w hw ⟨ht.1,ht.2.trans hT.2⟩).add
      (wpshAt_const (-C))⟩
  let S := {x : BLine (Tilt p (Cp p)) | x 0 ≤ pRad p b}

  have hS : S.Nonempty := ⟨pt 0, by simpa [S] using pRad_nonneg p b⟩
  let g z := f (cpTeich z) T
  have hg : WPSHOn S g := fun x hx ↦ hf.moving x (lt_of_le_of_lt hx hrad)
    (fun _ ↦ T) (harmAt_const _) (by rw [extend_const]; exact hT)
  obtain ⟨x,_,hx⟩ := UpperSemicontinuousOn.exists_isMaxOn hS (compact_eval_le ..)
    (fun x hx ↦ (hg x hx).upper.upperSemicontinuousWithinAt _)
  refine ⟨max (f 0 0) (extend g x) - C, ?_⟩
  intro z hz t ht
  have hzS : pt z ∈ S := (scale_lt hz).le
  have thick : Thick δ (cpTeich z) := thick_cpTeich pos.le
    (by simpa using ((scale_lt hz).trans hrad).le)
  refine sub_le_sub_right (hf.le thick hT.2 ?_ ?_ (Ioo_subset_Icc_self ht)) _
  · rw [hf.common pos thick thick_zero ⟨le_rfl,(hT.1.trans hT.2).le⟩ (by positivity)]
    exact le_max_left ..
  · exact (hg _ hzS).extend_pt.symm.trans_le ((hx hzS).trans (le_max_right ..))

private lemma extrapolate {g : ℝ → ℝ} {T m C : ℝ}
    (hg : ConvexOn ℝ (Icc 0 T) g) (hm : 0 < m) (hm' : 2 * m ≤ T)
    (up : ∀ t ∈ Icc 0 T, g t ≤ C) (lo : -C ≤ g m)
    {t} (ht : t ∈ Icc 0 T) : -(2*T/m*C) ≤ g t := by
  have hC : 0 ≤ C := by linarith [up m ⟨hm.le,by linarith⟩]
  have hT : 0 < T := by linarith
  let a := m/T
  have ha : 0 < a := div_pos hm hT
  have hae : a * T = m := div_mul_cancel₀ _ hT.ne'
  have ha' : 0 < 1 - a := sub_pos.mpr ((div_lt_one hT).mpr (by linarith))
  let z := (m - a*t)/(1-a)
  have hz : z ∈ Icc 0 T :=
    ⟨div_nonneg (by nlinarith [ht.2]) ha'.le,
     (div_le_iff₀ ha').mpr (by nlinarith [ht.1])⟩
  have h := hg.2 ht hz ha.le ha'.le (by ring)
  rw [smul_eq_mul,smul_eq_mul,mul_div_cancel₀ _ ha'.ne', add_sub_cancel,
    smul_eq_mul,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ha
  rw [mul_neg, ← mul_assoc, show a * (2*T/m) = 2 by unfold a; field_simp]
  nlinarith [mul_le_mul_of_nonneg_left (up z hz) ha'.le]

variable (r ι)

structure Target (δ : ℚ) (d L : ℝ) where
  k : ℤ
  color : F.G
  y : AinfC p
  thick : Thick δ y
  hit : ∀ q, r.Hits ι k color y q
  U : Potential (Tilt p (Cp p)) (scale p) L d
  close (z) (hz : pt z ∈ (scale p).band 0) (q : ℚ) (pos : 0 < q) :
    q ≤ U.u (pt z) → r.Close ι (cpTeich z) y q

def Retract (δ : ℚ) : Prop :=
  ∀ (y : AinfC p), Thick δ y → ∀ q : ℚ, 0 < q →
    ∃ z ≠ 0, ‖z‖ ≤ pRad p δ ∧ r.Close ι y (cpTeich z) q

def Targets (δ : ℚ) : Prop :=
  ∀ b : ℝ, ∃ d : ℝ, b < d ∧ ∀ L, d ≤ L → Nonempty (r.Target ι δ d L)

variable {r ι} {I : Type} [Fintype I] {b L : ℝ} {d : I → ℝ} {δ' : ℚ}

private lemma upper
    (ret : r.Retract ι δ)
    (R : Scale.Room b δ c h L d) (pos : 0 < δ') (hb : δ' < b)
    (tau : ∀ i, r.Target ι δ (d i) L)
    {H C : ℝ} (hH : c*L < H) (hf : r.Comparing ι c δ' H f)
    (zero : ∀ i, f (tau i).y 0 ≤ C) (endpt : ∀ i, f (tau i).y (c*L) ≤ C)
    (hy : Thick δ y) {t} (ht : t ∈ Icc 0 h) :
    f y t ≤ C := by
  have hδ : δ' < δ := by exact_mod_cast hb.trans R.inner
  have th i := (tau i).thick.mono hδ.le
  have hT : 0 < c*L := R.target.trans R.target_lt
  rcases ht.1.eq_or_lt with rfl|ht'
  · obtain ⟨i⟩ := R.nonempty
    rw [hf.common pos (hy.mono hδ.le) (th i) ⟨le_rfl,(hT.trans hH).le⟩
      (mul_pos R.rate (by positivity))]
    exact zero i
  obtain ⟨q,hq⟩ := exists_rat_gt (t/c)
  have hqp : 0 < q := by exact_mod_cast (div_pos ht' R.rate).trans hq
  obtain ⟨z,hne,hz,cl⟩ := ret y hy q hqp
  have depth : δ ≤ (scale p).v (pt z) := by
    simp only [Scale.v, pt_apply, dist_zero_right]
    rw [← scale_rad] at hz
    have hs := (scale p).dep_le (norm_pos_iff.mpr hne) hz
    rwa [Scale.dep_rad] at hs

  rw [hf.close (hy.mono hδ.le)
    ((thick_cpTeich (pos.trans hδ).le hz).mono hδ.le) hqp cl
      ⟨ht.1,ht.2.trans (R.target_lt.trans hH).le⟩ ((div_lt_iff₀' R.rate).mp hq)]
  refine sub_nonpos.mp (R.samples (fun i ↦ (tau i).U) _
    (hf.test R.rate pos hb ⟨hT,hH⟩ C) ?_ z hne depth t ⟨ht', ht.2⟩)
  intro i w hw s hs
  obtain ⟨q,hq,hql⟩ := exists_rat_btwn ((div_lt_iff₀' R.rate).mpr hs.2)
  have hqp : 0 < q := by exact_mod_cast (div_pos hs.1 R.rate).trans hq
  have hw0 := (scale p).band_anti R.outer.le hw
  have hs' : s < c*L := hs.2.trans_le <| mul_le_mul_of_nonneg_left
    ((tau i).U.le _ hw0) R.rate.le
  have hw' : Thick δ' (cpTeich w) := thick_cpTeich pos.le
    (by simpa using ((scale_lt hw).trans (pRad_strictAnti p hb)).le)
  apply sub_nonpos.mpr
  rw [hf.close hw' (th i) hqp ((tau i).close w hw0 q hqp hql.le)
    ⟨hs.1.le,(hs'.trans hH).le⟩ ((div_lt_iff₀' R.rate).mp hq)]
  exact hf.le (th i) hH (zero i) (endpt i) ⟨hs.1.le,hs'.le⟩

private lemma viaRoom
    (ret : r.Retract ι δ)
    (R : Scale.Room b δ c h L d) (tau : ∀ i, r.Target ι δ (d i) L) :
    Nonempty (r.High ι c δ h) := by
  classical
  obtain ⟨δ', hpos, hb⟩ := exists_rat_btwn R.outer
  have pos : 0 < δ' := by exact_mod_cast hpos
  have hδ : δ' < δ := by exact_mod_cast hb.trans R.inner
  obtain ⟨H,hH⟩ := exists_gt (c*L)
  obtain ⟨m,hm,hm'⟩ := exists_between (lt_min (mul_pos R.rate hpos) (half_pos R.target))
  obtain ⟨hmδ,hmh⟩ := lt_min_iff.mp hm'
  have hi := R.target_lt.trans hH
  have mh : m < h := hmh.trans (half_lt_self R.target)
  let sample (x : I × ℝ) : Sample p F := ⟨(tau x.1).k,(tau x.1).color,(tau x.1).y,x.2⟩
  let times : Finset ℝ := {0,m,c*L}
  let samples := (Finset.univ ×ˢ times).image sample
  have mem i s (hs : s ∈ times) : sample (i,s) ∈ samples :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,hs⟩)
  have up {f C} (hf : r.Comparing ι c δ' H f) (hs : ∀ s ∈ samples, f s.y s.t ≤ C)
      {y} (hy : Thick δ y) (t) (ht : t ∈ Icc 0 h) : f y t ≤ C :=
    upper ret R pos hb tau hH hf
      (fun i ↦ hs _ (mem i 0 (by simp [times])))
      (fun i ↦ hs _ (mem i (c*L) (by simp [times]))) hy ht

  have hpos' := R.target
  refine ⟨δ', H, 2*h/m, samples, pos, hδ, hi, by positivity, ?_, ?_, ?_, @up, ?_⟩
  · intro s hs
    obtain ⟨⟨i,t⟩,_,rfl⟩ := Finset.mem_image.mp hs
    exact (tau i).thick.mono hδ.le
  · intro s hs
    obtain ⟨⟨i,t⟩,ht,rfl⟩ := Finset.mem_image.mp hs
    have ht : t = 0 ∨ t = m ∨ t = c*L := by simpa [times] using (Finset.mem_product.mp ht).2
    change t ∈ Icc _ _
    rcases ht with rfl|rfl|rfl
    · exact ⟨le_rfl,(hpos'.trans hi).le⟩
    · exact ⟨hm.le,(mh.trans hi).le⟩
    · exact ⟨(hpos'.trans R.target_lt).le,hH.le⟩
  · intro s hs
    obtain ⟨⟨i,t⟩,_,rfl⟩ := Finset.mem_image.mp hs
    exact (tau i).hit
  · intro f C hf hs y hy t ht
    refine extrapolate ((hf.convex (hy.mono hδ.le)).subset
      (fun _ hx ↦ ⟨hx.1,hx.2.trans_lt hi⟩) (convex_Icc _ _))
      hm (by linarith) (up hf (fun s h ↦ (le_abs_self _).trans (hs s h)) hy) ?_ ht
    obtain ⟨i⟩ := R.nonempty
    rw [hf.common pos (hy.mono hδ.le) ((tau i).thick.mono hδ.le)
      ⟨hm.le,(mh.trans hi).le⟩ hmδ]
    exact (abs_le.mp (hs _ (mem i m (by simp [times])))).1

lemma high (ret : r.Retract ι δ) (tar : r.Targets ι δ)
    (hc : 0 < c) (pos : 0 < δ) (hh : 0 < h) :
    Nonempty (r.High ι c δ h) := by
  obtain ⟨b,hb,hδ⟩ := exists_between (show (0:ℝ) < δ by positivity)
  have ht : 0 < c/4 * (δ-b) := mul_pos (by positivity) (sub_pos.mpr hδ)
  obtain ⟨N,hN⟩ := exists_nat_gt (h/(c/4 * (δ-b)))
  choose u hu value using tar
  let seq (n : ℕ) := u^[n] (δ:ℝ)
  have step n : seq (n+1) = u (seq n) := Function.iterate_succ_apply' ..
  have mono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦
    (hu _).trans_eq (step n).symm
  let d (i : Fin N) := seq (i.val+1)
  obtain ⟨L,hL⟩ := exists_gt (∑ i, d i)
  have R : Scale.Room b δ c h L d := by
    refine ⟨hb,hδ,hc,hh, fun _ _ e ↦ Fin.ext (Nat.succ.inj (mono.injective e)),
      fun i ↦ mono.monotone (Nat.zero_le (i.val+1)), ?_, hL⟩
    rw [Fintype.card_fin,mul_left_comm]
    exact ((div_lt_iff₀ ht).mp hN).le
  refine viaRoom ret R fun i ↦ Classical.choice ?_
  have eq : d i = u (seq i.val) := step i.val
  rw [eq]
  exact value _ L (eq.symm.trans_le (R.below i).le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

/-!
# Finite poles from an untilt chart
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

open SharpChart

variable {p : ℕ} [Fact p.Prime] {F : GField} {r : Request F} {ι : F →+* Cp p}
variable {U : Type*} [NormedField U] [IsUltrametricDist U] [IsAlgClosed U]

lemma poles_of_chart (s : SharpChart p U) (surj : ∀ y : U, ‖y‖ ≤ 1 → ∃ z, s.sharp z = y)
    (w : unitBall (Tilt p (Cp p))) (hne : w.val ≠ 0) (hw : ‖w‖ < 1) {e : ℕ} (he : 0 < e)
    (pnorm : ‖(p : U)‖ = ‖w‖ ^ e)
    (test : ∀ z : unitBall (Tilt p (Cp p)), ‖z‖ < 1 → ∀ q : ℚ,
      r.Close ι (cpTeich z) (cpTeich w) q ↔ ‖s.sharp z - s.sharp w‖ ≤ pRad p q)
    (L : ℝ) :
    Nonempty (r.Poles ι w e L) := by
  have wn : 0 < ‖w‖ := show 0 < ‖w.val‖ from norm_pos_iff.mpr hne
  have pp : (p : U) ≠ 0 := norm_pos_iff.mp (pnorm.symm ▸ pow_pos wn e)
  have pone : ‖(p : U)‖ < 1 := by rw [pnorm]; exact pow_lt_one₀ wn.le hw he.ne'
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (pRad_pos p L) pone
  obtain ⟨ε,hε⟩ := s.exists_epsilon pp surj
  let v (i : Fin (p^N)) := ε^i.val*w

  have eq i : s.sharp (v i) = s.sharp w := by
    unfold v; rw [map_mul,map_pow,hε.1,one_pow,one_mul]
  have hp := pow_pos (Fact.out : p.Prime).pos N
  refine ⟨p^N,hp,fun i ↦ (v i).val, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · change ‖v i‖ = ‖w‖
    rw [← s.norm_sharp,eq,s.norm_sharp]
  · have h := s.max_sub w (v i)
    rw [eq,sub_self,norm_zero,max_eq_left (norm_nonneg _),pnorm] at h
    exact (le_max_right ..).trans_eq h.symm
  intro z hz q hq
  let x : unitBall (Tilt p (Cp p)) := ⟨z,hz.le⟩
  refine (test x hz q).trans ?_
  have h : ‖(p:U)‖ ^ (N+1) ≤ pRad p q :=
    (pow_le_pow_of_le_one (norm_nonneg _) pone.le (Nat.le_succ N)).trans
      (hN.le.trans ((pRad_strictAnti p).antitone hq))
  have hmax (a : ℝ) : max (‖(p:U)‖ ^ (N+1)) a ≤ pRad p q ↔ a ≤ pRad p q := by simp [h]
  rw [← hmax,s.max_norm_sub hε,hmax,
    ← Nat.cast_pow, Real.rpow_inv_le_iff_of_pos
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (pRad_nonneg p _) (Nat.cast_pos.mpr hp), Real.rpow_natCast]
  simp only [dist_eq_norm_sub]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

/-!
# Deep targets for high sampling
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

open BLine AinfOrder

variable {p : ℕ} [Fact p.Prime] {F : GField}
variable (r : Request F) (ι : F →+* Cp p)

lemma sigma_surjective : Function.Surjective (σ ι) := by
  intro τ
  let := ι.toAlgebra
  let τ' := τ.toRatAlgHom
  let g := τ'.restrictNormal' F
  refine ⟨g⁻¹, RingHom.ext fun x ↦ ?_⟩
  rw [σ,inv_inv]
  exact τ'.restrictNormal_commutes F x

variable [BoxBranchAPI]

theorem exists_return (k : ℤ) : ∃ h, r.Return ι k h := by
  obtain ⟨τ,eq⟩ := (BoxBranchAPI.branch (σ ι r.g) 0).sheet_represent (-k)
  obtain ⟨h,rfl⟩ := sigma_surjective ι τ
  exact ⟨h,eq.symm⟩

variable {r ι} {e : ℕ} {h : F.G}

lemma At.targets [PoleAPI] (hl : r.At ι e) (δ : ℚ) : r.Targets ι δ := by
  intro b
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have he := Uniform.pos hl
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max b δ * e) hp
  let d := (p:ℝ)^(k:ℤ) / e
  have hd : 0 < d := by have := zero_lt_one.trans hp; unfold d; positivity
  have hb : max b δ < d := (lt_div_iff₀ (by positivity)).mpr (by rwa [zpow_natCast])
  refine ⟨d,(max_lt_iff.mp hb).1, fun L hL ↦ ?_⟩
  obtain ⟨h,ret⟩ := exists_return r ι k
  obtain ⟨w,hw,th,hit⟩ := ret.actualTeich hl
  have th' : Thick δ (cpTeich w) := th.mono (by
    unfold d at hb
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact (max_lt_iff.mp hb).2.le)
  have hne : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact pRad_pos p _)
  have hn : ‖w‖ < 1 := by rw [← pRad_zero p, hw]; exact pRad_strictAnti p hd
  obtain ⟨P⟩ := PoleAPI.poles hl hne hn L
  have : NeZero P.n := ⟨P.pos.ne'⟩
  have eq i : ‖P.pole i‖ = (scale p).rad d := by rw [P.norm, hw,scale_rad]
  let U := (scale p).poles P.pole eq hL
  refine ⟨k,h,_,th',hit,U, ?_⟩

  intro z hz q _ hq
  have hn : ‖z‖ < 1 := by simpa using scale_lt hz
  have hqL := hq.trans (U.le _ hz)
  apply (P.contact z hn q hqL).mpr
  simpa [scale_rad] using ((scale p).le_poles_iff P.pole eq hL (pt z) hqL).mp hq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request
