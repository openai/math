module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reassemble
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity

@[expose] public section

noncomputable section

/-!
# Exact estimates on the cubical lattices
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.Probe.Stone.Privacy

open RAb P3.Zoom P3.Vol

variable {P : Probe.{0}} {B : P.Stone} (S q : B.Privacy)

variable {S q} {r s d : ℝ} {k : ℕ}

lemma cub_stair (hd : S.Width q d) (hr : 0 ≤ r) (hk : 0 < k) (bound : r ≤ s*k) :
    h ((S.cub q).cut r) ((S.cub q).cut s) ≤ ENNReal.ofReal (d * Real.log k) := by
  let n := ⌊s⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have np : (0:ℝ) < n := by positivity
  have low := div_nonneg hr np.le
  have bins := S.cub_bin q hn low
  simp only [div_mul_cancel₀ _ np.ne',cut_cub,show n-1=⌊s⌋₊ by rfl] at bins
  refine (h_mono_left bins (S.ibox q ⌊s⌋₊)).trans ?_
  suffices h ((S.ibox q ⌊r/n⌋₊).image (n • 𝟙 _)) ⊥ ≤ ENNReal.ofReal (d * Real.log k) by
    simpa using (h_add_add_le _ _ _ (S.ibox q ⌊s⌋₊)).trans
      (add_le_add this (le_refl (h (S.ibox q ⌊s⌋₊) _)))
  have lt : ⌊r/n⌋₊ < k :=
    (Nat.floor_lt low).mpr ((div_lt_iff₀' np).mpr (bound.trans_lt
      (mul_lt_mul_of_pos_right (by simpa [n] using Nat.lt_floor_add_one s) (by positivity))))
  rw [← Part.image_bot (n • 𝟙 (q.W ℤ))]
  refine (h_image_le ..).trans ((h_mono_left (ibox_mono _ _ (show ⌊r/n⌋₊ ≤ k-1 by omega)) _).trans_eq ?_)
  rw [hd.h_ibox,Nat.cast_sub hk,Nat.cast_one,sub_add_cancel]

lemma stair_upper (hb : q ≤ S) (hd : S.Width q d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hk : 0 < k) (bound : r ≤ s*k) :
    h (S.Rcut q r) (S.Rcut q s) ≤ ENNReal.ofReal (d * Real.log k) := by
  rw [← compare_ball hb large hr,← compare_ball hb large hs,h_image_of_mono,
    ← lens_sharp S q large hr,← lens_sharp S q large hs]
  refine (h_image_le ..).trans ?_
  rw [← h_image_of_mono _ _ (S.lens q τ).inc, Net.image_slice,Net.image_slice,
    Net.cut_zoom,Net.cut_zoom,P3.Zoom.transfer,h_star]
  refine (Up.scale_mono (b := fun _ => ENNReal.ofReal (d * Real.log k)) ?_).trans_eq ?_
  · refine .of_forall fun i => cub_stair hd (mul_nonneg hr (τ.cast_pos _).le) hk ?_
    rw [mul_right_comm s]
    exact mul_le_mul_of_nonneg_right bound (τ.cast_pos i).le

  · rw [Up.scale_one]
    exact tendsto_const_nhds.limUnder_eq

lemma stair_lower (hb : q ≤ S) (hd : S.Width q d) (hr : 0 < r) {m : ℕ} (bound : m*s < r) :
    ENNReal.ofReal (d * Real.log ((m:ℝ)+1)) ≤ h (S.Rcut q r) (S.Rcut q s) := by
  rcases m.eq_zero_or_pos with h|h
  · simp [h]
  let G := (fieldBan (up_mono hb)).gauge
  let c : ℝ := m/r
  have pos : 0 < c := by unfold c; positivity
  have := G.scalar.isIso (isUnit_iff_ne_zero.mpr pos.ne')
  have lt : c*s < 1 := by rwa [show c*s = (m:ℝ)*s/r by unfold c; ring, div_lt_one hr]
  change _ ≤ BSD.Probe.h (G.ball r) (G.ball s)
  rw [← h_image_of_mono _ _ (G.scalar c),G.image_ball_scalar,G.image_ball_scalar,
    Real.norm_of_nonneg pos.le,show c*r = m by exact div_mul_cancel₀ _ hr.ne']
  refine le_trans ?_ (h_preimage_le (f := S.up.incl q.up) ..)
  rw [← h_image_of_mono _ _ (S.up.group q.up ℤ).arrow]
  have eq (t) : ((G.ball t).preimage (S.up.incl q.up)).image (S.up.group q.up ℤ).arrow =
      S.up.ibox q.up ⌊t⌋₊ := incl_box (up_mono hb) t
  rw [eq,eq,Nat.floor_eq_zero.mpr lt,ibox_zero,Nat.floor_natCast,hd.up.h_ibox]

theorem staircase (hb : q ≤ S) (hd : S.Width q d) (hr : 0 < r) (hs : 0 < s) :
    h (S.Rcut q r) (S.Rcut q s) = ENNReal.ofReal (d * Real.log ⌈r/s⌉₊) := by
  have pos := div_pos hr hs
  have hk := Nat.ceil_pos.mpr pos
  refine le_antisymm (stair_upper hb hd hr.le hs.le hk ((div_le_iff₀' hs).mp (Nat.le_ceil _))) ?_
  have low : (↑(⌈r/s⌉₊-1) : ℝ)*s < r := by
    apply (lt_div_iff₀ hs).mp
    rw [Nat.cast_sub hk,Nat.cast_one,sub_lt_iff_lt_add]
    exact Nat.ceil_lt_add_one pos.le
  simpa [Nat.cast_sub hk] using stair_lower hb hd hr low

end BSD.Probe.Stone.Privacy

open Real

namespace BSD.P2.Realization

open P3.Zoom P3.Vol Probe RAb Stone Privacy

variable (R : Realization) (D : R.Rect) {a : Scale} (ha : a.Large)

abbrev zoomRect (a : Scale) := (R.rect D).lens R.q a

lemma V_Rcut (r) : (R.V D).arch.ball r = (R.rect D).Rcut R.q r :=
  R.V_ball D r

include ha in
/-- Relative radius model of the lattice and its balls. -/
theorem air :
    ∃ (i : (R.V D).disc ≅ (R.zoomRect D 1).D) (e : (R.zoomRect D a).X ≅ (R.V D).arch.obj),
      (i.hom ≫ ((R.rect D).cub R.q).iota a) ≫ e.hom = (R.V D).incl ∧
      ∀ r, 0 ≤ r →
        ((R.V D).arch.ball r).preimage e.hom = (R.zoomRect D a).balls.ball r := by
  refine ⟨discIso _ _,Privacy.compare (R.q_le_rect D) ha,root_compare ..,fun r hr => ?_⟩
  rw [R.V_Rcut]
  exact compare_cut _ _ hr

theorem shrinking {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    h ((R.V D).arch.ball r) ((R.V D).arch.ball s) = ENNReal.ofReal (D.volume * log ⌈r/s⌉₊) := by
  rw [R.V_Rcut,R.V_Rcut,← R.vol_volume]
  exact staircase (R.q_le_rect D) (R.rect_width D) hr hs

open Box
variable {D} {E F : R.Rect} {i : ℝ} (k : Split i D E F)

lemma le_ball_proj {r : ℝ} (hr : 0 < r) :
    (R.V E).arch.ball r ≤ ((R.V D).arch.ball r).image (k.proj R.VDiagram).arch.hom := by
  have co : ocost (inc R.VDiagram k.left).arch 0 = 0 := R.VDiagram_ocost _
  rw [Ban.ocost_scaled _ _ hr,exp_zero,one_mul,h_eq_zero] at co
  have h := Part.image_mono (k.proj R.VDiagram).arch.hom co
  rwa [← Part.image_comp,← Ban.comp_hom,← Lat.comp_arch,k.left_proj R.VDiagram,
    Lat.id_arch,Ban.id_hom,Part.image_id] at h

theorem vol_proj {r : ℝ} (hr : 0 < r) :
    volAt (integralOrigin (R.V E).incl)
        (((R.V D).arch.ball r).image (k.proj R.VDiagram).arch.hom) =
      ↑(E.volume * log r) := by
  let d := (R.V E).arch.dim
  have nd : 0 ≤ d := dim_nonneg _
  rw [R.integral_origin,← R.vol_volume,← R.V_dim]
  refine le_antisymm ?_ ((R.V E).finite.volAt_ball hr ▸ volAt_mono _ (R.le_ball_proj k hr))
  have lim : Tendsto (fun t => (↑(d * log ((exp t + 1)*r)) : EReal)) atBot
      (𝓝 (↑(d * log r))) := by
    have e : Tendsto (fun t => (exp t + 1)*r) atBot (𝓝 r) := by
      simpa using (tendsto_exp_atBot.add_const 1).mul_const r
    exact EReal.tendsto_coe.mpr ((e.log hr.ne').const_mul d)
  refine ge_of_tendsto' lim fun t => ?_
  have cost := R.proj_cost k t
  rw [Ban.ocost_scaled _ _ hr,← R.vol_volume,← R.V_dim] at cost
  have hs := mul_pos (exp_pos t) hr
  refine (volAt_le _ (.inl ((R.V E).finite.finiteVol hs).ne_bot)).trans
    ((add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr cost) le_rfl).trans_eq ?_)
  change (ENNReal.ofReal (d * log (1 + exp (-t))) : EReal) + _ = _
  have he : (1+exp (-t))*(exp t*r) = (exp t+1)*r := by
    rw [← mul_assoc,add_mul,one_mul,← exp_add]; simp
  rw [(R.V E).finite.volAt_ball hs,EReal.coe_ennreal_ofReal,max_eq_left
    (mul_nonneg nd (log_nonneg (le_add_of_nonneg_right (exp_pos _).le))),
    ← he,log_mul (by positivity) hs.ne',mul_add,EReal.coe_add]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
