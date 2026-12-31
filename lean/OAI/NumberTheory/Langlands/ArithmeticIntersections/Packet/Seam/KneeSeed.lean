module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.KneeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.MPZoomBasic
import OAI.NumberTheory.Langlands.MPMore

/-!
# Bootstrapping to aligned knees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {α ι : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

namespace Seam

open Langlands

variable {d e : ℝ} {X Y : α → MP G ι} {X₀ Y₀ : MP G ι}

theorem le_baseBound (f : Profile G) (hd : 0 ≤ d) (he : 0 ≤ e)
    {u v : ℝ} (hdu : u ≤ d) (hev : v ≤ e) (hu : u ≤ f.moment) (hv : v ≤ f.mass) :
    d * v + u * e - u * v ≤ baseBound f d e := by
  rw [baseBound, max_eq_left hd, max_eq_left he,
    show d * v + u * e - u * v = d*e - (d-u)*(e-v) from by ring]
  exact sub_le_sub_left (mul_le_mul
    (max_le (sub_le_sub_left hu d) (sub_nonneg.mpr hdu))
    (max_le (sub_le_sub_left hv e) (sub_nonneg.mpr hev))
    (le_max_right ..) (sub_nonneg.mpr hdu)) _

theorem target_le_baseBound (b : Band l z f m) (k : Knee l z m d e X Y X₀ Y₀) :
    b.isScale.Le (fun a => target z d e X₀ Y₀ * m a)
      (fun a => baseBound (f a) (d - (X a).mass) (e - (Y a).mass)) := by
  let u a := min (scale z) ((f a).moment / m a)
  let v a := min 1 ((f a).mass / m a)
  have tu : Tendsto u l (𝓝 (scale z)) := by
    simpa using (tendsto_const_nhds (x := scale z)).min b.moment
  have tv : Tendsto v l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min b.mass
  have h : Tendsto (fun a => (d - (X a).mass) * v a + u a * (e - (Y a).mass)
      - u a * v a * m a) l (𝓝 (target z d e X₀ Y₀)) := by
    simpa [target] using (((k.left_mass.const_sub d).mul tv).add
      (tu.mul (k.right_mass.const_sub e))).sub ((tu.mul tv).mul b.tendsto)
  refine (b.isScale.of_tendsto h).ge.trans (b.isScale.of_eventually ?_)
  filter_upwards [k.left, k.right, b.pos] with a hX hY hm
  have hd := (mul_nonneg (scale_pos z).le hm.le).trans hX
  have hu : u a * m a ≤ d - (X a).mass :=
    (mul_le_mul_of_nonneg_right (min_le_left ..) hm.le).trans hX
  have hv : v a * m a ≤ e - (Y a).mass :=
    (mul_le_of_le_one_left hm.le (min_le_left ..)).trans hY
  refine le_trans ?_ (le_baseBound (f a) hd (hm.le.trans hY) hu hv
    ((le_div_iff₀ hm).mp (min_le_right ..))
    ((le_div_iff₀ hm).mp (min_le_right ..)))
  exact le_of_eq (by ring)

theorem tendsto_zoom (h : Tendsto X l (𝓝 X₀)) (z) :
    Tendsto (fun a => (X a).zoom z) l (𝓝 (X₀.zoom z)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  simp only [MP.dist_zoom]
  simpa using h.div_const (scale z)

theorem tendsto_combine (hx : Tendsto X l (𝓝 X₀)) (hy : Tendsto Y l (𝓝 Y₀)) (z) :
    Tendsto (fun a => combine z (X a) (Y a)) l (𝓝 (combine z X₀ Y₀)) :=
  hx.add (tendsto_zoom hy z⁻¹)

theorem target_eq (z : TimeGroup G) (d e) (X Y : MP G ι) :
    target z d e X Y = d + scale z * e - (combine z X Y).mass := by
  rw [combine, MP.mass_add, MP.mass_zoom, scale_inv, target, div_inv_eq_mul]
  ring

theorem smul_lt {c : ℝ≥0} (hd : 0 < d) (hx : X₀.mass ≤ d) (hc : c < 1) :
    (c • X₀).mass < d := by
  rw [MP.mass_smul]
  exact (mul_le_mul_of_nonneg_left hx c.coe_nonneg).trans_lt
    (mul_lt_of_lt_one_left hd (by exact_mod_cast hc))

variable {S : RankPP Mat} {b : Band l z f m}
  {D : α → Cut S} {K : α → MP G ι → MP G ι → Cut S}

namespace Seed

variable {X' Y' : α → MP G ι} {X₁ Y₁ : MP G ι}

variable [l.NeBot]

theorem upper_bend (s : Seed b d e D K)
    (k : Bend True l z m d e X Y X₀ Y₀) (k' : Bend True l z m d e X' Y' X₁ Y₁) :
    b.isScale.Le (fun a => (D a).gap (K a (X a) (Y a) ⊓ K a (X' a) (Y' a)))
      (fun a => (d + scale z * e - (combine z X₀ Y₀ ⊓ combine z X₁ Y₁).mass) * m a) := by
  have ti : Tendsto id (𝓝[<] (1 : ℝ≥0)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t (X : MP G ι) : Tendsto (fun c : ℝ≥0 => c • X) (𝓝[<] 1) (𝓝 X) := by
    simpa using ti.smul_const X
  have tu : Tendsto (fun c : ℝ≥0 =>
      d + scale z * e - (combine z (c • X₀) (c • Y₀) ⊓
        combine z (c • X₁) (c • Y₁)).mass)
      (𝓝[<] 1) (𝓝 (d + scale z * e - (combine z X₀ Y₀ ⊓ combine z X₁ Y₁).mass)) :=
    tendsto_const_nhds.sub ((MP.continuous_mass.tendsto _).comp
      ((tendsto_combine (t X₀) (t Y₀) z).inf_nhds (tendsto_combine (t X₁) (t Y₁) z)))
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  refine b.isScale.le_of_close_right tu ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hu := s.upper
    ((k.ax trivial).jordan.smul c) ((k.ay trivial).jordan.smul c)
    (smul_lt s.pos_left (k.left_le b) hc) (smul_lt s.pos_right (k.right_le b) hc)
    ((k'.ax trivial).jordan.smul c) ((k'.ay trivial).jordan.smul c)
    (smul_lt s.pos_left (k'.left_le b) hc) (smul_lt s.pos_right (k'.right_le b) hc)
  refine (b.isScale.of_eventually ?_).trans hu
  filter_upwards [(k.ax trivial).le c hc, (k.ay trivial).le c hc,
    (k'.ax trivial).le c hc, (k'.ay trivial).le c hc] with a hx hy hx' hy'
  exact Cut.gap_mono le_rfl (inf_le_inf (s.mono _ hx hy) (s.mono _ hx' hy'))

theorem law (s : Seed b d e D K) : Law b d e D K True where
  loss k := by
    refine ⟨?_, s.lower k.toKnee⟩
    simpa only [inf_idem, target_eq] using s.upper_bend k k
  gap {_ _ _ _} k {_ _ _ _} k' := by
    apply ((s.upper_bend k k').add (s.lower k.toKnee)).transfer
    refine .of_forall fun a => ?_
    rw [Cut.gap_of_ge (inf_le_left.trans (s.inside ..)), Cut.gap_of_ge (s.inside ..),
      Cut.gap_def, MP.mass_sub, target_eq]
    exact le_of_eq (by ring)

end Seed

end Seam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
