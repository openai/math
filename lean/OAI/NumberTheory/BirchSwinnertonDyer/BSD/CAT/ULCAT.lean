module

public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.UL

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.Filter Filter Topology

namespace UL

variable {I : Type*} {X : I → Type*} [∀ i, MetricSpace (X i)]
  {l : Ultrafilter I} {o x y z : ∀ i, X i} {a b c : UL l o}

theorem Rep.isMix {r : I → ℝ} {t : ℝ}
    (hx : a.Rep x) (hy : b.Rep y) (hz : c.Rep z)
    (h : ∀ᶠ i in (l : Filter I), IsMix (r i) (x i) (y i) (z i))
    (hr : Tendsto r (l : Filter I) (𝓝 t)) :
    IsMix t a b c :=
  ⟨le_of_tendsto_of_tendsto (hx.dist_lim hz) (hr.mul (hx.dist_lim hy))
      (h.mono fun _ h => h.1),
   le_of_tendsto_of_tendsto (hz.dist_lim hy) (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul (hx.dist_lim hy))
      (h.mono fun _ h => h.2)⟩

theorem Bd.mix [∀ i, Busemann (X i)] (hx : Bd l o x) (hy : Bd l o y) (r : I → ℝ) :
    Bd l o (fun i => CAT.mix (r i) (x i) (y i)) := by
  refine hx.trans (bd_of_le (hy.symm.trans hx).tendsto ?_)
  filter_upwards with i
  rw [dist_comm, (isMix_mix_clip ..).left]
  exact mul_le_of_le_one_left dist_nonneg (clip_mem _).2
instance [∀ i, CAT0 (X i)] : CAT0 (UL l o) where
  exists_strong {t} ht a b := by
    have h := (a.rep.bd.mix b.rep.bd (fun _ => t)).rep
    refine ⟨_, fun c => le_of_tendsto_of_tendsto' ((c.rep.dist_lim h).pow 2)
      (((((c.rep.dist_lim a.rep).pow 2).const_mul (1-t)).add
        (((c.rep.dist_lim b.rep).pow 2).const_mul t)).sub
          (((a.rep.dist_lim b.rep).pow 2).const_mul (t*(1-t)))) ?_⟩
    exact fun _ => dist_mix_sq_le ht ..

section

variable [∀ i, Busemann (X i)] [Busemann (UL l o)]

theorem Rep.mix_lim {r : I → ℝ} {t : ℝ}
    (hx : a.Rep x) (hy : b.Rep y)
    (hr : Tendsto r (l : Filter I) (𝓝 t)) :
    (mix t a b).Rep (fun i => mix (r i) (x i) (y i)) := by
  have hb := hx.bd.mix hy.bd r
  exact ⟨hb, (hx.isMix hy hb.rep (Eventually.of_forall fun _ => isMix_mix_clip ..)
      (show Tendsto (fun i => clip (r i)) _ (𝓝 (clip t)) from
        tendsto_const_nhds.max (tendsto_const_nhds.min hr))).unique (clip_mem _)
      (isMix_mix_clip ..)⟩

theorem Rep.mix (hx : a.Rep x) (hy : b.Rep y) (t : ℝ) :
    (CAT.mix t a b).Rep (fun i => CAT.mix t (x i) (y i)) :=
  hx.mix_lim hy tendsto_const_nhds

theorem Rep.mid (hx : a.Rep x) (hy : b.Rep y) :
    (CAT.mid a b).Rep (fun i => CAT.mid (x i) (y i)) :=
  hx.mix hy _

end

end UL

/-- Change of distance scale by a positive factor (unchanged if `r ≤ 0`).
Useful for rescaled ultralimits. -/
structure Zoom (r : ℝ) (X : Type*) where
  val : X

namespace Zoom

def factor (r : ℝ) : ℝ := if 0 < r then r else 1

theorem factor_pos (r : ℝ) : 0 < factor r := by
  unfold factor
  split
  · assumption
  · exact zero_lt_one

variable {X : Type*} [MetricSpace X] {r : ℝ}

def zoom (r : ℝ) (x : X) : Zoom r X := ⟨x⟩

instance : MetricSpace (Zoom r X) where
  dist x y := factor r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm x.val]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) (factor_pos r).le
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    change factor r * dist x y = 0 at h
    have he : x = y := dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (factor_pos _).ne')
    cases he; rfl

theorem dist_def (x y : Zoom r X) : dist x y = factor r * dist x.val y.val := rfl

theorem dist_of_pos (hr : 0 < r) (x y : Zoom r X) : dist x y = r * dist x.val y.val := by
  rw [dist_def, factor, _root_.ite_eq_left hr]

theorem dist_zoom (hr : 0 < r) (x y : X) : dist (zoom r x) (zoom r y) = r * dist x y :=
  dist_of_pos hr _ _

theorem isMix_iff {x y z : Zoom r X} {t : ℝ} :
    IsMix t x y z ↔ IsMix t x.val y.val z.val := by
  unfold IsMix
  rw [dist_def _ z, dist_def z, dist_def x y, mul_left_comm t, mul_left_comm (1-t),
    mul_le_mul_iff_right₀ (factor_pos _), mul_le_mul_iff_right₀ (factor_pos _)]

instance [Busemann X] : Busemann (Zoom r X) where
  exists_mix ht x y := ⟨zoom r (mix _ x.val y.val), isMix_iff.mpr (isMix_mix ht ..)⟩
  dist_mix_mix_le {t} ht x y z x' y' z' h h' := by
    rw [dist_def _ z', dist_def x x', dist_def y y', mul_left_comm t,
      mul_left_comm (1-t), ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (Busemann.dist_mix_mix_le ht (isMix_iff.mp h) (isMix_iff.mp h')) (factor_pos _).le

@[simp] theorem val_mix [Busemann X] (t : ℝ) (x y : Zoom r X) :
    (mix t x y).val = mix t x.val y.val :=
  (isMix_iff.mp (isMix_mix_clip ..)).unique (clip_mem _) (isMix_mix_clip ..)

instance [CAT0 X] : CAT0 (Zoom r X) where
  exists_strong {t} ht x y := by
    refine ⟨mix t x y,fun a => ?_⟩
    rw [dist_def a _, dist_def a x, dist_def a y, dist_def x y, mul_pow, val_mix]
    refine (mul_le_mul_of_nonneg_left (dist_mix_sq_le ht a.val x.val y.val)
      (sq_nonneg (factor r))).trans ?_
    exact le_of_eq (by ring)

instance [CompleteSpace X] : CompleteSpace (Zoom r X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f h => ?_
  have hc : CauchySeq (fun n => (f n).val) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp h _ (mul_pos (factor_pos r) hε)
    exact ⟨n,fun i hi j hj => (mul_lt_mul_iff_right₀ (factor_pos r)).mp (hn i hi j hj)⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨x⟩,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change Tendsto (fun n => factor r * dist (f n).val x) _ _
  simpa using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul (factor r)

end Zoom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
