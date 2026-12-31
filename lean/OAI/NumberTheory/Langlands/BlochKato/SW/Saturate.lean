module

public import OAI.NumberTheory.Langlands.BlochKato.SW.ScoreRead
public import OAI.NumberTheory.Langlands.BlochKato.SW.Sockets
import OAI.NumberTheory.Langlands.BlochKato.SW.Factor
import Mathlib.Analysis.Matrix.Order

/-!
# Saturation on ordinary pairs

At a spot the marker-pair segment is bounded by temperature and
dummy is fully saturated. Also off-life segments vanish.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}
variable [Fintype T] [NeZero n]
variable {a : Patch} {w : W.Pod a} {R : Return n T}

structure Saturated (R : Return n T) (d : T → ℝ) : Prop where
  pos : R.val.PosSemidef
  cap (c) : (d c.1 • (1 : Box n) - segment R.val c c).PosSemidef
  dummy (s i) : segment R.val (s,i) (s,true) =
    if i then d s • 1 else 0

def heardTemp (H : Hall B T) (w : W.Pod a) (s) :=
  w.eval (fun _ z => H.temps a z s)

namespace Hall.Sound

variable (h : H.Sound)
include h

omit [Fintype T] [NeZero n] in
lemma tendsto_heardTemp (w : W.Pod a) (s) :
    Tendsto (fun z => H.temps a z.2 s) w.f (𝓝 (heardTemp H w s)) :=
  (((h.seat s).tight W).calm a).tendsto w

omit [Fintype T] [NeZero n] in
lemma heardTemp_nonneg (w : W.Pod a) (s) : 0 ≤ heardTemp H w s :=
  ge_of_tendsto (h.tendsto_heardTemp w s) (.of_forall fun _ => h.temps ..)

omit [NeZero n] in
private lemma cold_plug (w : W.Pod a) (c : Cable T) :
    Cold w.f (k:=fun z => W.k z.1) (fun z => H.sound a z.2)
      (heardTemp H w c.1) (fun _ => plug n c) := by
  intro b hb
  have hb₀ := (h.heardTemp_nonneg w c.1).trans hb.le
  filter_upwards [(h.tendsto_heardTemp w c.1).eventually (gt_mem_nhds hb)] with z hz x y
  refine (Head.le _ _ _ _ hb₀).mpr fun e he => ?_
  by_cases hc : e = c
  · rw [hc]; exact hz.le
  · exact (he (by rw [H.get_shift,mulVec_mulVec,socket_plug,ite_eq_right hc,
      zero_mulVec,add_zero])).elim

omit [NeZero n] in
private lemma hot_dummy (w : W.Pod a) (s) :
    Hot w.f (k:=fun z => W.k z.1) (fun z => H.sound a z.2)
      (heardTemp H w s) (fun _ x => socket n (s,true) *ᵥ x.2) := by
  intro b hb
  filter_upwards [(h.tendsto_heardTemp w s).eventually (lt_mem_nhds hb)] with z hz x y ne
  refine hz.le.trans (Head.at_le _ x y _ (c:=(s,true)) ?_)
  rwa [H.get_dummy, H.get_dummy]

/-- Compression at one temperature, on one seat. -/
private lemma sat_seat {C : Link B w.f (fun z => W.k z.1)}
    (g : Monitor H.panel C (fun z => H.sound a z.2) R)
    (s : T) :
    let b := heardTemp H w s
    (∀ i, (b • (1 : Box n) - segment R.val (s,i) (s,i)).PosSemidef) ∧
    ∀ i, segment R.val (s,i) (s,true) = if i then b • 1 else 0 := by
  intro b
  have gf := g.factor (.of_forall fun _ => tone_triangle (H.sound_good ..))
    (h.heardTemp_nonneg w s) zero_le_one
  rw [one_smul] at gf
  obtain ⟨A⟩ := gf
  have hs := (h.seat s).pos
  have fix (i) : socket n (s,i) * A.F = socket n (s,i) := by
    have := A.fixes (H.plug_col C (s,i)) (h.cold_plug w (s,i))
    exact smul_right_injective _ (inv_ne_zero hs.ne') (by simpa using this)
  have hot := g.hot (H.socket_row C (s,true)) (h.hot_dummy w s)
  have z : tr (-(cut (socket n (s,true)) (b • 1 - R.val) (socket n (s,true)))) ≥ 0 := by
    have t := (Complex.nonneg_iff.mp hot.trace_nonneg).1
    change 0 ≤ tr _ at t
    rw [← cut_neg_mid,neg_sub]
    rw [cut_smul_left,cut_smul_right,tr_smul,tr_smul] at t
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right t hs) hs
  rw [tr_neg,ge_iff_le,neg_nonneg,A.cut_eq (fix true) (fix true),tr_right_adj] at z
  have ze := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _)))
  constructor
  · intro i
    have q := A.cut_eq (fix i) (fix i)
    rw [socket_cut,segment_sub,segment_smul,segment_one,ite_eq_left rfl] at q
    rw [q]
    exact posSemidef_self_mul_conjTranspose _
  · intro i
    have q := A.cut_eq (fix i) (fix true)
    rw [ze,conjTranspose_zero,Matrix.mul_zero,socket_cut,segment_sub,sub_eq_zero,
      segment_smul,segment_one] at q
    rw [← q]; cases i <;> simp [b]

omit [Fintype T] [NeZero n] in
lemma heardTemp_off {s} (hw : ∀ᶠ z in w.f, z.2 ∉ (H.seat s).life a) :
    heardTemp H w s = 0 :=
  tendsto_nhds_unique (h.tendsto_heardTemp w s) (tendsto_const_nhds.congr'
    (hw.mono fun _ hz => (Seat.depth_off hz).symm))

lemma saturation (g : Guard H w R) :
    Saturated R (heardTemp H w) := by
  rcases g with ⟨rfl,hw⟩ | ⟨_,g⟩
  · have t (s) : heardTemp H w s = 0 :=
      h.heardTemp_off (hw.mono fun _ hz e => hz ((h.seat s).zone e))
    exact ⟨.zero,fun _ => by simp [t]; exact .zero, by simp [t]⟩
  · exact ⟨g.pos,fun _ => (h.sat_seat g _).1 _, fun s => (h.sat_seat g s).2⟩

end Hall.Sound

omit [NeZero n]

namespace Saturated

variable {d : T → ℝ}

lemma diag (h : Saturated R d) (c) : (segment R.val c c).PosSemidef :=
  h.pos.submatrix _

open scoped MatrixOrder in
lemma off_left (h : Saturated R d) (c e) (hc : d c.1 = 0) :
    segment R.val c e = 0 := by
  obtain ⟨X,g⟩ : ∃ X, R.val = X * Xᴴ :=
    CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.pos.nonneg
  have i := (Complex.nonneg_iff.mp (h.cap c).trace_nonneg).1
  change 0 ≤ tr _ at i
  rw [hc,zero_smul,zero_sub,tr_neg,neg_nonneg,← socket_cut,g,
    cut_pair,tr_right_adj] at i
  rw [← socket_cut,g,cut_pair,
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm i (sq_nonneg _))),
    Matrix.zero_mul]

lemma off_right (h : Saturated R d) (c e) (he : d e.1 = 0) :
    segment R.val c e = 0 := by rw [← adj_segment,h.off_left _ _ he,conjTranspose_zero]

end Saturated

end OAI.NumberTheory.Langlands.BlochKato.SW
