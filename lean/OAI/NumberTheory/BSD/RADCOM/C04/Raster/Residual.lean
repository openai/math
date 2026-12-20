module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Study
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.TripleBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.IntegralFrame
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Placing residual frames

Every requested primitive probe has an adapted frame at a live index.
Frame density and span agree with the intrinsic FA width geometry.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open FA QMat

variable {E : Curve} {p : Triple} {x : TI} {r : Frame p.g}

private lemma det_fin (p : Triple) (A : HMat ℕ) :
    (A.select (Fin.val (n := p.g))).detP = (A.restr p.axes).detP := by
  let e : Fin p.g ≃ p.axes :=
    ⟨fun i => ⟨i, Finset.mem_range.mpr i.isLt⟩,
     fun i => ⟨i, Finset.mem_range.mp i.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← HMat.detP_select (A.restr p.axes) e, HMat.restr, HMat.select_select]
  rfl

private lemma pd_fin_iff (p : Triple) (A : HMat ℕ) :
    (A.select (Fin.val (n := p.g))).PosDef ↔ A.PosDefOn p.axes := by
  rw [← HMat.detP_pos, det_fin, HMat.detP_pos, HMat.posDef_restr_iff]

private lemma sq_fin (g : ℕ) (v : QRow ℕ) :
    v.sq.select (Fin.val (n := g)) = (prj g v).sq :=
  HMat.ext (by simp [prj, inc, QMat.mul_assoc])

private lemma diagId_fin (p : Triple) :
    (HMat.diagId p.axes).select (Fin.val (n := p.g)) = 1 := by
  apply HMat.ext
  rw [HMat.mat_select, HMat.mat_diagId, HMat.mat_one]
  change inc p.g * diagId (Finset.range p.g) * _ = _
  rw [(inc_cols _).mul_diagId]
  exact inc_adj _

private lemma ready_iff (hx : p.Live E x) :
    Ready p.R x.1 r ↔ r.Valid ∧ r.width = (p.A x).select Fin.val := by
  rw [Triple.A, HMat.sub_select, eq_sub_iff_add_eq, HMat.smul_select, diagId_fin, WI.wt_eq,
    HMat.sum_select]
  simp_rw [HMat.smul_select, sq_fin]
  exact ⟨fun h => ⟨h.toValid, h.balance⟩, fun h => ⟨h.1, p.gpos, p.Rpos, hx.index.wi, h.2⟩⟩

private lemma density_eq (hx : p.Live E x) (hr : Ready p.R x.1 r) :
    density p r = p.ρ x := by
  rw [Triple.ρ, ← det_fin, ← ((ready_iff hx).mp hr).2, Frame.width, HMat.detP_pull _ _ rfl,
    HMat.detP_diag, hr.vol, density]
  simp_rw [max_eq_left (hr.apos _).le]
  ring

namespace Hatch
variable {s : Study} (h : Hatch s x)

lemma rho (i) : (h.page i).rho = s.p.ρ x :=
  (h.rho' i).trans (density_eq h.live h.ready)

lemma total : OAI.NumberTheory.HeckeWeil.AR.total h.Y.L = s.p.ρ x * s.p.w x := by
  rw [h.total_residual, density_eq h.live h.ready]

end Hatch

namespace Study

variable (s : Study)

/-- Frame containing a specified probe. -/
lemma hatch_probe (hx : s.p.Live s.E x) {v : QRow ℕ} (hv : Probe s.p.axes v) :
    ∃ (h : Hatch s x) (i : s.Ax), h.r.row i = v := by
  have hprj : prj s.p.g v ≠ 0 := fun e =>
    hv.ne (by rw [← prj_inc hv.cols, e, QMat.zero_mul])
  obtain ⟨i, X, hu, hint, hrow, a, ha, hpull⟩ :=
    ((pd_fin_iff _ _).mpr hx.pd).exists_integral_frame ((s.p.A_rat hx.index).select _)
      (hv.int.mul (entriesIn_inc _ _).adj) hprj
  obtain ⟨b, hb⟩ := hint.vol_nat
  have hb' : 0 < b :=
    Nat.cast_pos.mp (by rw [← hb, vol_pos, ← isUnit_iff_isFullCol]; exact hu)
  let r : Frame s.p.g := ⟨X, a, b⟩
  have hr : Ready s.p.R x.1 r :=
    (ready_iff hx).mpr ⟨⟨hint, fun j => (ha j).1, fun j => (ha j).2, hb', hb⟩, hpull⟩
  obtain ⟨h, hh⟩ := s.exists_hatch hx hr
  refine ⟨h, i, ?_⟩
  rw [hh, Frame.row]
  change unitRow i * X * _ = _
  rw [hrow]
  exact prj_inc hv.cols

lemma hatch_nonempty (hx : s.p.Live s.E x) : Nonempty (Hatch s x) := by
  obtain ⟨_, hi⟩ := s.p.axes_nonempty
  obtain ⟨h, _⟩ := s.hatch_probe hx (probe_unitRow hi)
  exact ⟨h⟩

/-- At diagonal width we can use a simultaneous axes frame. -/
lemma hatch_diag (hx : s.p.Live s.E x) (hd : (s.p.A x).Diagonal) :
    ∃ h : Hatch s x, h.r.φ = 1 ∧ ∀ i, h.r.a i = (s.p.A x).diagonal i.val := by
  let A := (s.p.A x).select (Fin.val (n := s.p.g))
  have hp : A.PosDef := (pd_fin_iff _ _).mpr hx.pd
  have hr : A.EntriesIn qRat := (s.p.A_rat hx.index).select _
  have hd' : A.Diagonal := by
    intro i j hij
    rw [show A = _ from rfl, HMat.select_apply]
    exact hd (fun e => hij (Fin.ext e))
  have hv := Frame.valid_diag hp.diagonal_pos fun i =>
    ratReal_iff_mem_qRat.mpr (hr.diagonal i)
  have hw : (Frame.diag A.diagonal).width = A :=
    (Frame.diag_width _).trans hd'.eq_diag.symm
  obtain ⟨h, hh⟩ := s.exists_hatch hx ((ready_iff hx).mpr ⟨hv, hw⟩)
  exact ⟨h, by rw [hh, Frame.diag_phi], fun i => by rw [hh]; exact HMat.diagonal_select ..⟩

end Study

private lemma pd_update_iff (hx : p.Live E x) (hr : Ready p.R x.1 r) (i : Fin p.g) (t : ℝ) :
    (p.A x - t • (r.row i).sq).PosDefOn p.axes ↔ t < r.a i := by
  rw [← pd_fin_iff, HMat.sub_select, HMat.smul_select, sq_fin, Frame.prj_row,
    ← ((ready_iff hx).mp hr).2, Frame.width, sq_mul,
    ← HMat.smul_pull, ← HMat.sub_pull,
    HMat.posDef_pull_iff_of_card rfl, ← isUnit_iff_isFullCol, and_iff_left hr.unit]
  have hpd := HMat.posDef_diag.mpr hr.apos
  rw [sub_eq_add_neg, ← neg_smul, ← cov_adj, adj_unitRow, HMat.posDef_update_iff hpd,
    HMat.inv_diag (fun j => (hr.apos j).ne'), HMat.quad_unitCol, HMat.diagonal_diag,
    _root_.neg_mul, ← sub_eq_add_neg, sub_pos, ← div_eq_mul_inv, div_lt_one (hr.apos i)]


namespace Hatch
variable {s : Study} (h : Hatch s x)

lemma row_ne (i) : h.r.row i ≠ 0 := by
  intro he
  apply lt_irrefl (h.r.a i)
  rw [← pd_update_iff h.live h.ready, he]
  simpa using h.live.pd

lemma span_row (i) : s.p.span x (h.r.row i) = h.r.a i := by
  have e (t : ℝ) : t < s.p.span x (h.r.row i) ↔ t < h.r.a i := by
    rw [← h.live.span_iff (h.r.row_cols i) (h.row_ne i), pd_update_iff h.live h.ready]
  exact le_antisymm (not_lt.mp (by rw [e]; exact lt_irrefl _))
    (not_lt.mp (by rw [← e]; exact lt_irrefl _))

lemma span_row_page (k i) : (h.page k).span i = s.p.span x (h.r.row i) := by
  rw [h.span, h.span_row]

end Hatch

/-! ## Query signs

Queries have normalized rays so the hits of wall lists are
unambiguous. For probes of either sign, simply flip row and
label simultaneously.
-/

section
variable {g : ℕ} {P P' : Type} [AddCommGroup P] [AddCommGroup P']

namespace Query

open scoped Classical in
def column (v : QRow ℕ) (u : P) : Query g P :=
  if v.Normed then .ray v u else .ray (-v) (-u)

variable {v : QRow ℕ}

lemma column_pos (hv : v.Normed) (u : P) :
    column (g := g) v u = ray v u := by
  rw [column, ite_eq_left hv]

lemma column_flip (hv : v.Primitive) (u : P) :
    column (g := g) (-v) (-u) = column v u := by
  rcases hv.normed_or_neg with hv | hv
  · rw [column_pos hv, column, ite_eq_right hv.not_neg, neg_neg, neg_neg]
  · have hn : ¬ v.Normed := by simpa using hv.not_neg
    rw [column_pos hv, column, ite_eq_right hn]

lemma map_column {f : P → P'} (hf : ∀ u, f (-u) = -f u) (v : QRow ℕ) (u : P) :
    (column (g := g) v u).map f = column v (f u) := by
  by_cases h : v.Normed <;> simp [column, h, hf]

lemma valid_column (hv : Probe (Finset.range g) v) (u : P) :
    (column (g := g) v u).Valid := by
  rw [column]
  split
  · exact ⟨‹_›, hv.cols⟩
  · exact ⟨hv.normed_or_neg.resolve_left ‹_›, cols_neg.mpr hv.cols⟩

lemma all_column {H : AddSubgroup P} {u : P} (hu : u ∈ H) (v : QRow ℕ) :
    (column (g := g) v u).All (· ∈ H) := by
  rw [column]
  split
  · exact hu
  · exact H.neg_mem hu

lemma attached_column {r : Frame g} {i} (hi : r.row i = v) (u : P) :
    (column v u).Attached r (.single i u) := by
  rw [column]
  split
  · exact .inl ⟨i, hi, rfl⟩
  · exact .inr ⟨i, _, _, rfl, by rwa [neg_neg], by rw [neg_neg]⟩

end Query

lemma Mask.pair_comm {i j : Fin g} (h : i ≠ j) (u v : P) :
    Mask.pair i j u v = Mask.pair j i v u := by
  apply Mask.ext
  · simp [Finset.pair_comm]
  funext k
  rw [Mask.label_pair, Mask.label_pair]
  by_cases hk : k = i
  · simp [hk, h]
  · simp [hk]

end

open Jet in
lemma Spray.Pair.le_column {g : ℕ} {sp : Spray E g} {J : AdjRows E} {s : Slot (Fin g)}
    {L : ℕ} (hp : sp.Pair J s L) {i j : Fin g} (h : i ≠ j) (u v : E.Point KB)
    {n : ℤ} (hn : n = 1 ∨ n = -1) (t : ℝ) :
    sp.rows J s (.axis (.pair i j u v)) t ≤
      sp.rows J s (.column (unitRow i.val + n • unitRow j.val) (u + n • v)) (t + slack L) := by
  rcases hn with rfl | rfl
  · rw [one_smul, one_smul, Query.column_pos (ray_add h).toNormed]
    rcases h.lt_or_gt with hij | hji
    · exact hp.add_le hij u v t
    rw [Mask.pair_comm h, add_comm (unitRow _), add_comm u]
    exact hp.add_le hji v u t
  · simp only [neg_smul, one_smul, ← sub_eq_add_neg]
    rcases h.lt_or_gt with hij | hji
    · rw [Query.column_pos (ray_sub hij).toNormed]
      exact hp.sub_le hij u v t
    rw [Mask.pair_comm h, ← neg_sub v, ← neg_sub (unitRow j.val),
      Query.column_flip (ray_sub hji).toPrimitive, Query.column_pos (ray_sub hji).toNormed]
    exact hp.sub_le hji v u t

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
