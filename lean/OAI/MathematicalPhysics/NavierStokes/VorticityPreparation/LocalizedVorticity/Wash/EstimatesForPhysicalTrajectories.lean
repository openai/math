module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Calibrate
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Block
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates

/-!
# Estimates for physical trajectories through the wash

All the cycles have the same reference and taper. Apply the
estimates to the unpacked fields. On a branch cube we also compare
to the reference on a shifted packet; the difference is controlled
by local stability with the calibration error as a source.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Wash
open Set
open scoped FastNormed FastVector

abbrev outputRadius (N : ℝ) := N ^ (0.09 : ℝ)
abbrev plateau (p : Cell) (R : ℝ) := 5 * R / p.h

/-- Scale conditions used here, in addition to `Big p.N`. -/
structure Stage (p : Cell) (R : ℝ) : Prop where
  cell : 0 < p.h ∧ p.h ≤ p.E ^ (-100 : ℝ)
  gap : 1 ≤ p.E ∧ p.N ≤ p.E ^ (1e-128 : ℝ)
  room : 1 ≤ R ∧ 10000 * R ≤ p.L
  log : Real.log p.E ≤ p.N ^ (0.001 : ℝ)

/-- Bundle the taper and possibly larger aperture unit (for a custom gear).
`R` continues to give the working plateau. -/
structure Aperture (p : Cell) (R : ℝ) extends Cycle.Taper where
  outer : ℝ
  valid : toTaper.Valid
  covers (x) : ‖x‖ ≤ plateau p R → x ∈ full
  room : plateau p R ≤ outer

abbrev Aperture.step {p R} (t : Aperture p R) (C : Cal p.N) (f g : VF) :=
  Cycle.Works p.N p.E (p.L / p.h) t.outer (design p.N) C.op t.toTaper
    (p.unpack 0 f) (p.unpack 0 g)

/-- Trajectory in physical coordinates through `m` cycles. -/
structure Experiment (p : Cell) (R : ℝ) (C : Cal p.N) (m : ℕ) (f : ℕ → VF)
    (t : Aperture p R) : Prop where
  well : ∀ j ≤ m, WellField p.L (f j)
  works : ∀ j < m, t.step C (f j) (f (j + 1))

/-! ## Coordinate conventions -/

def loc (p : Cell) (x : R3) : R3 := p.h⁻¹ • x

variable {p : Cell} {R : ℝ}

theorem loc_eval (hs : Stage p R) (x) : p.h • loc p x = x :=
  smul_inv_smul₀ hs.cell.1.ne' _

theorem unpack_loc (hs : Stage p R) (f x) : p.unpack 0 f (loc p x) = f x := by
  simp only [Cell.unpack_origin, loc_eval hs]

theorem loc_norm (hs : Stage p R) (x) : ‖loc p x‖ = ‖x‖ / p.h := by
  rw [loc, norm_smul, norm_inv, Real.norm_of_nonneg hs.cell.1.le, div_eq_inv_mul]

theorem dist_loc (hs : Stage p R) (x) (v : R3) :
    dist x (p.h • v) = p.h * ‖loc p x - v‖ := by
  rw [dist_eq_norm_sub, show x - p.h • v = p.h • (loc p x - v) by
      rw [smul_sub, loc_eval hs],
    norm_smul, Real.norm_of_nonneg hs.cell.1.le]

def cells (p : Cell) (f : ℕ → VF) (j : ℕ) : VF := p.unpack 0 (f j)

variable {C : Cal p.N} {m : ℕ} {f : ℕ → VF} {t : Aperture p R}

theorem Experiment.sol (h : Experiment p R C m f t) (j : ℕ) (hj : j ≤ m) :
    Sol (cells p f j) :=
  ((h.well j hj).toSol.comp_add_left 0).comp_smul _

theorem Stage.Lpos (hs : Stage p R) : 0 < p.L := by pay [hs.room]

theorem Stage.rep (hs : Stage p R) (y) :
    ∃ x, ‖x‖ ≤ 0.9 * (p.L / p.h) ∧
      ∀ ⦃f⦄, WellField p.L f → p.unpack 0 f y = p.unpack 0 f x := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hs.Lpos (p.h • y)
  let z := p.h • y + perShift p.L k
  refine ⟨loc p z, ?_, fun f hf => ?_⟩
  · rw [loc_norm hs, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_le_of_mem_perBox_three hs.Lpos.le hk) hs.cell.1.le
  · rw [unpack_loc hs, Cell.unpack_origin]
    exact (hf.per.perShift _ _).symm

variable [Big p.N]

theorem Stage.dust (h : Stage p R) : dust p.N ≤ p.E ^ (-10000 : ℝ) := by
  have hE : 0 < p.E := by pay [h.gap]
  rw [Wash.dust, Real.rpow_def_of_pos hE, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  pay [h.log, big p.N]

theorem Experiment.cover (h : Experiment p R C m f t) (hs : Stage p R) :
    Cover p.N m (cells p f) := by
  intro y
  obtain ⟨x, hx, he⟩ := hs.rep y
  refine ⟨x, fun j hj => he (h.well j hj), ?_⟩
  rcases le_total ‖x‖ t.outer with hi | ho
  · exact .inl ⟨_, t.valid.shift x, _, t.valid.gain x, t.valid.either x,
      fun j hj z hz => (h.works j hj).inside x hi z (by pay [hz, big p.N])⟩
  · exact .inr (fun j hj _ hb => (h.works j hj).outside hb x ho hx)

theorem Experiment.stable (h : Experiment p R C m f t)
    (hs : Stage p R) (hm : m ≤ steps p.N)
    {B} (hb : SupLe (f 0) B) (j) (hj : j ≤ m) :
    SupLe (f j) (p.N ^ 60 * B) := by
  have b0 : SupLe (cells p f 0) B := fun _ => hb _
  intro x
  rw [← unpack_loc hs (f j) x]
  exact Wash.stable hm (fun _ hi => (h.sol _ hi.le).cont) (h.cover hs) b0 j hj _

/-! ## A single packet -/

/-- Experiment starting with a packet at physical center `z`. -/
structure Trial (p : Cell) (R : ℝ) (C : Cal p.N)
    (f : ℕ → VF) (t : Aperture p R) (z : R3) (U : VF) : Prop
    extends Experiment p R C (steps p.N) f t where
  stage : Stage p R
  center : ‖z‖ ≤ 2 * R
  packet : IsPacket (inputRadius p.N) U
  bound : SupLe U p.allowance
  start : f 0 = p.pack z U

def Local (p : Cell) (R : ℝ) (v : R3) : Prop := ‖v‖ ≤ 4 * R / p.h

variable {v x y z : R3} {U : VF}

theorem Stage.one (hs : Stage p R) : p.N ^ 5 ≤ R / p.h := by
  pay [hs.cell, hs.gap, hs.room, big p.N]

theorem Stage.fits (hs : Stage p R) (hz : ‖z‖ ≤ 2 * R) :
    p.Fits z (inputRadius p.N) :=
  ⟨hs.Lpos, hs.cell.1, by pay [hs.room, hs.cell, hz, hs.one, big p.N]⟩

theorem Stage.local_of (hs : Stage p R) (hx : ‖x‖ ≤ 3 * R)
    (hv : ‖loc p x - v‖ ≤ 3 * p.N) : Local p R v := by
  have h : ‖loc p x‖ ≤ 3 * (R / p.h) := by
    rw [loc_norm hs, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hx hs.cell.1.le
  unfold Local
  rw [mul_div_assoc]
  refine (norm_le_norm_sub_add v (loc p x)).trans ?_
  rw [norm_sub_rev]
  tiny_linarith only [h, show ‖loc p x - v‖ ≤ R / p.h by pay [hs.one, hv, big p.N]]

theorem Local.plateau (h : Local p R v) (hs : Stage p R)
    (hy : ‖y - v‖ ≤ p.N ^ 4) : ‖y‖ ≤ Wash.plateau p R := by
  unfold Local at h
  unfold Wash.plateau
  rw [mul_div_assoc] at h ⊢
  refine norm_via v ?_
  tiny_linarith only [h, show ‖y - v‖ ≤ R / p.h by pay [hs.one, hy, big p.N]]

namespace Trial

theorem zero (h : Trial p R C f t z U) (hv : Local p R v)
    (hy : ‖y - v‖ ≤ p.N ^ 4) :
    cells p f 0 y = shift (loc p z) U y := by
  have hy' : p.h • y ∈ perBox p.L :=
    ball_subset_perBox _ (mem_ball_zero_iff.mpr (by
      pay [hv.plateau h.stage hy, h.stage.room, h.stage.cell]))
  simp only [cells, Cell.unpack_origin]
  rw [h.start, (h.stage.fits h.center).pack_box h.packet.supp hy',
    smul_sub, inv_smul_smul₀ h.stage.cell.1.ne']
  rfl

abbrev rough (p : Cell) : ℝ := p.E ^ (0.0001 : ℝ)

theorem rough_ok (hs : Stage p R) : p.N ^ 60 * p.allowance ≤ rough p := by
  unfold Cell.allowance
  pay [hs.gap, big p.N]

variable {j : ℕ}

theorem sup (h : Trial p R C f t z U) (hj : j ≤ steps p.N) :
    SupLe (cells p f j) (rough p) := by
  have h0 : SupLe (f 0) p.allowance := by
    rw [h.start]
    exact (h.stage.fits h.center).sup_pack h.packet.supp h.bound
  exact fun _ => ((h.stable h.stage le_rfl h0 _ hj).mono (rough_ok h.stage)) _

theorem slab (h : Trial p R C f t z U) : Slab p.N (cells p f) (rough p) :=
  ⟨h.sol, fun _ => h.sup⟩

theorem drift (h : Trial p R C f t z U) (hl : Local p R v) :
    Drift p.N (cells p f) 1 (patch p.N v) := by
  intro j hj y hy
  change ‖y - v‖ ≤ p.N ^ 4 at hy
  have hv' := hl.plateau h.stage (y := v) (by rw [sub_self, norm_zero]; pay [big p.N])
  have hit : Cycle.ApproxAt p.N (design p.N) (t.shift v) (t.gain v)
      (cells p f j) (cells p f (j + 1)) y :=
    (h.works j hj).inside v (hv'.trans t.room) y (by pay [hy, big p.N])
  obtain ⟨e, g⟩ := t.valid.plateau v (t.covers _ hv')
  rw [e, g] at hit
  exact @hit

theorem focus (h : Trial p R C f t z U) (hv : LatticePoint p.N v) (hl : Local p R v)
    {d : Dock} (hd : d ≠ .erase) (hz : loc p z = v + d.offset p.N) :
    Sharp p.N (cells p f) (rough p) v :=
  h.slab.focus hv (h.drift hl) fun x hx hn => by
    rw [h.zero hl hx, hz, shift] at hn
    refine initial_dock hd ((le_of_not_gt fun h' => hn (h.packet.supp h')).trans ?_)
    pay [big p.N]

/-- All but the destination cores are exponentially small locally.
Use a block tail estimate outside this region. -/
theorem clear (h : Trial p R C f t z U) {d : Dock}
    (hsink : WashSink p.N (loc p z - d.offset p.N)) (hx : ‖x‖ ≤ 3 * R)
    (hfar : ∀ b ∈ d.keeps, p.h * (outputRadius p.N / 2) ≤
      dist x (z - p.h • b.offset p.N)) :
    ‖f (steps p.N) x‖ ≤ p.expTail 0.0091 := by
  have e : dust p.N ^ 80 * rough p ≤ p.expTail 0.0091 := by
    refine le_trans (b := dust p.N) (by pay [h.stage.dust, h.stage.gap]) ?_
    rw [Cell.expTail, dust, Real.exp_le_exp, neg_le_neg_iff]
    pay [big p.N]
  rw [← unpack_loc h.stage (f _) x]
  change ‖cells p f (steps p.N) (loc p x)‖ ≤ _
  refine le_trans ?_ e
  obtain ⟨v, hv, hx'⟩ := cube_cover p.N (loc p x)
  have hl := h.stage.local_of hx (cube_norm hx')
  by_cases hempty : ∀ y ∈ Cube p.N v, cells p f 0 y = 0
  · refine (h.slab.empty le_rfl hv one_in
      (fun j hj y hy => h.drift hl j hj y (in_patch hy)) le_rfl
      (fun y hy => ?_) _ hx').trans (by pay [big p.N, h.slab.nonneg])
    rw [hempty y hy, norm_zero]
    pay [h.slab.nonneg]
  push Not at hempty
  obtain ⟨y, hy, hn⟩ := hempty
  rw [h.zero hl (in_patch hy), shift] at hn
  have hd := le_of_not_gt fun h' => hn (h.packet.supp h')
  rcases align hsink hv hy (by pay [hd, big p.N]) with ⟨he, hi⟩ | ⟨b, hb, he⟩
  · have hz : loc p z = v + Dock.center.offset p.N := by rw [he, Dock.offset, add_zero]
    exact (h.focus hv hl (by decide) hz).outer hx' (fun _ hv => (hi hv).elim)
  · refine (h.focus hv hl (keeps_ne hb) (by rw [he, sub_add_cancel])).outer hx' (fun _ _ => ?_)
    have hdst : p.h • v = z - p.h • b.offset p.N := by rw [he, smul_sub, loc_eval h.stage]
    have hf := hfar b hb
    rw [← hdst, dist_loc h.stage] at hf
    pay [hf, h.stage.cell, big p.N]

/-! ## Comparison to the reference -/

theorem compare (h : Trial p R C f t z U) (hv : LatticePoint p.N v)
    (hl : Local p R v) (hx : x ∈ Cube p.N v) :
    ‖cells p f (steps p.N) x - C.last (shift (loc p z) U) x‖ ≤ p.E ^ (-2.95 : ℝ) := by
  let X := cells p f
  let U' := shift (loc p z) U
  let Y := C.traj U'
  let W j := X j - Y j
  have hs : Sol U' := h.packet.toSol.shift _
  have hX {j} (hj : j ≤ steps p.N) : Sol (X j) := h.sol j hj
  have hY (j) : Sol (Y j) := C.traj_sol hs j
  have hW {j} (hj : j ≤ steps p.N) : Sol (W j) := (hX hj).sub (hY j)
  have hb {j} (hj : j ≤ steps p.N) : SupLe (W j) (rough p + rough p) :=
    (h.sup hj).sub
      ((C.bound hs (fun _ => h.bound _) j hj).mono (rough_ok h.stage))
  have hB : 0 ≤ p.E ^ (-2.96 : ℝ) := by pay [h.stage.gap]
  refine (cube_stable (W := W) le_rfl hB (fun _ hj => (hW hj.le).cont)
    one_in hv ?_ ?_ x hx).trans (by pay [h.stage.gap, big p.N])
  · intro y hy
    change ‖cells p f 0 y - U' y‖ ≤ _
    rw [h.zero hl (in_patch hy)]
    unfold U'
    rwa [sub_self, norm_zero]
  · intro j hj y hy
    have he : ‖W (j + 1) y - C.op (W j) y‖ ≤ p.E ^ (-2.97 : ℝ) * rough p := by
      have e : Y (j + 1) = C.op (Y j) := C.succ ..
      unfold W
      rw [e, C.good.sub (hX hj.le) (hY j), Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
      have hy' := hl.plateau h.stage (in_patch hy)
      exact (h.works j hj).compare (h.sup hj.le) y (hy'.trans t.room) (t.covers _ hy')
    exact (near (C.good.approx (hW hj.le) y) (hb hj.le) le_rfl).move
      (by pay [he, h.stage.gap, h.stage.dust, big p.N])

variable {k : WashKit} {d : Dock}

theorem model (h : Trial p R C f t z U) (hk : C.Fits k)
    (hd : d ≠ .erase) (hs : WashSink p.N (loc p z - d.offset p.N))
    (hx : ‖x‖ ≤ outputRadius p.N) :
    ‖(p.port (z - p.h • d.offset p.N)).localize (f (steps p.N)) x -
        k.scalar d U • k.profile x‖ ≤ p.E ^ (-2.94 : ℝ) := by
  let v := loc p z - d.offset p.N
  have he : p.h • (v + x) = z - p.h • d.offset p.N + p.h • x := by
    unfold v
    rw [smul_add, smul_sub, loc_eval h.stage]
  have hl : Local p R v := h.stage.local_of
    (show ‖z‖ ≤ 3 * R by tiny_linarith only [h.center, h.stage.room]) (by
      unfold v
      rw [sub_sub_cancel]
      pay [offset_le p.N hd, big p.N])
  have hx' : ‖x‖ ≤ 3 * p.N / 4 := by pay [hx, big p.N]
  have hc := h.compare hs.toLatticePoint hl (x := v + x)
    (cube_of_norm (by rwa [add_sub_cancel_left]))
  simp only [cells, Cell.unpack_origin, he] at hc
  refine err_via (C.last (shift (loc p z) U) (v + x)) ?_
  refine (add_le_add hc (hk.rank hs hd (sub_add_cancel ..).symm h.packet h.bound
    (cube_of_norm (by rwa [sub_zero])))).trans ?_
  unfold Cell.allowance
  pay [h.stage.gap, h.stage.dust, big p.N]

/-- Error after extracting the output packet for a branch. -/
theorem extract (h : Trial p R C f t z U) (hk : C.Fits k)
    (hd : d ≠ .erase) (hs : WashSink p.N (loc p z - d.offset p.N)) :
    SupLe ((p.port (z - p.h • d.offset p.N)).extract (outputRadius p.N) (f (steps p.N)) -
      k.scalar d U • k.profile) (p.E ^ (-2.925 : ℝ)) := by
  refine (Port.sup_extract_sub _ (by pay [big p.N]) (h.well _ le_rfl).toSol.cont
    (A := p.E ^ (-2.94 : ℝ)) (fun _ hx => h.model hk hd hs hx) ?_).mono ?_
  · intro x hx
    rw [hk.good.supp (x := x) (by pay [hx, big p.N]), smul_zero, norm_zero]
    pay [h.stage.gap]
  · unfold extractCost
    pay [Big.trim_le (N := p.N), h.stage.gap, big p.N]

end Trial
end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
