module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereRide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Back
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift

/-!
# Turning weak comparisons

There is weak comparison with a correction on the Cartesian domain,
and a passage from there into chamber coordinates. To use this also
for the opposite chamber, we first turn the Cartesian frame. We need
to transport both the comparison and the covariance of the correction
under *short* periods (even if the Ride uses an artificially long period).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ChangeFace

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Bichar Filter Real Ultra Cyl
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {g : Fabric} {p : ℕ} {x : V 4}

def turnMap (b : Bool) : Change where
  f := turn b
  w := fun _ => 1
  σ := if b then -1 else 1

lemma turnMetric_apply (b : Bool) (g : Fabric) (hx : x ∈ X) :
    (turnMap b).metric (met g) x = met (face b g) x := by
  rw [met_face b g hx, Change.metric, Change.frame]
  simp [turnMap, Change.jac]

lemma turnMetric (b : Bool) (hg : g 0 = 0) :
    (turnMap b).metric (met g) = met (face b g) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, Change.metric, met, turnMap, hg, zero_pull]
  · exact turnMetric_apply b g hx

lemma ready (b : Bool) (hg : Live g) (x) (hx : x ∈ X) :
    (turnMap b).Ready (met g) x := by
  have hs : Sliced ((turnMap b).metric (met g) x) :=
    turnMetric_apply b g hx ▸ (sliced_face b g hx).mpr (hg.good _ (turn_mem.mpr hx))
  refine ⟨hg _ (turn_mem.mpr hx), (contDiffAt_turn _ hx).of_le (by decide), contDiffAt_const,
    one_pos, by cases b <;> simp [turnMap], hs, ?_⟩
  obtain ⟨v, hv⟩ := hs.good.exists_time
  refine ⟨v, hv, ?_⟩
  cases b
  · simpa [turnMap, Change.jac, turn, jacmat_id] using hv.2
  · simpa [turnMap, Change.jac, jac_turn_time hx] using hv.2

def turned (b : Bool) (f v : Fabric) (c : Corr) : Corr :=
  (turnMap b).backCorr (met f) (met v) c

lemma plus [ChangeAPI] {ι : Type} {l : Filter ι} {f v : ι → Fabric} {c : ι → Corr} (b : Bool)
    (hg0 : g 0 = 0) (hv0 : ∀ᶠ i in l, v i 0 = 0)
    (h : Plus l (fun i => met (v i)) c (met g) X) (hf : TendsCOn 2 l f g X) :
    Plus l (fun i => met (face b (v i)))
      (fun i => turned b (f i) (v i) (c i)) (met (face b g)) X := by
  have hl : Live g := h.regular
  have hr := ready b hl
  have hu := h.changePlus (Ci := fun _ => turnMap b) isOpen_X
    (fun _ hx => turn_mem.mpr hx) hr (fun x hx => (hr x hx).fixed) (baseLimit_met hl.good hf)
    (fun x hx => (tendsCOn_met hf x hx).of_le (by decide))
  rw [turnMetric b hg0] at hu
  exact hu.congr (hv0.mono fun _ => turnMetric b) .rfl

lemma turned_dilate (b : Bool) (f v : Fabric) (c : Corr) (t : ℝ) :
    (turned b f v c).dilate (exp t) =
      turned b (dilate (exp t) f) (dilate (exp t) v) (c.dilate (exp t)) := by
  unfold Corr.dilate dilate
  simp only [turned, Change.backCorr, Change.ofFrame, Change.toFrame,
    Change.metric, Change.frame, Change.jac, turnMap, turn_exp_smul, met,
    jac_turn_smul _ (exp_pos t)]

lemma face_dilate (b : Bool) (f : Fabric) (t : ℝ) :
    dilate (exp t) (face b f) = face b (dilate (exp t) f) :=
  funext (face_smul_coord b f (exp_pos t))

def CorrEcho (p : ℕ) (c : Corr) : Prop :=
  c.dilate (exp (Cyl.shift p)) = c

lemma turned_echo {f v : Fabric} {c : Corr} (b : Bool) (hf : Echo p f)
    (hv : Echo p v) (hc : CorrEcho p c) : CorrEcho p (turned b f v c) := by
  unfold CorrEcho at *
  rw [turned_dilate, hc, exp_shift,
    show dilate _ f = f from funext hf, show dilate _ v = v from funext hv]

variable {n : ℕ} {P Q : Hy ℕ} {v f : Hy Fabric} {d : Hy Corr}
  {w : ℝ → Fabric}

/-- Turn the Cartesian frame for a ride, provided both seeds meet the
strict test. As usual we assume zero values at the puncture. -/
lemma ride_face [ChangeAPI] (R : Ride n P v f d w Q) (hn : 2 ≤ n)
    (hw0 : ∀ u, w u 0 = 0) (hv0 : Ev (v 0 = 0)) (b : Bool) (hg : ∀ u, Base (face b (w u))) :
    Ride n P (face b v) (face b f) (turned b f v d) (fun u => face b (w u)) Q where
  toLooping := R.toLooping
  periodic := R.periodic.mono fun h => h.face b
  periodic_aux := R.periodic_aux.mono fun h => h.face b
  periodic_corr := by
    filter_upwards [R.periodic, R.periodic_aux, R.periodic_corr] with _ hv hf hd
      using turned_echo b hf hv hd
  base_seed := hg
  even u := congrArg _ (R.even u)
  aux ht := by
    simp only [face_dilate]
    exact tendsCOn_face (WithTop.coe_le_coe.mpr le_top) (R.aux ht) b
  regular := by
    have hfin : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    filter_upwards [R.live hn, R.regular] with i hl hr x hx
    obtain ⟨hv, hf, hd⟩ := hr _ (turn_mem (b := b) |>.mpr hx)
    refine ⟨contDiffAt_face hfin hx hv, contDiffAt_face hfin hx hf,
      (ready b hl.1 x hx).backCorr_regular (ready b hl.2 x hx) ?_ hd⟩
    filter_upwards [isOpen_X.eventually_mem hx] with z hz
    obtain ⟨hv, hf, _⟩ := hr _ (turn_mem (b := b) |>.mpr hz)
    exact ⟨(contDiffAt_turn _ hz).of_le (WithTop.coe_le_coe.mpr le_top), contDiffAt_const,
      contDiffAt_met hv, contDiffAt_met hf⟩
  plus {a _} ht := by
    simp only [face_dilate, turned_dilate]
    exact plus b (hw0 _) (hv0.mono fun h => by rw [dilate, smul_zero, h]) (R.plus ht)
      (fun x hx => (R.aux ht x hx).of_le (by exact_mod_cast hn))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ChangeFace
