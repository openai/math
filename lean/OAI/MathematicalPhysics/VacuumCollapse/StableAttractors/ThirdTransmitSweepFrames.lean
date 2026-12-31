module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.FlightCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows

/-!
# Frames and fan at a sweep

Elementary null frame lemmas (relation with spatial momentum,
`Leg.rotation` and the geometry of its sweep).
For use on ideal legs; for further frame algebra for
design, see `Screen`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Transmit

open Mat
open scoped Accelerate FastAdditive Cache SpaceMemo

section
open scoped Entries Est

/-! ## Frames and momenta -/

/-- A positive null frame for a temporal metric. -/
structure Equipped (g F : Mat 4) : Prop where
  nullFrame : NullFrame g F
  det : 0 < F.det
  future : 0 < F 0 0

/-- Lorentz group in null coordinates (either sign of determinant). -/
abbrev Lor (F : Mat 4) := NullFrame nullMink F

variable {g F H : Mat 4}

theorem frame_mm (f : NullFrame g F) (h : Lor H) : NullFrame g (F.mm H) := by
  rw [NullFrame, pull_mm, f]; exact h

theorem frame_relative (f : NullFrame g F) (h : NullFrame g H) :
    Lor (F.inv.mm H) := by
  rw [Lor, NullFrame, pull_mm, f.pull_inv]; exact h

theorem col_mm {d e f : ℕ} (A : Mat d e) (B : Mat e f) (j : Fin f) :
    (A.mm B).tp j = A.mv (B.tp j) :=
  rfl

theorem inv_cancel {d e : ℕ} {A : Mat d} (h : A.det ≠ 0) (B : Mat d e) :
    A.inv.mm (A.mm B) = B := by
  rw [← mm_assoc, inv_mm_self h, one_mm]

theorem cancel_inv {d e : ℕ} {A : Mat d} (h : A.det ≠ 0) (B : Mat d e) :
    A.mm (A.inv.mm B) = B := by
  rw [← mm_assoc, mm_inv h, one_mm]

/-- Spatial momentum from spacetime velocity. -/
def mom (g : Mat 4) (k : X 4) : X 3 := X.tail (g.mv k)

theorem mom_smul (g : Mat 4) (r : ℝ) (k : X 4) : mom g (r • k) = r • mom g k := by
  rw [mom, mv_smul, X.tail_smul, mom]

theorem mom_neg (g : Mat 4) (k : X 4) : mom g (-k) = -mom g k := by
  rw [mom, mv_neg, X.tail_neg, mom]

theorem mom_vel (hg : Temporal g) (p : X 3) : mom g (Ray.vel g 0 p) = p := by
  rw [mom, Ray.mv_vel hg, Ray.cov, X.tail_cons]

theorem vel_pos {p : X 3} (hg : Temporal g) (hp : p ≠ 0) : 0 < Ray.vel g 0 p 0 :=
  Ray.vel_pos hg ((Ray.radicand_zero_pos hg).mpr hp)

theorem vel_smul (g : Mat 4) {r : ℝ} (hr : 0 ≤ r) (p : X 3) :
    Ray.vel g 0 (r • p) = r • Ray.vel g 0 p := by
  simpa only [mul_zero] using Ray.vel_dil g 0 hr p

variable {k l : X 4}

theorem light_pos (h : Lightlike g dtCov k) : 0 < k 0 := by
  simpa [dtCov] using h.2

theorem vel_mom (hg : Temporal g) (h : Lightlike g dtCov k) :
    Ray.vel g 0 (mom g k) = k :=
  Ray.vel_tail hg (by rw [h.1, neg_zero]) (light_pos h).le

theorem mom_ne (hg : Temporal g) (h : Lightlike g dtCov k) : mom g k ≠ 0 := by
  intro he
  apply h.ne
  have h0 : Ray.vel g 0 (0 : X 3) = 0 := by
    simpa using vel_smul g (le_refl 0) 0
  rw [← vel_mom hg h, he, h0]

theorem light_paired (hg : Temporal g) (h : Lightlike g dtCov k)
    (he : g.bil l l = 0) (hp : g.bil k l < 0) : Lightlike g dtCov l := by
  refine ⟨he, hg.dot_pos (hg.future_of_neg h.future he.le hp) ?_⟩
  rintro rfl
  rw [bil_zero_right] at hp; exact lt_irrefl _ hp

theorem pair_03 (h : NullFrame g F) : g.bil (F.tp 0) (F.tp 3) = 1 :=
  h.bil_col 0 3

theorem pair_00 (h : NullFrame g F) : g.bil (F.tp 0) (F.tp 0) = 0 :=
  h.bil_col 0 0

theorem pair_33 (h : NullFrame g F) : g.bil (F.tp 3) (F.tp 3) = 0 :=
  h.bil_col 3 3

namespace Equipped

theorem light (h : Equipped g F) : Lightlike g dtCov (F.tp 0) :=
  ⟨pair_00 h.nullFrame, by simpa [dtCov] using h.future⟩

theorem pole (h : Equipped g F) (hg : Temporal g) :
    Lightlike g dtCov (-(F.tp 3)) := by
  apply light_paired hg h.light
  · rw [bil_neg_left, bil_neg_right, neg_neg, pair_33 h.nullFrame]
  · rw [bil_neg_right, pair_03 h.nullFrame]
    exact neg_neg_of_pos zero_lt_one

theorem relative_det (f : Equipped g F) (h : Equipped g H) :
    0 < (F.inv.mm H).det := by
  rw [det_mm, det_inv]
  exact mul_pos (inv_pos.mpr f.det) h.det

end Equipped

/-! ## Leg rotation -/

open Leg (rotation)

/-- Leg rotation identities (also provided to users of ideal paths). -/
theorem turn_zero : rotation 0 = one 4 := by entries (defs := [rotation])

theorem turn_add (a b : X 2) : rotation (a+b) = (rotation a).mm (rotation b) := by
  entries (defs := [rotation])

theorem turn_inv (b : X 2) : (rotation b).inv = rotation (-b) :=
  inv_eq_right_inv (by rw [← turn_add, add_neg_cancel, turn_zero])

theorem turn_lor (b : X 2) : Lor (rotation b) := by
  entries (defs := [Lor, NullFrame, nullMink, rotation])

theorem turn_det (b : X 2) : (rotation b).det = 1 := by entries (defs := [rotation])

theorem turn_col (F : Mat 4) (b : X 2) :
    (F.mm (rotation b)).tp 3 = F.tp 3 := by entries (defs := [rotation])

theorem Equipped.byTurn (h : Equipped g F) (hg : Temporal g) (b : X 2) :
    Equipped g (F.mm (rotation b)) := by
  have h' := frame_mm h.nullFrame (turn_lor b)
  refine ⟨h', ?_, light_pos (k := (F.mm _).tp 0) (light_paired hg (h.pole hg) (pair_00 h') ?_)⟩
  · rw [det_mm, turn_det, mul_one]; exact h.det
  · rw [bil_neg_left, hg.lorentz.symm.bil, ← turn_col F b, pair_03 h']
    exact neg_neg_of_pos zero_lt_one

/-! ## Smoothness -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {j : ℕ∞}

namespace Reg

variable {r : 𝕊 (E → ℝ)} {A : 𝕊 (E → Mat 4)}

@[est] theorem inv (h : Reg j r x) (hx : tip r x ≠ 0) :
    Reg j (fun y => (r y)⁻¹) x :=
  h.smooth (contDiffAt_id.inv hx)

@[est] theorem len {n : ℕ} {f : 𝕊 (E → X n)} (h : Reg j f x) (hx : tip f x ≠ 0) :
    Reg j (fun y => len (f y)) x :=
  h.smooth (contDiffAt_len hx)

@[est] theorem bil {n : ℕ} {A : 𝕊 (E → Mat n)} {a b : 𝕊 (E → X n)}
    (h : Reg j A x) (ha : Reg j a x) (hb : Reg j b x) :
    Reg j (fun y => (A y).bil (a y) (b y)) x := by
  simp only [bil_eq_dot]
  est

@[est] theorem mom {a : 𝕊 (E → X 4)} (h : Reg j A x) (ha : Reg j a x) :
    Reg j (fun y => mom (A y) (a y)) x :=
  (h.mv ha).tail

@[est] theorem momDir {p : 𝕊 (E → X 3)} (h : Reg j p x) (hx : tip p x ≠ 0) :
    Reg j (fun y => momDir (p y)) x :=
  ((h.len hx).inv (len_ne_zero.mpr hx)).smul h

end Reg

variable {r : ℝ}

/-! ## The sweep and its pole chart

These lemmas give the sweep angle and interpolation from directions
alone. The interpolation formula 'swept' matters for geometric
perturbation of polygons.
-/

theorem dir_nonzero {p : X 3} (hp : p ≠ 0) : momDir p ≠ 0 :=
  smul_ne_zero (inv_ne_zero (len_ne_zero.mpr hp)) hp

theorem dir_scale (p : X 3) (hr : 0 < r) : momDir (r • p) = momDir p := by
  rw [momDir, len_smul, abs_of_pos hr, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one, momDir]

theorem vel_dir (g : Mat 4) (p : X 3) :
    Ray.vel g 0 (momDir p) = (len p)⁻¹ • Ray.vel g 0 p :=
  vel_smul _ (inv_nonneg.mpr (len_nonneg p)) p

@[est] theorem Reg.paired {A : 𝕊 (E → Mat 4)} {n : 𝕊 (E → X 4)} {p : 𝕊 (E → X 3)}
    (h : Reg j A x) (hn : Reg j n x) (hp : Reg j p x)
    (ht : Temporal (tip A x)) (hp0 : tip p x ≠ 0)
    (hb : (tip A x).bil (Ray.vel (tip A x) 0 (tip p x)) (tip n x) ≠ 0) :
    Reg j (fun y => paired (A y) (n y) (p y)) x :=
  let hv := h.vel hp ht hp0
  ((h.bil hv hn).inv hb).smul hv

/-- Ruling's spatial momentum. -/
def poleMom (g F : Mat 4) := -mom g (F.tp 3)

namespace Fan

variable (g F)

/-- Swept velocity. -/
def aim (b : X 2) := (F.mm (rotation b)).tp 0

/-- Swept direction. -/
def look (b : X 2) := momDir (mom g (aim F b))

/-- Inverse chart. -/
def chart (p : X 3) : X 2 :=
  let x := F.inv.mv (paired g (F.tp 3) p)
  ![x 1, x 2]

variable {g F} (t : Temporal g) (f : Equipped g F)
include t f

theorem pole_ne : poleMom g F ≠ 0 := by
  rw [poleMom, ← mom_neg]
  exact mom_ne t (f.pole t)

theorem pole_vel : Ray.vel g 0 (poleMom g F) = -(F.tp 3) := by
  rw [poleMom, ← mom_neg]
  exact vel_mom t (f.pole t)

variable (b : X 2)

theorem aim_vel : Ray.vel g 0 (mom g (aim F b)) = aim F b :=
  vel_mom t (f.byTurn t b).light

theorem aim_ne : mom g (aim F b) ≠ 0 :=
  mom_ne t (f.byTurn t b).light

theorem look_ne : look g F b ≠ 0 :=
  dir_nonzero (aim_ne t f b)

theorem look_pair :
    g.bil (Ray.vel g 0 (look g F b)) (F.tp 3) = (len (mom g (aim F b)))⁻¹ := by
  have one := pair_03 (f.byTurn t b).nullFrame
  rw [turn_col] at one
  rw [look, vel_dir, aim_vel t f, bil_smul_left, aim, one, smul_eq_mul, mul_one]

theorem pair_ne : g.bil (Ray.vel g 0 (look g F b)) (F.tp 3) ≠ 0 := by
  rw [look_pair t f]
  exact inv_ne_zero (len_ne_zero.mpr (aim_ne t f b))

theorem pole_sep : look g F b ≠ momDir (poleMom g F) := by
  intro e
  apply pair_ne t f b
  rw [e, vel_dir, pole_vel t f, bil_smul_left, bil_neg_left,
    pair_33 f.nullFrame, neg_zero, smul_zero]

theorem paired_look : paired g (F.tp 3) (look g F b) = aim F b := by
  rw [paired, look_pair t f, look, vel_dir, aim_vel t f, smul_smul,
    inv_mul_cancel₀ (inv_ne_zero (len_ne_zero.mpr (aim_ne t f b))), one_smul]

theorem chart_look : chart g F (look g F b) = b := by
  rw [chart, paired_look t f, aim, col_mm, inv_mv_mv f.det.ne']
  entries (defs := [rotation])

theorem look_injective (hb : b ≠ 0) :
    Function.Injective (fun θ : ℝ => look g F (θ • b)) := by
  intro θ θ' e
  have e' := congrArg (chart g F) e
  rw [chart_look t f, chart_look t f] at e'
  exact smul_left_injective ℝ hb e'

/-! ### Interpolation -/

omit t f in
def secant (g : Mat 4) (a b n : X 4) (θ : ℝ) : X 4 :=
  (1-θ) • a + θ • b - (θ * (1 - θ) * g.bil a b) • n

omit t in
theorem secant_aim (θ : ℝ) :
    secant g (aim F 0) (aim F b) (F.tp 3) θ = aim F (θ • b) := by
  rw [secant, aim, aim, col_mm, col_mm, f.nullFrame.bil_mv]
  entries (defs := [aim, rotation, nullMink])

def post (g : Mat 4) (r : X 3) := -Ray.vel g 0 r

def ray (g : Mat 4) (i o r : X 3) (θ : ℝ) :=
  secant g (paired g (post g r) i) (paired g (post g r) o) (post g r) θ

def north (g F : Mat 4) := momDir (poleMom g F)

theorem post_north : post g (north g F) = (len (poleMom g F))⁻¹ • F.tp 3 := by
  rw [post, north, vel_dir, pole_vel t f, smul_neg, neg_neg]

theorem clear :
    g.bil (Ray.vel g 0 (look g F b)) (post g (north g F)) ≠ 0 := by
  rw [post_north t f, bil_smul_right]
  exact smul_ne_zero (inv_ne_zero (len_ne_zero.mpr (pole_ne t f))) (pair_ne t f b)

theorem ray_calc (θ : ℝ) :
    ray g (look g F 0) (look g F b) (north g F) θ =
      len (poleMom g F) • aim F (θ • b) := by
  have calcPair (b) :
      paired g (post g (north g F)) (look g F b) = len (poleMom g F) • aim F b := by
    rw [← paired_look t f b, paired, post_north t f, bil_smul_right, smul_eq_mul,
      mul_inv, _root_.inv_inv, mul_smul, paired]
  rw [ray, calcPair, calcPair, post_north t f, ← secant_aim f b θ, secant, secant,
    bil_smul_left, bil_smul_right]
  entries (stop := [Mat.bil]) [len_ne_zero.mpr (pole_ne t f)]

theorem swept_eq (θ : ℝ) :
    swept g (look g F 0) (look g F b) (north g F) θ = look g F (θ • b) := by
  change momDir (mom g (ray g (look g F 0) (look g F b) (north g F) θ)) = _
  rw [ray_calc t f, mom_smul, dir_scale _ (len_pos.mpr (pole_ne t f)), look]

theorem swept_cat (θ : ℝ) (j : ℕ∞) :
    CAt j (fun y : Mat 4 × X 3 × X 3 × X 3 × ℝ =>
        swept y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
      (g, look g F 0, look g F b, north g F, θ) := by
  let x := (g, look g F 0, look g F b, north g F, θ)
  have h : Reg j (fun y => y) x := .id
  have n : Reg j (fun y => post y.1 y.2.2.2.1) x :=
    (h.fst.vel h.snd.snd.snd.fst t (dir_nonzero (pole_ne t f))).neg
  have a := h.fst.paired n h.snd.fst t (look_ne t f 0) (clear t f 0)
  have c := h.fst.paired n h.snd.snd.fst t (look_ne t f b) (clear t f b)
  have s := h.snd.snd.snd.snd
  have d := (Reg.fix 1).sub s
  have v : Reg j (fun y => ray y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) x :=
    ((d.smul a).add (s.smul c)).sub (((s.mul d).mul (h.fst.bil a c)).smul n)
  refine ((h.fst.mom v).momDir ?_).cat
  change mom g (ray g _ _ (north g F) θ) ≠ 0
  rw [ray_calc t f, mom_smul]
  exact smul_ne_zero (len_ne_zero.mpr (pole_ne t f)) (aim_ne t f _)

end Fan

end

/-! ## Pointing -/

def nose (g F : Mat 4) : X 3 := mom g (F.tp 0)

/-- A frame at a direction of motion with a given spatial momentum. -/
structure Aimed (g : Mat 4) (p : X 3) (F : Mat 4) : Prop extends Equipped g F where
  temporal : Temporal g
  nose : nose g F = p

abbrev Pointing (G : Met) (t : ℝ) (z : Pose) :=
  Aimed (G (Ray.event t z)) z.2

variable {F g : Mat 4} {p : X 3}

theorem Equipped.valid (h : Equipped g F) : Valid F := ⟨h.det.ne', h.future⟩

namespace Aimed

theorem ne (h : Aimed g p F) : p ≠ 0 :=
  h.nose ▸ mom_ne h.temporal h.light

theorem first (h : Aimed g p F) : F.tp 0 = Ray.vel g 0 p := by
  rw [← h.nose]
  exact (vel_mom h.temporal h.light).symm

theorem of_vel (hg : Temporal g) (nf : NullFrame g F) (hd : 0 < F.det)
    (hp : p ≠ 0) (vel : F.tp 0 = Ray.vel g 0 p) :
    Aimed g p F where
  nullFrame := nf
  det := hd
  future := show 0 < F.tp 0 0 by rw [vel]; exact vel_pos hg hp
  temporal := hg
  nose := by rw [Transmit.nose, vel, mom_vel hg]

end Aimed

end Transmit
end

namespace Leg.Live

open Transmit

variable {l : Leg} {G : Met}

theorem pointing (h : l.Live G) : Pointing G l.t (l.before G) l.F :=
  Aimed.of_vel h.incoming.good.metric.temporal h.nullFrame h.det_pos
    h.incoming.good.snd_ne h.velocity

theorem equipped (h : l.Live G) : Equipped (G (l.event G)) l.F :=
  h.pointing.toEquipped

theorem sight (θ : ℝ) :
    momDir (l.sweep G θ).2 = Fan.look (G (l.event G)) l.F (θ • l.turn) := rfl

end Leg.Live

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
