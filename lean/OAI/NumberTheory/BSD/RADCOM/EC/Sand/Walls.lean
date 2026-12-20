module
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Galois
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Hit
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Paid
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverWidth
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Deck

/-!
# Wall multipliers
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand

open C04 C04.Raster Curve AG AG.Space

def szRate (E : Curve) : ℝ := max 2 (E.geo.Cgeo : ℝ)

variable {E : Curve} {g L : ℕ}

private lemma size_sz_le {r} (v : Abs r) (x) :
    (E.theta KB).size v (E.sz KB) x ≤ allowance E r (szRate E) := by
  obtain ⟨P,rfl⟩ := Point.toProj_bijective.2 x
  rw [size_sz]
  rcases eq_or_ne P 0 with rfl | h
  · rw [deltaV_zero]; exact (allowance_pos ..).le
  rw [←greenV_of_ne _ _ h]
  apply (greenV_le ..).trans
  rw [geoSlack_clip]
  exact E.clip_mono _ (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))

private def wallAt (P : Site E) (d : ℕ) :=
  E.thetaDeck d (-(E.points KB P)) (E.sz KB ^ d)

private lemma paid_wallAt [CubeLaw] {P : Site E} {d : ℕ}
    (hL : 0 < L) (hP : P ∈ E.grid L) (hd : L^2 ∣ d) :
    Paid E (fun F => P ∈ E.rational F) (d • E.theta KB) (wallAt P d) (d*szRate E) := by
  have ht : L • (-E.points KB P) = 0 := by
    rw [smul_neg, ← map_nsmul, E.mem_grid.mp hP, map_zero, neg_zero]
  refine ⟨E.thetaDeck_mem hL ht hd (Line.pow_mem (E.sz_mem KB) d), fun h =>
    E.over_thetaDeck d ((E.over_points_iff_map _).mpr ((E.rational_iff_fix ..).mp h)).neg
      (E.over_sz.pow d), fun v x => ?_⟩
  rw [wallAt, E.size_thetaDeck hL ht hd, Line.size_pow, allowance_nsmul]
  exact pow_le_pow_left₀ (Line.size_nonneg ..) (size_sz_le ..) _

private def glue (g L : ℕ) (b : WallId → Site E) (l : WallId) (d : ℕ) : (Box E (Fin g)).Fn :=
  (scan E (L • prj g l.1)).comap (wallAt (b l) d)

private lemma glue_assoc {l : WallId} (hl : Ray g l.1) (b : WallId → Site E)
    (x : Fin g → Path E) (d : ℕ) :
    Associated ((sample x L b l).z ^ d) (rd x (glue g L b l d)) := by
  rw [glue, rd, Fn.eval_apply, Hom.comap_apply, scan_apply, wallAt,
    thetaDeck, Line.shift_def, Fn.mul_apply, Hom.comap_apply, Fn.pow_apply, translate_apply,
    Hom.neg_apply, sz_apply, points_apply, sample]
  have e := act_zsmul hl.normed_prj.int (L:ℤ) x
  rw [natCast_zsmul, natCast_zsmul] at e
  rw [e, Pi.smul_apply, sub_eq_add_neg, mul_comm]
  symm; apply associated_mul_unit_left; exact Line.shiftFactor_isUnit_apply ..

def wallWidth (g : ℕ) (w : WI) : HMat (Fin g) := ∑ l ∈ w.support, w l • (prj g l.1).sq

def ok (b : WallId → Site E) (F : NF) : Prop := ∀ l, b l ∈ E.rational F

/-- Combined multiplier for walls in w, at spacing L and degree scale N. -/
structure Mortar (g L N : ℕ) (b : WallId → Site E) (w : WI) where
  line : Line (Box E (Fin g))
  sec : (Box E (Fin g)).Fn
  tracks : Tracks line (N • wallWidth g w)
  paid : Paid E (ok b) line sec (N * ((total w * szRate E) / L^2))
  high {q : Ask E g} {x} (hx : Reaches x q) :
    High (rd x sec) (N * offset L b w q)
  low {r : Chart g} (J : Twin r) {q : Ask E g} {a} {x}
    (h : q.Attached r a) (hv : q.Valid) (hx : Reaches x q)
    {p D z} (hz : Spins z a.active p D)
    (k : Fin g → Site E) (e : x = act J.mat z + fun i => rise (k i)) :
    Low (rd x sec) (N * offset L b w q)

variable {N : ℕ} {w : WI} {b : WallId → Site E}

open scoped Classical in
lemma mortar_exists [CubeLaw] (hw : WI.Legal (Finset.range g) w)
    (hL : 0 < L) (hb : ∀ l, b l ∈ E.grid L)
    (d : WallId → ℕ)
    (hd : ∀ l ∈ w.support, L^2 ∣ d l ∧ Even (d l) ∧ (d l:ℝ) = N * (w l / L^2)) :
    Nonempty (Mortar g L N b w) := by
  have e (q : Ask E g) : N * offset L b w q =
      ∑ l ∈ w.support, (d l : ℝ) * (if Hit L b q l then 1 else 0) := by
    rw [offset, through_eq, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [(hd l hl).2.2]; split <;> ring
  refine ⟨⟨∑ l ∈ w.support,
      (d l • E.theta KB).pull (scan E (L • prj g l.1)),
    ∏ l ∈ w.support, glue g L b l (d l), ?_, ?_, ?_, ?_⟩⟩
  · rw [wallWidth, Finset.smul_sum]
    refine Tracks.sum (fun l hl => ?_)
    rw [show N • (w l • (prj g l.1).sq) = d l • (L • prj g l.1).sq by
      simp only [←Nat.cast_smul_eq_nsmul ℝ, QMat.sq_smul, smul_smul, (hd l hl).2.2]
      congr 1
      field_simp]
    rw [←Nat.cast_smul_eq_nsmul ℝ L]
    refine tracks_scan ((ray_wall hw hl).normed_prj.int.smul ?_) (hd l hl).2.1
    norm_cast
    exact natCast_mem _ _
  · rw [total,Finset.sum_mul,Finset.sum_div,Finset.mul_sum]
    refine Paid.prod (fun l hl => ?_)
    rw [show (N : ℝ) * (w l * szRate E / L^2) = d l * szRate E by
      rw [(hd l hl).2.2]; ring]
    exact ((paid_wallAt hL (hb l) (hd l hl).1).restrict (fun _ h => h l)).comap
      (E.theta_canonical.nsmul _) (scan_add ..) (fun _ => over_scan _ _)
  · intro q x hx
    rw [e, map_prod]
    exact High.prod (fun l hl =>
      ((high_sample hx).pow _).assoc (glue_assoc (ray_wall hw hl) ..))
  · intro r J q a x h hv hx p D z hz k ex
    rw [e, map_prod]
    exact Low.prod (fun l hl =>
      ((low_sample J (ray_wall hw hl) h hv hx hz k ex hL).pow _).assoc
        (glue_assoc (ray_wall hw hl) ..))

end OAI.NumberTheory.BSD.RADCOM.Sand
