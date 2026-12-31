module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.GeoRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.UnitSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RampHit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MotionActual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape
import OAI.NumberTheory.Langlands.PrismGeo
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Velocity law of motion

Along fixed root: initial germ via contact hit of the original address
of the request. Thus velocity of the entire geodesic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands


open Arith AinfOrder _root_.MeasureTheory

variable {F : GField}

theorem Request.Local.tiny_hit [BoxBranchAPI]
    {p : ℕ} [Fact p.Prime] {ι : F →+* Cp p}
    {r : Request F} (h : r.Local ι) {y : AinfC p} (hy : IsRoot y) :
    ∃ d : ℚ, 0 < d ∧ r.Hits ι 0 r.g y d := by
  obtain ⟨e,he⟩ := h
  obtain ⟨z,hz,h⟩ := he.actual
  obtain ⟨δ,hδ,hy⟩ := hy
  have ep : 0 < e := he.pos
  exact ⟨min δ (1/e), lt_min hδ (by positivity),
    (r.close_of_thick ι (hy.mono (min_le_left ..)) (hz.mono (min_le_right ..))).hits (h _)⟩

variable {p : Nat.Primes} {R : Arith} {X : R.Bundle}

/-- Rank form of the target levels, specifying the uniform and unit-end masses.
The remaining rank will be the zero-end mass. -/
def Target.Descends (q : Target F X) (b c : ℝ) : Prop :=
  ∀ k g, ∀ t ∈ Set.Icc (0:ℝ) 1, R.rank (q.level k g t).obj = b * (1-t) + c


theorem Target.Descends.push {q : Target F X} {b c}
    (h : q.Descends b c) {Z : R.Bundle} {f}
    (ker : ∀ k g, ∀ t ∈ Set.Icc (0:ℝ) 1, (X.map Z f).ker ≤ q.level k g t) :
    (q.push Z f).Descends b (c - R.rank (X.map Z f).ker.obj) := by
  intro k g t ht
  have e : R.rank ((X.map Z f).push (q.level k g t)).obj +
      R.rank (q.level k g t ⊓ (X.map Z f).ker).obj = R.rank (q.level k g t).obj :=
    (len R.G).sb_push_add _ _
  rw [inf_eq_right.mpr (ker k g t ht), h k g t ht] at e
  exact (eq_sub_of_add_eq e).trans (add_sub_assoc ..)

theorem Spindle.Valid.descends {s : Spindle R} {w : ℝ} {A K}
    (hs : s.Valid A K 1) (hF : F ∈ K)
    {r : Request F} (hr : r.Fits p w) :
    (s.target w p r).Descends (r.b * r.area) (r.A.mass + (r.a - r.b) * r.area) := by
  intro k g t ht
  dsimp only [target]
  rw [((hs.holds hr.width_pos.le).active hF).slot_rank, one_mul,
    min_eq_right (hr.level_mass_lt k g ht.1).le, hr.level_mass k g ht.2]
  ring

theorem Target.Descends.law [LengthComplete R.G] {q : Target F X} {b c}
    (h : q.Descends b c) (hq : q.Good) (k : ℤ) (g : F.G) :
    (q.ramp k g).score.law = unitSlope (X.rank - (b+c)) b c := by
  have top : rk (⊤ : X.Cut) = X.rank := by simp; rfl
  have anti := hq.anti k g
  have fits : ∀ t ∈ Set.Icc (0:ℝ) 1, rk (q.level k g t) = b*(1-t)+c := h k g
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have o : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  refine unitSlope_law ?_ ?_ ?_ ?_ anti fits
  · simpa [fits _ z, top, sub_nonneg] using rk_mono (le_top (a := q.level k g 0))
  · simpa [fits _ z, fits _ o] using rk_mono (anti z o zero_le_one)
  · simpa [fits _ o] using rk_nonneg (q.level k g 1)
  rw [top]; ring

variable [BoxBranchAPI] [HaveCanSpec] [EvalRank] [LMS.RevalueAPI.{0}] [BT.AptAPI.{0}]

theorem Stream.Fulfills.velocity [Full R]
    {v : R.Place} {s : Stream p v X}
    {e : v.Eval} {ι : F →+* Cp p} {r : Request F} {q : Target F X}
    (h : s.Fulfills e ι r q)
    (hl : r.Local ι) (hp : 0 < r.rate p)
    {y} (hy : IsRoot y) (hr : IsGeoRay (s.display e h.pos y))
    {b c} (hd : q.Descends b c) :
    displacement 0 (s.display e h.pos y 1) = unitSlope (X.rank - (b+c)) b c := by
  obtain ⟨d,hp',hi⟩ := hl.tiny_hit hy
  let t := r.rate p * d
  have ht : 0 < t := mul_pos hp (by exact_mod_cast hp')
  have eq : s.display e h.pos y t = ⟨(q.ramp 0 r.g).pt e h.pos t⟩ := by
    ext
    exact h.hit hy ht.le hi le_rfl
  have hs := (h.good.ramp 0 r.g).sends_eval e h.pos ht.le
  rw [← eq] at hs
  have : RankCC (e.system (X.row h.pos)) := BTMetric.rankCC _
  simpa [hd.law h.good] using hs.displacement_radial ht hr (s.display_zero ..) zero_le_one

namespace Flow

variable {B : Base} {s : Spindle B.R} {d : Flow B s}
  {T : PlaceTower} {w : ℝ} {e : (B.prime p).Eval} {ι : F →+* Cp p} {r : Request F}

omit [BoxBranchAPI] [HaveCanSpec] [EvalRank] in
theorem ray (joint : (d.marking T).JointAt p) (ok : Allowed B T w e ι r)
    (hx : 0 < (s.X w).rank)
    (hS : ∃ S : Study (Tilt p (Cp p)), S.Domain Set.univ)
    {y} (hy : IsRoot y) :
    IsGeoRay ((d.stream w p ι r).display e hx y) :=
  Stream.display_ray hS (d.visible ok hx) (joint e) hy

namespace Good

theorem velocity [Full B.R] (hs : s.Valid B.pal Set.univ 1)
    (hd : d.Good T) (joint : (d.marking T).JointAt p)
    (ok : Allowed B T w e ι r) (hx : 0 < (s.X w).rank)
    (hS : ∃ S : Study (Tilt p (Cp p)), S.Domain Set.univ)
    {y} (hy : IsRoot y) :
    displacement 0 ((d.stream w p ι r).display e hx y 1) =
      unitSlope (w - (r.A.mass + r.a * r.area))
        (r.b * r.area) (r.A.mass + (r.a-r.b)*r.area) := by
  rw [(hd.fulfills hs ok).velocity ok.uniform ok.fits.rate_pos hy
    (ray joint ok hx hS hy) (hs.descends trivial ok.fits),
    (hs.holds ok.fits.width_pos.le).rank]
  congr 1
  ring

end Good

namespace QuotLaw

theorem velocity [Full B.R] (h : d.QuotLaw T p) (hs : s.Valid B.pal Set.univ 1)
    (joint : (d.quotients T).JointAt p)
    (ok : Allowed B T w e ι r) {Z f} (ex : s.Exit w r Z f) (hz : 0 < Z.rank)
    (hS : ∃ S : Study (Tilt p (Cp p)), S.Domain Set.univ)
    {y} (hy : IsRoot y) :
    let b := r.b * r.area
    let c := r.A.mass + (r.a-r.b)*r.area - B.R.rank ((s.X w).map Z f).ker.obj
    displacement 0 (((d.stream w p ι r).push Z f).display e hz y 1) =
      unitSlope (Z.rank - (b + c)) b c :=
  (h.fulfills ok ex).velocity ok.uniform ok.fits.rate_pos hy
    (Stream.display_ray hS (d.quot_visible ok ex hz) (joint e) hy)
    ((hs.descends trivial ok.fits).push
      (fun _ _ _ _ => hs.kernel_level ex trivial ok.fits.width_pos.le ..))

end QuotLaw
end Flow
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
