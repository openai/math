module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Route
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Layout
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Edge


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField Meridian Long

/-- Terminal placement takes every eligible point and unstable tangent to
the turn regime. -/
public structure Route.LaidOut [Scale] (r : Route) (T : Tip.Turn) : Prop where
  good : T.Good
  bend {x : Plane} {b : 𝓡} (hx : r.clear r.N 2 x) (hb : |b| ≤ 1/4) :
    let y := r.Y r.N x
    let dy := fderiv 𝓡 (r.Y r.N) x (eu + b • ev)
    T.Bend y.1 y.2 dy.1 dy.2

namespace Meander

open Filter Disk
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

/-!
## Physical placement

The near-column criterion (width i² in placed coordinates) fits
within the o(i) criterion of `Grade`. We used i for vacancy clearance.
Round on a much finer width, nib(i), fine even for the later stretches:
nested well inside their allowance `Tip.Turn.cusp`. All these widths
still have norm one.
-/

def nib (i : 𝓡) := (i^2)^100 / clogN^100 * i

structure Frame (i H B : 𝓡) : Prop where
  pos : 0 < i
  tiny : i ≺ₐ 1
  norm : ‖i‖ = 1
  width : Fat H
  limited : Limited B
  right : 1 + 22*H ≤ B

def abscissa (H B x : 𝓡) := B + -H*x
def altitude (t : 𝓡) := -0.95 + Z*t

def stripes (i H B : 𝓡) : Tip.Turn where
  center j := abscissa H B (column j)
  w := i^2
  h := 1/50
  R := B + 22*H

variable {i H B : 𝓡}

namespace Frame

open Tip.Turn (gap)

variable {x t : 𝓡} {a j : Bool}

local notation "T" => stripes i H B
local notation "A" => abscissa H B

lemma offset :
    A x - (T).center j = -H * (x-column j) :=
  (add_sub_add_left_eq_sub ..).trans (mul_sub ..).symm

lemma clearance :
    gap a (altitude t) = 1/50 + Z * level a t := by
  cases a <;>
    simp [Tip.Turn.gap, Tip.Turn.inward, inward, height, level, altitude, Tip.topZ, Z] <;> ring

lemma side :
    gap a (altitude t) ≤ (T).h ↔ level a t ≤ 0 := by
  rw [clearance]
  change 1/50 + _ ≤ 1/50 ↔ _
  rw [add_le_iff_nonpos_right]
  nth_rw 1 [← mul_zero Z]
  exact mul_le_mul_iff_right₀ Z_fat.pos

variable (f : Frame i H B)

include f

lemma one : 1 ≤ (T).R := by
  change 1 ≤ B + 22*H
  linear_combination f.right + 44*f.width.pos

lemma bounds (h : |x| ≤ 22) :
    (T).R⁻¹ ≤ A x ∧ A x ≤ (T).R := by
  obtain ⟨l, r⟩ := abs_le.mp h
  have p := f.width.pos
  refine ⟨(inv_le_one_of_one_le₀ f.one).trans ?_, ?_⟩
  · unfold abscissa
    linear_combination f.right + H*r
  · change B + -H*x ≤ B + 22*H
    linear_combination H*l

lemma good : (T).Good := by
  have p j := f.bounds (x := column j) (by cases j <;> norm_num [column])
  have s : 1 ≼ₐ A (column true) - (T).center false := by
    rw [offset]
    ctrop [f.width.unit, column_sep (show true ≠ false by decide)]
  refine ⟨f.one, ?_, fun j => (p j).1, fun j => (p j).2, s,
    ?_, ?_, ?_, pow_pos f.pos _, ?_, ?_⟩ <;> dsimp [stripes]
  · actrop [f.limited, f.width.limited]
  · norm_num
  · norm_num
  · ctrop
  · ctrop [f.tiny]
  · rw [norm_pow, f.norm, one_pow]

lemma near (n : |A x - (T).center j| ≤ (T).w) :
    x - column j ≺ₐ i := by
  rw [offset] at n
  change _ ≤ i^2 at n
  ctrop [n, f.width.unit, f.pos, f.tiny]

lemma far (s : (T).cusp ≤ |A x - (T).center j|) :
    nib i ≤ |x - column j| := by
  rw [offset] at s
  change (i^2)^100 / clogN^100 ≤ _ at s
  unfold nib
  actrop [s, f.width.limited, f.pos, f.tiny]

lemma panel (n : |x - column j| ≤ nib i) (p : level a t ≤ 0) :
    (T).panel a j (A x) (altitude t) := by
  refine ⟨?_, side.mpr p⟩
  rw [offset]
  change _ ≤ i^2
  unfold nib at n
  actrop [n, f.width.limited, f.pos, f.tiny]

variable {y v : Plane} (g : Grade i (nib i) y v)

include g

omit f in
lemma depth (a) : 1/1000 ≤ gap a (altitude y.2) := by
  rw [clearance, Z]
  linear_combination 3.8 * g.level_lb a

omit f in
lemma inside : |altitude y.2| < Tip.topZ := by
  have l := depth g false
  have r := depth g true
  simp [Tip.Turn.gap, Tip.Turn.inward] at l r
  exact abs_lt.mpr ⟨by linear_combination l, by linear_combination r⟩

lemma clear (n : |A y.1 - (T).center j| ≤ (T).w) :
    (T).w ≤ |gap a (altitude y.2) - (T).h| := by
  rw [clearance]
  change i^2 ≤ |1/50 + _ - 1/50|
  rw [add_sub_cancel_left]
  ctrop [(g.lanes a j (f.near n)).1, f.pos, f.tiny, Z_fat.unit]

lemma radial (p : (T).panel a j (A y.1) (altitude y.2)) :
    1 ≼ₐ v.1 :=
  ((g.lanes _ _ (f.near p.1)).2 (side.mp p.2)).1

variable {k : 𝓡}

/-- A graded position and tangent have the required bend geometry
after formatting and a scalar adjustment of velocity by k. -/
lemma bend (hk : Fat |k|) :
    (T).Bend (A y.1) (altitude y.2) (k*(-H*v.1)) (k*(Z*v.2)) := by
  obtain ⟨l, r⟩ := f.bounds g.horizontal
  have u : Limited (k*(-H*v.1)) := by actrop [hk.limited, f.width.limited, g.limit.fst]
  have w : Limited (k*(Z*v.2)) := by actrop [hk.limited, Z_fat.limited, g.limit.snd]
  have hu (h : 1 ≼ₐ v.1) : 1 ≼ₐ k*(-H*v.1) := by ctrop [h, hk.unit, f.width.unit]
  refine ⟨l, r, inside g, fun a => by ctrop [depth g a], fun _ _ => f.clear g,
    u.norm, w.norm, ?_, fun _ _ p => sharp_unit u (hu (f.radial g p)), ?_, ?_⟩
  · intro h
    rcases g.vertical with d | ⟨a, j, n, p⟩
    · exact sharp_unit w (by ctrop [d, hk.unit, Z_fat.unit])
    · exact (h a j (f.panel n p)).elim
  · intro a j p
    actrop [w, hu (f.radial g p)]
  · intro a j p s
    obtain ⟨b, d⟩ := (g.lanes _ _ (f.near p.1)).2 (side.mp p.2)
    obtain ⟨c, sign⟩ := d (f.far s)
    refine ⟨by actrop [hu b, c, hk.unit, Z_fat.unit, u, abs_inward a], ?_⟩
    rw [offset, show Tip.Turn.inward a = inward a from rfl]
    refine (mul_pos Z_fat.pos sign).trans_eq ?_
    field_simp (disch := first | exact f.width.ne | exact abs_ne_zero.mp hk.ne)

end Frame

/-! ## Completing the geometric route -/

namespace Slot

open Cusp

variable {p : Pillow} {d o : 𝓡} (s : Slot p d o i)
variable {r : Route} {M : Plane → Plane}

lemma end_near (g : r.Good) (e : Geo.Ends r p d o i M)
    {x} (hx : r.clear r.N 2 x) :
    ∀ᶠ v in 𝓝 x, Mark o i v ∧ r.Y r.N v = Geo.finalMap p d M v := by
  have a := g.node (show r.N ∈ r.nodes from ⟨g.N_int, g.N_pos.le, le_rfl⟩)
  have two : 2 ≤ r.score r.N x := (a.score_iff (by constructor <;> norm_num)).mpr hx
  filter_upwards [(a.score_jet x).reg.diff.continuousAt.eventually
    (le_mem_nhds (one_lt_two.trans_le two))] with v hv
  have c := (a.score_iff (b := 1) (by constructor <;> norm_num)).mp hv
  refine ⟨⟨fun {k} dk => ?_, fun {k} ck => ?_⟩, e.eq c⟩
  · simpa [Route.eps, dk, e.outer_eq] using c k dk.center
  · rw [← e.inner_eq]
    refine le_trans ?_ (c k ck)
    rw [one_mul, Route.eps]
    split
    · exact a.eo_lb
    · exact le_rfl

include s in
lemma lay_out :
    ∃ M T, Geo.Finish M ∧
      ∀ r : Route, r.Good → Geo.Ends r p d o i M → r.LaidOut T := by
  have pδ : 0 < nib i := by unfold nib; ctrop [s.inner_pos]
  have fine : nib i ≺ₐ i := by unfold nib; ctrop [s.inner_small, s.inner_pos]
  obtain ⟨ν, h⟩ := tune s.width pδ (by simp [nib, norm_pow, s.inner_norm])
  obtain ⟨H, B, M, width, limited, right, finish, q⟩ :=
    s.display h.toAspect (limited_ofNat 22) h.act h.compact
  have f : Frame i H B := ⟨s.inner_pos, s.inner_small, s.inner_norm, width, limited, right⟩
  refine ⟨_, _, finish, fun r g e => ⟨f.good, fun {x b} hx hb => ?_⟩⟩

  -- Read off the germ at a terminal mark from one of the layout zones.
  have n := end_near g e hx
  obtain ⟨U, X, k, w, box, clear, hk, hw, dX, raw⟩ :=
    s.inspect h.toAspect n.self_of_nhds.1 hb
  let C := op s.τ (nib i) ν
  have eq : r.Y r.N =ᶠ[𝓝 x] fun y => (B, -0.95) + diag (-H) Z (C (U.map ν (X y))) := by
    filter_upwards [n, raw] with y a z
    rw [a.2, q _ a.1, z]

  -- Tangent in corrected zone coordinates; compose with placement.
  have l : Limited i := by actrop [s.inner_small]
  obtain ⟨v, dv, grade⟩ := Grade.tangent h l hw fine box clear
  have j := (HasRegularDerivAlongAt.const (B, -0.95)).add ((diag_d (-H) Z _ _).comp dv)
  have t := cd_congr ((cd_smul_dir (j.of_eq (zero_add _)) k).comp dX) eq
  rw [eq.self_of_nhds, fderiv_eq_dirDerivWithin t.eqn]
  exact f.bend grade hk

end Slot

end Meander

/-- A5.4. A folding route, ending with the meander layout. -/
public theorem Meander.exists_route :
    ∃ K : ℕ, ∀ [Scale] (p : Atlas), p.Good →
    ∀ D : ℝ, 1 < D →
    ∃ (r : Route) (T : Tip.Turn),
      r.Good ∧ r.Starts clogN⁻¹ (p.place ∘ p.pillow.proj) ∧ ‖r.q r.N‖ = D ∧
        r.LaidOut T ∧ r.Cheap D K := by
  obtain ⟨K, F⟩ := Geo.exists_route
  refine ⟨K, ?_⟩
  intro _ p hp D hD
  obtain ⟨d, o, i, a, t⟩ := F p hp D hD
  obtain ⟨s⟩ := Meander.slot hp.pillow a
  obtain ⟨M, T, m, l⟩ := s.lay_out
  obtain ⟨r, g, b, e, z, k⟩ := t M m
  exact ⟨r, T, g, b, e, l r g z, k⟩

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
