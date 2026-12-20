module
public import OAI.NumberTheory.EllipticRank.FW.Face
public import OAI.NumberTheory.EllipticRank.FW.Vertex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

@[internal] def terminal (p : ★(Stage)) : Scene p := ★(Board.terminal p)

@[internal] def miss (p : ★(Stage)) (i : Color) (x : ★(Glyph)) : Scene p :=
  ★(Board.one p i x)

namespace Cube
variable {p : ★(Stage)} (a : Cube p V)

/-- Terminal fog kernel. -/
def sheet : V.Sub := a.drop (terminal p) F

/-- For non-fog color `i`, the arm at terminal obtained by resetting `i`
(with glyph `x`) and completing. Lives in `sheet`, of dimension ~48
in signal units. -/
def ink (i : Color) (x : Glyph) : V.Sub := a.arm (miss p i (std x)) i

theorem ink_in (i x) (nf : i ≠ F) : a.ink i x ≤ a.sheet := by
  have h := a.ride_drop (miss p i (std x)) i F nf
  rw [show (miss p i (std x)).fill i = terminal p by
    standardize with nf; exact Board.one_push p i nf x] at h
  exact h

theorem sheet_bound : a.sheet.dim ≤ a.signal * 48 + 3 * a.δ := by
  have h := (a.fog_bill (terminal p) (by standardize; rfl)).2
  rw [show (terminal p).count = 48 by standardize; exact Board.count_terminal p] at h
  simpa [sheet] using h

theorem mark_bound (x) : (a.ink M x).dim ≤ a.signal + 3 * a.δ := by
  have h := (a.arm_bill (s := miss p M (std x)) (by standardize; rfl) mark_nf).2
  rw [show (miss p M (std x)).count = 1 by standardize; exact Board.count_mark _ _ rfl] at h
  simpa [ink] using h

theorem mark_incident {i : Hue} {x y : Glyph}
    (nf : i ≠ fog) (h : Compat i y mark x) :
    a.signal - 8 * a.δ ≤ (a.ink M x ⊓ a.ink (std i) y).dim := by
  obtain ⟨s,fresh,count,e,f⟩ :
      ∃ s : Scene p, s.Fresh ∧ s.count = 1 ∧
        s.fill (std i) = miss p M (std x) ∧
        s.fill M = miss p (std i) (std y) := by
    standardize
    have nm : mark ≠ fog := by decide
    refine ⟨Board.pair p nf nm h,?_,?_,Board.pair_push p nf nm h⟩
    · simp [Board.pair]
    · apply Board.count_mark; simp [Board.pair]
  have r := a.common_lower fresh (i := std i) (by standardize; exact nf)
    mark_nf (by standardize; exact h.ne)
  rw [count,e,f] at r
  simpa [ink] using r

theorem contrast (x) : (a.ink B x ⊓ a.ink R x).dim ≤ 12 * a.δ := by
  obtain ⟨s,fresh,count,e,f,state⟩ :
      ∃ s : Scene p, s.Fresh ∧ s.count = 0 ∧
        s.fill R = miss p B (std x) ∧
        s.fill B = miss p R (std x) ∧
        ★(s.n red = 0 ∧ s.n blue = 0) := by
    standardize
    have hr : red ≠ fog := by decide
    have hb : blue ≠ fog := by decide
    have h : Compat red x blue x := rfl
    have g := Board.pair_push p hr hb h
    exact ⟨_,rfl,Board.count_rb _ _ rfl rfl rfl,g.1,g.2,rfl,rfl⟩
  have r := a.common_upper fresh state
  rw [count,e,f] at r
  simpa [ink] using r

/-- Mark/blue intersection. Large leak against same-glyph red, small leak
against red for orthogonal glyphs. Uses mark dimension ~1,
mark intersections ~1 when compatible, and same-glyph red-blue
intersection ~0. -/
def point (x : Glyph) : V.Sub := a.ink M x ⊓ a.ink B x

theorem point_in (x) : a.point x ≤ a.sheet :=
  le_trans inf_le_left (a.ink_in _ _ mark_nf)

theorem diagonal (x) : a.signal - 20 * a.δ ≤ (a.point x).leak (a.ink R x) := by
  have h : a.signal - 8 * a.δ ≤ (a.point x).dim :=
    a.mark_incident (i := blue) (by decide) (show Compat blue x mark x from rfl)
  have k : (a.point x ⊓ a.ink R x).dim ≤ 12 * a.δ :=
    (Sub.dim_mono (inf_le_inf (show a.point x ≤ a.ink B x from inf_le_right) le_rfl)).trans
      (a.contrast x)
  rw [Sub.leak]; linarith only [h,k]

theorem off {x y} (h : Glyph.Orthogonal x y) :
    (a.point y).leak (a.ink R x) ≤ 11 * a.δ := by
  refine (Sub.leak_mono_left (show a.point y ≤ a.ink M y from inf_le_left) _).trans ?_
  have l : a.signal - 8 * a.δ ≤ (a.ink M y ⊓ a.ink R x).dim :=
    a.mark_incident (i := red) (by decide) h
  rw [Sub.leak]; linarith only [l,a.mark_bound y]

end Cube
end OAI.NumberTheory.EllipticRank.FW
