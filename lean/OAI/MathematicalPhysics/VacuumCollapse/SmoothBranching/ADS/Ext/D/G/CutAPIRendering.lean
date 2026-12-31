module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Post
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Kit

/-!
# Transition waves: rendering the marker

See ADS `dann`, F.C2. Real formula given the data and the Lyre
projector step scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

namespace Lyre.Kit

variable (k : Kit m ℝ) (scale : ℝ) (w : ℝ × ℝ) (P : Post m ℝ) (e : Leaf m)

def displacementR (h : Hue m) (l : Launch ℝ) : Launch ℝ :=
  let s := k.b.spindle h
  s.delta (s.center l) w.1 w.2

def packetR (h : Hue m) (a : Coord ℝ) : ℝ × Launch ℝ × Sym ℝ :=
  let t := k.b.packet h a
  (t.1, t.2.1 + k.displacementR w h a.1, t.2.2)

def psiR (h : Hue m) (l : Launch ℝ) : ℝ :=
  k.b.penMask h ((k.b.spindle h).center l) (l + k.displacementR w h l)

def gustR (a : Coord ℝ) (n : ℝ) : ℝ :=
  k.b.pen e.hue e.pool e.val 1 n (k.packetR w e.hue a)

def tintR (h : Hue m) (a : Coord ℝ) : ℝ :=
  Real.smoothTransition (10 * (k.b.wing h).shine a.1 - 8) *
    Real.smoothTransition (10 * (k.b.wing h).canvas a - 5) *
    k.cut ((k.b.wing h).chart.pos a)

def braceR (a : Coord ℝ) : KMR :=
  (k.tintR e.hue a : ℂ) • k.badgeR scale e.hue (k.b.vel e.pool e.val) e.pol a

variable [E.Size] (I : Launch ℝ → ℝ → ℂ)

def flagR (θ : Mode m ℝ) (a : Coord ℝ) : ℂ :=
  let ψ := θ (Yard.clock e.hue .mask) + k.psiR w e.hue a.1
  let n := Post.Raw.note k.b e.hue e.pool ψ
  (Post.Raw.badge P k.b e.hue e.pool ψ : ℂ) * I a.1 (k.b.plot e.hue n) *
    Complex.exp (k.gustR w e a n * Complex.I) *
    Complex.exp (Complex.ofReal (2 * Real.pi * (e.tone n ⬝ᵥ θ)) * Complex.I)

def pixelR (θ : Mode m ℝ) (a : Coord ℝ) : KMR :=
  k.flagR w P e I θ a • k.braceR scale e a

def seedR (z : Mode m ℝ × K4R) : KMR :=
  let c := (k.b.wing e.hue).chart
  Stave.flareR 5 (c.pad z.2) • ∑ j, (c.share j z.2 : ℂ) •
    k.pixelR scale w P e I z.1 (c.back j z.2)

end Lyre.Kit

variable [Zoom]

theorem Leaf.reads_hard (e : Leaf m) {n : K} {x : Hy ℝ} (hn : Reads n x) :
    Reads (e.hard n) (e.hard x) := by
  let t {R : Type} [Field R] : Knots m R := fun p =>
    if p = e.pool then Label.single e.val 1 else 0
  have h : Reads (t (R := K)) (t (R := ℝ)) := by
    intro p
    unfold t
    by_cases hp : p = e.pool
    · simp only [ite_eq_left hp]
      have hs (j : Fin 24) : Reads (if e.val = j then 1 else (0 : K)) (if e.val = j then 1 else 0) := by
        by_cases he : e.val = j
        · simp only [ite_eq_left he]; exact .one
        · simp only [ite_eq_right he]; exact .zero
      intro i
      exact (hs _).sub (hs _)
    simp only [ite_eq_right hp]
    exact Reads.zero
  exact h.pair (fun p i => hn.mul (h p i))

theorem Leaf.model_tone [E.Size] (e : Leaf m) : Models (e.tone (R := K)) e.tone := by
  intro n _ x hn
  have h := e.reads_hard hn
  intro i
  simp only [tone, Yard.embed]
  rcases (dial m).symm i with ⟨j, p⟩ | _
  · by_cases he : j = e.hue
    · simp only [ite_eq_left he]
      cases p
      · exact Reads.zero
      · exact h.fst _ _
      · exact h.snd _ _
    simp only [ite_eq_right he]
    exact Reads.zero
  exact Reads.zero

theorem Post.model_badge_copy {b : Roll m K} {r : Hy (Roll m ℝ)}
    {P : Post m K} {Q : Hy (Post m ℝ)}
    (c : b.Copy r) (p : P.Renders Q) (h t) :
    Models (P.badge b h t) (Raw.badge Q r h t) := by
  unfold badge Raw.badge
  zread [model_gate, model_beat c.toRenders h t, model_paint, model_note c.toRenders h t,
    model_wrap, c.pool, c.plot h, p.cotton]

namespace Yard

variable {ρ : Type} {y : Yard m ρ}
  {k : Hy (Kit m ℝ)} {scale : Hy ℝ} (f : y.kit.Project k scale)
  {P : Post m K} {Q : Hy (Post m ℝ)} (p : P.Renders Q)

include f

theorem model_tint (h) :
    Models (y.tint h) (k.tintR h) := by
  unfold tint sprout pop Kit.tintR
  have d := f.roll.wing h
  zread [f.cut, d.shine, d.canvas, d.chart.pos]

theorem model_brace (e) :
    Models (y.brace e) (k.braceR scale e) := by
  intro _ _ _ ha
  have v := (f.roll.vel.apply e.pool).apply e.val
  exact (model_tint f e.hue trivial ha).ofK.smul (f.badge _ v _ trivial ha)

variable {σ : ρ → K} {w : Hy (ℝ × ℝ)} (hw : Reads (y.wind σ) w)
include hw

theorem model_displacement (h) :
    Models (y.displacement h σ) (k.displacementR w h) := by
  have d := f.roll.spindle h
  unfold displacement Kit.displacementR Spindle.delta pivot
  zread [d.azim, d.tilt, d.center, hw]

theorem model_packet (h) :
    Models (y.packet h σ) (k.packetR w h) := by
  unfold packet Kit.packetR
  zread [model_displacement f hw h, f.roll.packet h]

theorem model_psi (h) :
    Models (y.psi h σ) (k.psiR w h) := by
  intro _ _ _ hl
  exact f.roll.penMask h ((f.roll.spindle h).center trivial hl) trivial
    (hl.add (model_displacement f hw h trivial hl))

theorem reads_gust (e) {a : Coord K} {r : Hy (Coord ℝ)} (ha : Reads a r)
    {n : K} {x : Hy ℝ} (hn : Reads n x) :
    Reads (y.gust e σ a n) (k.gustR w e r x) :=
  f.roll.pen e.hue e.pool e.val .one hn trivial (model_packet f hw _ trivial ha)

variable [E.Size] {I : Ink ρ} {J : Hy (Launch ℝ → ℝ → ℂ)}
  (hI : Models (Function.uncurry (I σ)) (Function.uncurry J))

include p hI

theorem reads_flag (e) {θ : Mode m K} {v : Hy (Mode m ℝ)}
    (ht : Reads θ v) {a : Coord K} {r : Hy (Coord ℝ)} (ha : Reads a r) :
    Reads (y.flag P e I θ σ a) (k.flagR w Q e J v r) := by
  have hm := (ht.apply (clock e.hue .mask)).add (model_psi f hw e.hue trivial ha.fst)
  have hn := Post.model_note f.roll.toRenders e.hue e.pool trivial hm
  have b := Post.model_badge_copy f.roll p e.hue e.pool trivial hm
  have i := hI trivial (ha.fst.pair (f.roll.plot e.hue trivial hn))
  have t := e.model_tone trivial hn
  exact ((b.ofK.mul i).mul (reads_gust f hw e ha hn).phase).mul
    (Reads.sum fun j _ => (t.apply j).mul (ht.apply j)).wave

/-- Marker rendered, at the sky with given wind and ink. -/
theorem model_seed (e) :
    Models (fun z : Mode m K × K4 => y.seed P e I (z.1, σ, z.2))
      (k.seedR scale w Q e J) := by
  intro _ _ _ hz
  have c := (f.roll.wing e.hue).chart
  refine (Stave.reads_flareR 5 (c.pad trivial hz.snd)).smul (Reads.sum fun j _ => ?_)
  have ha := c.back j trivial hz.snd
  exact (c.share j trivial hz.snd).ofK.smul
    ((reads_flag f p hw hI e hz.fst ha).smul (model_brace f e trivial ha))

end Yard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
