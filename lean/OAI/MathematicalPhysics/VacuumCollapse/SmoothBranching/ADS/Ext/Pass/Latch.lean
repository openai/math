module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Stave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Lattice

/-!
# Latching a pair of patches

For activations, we'll work often with a symmetry of the full stave
geometry (as part of periodicity). It's useful to mark a pair of patches
by just asking for correspondence of positions and flashes. This file
gives the associated facts.

In particular we have continuation along a ruling, to any other flash
on the ruling: we argue using slope pairing from the full symmetry,
together with deck consistency in each snapshot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc DSL Stave Rotate

variable [Zoom]

/-- Simple criterion for pairing. -/
structure Latch (f g : Wing K) (i : Iso) (a b : Coord K) : Prop where
  left : Flash f a
  right : Flash g b
  pos : g.chart.pos b = i.pos (f.chart.pos a)

/-- Invariance on poses. -/
def Latched {Y : Type} (group : Credit.Lattice) (f : K → Wing K)
    (F : K × K × Coord K → Y) : Prop :=
  ∀ ⦃v v' t z⦄, group.Jump v v' t z →
    ∀ ⦃a b⦄, Latch (f v) (f v') (.az t z) a b →
      ∀ w, F (v', w, b) = F (v, w, a)

/-- Main latch facts. -/
structure LatchLaw (r : Gear) (f g : Wing K) (i : Iso) : Prop where
  left {a} : Flash f a → ∃ b, Latch f g i a b
  right {b} : Flash g b → ∃ a, Latch f g i a b
  left_of_pos {a b} : Flash f a → g.Lit b →
    g.chart.pos b = i.pos (f.chart.pos a) → Latch f g i a b
  right_of_pos {a b} : Flash g b → f.Lit a →
    g.chart.pos b = i.pos (f.chart.pos a) → Latch f g i a b
  paired {a b} : Latch f g i a b → Paired r.pitch r.ratio i f g a b
  along {a b s} : Latch f g i a b →
    Flash f (a.1, s) ∨ Flash g (b.1, s) →
    Latch f g i (a.1, s) (b.1, s)

variable {r : Gear} {f g : Wing K} {i : Iso} {a b : Coord K}

theorem LatchLaw.patch (h : LatchLaw r f g i) (l : Latch f g i a b) :
    Patch r.ratio i f g a b := (h.paired l).patch

theorem LatchLaw.slide (h : LatchLaw r f g i) (l : Latch f g i a b) {u}
    (hu : High r.pitch u) (hf : Flash f (a + u) ∨ Flash g (b + u)) :
    Latch f g i (a + u) (b + u) := by
  have p := (h.paired l).halo hu
  have hl := hf.elim id p.flash_iff.mp
  exact ⟨hl, p.flash_iff.mpr hl, p.pos⟩

theorem Latch.symm (l : Latch f g i a b) : Latch g f i.symm b a :=
  ⟨l.right, l.left, by rw [l.pos, Iso.pos_symm_pos]⟩

variable {n n' : K4 → RM}

theorem lit_of_flash (h : f.Aperture r) (ha : Flash f a) : f.Lit a := by
  have hl := h.light (lt_of_lt_of_le (by positivity) ha.canvas)
  exact ⟨1, one_pos, by rw [hl, map_one]⟩

private theorem bright_pos {t} (h : Bright t) : 0 < t := by
  obtain ⟨_, h1, h2⟩ := h
  simpa only [map_zero] using (K.real_strictMono h1).trans_le h2

theorem mate_of_pos (ha : f.Lit a) (hb : f.Lit b) (e : f.chart.pos a = f.chart.pos b) :
    f.Mate a b :=
  ⟨ha, hb, bright_pos ha, bright_pos hb, e⟩

theorem mate_flash_iff (h : f.Legal r n) (m : f.Mate a b) : Flash f a ↔ Flash f b := by
  have p := h.deck m.left m.same
  constructor
  · intro l
    exact ⟨p.shine ▸ l.shine, p.canvas ▸ l.canvas⟩
  · intro l
    exact ⟨p.shine.symm ▸ l.shine, p.canvas.symm ▸ l.canvas⟩

theorem latch_zero_iff (h : f.Legal r n) :
    Latch f f (.az 0 0) a b ↔ Flash f a ∧ f.Mate a b := by
  rw [Iso.az_zero]
  constructor
  · intro l
    refine ⟨l.left, mate_of_pos (lit_of_flash h.aperture l.left)
      (lit_of_flash h.aperture l.right) ?_⟩
    rw [l.pos, Iso.pos_ident]
  · rintro ⟨ha, m⟩
    exact ⟨ha, (mate_flash_iff h m).mp ha, by rw [Iso.pos_ident, m.same.pos]⟩

private theorem int_trans {a b c : K} (h : IntK (a - b)) (g : IntK (b - c)) : IntK (a - c) := by
  simpa only [sub_add_sub_cancel] using h.add g

private theorem patch_change {c} (hg : g.Rich r n') (p : Patch r.ratio i f g a b)
    (m : g.Mate c b) : Patch r.ratio i f g a c := by
  have t := hg.twins m
  exact {
    ruling := t.snd.trans p.ruling
    pos := m.same.pos.trans p.pos
    hit z := (t.hit (by rw [sub_self]; exact IntK.zero)).trans (p.hit z)
    shine := t.shine.trans p.shine
    canvas := t.canvas.trans p.canvas
    hinge := t.hinge.trans p.hinge
    slope := t.slope.trans p.slope
    q := t.q.trans p.q
    p := t.p.trans p.p
    w z := (t.w z).trans (p.w z)
    pol z := (t.pol z).trans (p.pol z)
    theta := int_trans t.theta p.theta
    knit j := int_trans (t.knit j) (p.knit j)
    mask z := int_trans (t.mask z) (p.mask z) }

private theorem paired_change {c} (hg : g.Rich r n') (p : Paired r.pitch r.ratio i f g a b)
    (m : g.Mate c b) : Paired r.pitch r.ratio i f g a c := by
  have t := hg.twins m
  have le : r.b ≤ r.pitch := by
    have v := hg.valid
    linarith only [v.lt_pitch, v.η_nonneg.trans v.η_le]
  exact {
    halo h := patch_change hg (p.halo h) (t.mate_shift (h.mono le))
    theta_shift h := (t.theta_shift (h.mono le)).trans (p.theta_shift h)
    knit_shift h := (t.knit_shift (h.mono le)).trans (p.knit_shift h)
    fine_shift h := (t.fine_shift (h.mono le)).trans (p.fine_shift h)
    u_shift h z := (t.u_shift (h.mono le) z).trans (p.u_shift h z) }

/-! ## Along the ruling -/

/-- Matching requested only on the left, and just slope pairing. -/
private def Forward (f g : Wing K) (i : Iso) : Prop :=
  ∀ ⦃a⦄, Flash f a → ∃ c, Latch f g i a c ∧ c.2 = a.2 ∧ SlopePair i f g a.1 c.1

private theorem slope_symm {l l'} (h : SlopePair i f g l l') : SlopePair i.symm g f l' l := by
  intro y a b br
  have ⟨eq, hp, leg⟩ := h y br.symm
  exact ⟨eq.symm, (congrArg i.symm.pos hp |>.trans (Iso.pos_symm_pos ..)).symm, leg.symm⟩

private theorem mate_right {c} (hg : g.Legal r n') (l : Latch f g i a c)
    (lit : g.Lit b) (hp : g.chart.pos b = i.pos (f.chart.pos a)) :
    g.Mate b c :=
  mate_of_pos lit (lit_of_flash hg.aperture l.right) (hp.trans l.pos.symm)

private theorem Forward.extend (h : Forward f g i)
    (hg : g.Legal r n') (hf : Flash f a)
    (lit : g.Lit b) (hp : g.chart.pos b = i.pos (f.chart.pos a)) :
    Latch f g i a b ∧ b.2 = a.2 := by
  obtain ⟨c, l, e, -⟩ := h hf
  have m := mate_right hg l lit hp
  exact ⟨⟨hf, (mate_flash_iff hg m).mpr l.right, hp⟩, (hg.chart.deck_snd m.same).trans e⟩

private theorem Forward.by_slope {l l' s}
    (h : Forward f g i) (hf : f.Legal r n) (hg : g.Legal r n')
    (hp : SlopePair i f g l l') (fl : Flash f (l, s)) :
    Latch f g i (l, s) (l', s) := by
  let y := f.warp.slope (l, s)
  have e : f.warp.unbend (l, y) = (l, s) := Prod.ext rfl (hf.warp.aff_slope l s)
  have lit := lit_of_flash hf.aperture fl
  have pair := hp y
  dsimp only at pair
  rw [e] at pair
  obtain ⟨eq, pos, -⟩ := pair (.inl lit)
  have ⟨q, snd⟩ := h.extend hg fl (show Bright _ from eq.symm ▸ lit) pos
  rwa [show g.warp.unbend (l', y) = (l', s) from Prod.ext rfl snd] at q

private theorem Forward.along {s}
    (h : Forward f g i) (hf : f.Legal r n) (hg : g.Rich r n')
    (l : Latch f g i a b) (fl : Flash f (a.1, s)) :
    Latch f g i (a.1, s) (b.1, s) := by
  -- Use a partner with slope-pairing to continue to s.
  obtain ⟨c, lc, _, p⟩ := h l.left
  have there := h.by_slope hf hg.toLegal p fl
  -- Pass from c to b, which is a deck change.
  have m := mate_right hg.toLegal l (lit_of_flash hg.aperture lc.right) lc.pos
  have m' := (hg.twins m).along (lit_of_flash hg.aperture there.right)
  exact (h.extend hg.toLegal fl m'.right (m'.same.pos.symm.trans there.pos)).1

private theorem BridgePair_slope {U z}
    (p : BridgePair r.pitch r.ratio U i true f g z a b) : SlopePair i f g a.1 b.1 := by
  simpa only [add_zero] using p.slope rfl High.zero

/-- With full matching, the simple latch criterion suffices. -/
theorem latchLaw {zs} (hf : f.Rich r n) (hg : g.Rich r n')
    (h : WingMatch r.pitch r.ratio zs Set.univ i true f g)
    (hzs : zs.Nonempty) : LatchLaw r f g i := by
  obtain ⟨_, hz⟩ := hzs
  have forth : Forward f g i := by
    intro a ha
    obtain ⟨b, p⟩ := h.left hz ha (Set.mem_univ _)
    have t := p.here.patch
    exact ⟨_, ⟨ha, t.flash_iff.mpr ha, t.pos⟩, t.ruling, BridgePair_slope p⟩
  have back : Forward g f i.symm := by
    intro b hb
    obtain ⟨a, p⟩ := h.right hz hb (Set.mem_univ _)
    have t := p.here.patch
    have l : Latch f g i a b := ⟨t.flash_iff.mp hb, hb, t.pos⟩
    exact ⟨_, l.symm, t.ruling.symm, slope_symm (BridgePair_slope p)⟩
  have uns : ∀ ⦃a b⦄, Latch g f i.symm b a → Latch f g i a b := by
    intro a b l; simpa only [Iso.symm_symm] using l.symm
  constructor
  · intro a ha; exact (forth ha).imp fun _ l => l.1
  · intro b hb; exact (back hb).imp fun _ l => uns l.1
  · intro _ _ ha lit hp; exact (forth.extend hg.toLegal ha lit hp).1
  · intro _ _ hb lit hp
    exact uns (back.extend hf.toLegal hb lit (by rw [hp, Iso.pos_symm_pos])).1
  · intro a b l
    obtain ⟨c, p⟩ := h.left hz l.left (Set.mem_univ _)
    have t := p.here.patch
    have lc : Latch f g i a c := ⟨l.left, t.flash_iff.mpr l.left, t.pos⟩
    exact paired_change hg p.here
      (mate_right hg.toLegal lc (lit_of_flash hg.aperture l.right) l.pos)
  · rintro a b s l (fl | fl)
    · exact forth.along hf.toLegal hg l fl
    · exact uns (back.along hg.toLegal hf l.symm fl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
