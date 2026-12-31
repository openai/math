module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Signal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap

/-!
# Zoom and horizontal comparison

Compatibility square for zooming paired apertures while increasing
the layout at both ends. The formula is proved at cells and high
ticks, then elevated to the enhancements by signal detection.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)

variable {N : Layout S}
    {D : Dock z F N} {E : Dock w F N} {θ : Enh D.D E.D}
    (T : Wake H D E θ)

open DG.Brand

variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    {r : Antenna H a a'} {m : S.Move}
    {v : z.Y F L} {X : x.Spool} {X' : y.Spool}
    {k : Wind L N} {t : Line ℚ d}

namespace Aperture.Zoom

variable (q : a.Zoom A D k m) (α : a.Inked A m) (δ : a.Inked D m)
    (u : (Winch.boost k).Tight A D)

include α δ u in
theorem ink_word (X) (ht : a.Sees v t) :
    trail (a.ink A m v X t) *
      (Galley.pulse (corner d t.level) (A.cell v X) (sig q.iso) *
        listen (corner d t.level) (a.lamp D m) (trail ((Winch.boost k).line A D v X))) =
      trail (a.ink D m (v.enlarge k.roles) X t) := by
  have h := ((Spells.sig q.iso).pulse (corner d t.level) (A.cell v X)).mul
    ((Spells.trail (u.iso v X)).listen (corner d t.level) (a.lamp D m))
  have g := (Spells.trail (α.iso v X _ ht)).mul h
  exact g.eq (Spells.trail (δ.iso (v.enlarge k.roles) X t ht)) (q.ink v X t ht)

end Aperture.Zoom

namespace Antenna

variable {W} (α : a.Inked A m) (β : a'.Inked B m)
    (p : r.Ready W m)

include α β p in
theorem Ready.ink_word (h : W.Underway)
    (c : Cover g X X') {e} (page : r.Certified W v t e) (ht : a.Sees v t) :
    push g.pour (trail (a.ink A m v X t)) *
      (pulse (corner d t.level) (A.cell v X) (r.tag W m) *
        listen (corner d t.level) (a'.lamp B m) (trail (W.start v c))) =
      sig (c.zip e).step * trail (a'.ink B m (W.echo v) X' t) := by
  let l := corner d t.level
  have h1 := ((Spells.of_fit p.fits).pulse l (A.cell v X)).mul
    ((Spells.trail (h.iso v c)).listen l (a'.lamp B m))
  have h2 := ((Spells.trail (α.iso v X _ ht)).push g.pour).mul h1
  have h3 := (Spells.sig (c.zip e).step).mul
    (Spells.trail (β.iso _ X' _ ((r.sees W v t).mp ht)))
  exact h2.eq h3 (p.ink v c ht page)

end Antenna

variable {W T}

omit [Db.Law] in
theorem Strap.boost_word (h : W.Underway) (j : T.Underway)
    (s : (Strap.boost k).Ready W T)
    (v) (c : Cover g X X') :
    vertex (A.cell v X) ((Strap.boost k).tag W T) *
      (push ((Winch.boost k).send B E) (trail (W.start v c)) *
        trail ((Winch.boost k).line B E (W.echo v) X')) =
      push θ (trail ((Winch.boost k).line A D v X)) * trail (T.start (v.enlarge k.roles) c) := by
  have l : (Winch.boost k).Tight A D := s.left
  have r : (Winch.boost k).Tight B E := s.right
  have h1 := ((Spells.trail (h.iso v c)).push ((Winch.boost k).send B E)).mul
    (Spells.trail (r.iso (W.echo v) X'))
  have h2 := ((Spells.of_fit s.fits).vertex (A.cell v X)).mul h1
  have h3 := ((Spells.trail (l.iso v X)).push θ).mul (Spells.trail (j.iso (v.enlarge k.roles) c))
  exact h2.eq h3 (s.step v c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

private theorem paste {G : Type*} [Group G]
    {A B D E S a d d' zA zB zB' W w T l l' r h : G}
    (small : A * (a * W) = S * B)
    (large : D * (d' * T) = S * E)
    (left : A * (zA * l) = D)
    (right : B * (zB' * r) = E)
    (strap : h * (w * r) = l' * T)
    (across : W * zB' = zB * w)
    (down : l * d' = d * l') :
    a * zB = zA * (d * h) := by
  refine mul_left_cancel (a := A) (mul_right_cancel (b := w * r) ?_)
  rw [mul_assoc A, mul_assoc a, ← mul_assoc zB, ← across, mul_assoc W,
    ← mul_assoc a, ← mul_assoc A, small, mul_assoc S, right]
  rw [← large, ← left, mul_assoc A, mul_assoc A, mul_assoc zA, mul_assoc zA,
    mul_assoc d, strap, ← mul_assoc l, down, mul_assoc d]

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)

variable {N : Layout S}
    {D : Dock z F N} {E : Dock w F N} {θ : Enh D.D E.D}
    (T : Wake H D E θ)

open DG.Brand

variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {a' : Aperture w F d}
    {r : Antenna H a a'} {m : S.Move}
    {v : z.Y F L} {X : x.Spool} {X' : y.Spool}
    {k : Wind L N} {t : Line ℚ d}

/-- Data for comparing two zooms. -/
structure Radar (W : Wake H A B η) (T : Wake H D E θ)
    (k : Wind L N) (r : Antenna H a a') (m : S.Move) where
  α : a.Inked A m
  β : a'.Inked B m
  δ : a.Inked D m
  ε : a'.Inked E m
  small : r.Ready W m
  large : r.Ready T m
  up : (Strap.boost k).Ready W T
  left : a.Zoom A D k m
  right : a'.Zoom B E k m

namespace Radar

variable {W T} (p : Radar W T k r m)

abbrev across :=
  r.tag W m * pre η (sig p.right.iso)

abbrev down :=
  HMul.hMul (α := Brand (Enh A.D (cat ℚ d y.C))) (post (g.pour.post (shape ℚ d)) (sig p.left.iso))
    (pre ((Winch.boost k).send A D) (r.tag T m) *
      post (a'.lamp E m) ((Strap.boost k).tag W T))

theorem fits_across :
    Fits p.across ((g.pour.post (shape ℚ d)).comp (a.lamp A m))
      (((a'.lamp E m).comp ((Winch.boost k).send B E)).comp η) :=
  p.small.fits.trans ((fits _).pre η)

theorem fits_down :
    Fits p.down ((g.pour.post (shape ℚ d)).comp (a.lamp A m))
      (((a'.lamp E m).comp ((Winch.boost k).send B E)).comp η) := by
  have h := (fits p.left.iso).post (g.pour.post (shape ℚ d))
  have l := Hall.Leg.pairFits p.large.fits p.up.fits
  have k := h.trans l
  exact k

theorem high (h : W.Underway) (j : T.Underway)
    (c : Cover g X X') {e} (page : r.Certified W v t e) (ht : a.Sees v t) :
    pulse (corner d t.level) (A.cell v X) p.across =
      pulse (corner d t.level) (A.cell v X) p.down := by
  let u := v.enlarge k.roles
  have small := p.small.ink_word p.α p.β h c page ht
  have large := p.large.ink_word p.δ p.ε j c (v := u) (t := t) page ht
  have left := congrArg (push g.pour) (p.left.ink_word p.α p.δ p.up.left X ht)
  rw [map_mul, map_mul] at left
  have right := p.right.ink_word p.β p.ε p.up.right X' ((r.sees W _ _).mp ht)
  let l := corner d t.level
  have strap := congrArg (listen l (a'.lamp E m)) (Strap.boost_word h j p.up v c)
  rw [map_mul, map_mul, map_mul] at strap
  have i := pulse_cross l (fits p.right.iso) (Spells.trail (h.iso v c)).fits
  rw [listen_comp] at i
  have i' := pulse_cross l p.large.fits (Spells.trail (p.up.left.iso v X)).fits
  rw [listen_after, listen_comp] at i'
  rw [across, down, map_mul, map_mul, map_mul, pulse_pre, pulse_after, pulse_pre, pulse_post]
  have f := paste small large left right strap i i'
  exact f

include p in
theorem positive (v X) :
    Positive (M := y.metal)
      (((g.pour.post (shape ℚ d)).comp (a.lamp A m)).ob (A.cell v X)) := by
  have e : ∀ᶠ i in atTop, a.Sees v (bundle d i) := p.α.opens.high v
  refine e.mono fun i t => ?_
  obtain ⟨Y', ⟨c⟩⟩ := H.k.exists_cover (X ⊗ₒ a.page v (bundle d i))
  have := p.α.iso v X _ t
  let iso := c.step.symm ≪≫ g.pour.h.mapIso (asIso (a.ink A m v X _))
  have b := Db.lands y.E (y.Ws.F Y')
  exact ⟨Cuts.high_iso _ b.1 iso, Cuts.low_iso _ b.2 iso⟩

variable [InkLaw] [PricingAPI] [ComparisonAPI] [SealLaw] [PrismLaw]
    [WakeLaw] [CertLaw] [S.Pulls] [U.CI] [V.CI]

theorem same : p.across = p.down := by
  obtain ⟨c, n⟩ := Course.exists_runs p.α.opens.cover
  have run : A.Runs (c.price d y.good) (1*1)
      (DMap.mk ((g.pour.post (shape ℚ d)).comp (a.lamp A m))) := by
    rw [DMap.mk_comp]
    exact fun _ h => (p.α.runs x.good n h).trans
      (c.shows_post x.good y.good g.shows_pour h)
  refine W.left.signal y.good (fun _ => c.complete y.good A.mode) run p.positive
    p.fits_across p.fits_down ?_
  intro v X
  obtain ⟨X', ⟨e⟩⟩ := H.k.exists_cover X
  have u : ∀ᶠ i in atTop, a.Sees v (bundle d i) := p.α.opens.high v
  refine u.mono fun i t => ?_
  obtain ⟨_, page⟩ := r.exists_cert W p.α.opens p.β.opens t
  have f := p.high W.underway T.underway e page t
  simp only [pulse, MonoidHom.comp_apply] at f
  exact f

theorem compares :
    (r.leg W m).Compares ((r.leg T m).comp ((Strap.boost k).leg W T))
      (sig p.left.iso) (sig p.right.iso) where
  left := fits p.left.iso
  right := fits p.right.iso
  square := p.same

end Radar

variable [InkLaw] [PricingAPI] [SealLaw] [PrismLaw]
    [AntennaLaw] [StrapLaw] [S.Pulls] [U.CI] [V.CI]

theorem Antenna.zoom (r : Antenna H a a') (eq : k.motion = none)
    (le : A.mode ≤ D.mode) (le' : B.mode ≤ E.mode)
    (i : a.Opens A) (j : a'.Opens B) (i' : a.Opens D) (j' : a'.Opens E)
    (l : Bay L m) (n : Bay N m) :
    Nonempty (Radar W T k r m) := by
  have α := i.inked W.left.ready l
  have β := j.inked W.right.ready l
  have δ := i'.inked T.left.ready n
  have ε := j'.inked T.right.ready n
  have h := (Strap.boost k).ready W T le le' r i' j' i j
  exact ⟨⟨α, β, δ, ε, r.tune W i j l, r.tune T i' j' n, h,
    (Aperture.exists_zoom eq h.left α δ).some,
    (Aperture.exists_zoom eq h.right β ε).some⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
