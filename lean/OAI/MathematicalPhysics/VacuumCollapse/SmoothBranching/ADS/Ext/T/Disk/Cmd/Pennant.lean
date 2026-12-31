module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportPortfolio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Breeze.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Pair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Seat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails

/-!
# Crossing staves on a private disk

For the argument see ADS `tprivate`. This part checks one pencil at a time:
taking a warm disk wing through the lens into its pen, symmetry, and
angle diagnostics. The pitch tags will let us check pairs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith

/-!
## Private-disk rays: from the lens to symmetries

One wing of the private-disk packet (ADS `tprivate`). Here we apply
the construction from `Disk.Bow` (in particular, untiled) and the lens.
`Travel` records input conditions common to different uses of this wing.

In the effective equations we'll need exact compatibility of the phases
and all their ancillary fields under the imposed lattice symmetries. These
are not the same as deck symmetries of a single pen. So we use full
covariance of the warm construction, including rays from second shots
associated with a translated nominal geometry. Belt coordinates make the
symmetry explicit: spacetime motion becomes translation in time and
longitude, exactly the same translation at launch as at arrival. The chart
back maps need not intertwine this translation.

The criterion for lens covariance allows us to
match the polarized wings on ink. We check here that this suffices also for
nonlocal comparisons in slope coordinates. The end result `Pennant.faces`
is the matching criterion to use for programs, even programs allowed to
sample nonblank on a whole ruling.
-/

section
open Ultra ZoomCalc
open DSL Stave Rotate Bow Relay
open scoped Matrix

variable [Zoom]

@[expose] public section

abbrev Sky := Fin 3 → K

/-- Lens wing in one snapshot. -/
abbrev wing (c : Setup K) (d : Load K) : Wing K := Lens.lens.wing (c.shot d)

/-- Input conditions for one setup and a load family. -/
structure Travel (w : ℝ) (ε : K) (c : Setup K) (g : Sky → Load K) (r : Gear) : Prop where
  warm : WarmInput w ε c g
  tiny : ε ≤ 1 / 10 ^ 30
  cut : ε ≤ K.real cutoffValue
  fits : ∃ D, Fit w D c g r

variable {w : ℝ} {ε : K} {c : Setup K} {g : Sky → Load K} {r : Gear}

namespace Travel

variable (h : Travel w ε c g r)
include h

theorem tiled : r.tiled = false :=
  let ⟨_, k⟩ := h.fits
  k.tiled

variable [Keel]

theorem guarantees : Guarantees w ε c g :=
  cutoff_good.2.2 h.warm h.cut

theorem valid : Valid w c g r :=
  let ⟨_, k⟩ := h.fits
  h.guarantees.valid k

variable [Lens.Theory]

theorem solo (v : Sky) : Lens.Shot.Solo (fee w) r (c.shot (g v)) :=
  h.valid.quality.solo v

theorem quality : Wing.Quality r (fun v => wing c (g v)) :=
  (Lens.valid _ _).quality h.valid.quality

theorem legal (v : Sky) : Wing.Legal r (g v).g (wing c (g v)) :=
  (Lens.valid _ _).legal (h.solo v)

theorem hit (v : Sky) (z a) : (wing c (g v)).hit z a = (wing c (g v)).chart.pos a := by
  simp only [Wing.hit, Wing.enter, ((h.legal v).plain h.tiled).skew, Pi.zero_apply, add_zero]

end Travel

/-- Pennant in a symmetry comparison. Shift of normalized coordinates
is by `shift t z`. No phase or field matching to be assumed, just the
inputs on the two sides, with whole-turn conditions on mesh and mask. -/
structure Pennant (c : Setup K) (d d' : Load K) (r : Gear) (t z : K) (i : Iso) : Prop where
  port (U) : c.port (U + shift t z) = i.pos (c.port U)
  nom : NomMatch i Set.univ d.g d'.g
  wall (U) : d'.wall (U + shift t z) = d.wall U
  wallLight (U) : d'.wallLight (U + shift t z) = d.wallLight U
  knit (j) : IntK (c.diag j * (c.out (shift t z)).1 j)
  mask : IntK (r.ratio * ((c.out (shift t z)).1 0 - c.mount.b * (c.out (shift t z)).1 1) +
    c.fine ⬝ᵥ (c.out (shift t z)).1)

end

variable {w : ℝ} {ε : K} {c : Setup K} {g : Sky → Load K} {r : Gear}

/-! ## Translation on positions -/

/-- Transfer any derivative under translation of the source. -/
theorem dif_shift [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f g : A → K4} {k x : A} {i : Iso}
    (hf : HolAt f x) (e : ∀ a, g (a + k) = i.pos (f a)) (u : A) :
    difZ g (x + k) u = i.m *ᵥ difZ f x u := by
  have d : HasDifZ (fun a => g (a + k)) x u (i.m *ᵥ difZ f x u + 0) := by
    rw [funext e]
    exact ((hf.hasDifZ u).linear i.m.mulVecLin).add (.const i.a)
  rw [add_zero] at d
  apply HasDifZ.difZ
  simpa only [HasDifZ, add_right_comm x _ k] using d

namespace Pennant
variable {t z : K} {i : Iso}

section Point
variable {d d' : Load K} (p : Pennant c d d' r t z i)
include p

theorem gram (x) : i.mᵀ * d'.g (i.pos x) * i.m = d.g x := by
  rw [p.nom (Set.mem_univ _), ← mul_assoc, ← mul_assoc, i.orth, one_mul,
    mul_assoc, i.orth, mul_one]

theorem metric [ArcTheory] (h : ∀ U, HolAt c.port U) (U) :
    c.metric d' (U + shift t z) = c.metric d U := by
  have hj : c.J (U + shift t z) = i.m * c.J U := by
    simp only [Setup.J, Matrix.mul_smul]
    congr 1
    ext j k
    rw [Bow.jac, Matrix.of_apply, Bow.pd, dif_shift (h U) p.port]
    rfl
  rw [Setup.metric, Setup.metric, hj, p.port, Matrix.transpose_mul]
  rw [← p.gram]
  simp only [mul_assoc]

end Point

variable {v v' : Sky} (p : Pennant c (g v) (g v') r t z i) (h : Travel w ε c g r)
include h p

public theorem path_shift [ArcTheory] [Keel] :
    Charting.Shift t z (c.path (g v)) (c.path (g v')) := by
  have cut := h.cut.trans ((Reads.real _).le (.real _) (.of_forall cutoff_good.2.1))
  exact h.guarantees.works.shift v h.guarantees.warm cut v' _ _
    (fun U _ => p.metric (fun U => ⟨_, h.warm.port.hol U⟩) U)

end Pennant

@[expose] public section

theorem into_out (hne : c.len ≠ 0) (U) : c.into (c.out U) = U := by
  funext j
  rw [Setup.into, Pi.smul_apply]
  fin_cases j <;> exact inv_smul_smul₀ hne (U _)

/-- Physical launch shift and coordinate shift. -/
abbrev jump (c : Setup K) (t z : K) : Launch K :=
  (c.out (shift t z)).1

abbrev moved (c : Setup K) (t z : K) (a : Coord K) : Coord K :=
  (a.1 + jump c t z, a.2)

end

variable {t z : K} {i : Iso}

theorem jump₂ : jump c t z 2 = 0 := mul_zero c.len

theorem moved_add (a) : moved c t z a = a + c.out (shift t z) := by
  refine Prod.ext rfl ?_
  change a.2 = a.2 + c.len • (0 : K)
  rw [smul_zero, add_zero]

theorem move_add (a b) : moved c t z a + b = moved c t z (a + b) := by
  rw [moved_add, moved_add, add_right_comm]

theorem moved_surjective : Function.Surjective (moved c t z) :=
  fun b => ⟨_, by rw [moved_add]; exact sub_add_cancel ..⟩

/-! ## Launch computations -/

theorem shine_move (d d' : Load K) (l) :
    (wing c d').shine (l + jump c t z) = (wing c d).shine l := by
  change c.awakeVal * c.mount.shine ops ((l + jump c t z) 2 / c.len) = _
  rw [Pi.add_apply, jump₂, add_zero]
  rfl

theorem phase_jump (l) :
    c.phase ops (l + jump c t z) =
      c.phase ops l + (jump c t z 0 - c.mount.b * jump c t z 1) := by
  simp only [Setup.phase, Pi.add_apply, jump₂, add_zero, mul_add]
  abel

theorem phase_add (l s) :
    c.phase ops (l + jump c t z + s) - c.phase ops (l + jump c t z) =
      c.phase ops (l + s) - c.phase ops l := by
  rw [add_right_comm, phase_jump, phase_jump, add_sub_add_right_eq_sub]

/-! ## Signals and transport -/

namespace Pennant
variable {v v' : Sky} (p : Pennant c (g v) (g v') r t z i) (h : Travel w ε c g r)
include h

local notation "wl" => wing c (g v)
local notation "wr" => wing c (g v')
local notation "shl" => c.shot (g v)
local notation "shr" => c.shot (g v')
local notation "M" => moved c t z

theorem into (a) :
    c.into (M a) = c.into a + shift t z := by
  rw [moved_add, into_add, into_out h.warm.len_pos.ne']

variable [ArcTheory] [Keel]
include p

theorem trail (a) :
    (c.path (g v')).trail (c.into (M a)) = (c.path (g v)).trail (c.into a) + shift t z := by
  rw [into h, (p.path_shift h).trail]

theorem pos (a) : (wr).chart.pos (M a) = i.pos ((wl).chart.pos a) := by
  change c.port ((c.path (g v')).trail (c.into (M a))) = _
  rw [p.trail h, p.port]
  rfl

theorem light (a) : (wr).chart.light (M a) = (wl).chart.light a := by
  change c.light ops (g v') (c.path (g v')) (c.into (M a)) =
    c.light ops (g v) (c.path (g v)) (c.into a)
  simp only [Setup.light, p.trail h, p.wallLight]
  simp only [Mount.light, into h, shift, Pi.add_apply, Matrix.cons_val, add_zero]

theorem canvas (a) : (wr).canvas (M a) = (wl).canvas a := by
  change c.canvas ops (g v') (c.path (g v')) (c.into (M a)) =
    c.canvas ops (g v) (c.path (g v)) (c.into a)
  simp only [Setup.canvas, p.trail h, p.wall]
  simp only [Mount.canvas, into h, shift, Pi.add_apply, Matrix.cons_val, add_zero]

theorem mirrors (a) : (shl).Mirrors i.m i.a shr a (M a) := by
  apply Filter.Eventually.of_forall
  intro d
  change (wr).chart.pos (M a + d.2) = i.pos ((wl).chart.pos _) ∧
    i.mᵀ * (g v').g ((wr).chart.pos (M a + d.2)) * i.m = (g v).g ((wl).chart.pos _)
  rw [move_add, p.pos h, p.gram]
  exact ⟨rfl, rfl⟩

/-- No lens-specific information needed for light velocity pairing. -/
theorem lightPair (a) : LightPair i (wl).chart (wr).chart a (M a) where
  light := p.light h a
  pos := p.pos h a
  vel := by
    have hol : HolAt (fun b : Sky × Coord K => (wing c (g b.1)).chart.pos b.2) (v, a) :=
      ⟨_, h.valid.sharp.pos.hol (v, a)⟩
    rw [moved_add]
    exact dif_shift (hol.comp ((HolAt.const v).pair .id))
      (fun b => by rw [← moved_add, p.pos h]) _

variable [Lens.Theory] {a : Coord K}

theorem alike (ha : 0 < (wl).chart.light a) :
    Lens.Alike i.m i.a wl wr a (M a) := by
  apply (Lens.valid _ _).alike (h.solo v) (h.solo v')
  have big : (9 / 10 : K) ≤ 1 := by norm_num
  have left := h.valid.quality.meets v
  have right := h.valid.quality.meets v'
  have ha' : 0 < (wr).chart.light (M a) := by rw [p.light h]; exact ha
  exact {
    first := le_of_le_of_eq big (left.aperture.extend ha).symm
    second := le_of_le_of_eq big (right.aperture.extend ha').symm
    snd := rfl
    tau := rfl
    port := rfl
    q := rfl
    p := rfl
    tile := Filter.Eventually.of_forall fun _ => rfl
    u := Filter.Eventually.of_forall fun d => (phase_add a.1 d.2).symm
    mirrors := fun _ => p.mirrors h _
  }

theorem patch (ha : 0 < (wl).chart.light a) :
    Rotate.Patch r.ratio i wl wr a (M a) where
  ruling := rfl
  pos := p.pos h a
  hit z := (p.alike h ha).hit z
  shine := shine_move _ _ a.1
  canvas := p.canvas h a
  hinge := rfl
  slope := (p.alike h ha).slope.symm
  q := rfl
  p := rfl
  w z := ((p.alike h ha).w z).symm
  pol z := ((p.alike h ha).pol z).symm
  theta := by
    change IntK (0 / c.tau - 0 / c.tau)
    rw [sub_self]
    exact .zero
  knit j := by
    change IntK (c.diag j * (a.1 j + jump c t z j) - c.diag j * a.1 j)
    rw [mul_add, add_sub_cancel_left]
    exact p.knit j
  mask s := by
    change IntK ((r.ratio * c.phase ops (a.1 + jump c t z) + c.fine ⬝ᵥ (a.1 + jump c t z)) -
      (r.ratio * c.phase ops a.1 + c.fine ⬝ᵥ a.1))
    rw [phase_jump, mul_add, dotProduct_add, add_add_add_comm, add_sub_cancel_left]
    exact p.mask

theorem paired (ha : Flash wl a) :
    Rotate.Paired r.pitch r.ratio i wl wr a (M a) where
  halo hs := by
    rw [move_add]
    have atA : (wl).chart.light a = 1 :=
      (h.legal v).aperture.light (lt_of_lt_of_le (by norm_num) ha.canvas)
    have rg := h.valid.quality.valid
    apply p.patch h
    exact Bow.Commission.stay h.valid.sharp (by
      show Bright ((wl).chart.light a)
      rw [atA]
      exact ⟨1, zero_lt_one, by rw [map_one]⟩)
      (hs.mono (by karith [rg.lt_pitch, rg.η_nonneg.trans rg.η_le]))
  theta_shift _ := rfl
  knit_shift _ := c.knot_inc ..
  fine_shift _ := c.fine_inc ..
  u_shift {s} _ _ := phase_add a.1 s

/-- The two affine readings of a lit slope necessarily agree. -/
theorem at_slope (l : Launch K) (y s : K)
    (ha : 0 < (wl).chart.light (l, s))
    (hs : s = (wl).warp.aff (l, y) ∨ s = (wr).warp.aff (l + jump c t z, y)) :
    s = (wl).warp.aff (l, y) ∧ s = (wr).warp.aff (l + jump c t z, y) ∧
      (wr).leg (l + jump c t z, y) = (wl).leg (l, y) := by
  let hl := (h.legal v).warp
  let hr := (h.legal v').warp
  have match' := p.alike h ha
  have e : (wl).warp.slope (l, s) = (wr).warp.slope (l + jump c t z, s) := match'.slope
  have el : (wl).warp.slope (l, s) = y := by
    rcases hs with rfl|rfl
    · exact hl.slope_aff ..
    · exact e.trans (hr.slope_aff ..)
  have er := e.symm.trans el
  refine ⟨by rw [← el, hl.aff_slope], by rw [← er, hr.aff_slope], ?_⟩
  have k := match'.leg.symm
  change (wr).leg (_, (wr).warp.slope (l+jump c t z, s)) = (wl).leg (_, (wl).warp.slope _) at k
  rwa [er, el] at k

theorem slope (l : Launch K) :
    SlopePair i wl wr l (l + jump c t z) := by
  intro y
  let r' := l + jump c t z
  let s := (wl).warp.aff (l, y)
  let s' := (wr).warp.aff (r', y)
  intro _ _ hh
  have k : s' = s ∧ (wr).leg (r', y) = (wl).leg (l, y) := by
    rcases hh with h1|h2
    · obtain ⟨_, e, d⟩ := p.at_slope h l y s (Bow.Shade.bright h1) (.inl rfl)
      exact ⟨e.symm, d⟩
    · have hm : 0 < (wr).chart.light (M (l, s')) := Bow.Shade.bright h2
      rw [p.light h] at hm
      obtain ⟨e, _, d⟩ := p.at_slope h l y s' hm (.inr rfl)
      exact ⟨e, d⟩
  change (wr).chart.light (r', s') = _ ∧ (wr).chart.pos (r', s') = _ ∧ _
  rw [k.1]
  exact ⟨p.light h (l, s), p.pos h (l, s), k.2⟩

theorem bridge (ha : Flash wl a) (u) :
    BridgePair r.pitch r.ratio Set.univ i true wl wr u a (M a) where
  here := p.paired h ha
  trail {s} hs :=
    have t : Trail wl a s := hs.elim id id
    ⟨Set.mem_univ _, p.paired h (t.flash_input (h.legal v).aperture ha)⟩
  slope _ s _ := by
    have eq : (M a).1 + s = a.1 + s + jump c t z := add_right_comm ..
    rw [eq]
    exact p.slope h _

/-- The symmetry criteria for a wing. -/
public theorem faces (zs : Set K) :
    WingMatch r.pitch r.ratio zs Set.univ i true wl wr ∧
      LightMatch i Set.univ (wl).chart (wr).chart := by
  constructor
  · refine ⟨fun _ ha _ => ⟨_, p.bridge h ha _⟩, ?_⟩
    intro b u _ hb _
    obtain ⟨a, rfl⟩ : ∃ a, M a = b := moved_surjective b
    have k : (wr).shine (M a).1 = (wl).shine a.1 := shine_move _ _ a.1
    have ha : Flash wl a :=
      ⟨by rw [← k]; exact hb.shine,
       by rw [← p.canvas h]; exact hb.canvas⟩
    exact ⟨a, p.bridge h ha u⟩
  · refine ⟨fun _ _ => ⟨_, p.lightPair h _⟩, ?_⟩
    intro b _ _
    obtain ⟨_, rfl⟩ : ∃ a, M a = b := moved_surjective b
    exact ⟨_, p.lightPair h _⟩

end Pennant
end

/-!
## Checking whole crossing staves

This part of checking the crossing geometry (ADS `tprivate`) focuses on one
private-disk pen **in isolation**. It gives the basis for using these pens
in various settings related by budgets or observer changes. A stave has a
pair of lens wings and is otherwise blank; see `pair`.

* `arm` the stave: loan it wing quality, incl. the sharp chart guarantee,
  and use that the second wing is dark. Untiled!
* Consequently (if also the nominal metric is good), it's well-equipped for
  use in a portfolio; esp. the token for conditioning of iterated moves.
* `facing`: in a symmetry comparison, we can use the results of
  `Pennant` directly.
-/

section
open Ultra ZoomCalc

open DSL Stave Rotate Bow Relay
open Silo

variable [Zoom]

@[expose] public section

/-- Pair the two wings. -/
def pair (port : K) (c : Bool → Setup K) (g : Bool → Load K) : Stave K :=
  ⟨false, port, ⟨0, 0⟩, fun e => wing (c e) (g e)⟩

/-- Pair family. -/
abbrev pairs (port : K) (c : Bool → Setup K) (g : Bool → Sky → Load K) (v : Sky) : Stave K :=
  pair port c (fun e => g e v)

abbrev channel (_ : Sky) (_ : K4) : K := 1e-12

abbrev post (_ : Sky) : Mast := ⟨0, 0⟩

/-- Summary of wing guarantees on a blank-sail untiled stave with second wing dark. -/
structure Armed (r : Gear) (g : Sky → Metric K) (s : Sky → Stave K) : Prop where
  valid : r.Valid
  tiled : r.tiled = false
  plain (v) : (s v).tiled = false
  port (v) : (s v).port = r.port
  sail (v) : (s v).sail = ⟨0, 0⟩
  dark (v x) : ((s v).wing true).chart.pad x = 0
  legal (v e) : Wing.Legal r (g v) ((s v).wing e)
  wing (e) : Wing.Quality r (fun v => (s v).wing e)
  sharp (e) : Chart.Quality r.b 0 (fun v => ((s v).wing e).chart)
end

variable {r : Gear} {g : Sky → Metric K}

lemma Travel.rig {w ε c d} (h : Travel w ε c d r) : r.Valid :=
  let ⟨_, f⟩ := h.fits; f.valid

lemma asleep {c : Setup K} (asleep : c.awake = false) (d : Load K) (x) :
    (wing c d).chart.pad x = 0 := by
  let f := c.path d
  change ∑ j, c.share j x * c.light ops d f (f.back (c.scan j x)) = 0
  simp [Setup.light, Setup.awakeVal, asleep]

public lemma dull : ¬ Bright (0 : K) :=
  fun h => (lt_irrefl _ (Bow.Shade.bright h)).elim

section Pair
variable [Keel] [Lens.Theory]
  {w : ℝ} {ε : K} {c : Bool → Setup K} {d : Bool → Sky → Load K}
  (h : ∀ e, Travel w ε (c e) (d e) r)
include h

public theorem arm (nom : ∀ e v, (d e v).g = g v) (dark : (c true).awake = false) :
    Armed r g (pairs r.port c d) where
  valid := (h false).rig
  tiled := (h false).tiled
  plain _ := rfl
  port _ := rfl
  sail _ := rfl
  dark _ := asleep dark _
  legal v e := (nom e v) ▸ (h e).legal v
  wing e := (h e).quality
  sharp e := (h e).valid.sharp

/-- Facing in one symmetry comparison. -/
public theorem facing [ArcTheory] {i : Iso} {v v' : Sky}
    (p : ∀ e, ∃ t z, Pennant (c e) (d e v) (d e v') r t z i) :
    Passport.Facing r.pitch r.ratio Set.univ i false true
      (pairs r.port c d v) (pairs r.port c d v') (channel v) (channel v') where
  stave := {
    tiled := rfl
    port := rfl
    wing e := by
      obtain ⟨_, _, hp⟩ := p e
      rw [Bool.xor_false]
      exact (hp.faces (h e) _).1
    flag _ := rfl
    freq _ h := (dull h).elim
  }
  light e := by
    obtain ⟨_, _, hp⟩ := p e
    rw [Bool.xor_false]
    exact (hp.faces (h e) ∅).2
  band _ _ := rfl

end Pair

lemma blank_sail {b : Metric K} : Sail.Legal r b ⟨0, 0⟩ where
  flag _ := ⟨le_refl 0, zero_le_one⟩
  freq h := (dull h).elim
  symbol_pos h := (dull h).elim
  symbol_low h := (dull h).elim
  untiled _ := ⟨rfl, rfl⟩

lemma mast {s : Sky → Stave K} (h : r.tiled = false) : Mast.Quality r s post where
  legal _ := {
    mark _ := ⟨le_refl 0, zero_le_one⟩
    flag h := (dull h).elim
    phase h := (dull h).elim
    pad _ _ ht := by simp [h] at ht
    tile _ _ _ ht := by simp [h] at ht
    untiled _ := rfl
  }
  mark := UniformZ.const 0
  tile _ := UniformZ.const 0

lemma band {s : Sky → Stave K} {w : ℝ} (hw : 0 ≤ w) :
    Pen.Glass.GoodBand w s channel := by
  have ep : ExactPrice 0 (1e-12 : K) := by
    rw [show (1e-12 : K) = 1 / 1000000000000 by norm_num,
      ← map_one K.real, ← map_ofNat K.real, ← map_div₀]
    exact .real (by norm_num)
  have u : UniformZ w (Function.uncurry channel) := UniformZ.const _
  exact ⟨u.lifts, fun _ _ _ _ => ⟨by unfold channel; norm_num,
    ep.price.mono (neg_nonpos.mpr hw), ep.low.mono hw, u.hol _⟩⟩

namespace Armed

variable {s : Sky → Stave K} (h : Armed r g s)
include h

theorem nonneg : 0 ≤ r.b := h.valid.η_nonneg.trans h.valid.η_le

theorem quality [ArcTheory]
    (health : ∀ v x, Healthy (g v x)) (width : UniformZ r.b (Function.uncurry g)) :
    Stave.Quality r g s where
  legal v := {
    valid := h.valid
    nominal := Passport.nominal_of_healthy h.nonneg (health v)
    tiled := (h.plain v).trans h.tiled.symm
    port := h.port v
    wing := h.legal v
    sail := by rw [h.sail]; exact blank_sail
    disjoint := by intro x _ _; rw [h.dark]; exact dull
  }
  nominal := width
  nominal_inv := width.inv_matrix (p := 0) fun (v, x) =>
    ⟨by simpa only [mul_zero] using! (health v x).price.detZ, (health v x).det_low⟩
  wing := h.wing
  flag := by simp only [h.sail]; exact UniformZ.const 0
  freq := by simp only [h.sail]; exact UniformZ.const 0

/-- Equipped; the conditioning token uses the actual ruling, no
change of coordinates. -/
public theorem equipped [ArcTheory] {t : Toll}
    (hb : r.b = t.charge) (he : r.η = t.η)
    (health : ∀ v x, Healthy (g v x)) (width : UniformZ r.b (Function.uncurry g)) :
    Passport.Equipped t r g s channel post where
  quality := h.quality health width
  mast := mast h.tiled
  good := band h.nonneg
  token e := by
    refine ⟨_, .refl _, ?_⟩
    rw [← hb, ← he]
    refine ⟨le_refl 0, h.nonneg, h.valid.η_nonneg, h.nonneg, fun _ => ?_, fun _ => ?_⟩
    · have cmp := neg_le_neg h.valid.η_nonneg
      exact { h.sharp e with
        dif_pos := fun hx _ hp => ((h.sharp e).dif_pos hx hp).mono cmp
        dif_back := fun hx hj _ hp => ((h.sharp e).dif_back hx hj hp).mono cmp }
    · have cmp := neg_le_neg h.valid.cost_le
      exact { (h.wing e).warp with
        sec_g_inv := fun v l y z => ((h.wing e).warp.sec_g_inv v l y z).mono cmp }

open Breeze.Spin in
/-- Recheck armed conditions in portfolio observers. -/
public theorem spin [ArcTheory] [ElemTheory]
    (compact : ∀ e v, CompactT ((s v).wing e).chart) :
    Armed r (fun v => Breeze.base (Passport.wind v) (g v))
      (fun v => Breeze.stave (Passport.wind v) (s v)) where
  valid := h.valid
  tiled := h.tiled
  plain := h.plain
  port := h.port
  sail v := by simp [Breeze.stave, h.sail, Breeze.sail]; rfl
  dark v _ := h.dark v _
  legal v e := wing_legal (h.wing e) (h.legal v e) _
  wing e := wing_quality_t h.nonneg (h.wing e) (compact e) 0 1
  sharp e := chart_quality_t h.nonneg (le_refl 0) (h.sharp e) (compact e) 0 1

end Armed

end

/-!
## Separation of crossing rays

For disk crossings (ADS `tprivate`), think of assigning a static tag to
every pen: the designed axial angular momentum per unit time momentum.
It will be made to roughly persist along the ruling, to better than
the gap between different tags, even for contacts with a different
year's crossing rays.

We give a convenient separation check in terms of these tags.
`Loft` is a specification up to the price-zero precision, so we can
change between sufficiently close nominal metrics. Separation of
tags then gives clearance at a crossing: two null vectors (up to
high error) with distinct angular-to-time ratios have a significant
inner product. And to engage short chords we can use the `Major`
criterion directly once we know the angular component is appreciable.
-/

section
open Ultra ZoomCalc

open DSL Stave D.Geo.Pair
open scoped Matrix

variable [Zoom]

@[expose] public section

/-- Axial momentum at unit time momentum. -/
abbrev yaw (x q : K4) : K := normed q ⬝ᵥ AxK.axis x

/-- Ray direction emulating a static tag. -/
structure Loft (gap : ℝ) (tag : K) (g : Wing.M4) (x v : K4) : Prop where
  price : Price 0 v
  time : ExactPrice 0 ((g *ᵥ v) 0)
  axis : Price 0 (AxK.axis x)
  axial : Low 0 (yaw x (g *ᵥ v))
  close : ∃ a, |a - tag| ≤ K.real gap / 4 ∧ High 0 (yaw x (g *ᵥ v) - a)
  null : High 0 (v ⬝ᵥ (g *ᵥ v))

end

namespace Loft

variable {gap : ℝ} {tag tag' : K} {g g' : Wing.M4} {x v w : K4}

theorem smul (h : Loft gap tag g x v) {s : K} (hs : ExactPrice 0 s) :
    Loft gap tag g x (s • v) := by
  have e : yaw x (g *ᵥ s • v) = yaw x (g *ᵥ v) := by
    unfold yaw normed
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
      inv_smul_smul₀ hs.ne_zero]
  exact {
    price := by zprice [hs, h.price]
    time := by rw [Matrix.mulVec_smul, Pi.smul_apply]; zprice [hs, h.time]
    axis := h.axis
    axial := e.symm ▸ h.axial
    close := e.symm ▸ h.close
    null := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
      zprice [hs, h.null]
  }

lemma normed_high {q p : K4}
    (hq : Price 0 q) (hq0 : ExactPrice 0 (q 0)) (e : High 0 (p - q)) :
    High 0 (normed p - normed q) := by
  have ep : High 0 (p 0 - q 0) := e.apply 0
  have hp0 : ExactPrice 0 (p 0) := by zprice [ep, hq0]
  rw [normed, normed, ← sub_add_sub_cancel _ ((p 0)⁻¹ • q), ← smul_sub, ← sub_smul,
    inv_sub_inv hp0.ne_zero hq0.ne_zero, ← neg_sub (p 0)]
  zprice [ep, hq0, hp0, e, hq]

/-- Transfer across a small metric error. -/
theorem perturb (h : Loft gap tag g x v) (hg : Price 0 g) (e : High 0 (g' - g)) :
    Loft gap tag g' x v := by
  have eq : High 0 (g' *ᵥ v - g *ᵥ v) := by
    rw [← Matrix.sub_mulVec]
    zprice [h.price, e]
  have ey : High 0 (yaw x (g' *ᵥ v) - yaw x (g *ᵥ v)) := by
    unfold yaw
    rw [← sub_dotProduct]
    zprice [normed_high (by zprice [hg, h.price]) h.time eq, h.axis]
  obtain ⟨a, ha, ea⟩ := h.close
  exact {
    price := h.price
    time := by
      have e0 : High 0 ((g' *ᵥ v) 0 - (g *ᵥ v) 0) := eq.apply 0
      zprice [e0, h.time]
    axis := h.axis
    axial := by zprice [ey, h.axial]
    close := ⟨a, ha, by rw [← sub_add_sub_cancel _ (yaw x (g *ᵥ v))]; exact ey.add ea⟩
    null := by
      rw [← sub_add_cancel (v ⬝ᵥ (g' *ᵥ v)) (v ⬝ᵥ (g *ᵥ v)), ← dotProduct_sub]
      zprice [eq, h.null, h.price]
  }

/-! ## Clearance -/

lemma quad (hg : IsUnit g.det) (v : K4) :
    quadForm g (g *ᵥ v) = v ⬝ᵥ (g *ᵥ v) := by
  rw [quadForm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
    dotProduct_comm]

public theorem major (h : Loft gap tag g x v) (pg : Price 0 g) {b} (hb : 0 ≤ b) :
    Major 0 b 0 g x (g *ᵥ v) where
  low := h.time.low.mono (by positivity)
  price := by unfold normed; zprice [pg, h.price, h.time]
  axial := h.axial
  null := by
    by_cases hg : IsUnit g.det
    swap
    · rw [quadForm, Matrix.nonsing_inv_apply_not_isUnit _ hg, Matrix.zero_mulVec, dotProduct_zero]
      exact .zero
    rw [normed, ← Matrix.mulVec_smul, quad hg, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul]
    zprice [h.time, h.null]

lemma pricey {f} (e : High 0 (f - g)) (p : Healthy g) : Price 0 f := by
  simpa using e.price.add p.price

lemma spatial (hg : Healthy g) (q : K4) (hq0 : q 0 = 0) (hq : Low 0 q) :
    Low 0 (quadForm g q) := by
  rw [← Fin.cons_self_tail q, hq0]
  refine hg.spatial_low _ (fun hj => hq (high_pi_iff.mpr ?_))
  intro i; cases i using Fin.cases
  · rw [hq0]; exact .zero
  · exact hj.apply _

lemma clear_of_axial (hg : Healthy g)
    (h : Loft gap tag g x v) (k : Loft gap tag' g x w)
    (lo : Low 0 (yaw x (g *ᵥ v) - yaw x (g *ᵥ w))) :
    Low 0 (v ⬝ᵥ (g *ᵥ w)) := by
  have hn : Low 0 (normed (g *ᵥ v) - normed (g *ᵥ w)) := by
    unfold yaw at lo
    rw [← sub_dotProduct] at lo; zprice [lo, h.axis]
  have q := spatial hg _ (by
    rw [Pi.sub_apply, normed, normed, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ h.time.ne_zero, inv_mul_cancel₀ k.time.ne_zero, sub_self]) hn
  have e : w ⬝ᵥ (g *ᵥ v) = v ⬝ᵥ (g *ᵥ w) := by
    conv_lhs => rw [← hg.symm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  intro t
  apply q
  rw [normed, normed, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
    ← Matrix.mulVec_sub, quad (isUnit_iff_ne_zero.mpr hg.det_neg.ne)]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, e]
  zprice [h.time, k.time, h.null, k.null, t]

/-- Clearance at an encounter. -/
theorem clear (hg : Healthy g)
    (h : Loft gap tag g x v) (k : Loft gap tag' g x w)
    (pos : 0 < gap) (sep : K.real gap ≤ |tag - tag'|) :
    Low 0 (v ⬝ᵥ (g *ᵥ w)) := by
  obtain ⟨a, ha, ea⟩ := h.close
  obtain ⟨b, hb, eb⟩ := k.close
  have s : |K.real gap| ≤ 2 * |a-b| := by
    rw [abs_of_nonneg (by simpa using (K.real_strictMono pos).le)]
    rw [abs_sub_comm] at ha
    linarith only [ha, hb, sep, abs_sub_le tag a tag', abs_sub_le a b tag']
  have lo : Low 0 (a-b) := by zprice +sign [s, ExactPrice.real pos.ne']
  apply clear_of_axial hg h k
  zprice [lo, ea.sub eb, (sub_sub_sub_comm (yaw x (g *ᵥ v)) a (yaw x (g *ᵥ w)) b)]

end Loft

/-! ## Wing and stave conditions -/

open Silo Bow

@[expose] public section

abbrev tangentV (w : Wing K) (a : Coord K) := difZ w.chart.pos a (0, 1)

/-- Snapshot velocity checks. We keep the ingredient in
affine coordinates but also require a price on conversion. -/
structure Flies (gap : ℝ) (tag : K) (g : Metric K) (w : Wing K) : Prop where
  hit (z a) : w.hit z a = w.chart.pos a
  light {a} : 0 < w.chart.light a →
    Loft gap tag (g (w.chart.pos a)) (w.chart.pos a) (tangentV w a)
  stretch {a} : 0 < w.chart.light a → ExactPrice 0 (w.warp.stretch (w.warp.bend a))

/-- A quality pen checked for contacts. The mast is to be blank. -/
structure Skipper (gap : ℝ) (tag : K) (r : Gear) (g : Sky → Metric K)
    (s : Sky → Stave K) : Prop where
  quality : Stave.Quality r g s
  healthy (v x) : Healthy (g v x)
  flies (v e) : Flies gap tag (g v) ((s v).wing e)

end

public lemma pad_point {c : Chart K} (hc : c.Legal) {x} (hx : 0 < c.pad x) :
    ∃ a, 0 < c.light a ∧ c.pos a = x := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < c.share j x := by
    by_contra! hh
    exact zero_lt_one.not_ge ((hc.sum_share hx).symm.trans_le
      (Finset.sum_nonpos fun i _ => hh i))
  exact ⟨_, (hc.light_back hx hj).symm ▸ hx, hc.pos_back hx hj⟩

variable {gap : ℝ} {tag tag' : K}

/-- In an untiled pose, the last column of the Rosen
Jacobian is just the affine chart velocity. -/
public theorem Flies.jac {g w} (h : Flies gap tag g w) (z a) :
    (fun i => w.jac z a i 3) = tangentV w a := by
  change difZ (Function.uncurry w.hit) (z, a) (w.direction a 3) = _
  have e : Function.uncurry w.hit = fun x => w.chart.pos x.2 :=
    funext fun _ => h.hit ..
  have u : Wing.unit 3 = (0, 1) := by
    refine Prod.ext ?_ rfl; funext i; fin_cases i <;> rfl
  rw [e, Wing.direction, u]
  rfl

namespace Skipper

variable {r r' : Gear} {g g' : Sky → Metric K} {s s' : Sky → Stave K}

variable (h : Skipper gap tag r g s)
include h

public theorem nonneg : 0 ≤ r.b :=
  (Tabs.standard h.quality false).nonneg

/-- Reading the loft criterion intrinsically at spacetime `x`. -/
theorem loft [ChartTheory] {v : Sky} {e} {x}
    (hp : Bright (((s v).wing e).chart.pad x)) :
    Loft gap tag (g v x) x ((Passport.ruling s e v).velocity x) := by
  let q := Tabs.standard h.quality e
  let f := h.flies v e
  obtain ⟨a, ha, rfl⟩ := pad_point (q.chart.legal v) (Bow.Shade.bright hp)
  let p := Tabs.palette (Passport.ruling s e) 0
  have hq : Palette.Quality r.b r.b r.b p :=
    ⟨le_refl 0, h.nonneg, h.nonneg, h.nonneg, fun _ => q.chart, fun _ => q.warp⟩
  change Loft gap tag _ _ (p.velocity () v ((p.chart () v).pos a))
  rw [hq.vision.velocity_pos ha]
  exact (f.light ha).smul (f.stretch ha)

public theorem major_wing {v e a} (ha : Bright (((s v).wing e).chart.light a))
    {x} (hx : ((s v).wing e).chart.pos a = x)
    {f} (he : High 0 (f - g v x)) (z) :
    Major 0 r.b 0 f x (f *ᵥ (fun i => ((s v).wing e).jac z a i 3)) := by
  rw [(h.flies v e).jac]; subst x
  have lo := (h.flies v e).light (Bow.Shade.bright ha)
  exact (lo.perturb (h.healthy _ _).price he).major
    (Loft.pricey he (h.healthy ..)) h.nonneg

variable [ChartTheory]

/-- Cuff permission for ordinary weather; the short chords may
compare against their own sufficiently close ambient metric. -/
public theorem cuff {f : Metric K} {occ : Set (Tabs.State (Fin 3))}
    (close : ∀ {v x}, (v, x) ∈ occ → High 0 (f x - g v x)) (W) :
    Cuff (Tabs.iso (1000 * r.b)) W 0 r f occ s post where
  hem _ := {
    point := fun hx hp =>
      ((h.loft hp).perturb (h.healthy _ _).price (close hx)).major
        (Loft.pricey (close hx) (h.healthy ..)) h.nonneg
    smooth := fun hr => (hr.2 hr.1).elim
  }
  lapel := {
    wing := fun _ _ _ _ hx ha he => h.major_wing ha he (close hx) _
    sail := fun _ hb => (dull hb).elim
    wing_smooth := fun hr => (hr.2 hr.1).elim
    sail_smooth := fun hr => (hr.2 hr.1).elim
  }

variable (k : Skipper gap tag' r' g' s')
  (close : ∀ v x, High 0 (g v x - g' v x))
  (pos : 0 < gap) (sep : K.real gap ≤ |tag - tag'|)
include k close pos sep

/-- Clearance. -/
public theorem speed {v e e' a}
    (ha : Bright (((s v).wing e).chart.light a))
    (hp : Bright (((s' v).wing e').chart.pad (((s v).wing e).chart.pos a))) (z) :
    Low 0 (((s v).wing e).speed (Passport.ruling s' e' v).velocity (g v) z a) := by
  have f := h.flies v e
  have lo := f.light (Bow.Shade.bright ha)
  have lo' := (k.loft hp).perturb (k.healthy _ _).price (close _ _)
  rw [Wing.speed, f.hit, f.jac]
  exact (Loft.clear (h.healthy ..) lo lo' pos sep).neg

/-- Enough to check ordinary weather. -/
public theorem cross (e' H) :
    Tabs.Cross (Tabs.iso (1000 * r.b)) r H g s post
      (fun v => (Passport.ruling s' e' v).chart) (fun v => (Passport.ruling s' e' v).velocity) :=
  Tabs.cross_of_no_ride (Tabs.iso_valid _)
    (fun _ _ _ ha hp => Or.inl ((h.speed k close pos sep ha hp 0).mono
      (mul_nonneg (by norm_num) h.nonneg)))
    (fun _ _ _ hb => (dull hb).elim)
    (fun _ hr => (hr.2 hr.1).elim)

end Skipper

/-! ## Observer change -/

open Rotate

lemma az_axis (t z : K) (x) :
    AxK.axis ((Iso.az t z).pos x) = (Iso.az t z).m *ᵥ AxK.axis x := by
  funext j
  fin_cases j <;> simp [AxK.axis, vec4, Iso.pos_az, Matrix.mulVec, Iso.azMat,
    dotProduct, Fin.sum_univ_four]
  ring

variable (t z : K)

local notation "i" => Iso.az t z
local notation "L" => (Iso.m i)ᵀ

lemma Loft.change {g x v} (h : Loft gap tag g x v) (hp : Price 0 (i).m) :
    Loft gap tag (L * g * (i).m) ((i).symm.pos x) (L *ᵥ v) := by
  have e : (L * g * (i).m) *ᵥ (L *ᵥ v) = L *ᵥ (g *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, (i).orth', mul_one]
  have time (u) : (L *ᵥ u) 0 = u 0 := by
    simp [Iso.azMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have axis : AxK.axis ((i).symm.pos x) = L *ᵥ AxK.axis x := by
    rw [Iso.symm_az, az_axis, ← Iso.symm_az, Iso.m_symm]
  have dot (u s) : (L *ᵥ u) ⬝ᵥ (L *ᵥ s) = u ⬝ᵥ s := by
    nth_rw 1 [← Matrix.vecMul_transpose]
    rw [Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      (i).orth', Matrix.one_mulVec]
  have ey (q) : yaw ((i).symm.pos x) (L *ᵥ q) = yaw x q := by
    unfold yaw normed
    rw [time, axis, smul_dotProduct, smul_dotProduct, dot]
  exact {
    price := by zprice [hp, h.price]
    time := by rw [e, time]; exact h.time
    axis := by rw [axis]; zprice [hp, h.axis]
    axial := by rw [e, ey]; exact h.axial
    close := by rw [e, ey]; exact h.close
    null := by rw [e, dot]; exact h.null
  }

public theorem Flies.change [ArcTheory] {g w} (h : Flies gap tag g w)
    (hp : Price 0 (i).m) (reg : ∀ a, HolAt w.chart.pos a) :
    Flies gap tag (Breeze.base i g) (Breeze.wing i w) where
  hit u a := by rw [Breeze.wing_hit, h.hit]; rfl
  light {a} ha := by
    change Loft _ _ (Breeze.base i g ((i).symm.pos _)) _
      (difZ (Breeze.chart i w.chart).pos _ _)
    rw [Breeze.chart_dif_pos _ _ _ _ (reg a), Breeze.base, (i).pos_pos_symm]
    exact (h.light ha).change _ _ hp
  stretch := h.stretch

end

/-!
## Course along a crossing ray

We compute directions at labels with positive light in a lens
wing. These are private-disk rays as in ADS `tprivate`,
on the private-disk belt. In a frame with first columns along
time and axial orbit, a ray has nearly fixed axial and time
velocities. This lets us assign and verify static tags for clearance
between crossing rays, and verify the `Major` criterion for
clearance against short chords: see `Loft`. We take more precise
stock too, to later check clearance of the pencil against the angular
test region.

The velocity here is the affine one (and it is the same at every
offset since untiled); we also check the conversion factor to
velocity for slope time.
-/

open scoped KBnd
open Ultra ZoomCalc

open DSL Bow Stave Relay D.Geo.Pair ZoomCalc.Cart
open scoped Matrix
variable [Zoom]

section
variable {w : ℝ} {ε : K} {c : Setup K} {g : Sky → Load K} {r : Gear}

public theorem out_into (hne : c.len ≠ 0) (b) : c.out (c.into b) = b := by
  refine Prod.ext ?_ (smul_inv_smul₀ hne b.2)
  funext j
  fin_cases j <;> exact smul_inv_smul₀ hne (b.1 _)

namespace Travel

variable (h : Travel w ε c g r)
include h

public theorem out (b) : c.out (c.into b) = b := out_into h.warm.len_pos.ne' b

public theorem into (a) : c.into (c.out a) = a := into_out h.warm.len_pos.ne' a

public theorem ready : c.mount.Ready w ε := h.warm.bounds.ready

variable [Keel] {v : Sky} {b : Coord K}

theorem ink (hb : 0 < (wing c (g v)).chart.light b) : (c.shot (g v)).ink b = 1 :=
  (h.valid.quality.meets v).aperture.extend hb

public theorem line (hb : 0 < (wing c (g v)).chart.light b) : c.mount.Line (c.into b) :=
  h.valid.footprint v (by rw [h.ink hb]; exact zero_lt_one)

public theorem ray {a} (ha : c.mount.Line a) (v) :
    Ray ε c.mount (c.metric (g v)) (c.path (g v)).trail a :=
  (h.guarantees.path.slice v).ray ha

public theorem tangent (v b) :
    let x := (c.path (g v)).trail
    tangentV (wing c (g v)) b = c.J (x (c.into b)) *ᵥ Bow.pd 3 x (c.into b) := by
  have f := h.guarantees.formulas v 0 (c.into b)
  have k := f.core.trans f.position_jac
  rw [h.out] at k
  have un : Wing.unit 3 = (0, 1) := by
    refine Prod.ext ?_ rfl; funext i; fin_cases i <;> rfl
  intro x
  unfold tangentV
  rw [← un]
  funext i
  exact congrArg (fun m => m i 3) k

variable [Lens.Theory]

public theorem formulas (hb : 0 < (wing c (g v)).chart.light b) :
    Lens.Formulas r (c.shot (g v)) (wing c (g v)) (Lens.lens.mu (c.shot (g v))) b :=
  (Lens.valid _ _).formulas (h.solo v) (by rw [h.ink hb]; norm_num)

omit [Lens.Theory] in
theorem rate (hb : 0 < (wing c (g v)).chart.light b) :
    (c.shot (g v)).rate b ∈ Set.Icc 0.001 0.004 := by
  have k := (h.guarantees.estimates v (h.line hb)).rate
  rwa [h.out] at k

theorem stretch (hb : 0 < (wing c (g v)).chart.light b) :
    ExactPrice 0 ((wing c (g v)).warp.stretch ((wing c (g v)).warp.bend b)) := by
  rw [Warp.stretch, (h.formulas hb).stretch]
  zprice +sign [(h.rate hb).1, (h.rate hb).2]

end Travel
end

/-! ## Estimating in a frame -/

@[expose] public section

abbrev rt : K := K.sqrt 3

/-- Static tag designed from a pitch. -/
def pennon (b : K) : K := -(3 * rt) * b

end

open Bearing

namespace Course

variable {x q : K4} {b ε : K} (h : Yaw x q b ε)
include h

theorem time : q 0 ∈ Set.Icc (-1.1) (-0.49) := by
  rw [← mul_div_cancel_left₀ (q 0) (show K.sqrt 3 ≠ 0 by kbnd [])]
  kbnd [h.forward.trans h.small]

theorem skew : |yaw x q - pennon b| ≤ 10*ε := by
  have ht := time h
  have eq : yaw x q - pennon b =
      (q 0)⁻¹ * (3 * (q ⬝ᵥ AxK.axis x / 3 - b) + 3*b * (rt*q 0 + 1)) := by
    rw [yaw, normed, smul_dotProduct, smul_eq_mul, pennon]
    karith [(inv_mul_cancel₀ (show q 0 ≠ 0 by kbnd [ht])) * (3*b*rt)]
  rw [eq, abs_mul]
  have m : |(q 0)⁻¹| ≤ 2.1 := by kbnd [ht]
  have n : |3*b * (rt*q 0 + 1)| ≤ 0.24 * ε := by
    rw [abs_mul]
    exact mul_le_mul (by kbnd [h.pitch]) h.forward (abs_nonneg _) (by karith)
  have p : |3 * (q ⬝ᵥ AxK.axis x / 3 - b)| ≤ 3*ε := by
    rw [abs_mul, abs_of_pos (show (0 : K) < 3 by karith)]
    karith [h.axial]
  apply (mul_le_mul m ((abs_add_le ..).trans (add_le_add p n))
    (abs_nonneg _) (by karith)).trans
  karith [(abs_nonneg _).trans h.forward]

end Course

open Glide ZoomCalc.BigZ
variable [Request] [Design]

lemma commute (d : Seat) : d.rot * keta 4 = keta 4 * d.rot := by
  ext i j
  rw [keta, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> (first
    | exact mul_comm _ _
    | exact (zero_mul _).trans (mul_zero _).symm)

variable [GenericTheory]

omit [Request] [Design] in
lemma abs_orth {A : Wing.M4} (h : Aᵀ * A = 1) : size A ≤ 1 := by
  refine size_matrixK_le zero_le_one fun i j => ?_
  apply abs_le_of_sq_le_sq _ zero_le_one
  rw [pow_two, one_pow, ← Matrix.one_apply_eq j, ← h, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun i => A i j * A i j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- Rotate back from heading coordinates. -/
lemma of_line (d : Seat) {G : Wing.M4} {v : K4} {b ε : K}
    (he : ε ∈ Set.Icc 0 0.001)
    (hb : b ∈ Set.Icc (-0.08) (-0.07))
    (ht : |v 0 - 1| ≤ ε^10)
    (hz : |v 1 - b| ≤ ε^10)
    (hg : size (d.rotᵀ * G * d.rot - keta 4) ≤ ε ^ 10)
    (hn : v ⬝ᵥ (d.rotᵀ * G * d.rot) *ᵥ v = 0) :
    OnCourse G (d.rot *ᵥ v) b (ε ^ 8) := by
  have small : ε ^ 8 ≤ 1e-24 := by kbnd [he]
  have small' : 16 * ε^10 ≤ ε^8 := by
    karith [(show 16 * ε ^ 2 ≤ 1 by kbnd [he]) * (show 0 ≤ ε ^ 8 by kbnd [he])]
  have near : size (G - keta 4) ≤ ε ^ 8 := by
    have h := size_matMul_le_of_le (size_matMul_le_of_le (abs_orth d.ortho) hg)
      (abs_orth (show d.rotᵀᵀ * d.rotᵀ = 1 by rw [Matrix.transpose_transpose, d.ortho']))
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, d.ortho', one_mul,
      mul_assoc, d.ortho', commute, mul_assoc, d.ortho', mul_one, mul_one,
      Fintype.card_fin, Nat.cast_ofNat] at h
    karith [h, small']
  have ke : keta 4 = η := by
    unfold keta η
    congr 1; funext i; fin_cases i <;> rfl
  have pos : 0 ≤ ε ^ 8 := by kbnd [he]
  refine ⟨small.trans (by karith), pos, ?_, ?_, ?_, ?_, ?_, hb⟩
  · rw [← ke]
    exact size_matrixK_le_iff.mp near
  · have s := sound_of_near (near.trans (small.trans (by karith)))
    intro i j
    rw [← ke]
    refine (abs_entry_le_size ..).trans ?_
    rw [inv_perturb s, size_neg]
    exact (size_matMul_le_of_le (size_matMul_le_of_le s.inv_bound near) eta_size).trans (by
      rw [Fintype.card_fin, Nat.cast_ofNat]; karith [small])
  · nth_rw 1 [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact hn
  · rw [d.rotT]; karith [small', ht, pos]
  · rw [d.rotZ]; karith [small', hz, pos]

variable [Block] [Ridge] [Loop]

lemma stamp {b : Belt} {w} (s : b.Regular w) {t z : K} {p : KV 2} (h : size p ≤ 20)
    {a : Hall K} (scale : a.s = b.mag.s) {β ε g v} {gap : ℝ}
    (small : 400 * ε ≤ K.real gap)
    (d : let F := b.frame t z p; OnCourse (Fᵀ * g * F) v β ε) :
    let x := b.send t z p
    let V := b.frame t z p *ᵥ v
    Stamp a x g V β (9*ε) ∧ Loft gap (pennon β) g x V := by
  have st := OnCourse.stamp s h scale d
  dsimp only at d
  exact ⟨st, {
    price := by
      have pv : Price 0 v := price_pi_iff.mpr fun i => by zprice +sign [d.bound i]
      zprice [pv, price_of_size ((s.frame_bound t z h).trans (by karith))]
    time := by
      have tm := Course.time st.yaw
      zprice +sign [tm.1, tm.2]
    axis := price_of_size ((s.axis_bound t z h).trans (by karith))
    axial := by
      have sk := Course.skew st.yaw
      unfold pennon rt at sk
      have hy : 0.2 ≤ yaw (b.send t z p) (g *ᵥ b.frame t z p *ᵥ v) := by
        karith [abs_le.mp sk, show 0.3 ≤ -(3 * K.sqrt 3) * β by kbnd [st.yaw.pitch], st.yaw.small]
      zprice +sign [hy]
    close := ⟨_, (Course.skew st.yaw).trans (by karith [small, d.nonneg]),
      by rw [sub_self]; exact .zero⟩
    null := by
      nth_rw 1 [← Matrix.vecMul_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, d.null]
      exact .zero
  }⟩

variable [Forecast] [Net]

@[expose] public section
def tag (odd : Bool) (a : Year.Cell) : K := pennon (K.real (Net.pitch odd a))

/-- Links a line to a net cell and belt. We explicitly require
the normalized port derivative in seat frame. -/
structure Rig (d : Seat) (odd : Bool) (h : Hall K) (ε : K) (c : Setup K) : Prop where
  scale : h.s = d.belt.mag.s
  belt : ∃ w, d.belt.Regular w
  port {U} : mer U ≤ 3 → c.port U = d.map U
  frame {U} : mer U ≤ 3 → c.J U = d.frame U
  pitch : c.mount.b = K.real (Net.pitch odd d.cell)
  small : 400 * ε ^ 8 ≤ K.real Net.gap
end

omit [GenericTheory] [Ridge] [Loop] in
public theorem tag_gap {i j : Bool} {a b : Year.Cell} (ne : (i, a) ≠ (j, b)) :
    K.real Net.gap ≤ |tag i a - tag j b| := by
  rw [tag, tag, pennon, pennon, ← mul_sub, abs_mul, ← map_sub]
  apply le_trans (K.real_strictMono.monotone (Net.separation ne))
  rw [abs_eq_max_neg, K.real_strictMono.monotone.map_max, map_neg, ← abs_eq_max_neg]
  simpa using mul_le_mul_of_nonneg_right
    (show (1 : K) ≤ |-(3 * rt)| by unfold rt; kbnd []) (abs_nonneg _)

namespace Travel

variable {w : ℝ} {ε : K} {c : Setup K} {g : Sky → Load K} {r : Gear}
  (h : Travel w ε c g r)
include h

omit [Request] [Design] [GenericTheory] [Block] [Ridge] [Loop] [Forecast] [Net] in
public theorem cold : ε ∈ Set.Ioc 0 0.001 :=
  ⟨h.ready.pos, h.ready.small.trans h.ready.radius⟩

variable {d : Seat} {odd : Bool} {a : Hall K} [Keel]
variable (rg : Rig d odd a ε c)
include rg

lemma course {q} (ha : c.mount.Line q) (v) :
    let x := (c.path (g v)).trail
    let U := x q
    let pos := c.port U
    let V := c.J U *ᵥ Bow.pd 3 x q
    Stamp a pos ((g v).g pos) V c.mount.b (9 * ε ^ 8) ∧
    Loft Net.gap (tag odd d.cell) ((g v).g pos) pos V := by
  intro x U
  have e := h.ray ha v
  have cold := h.cold
  have sm {n : ℕ} (hn : 10 ≤ n) : ε^n ≤ ε^10 :=
    pow_le_pow_of_le_one cold.1.le (by kbnd [cold]) hn
  have near (i) : |Bow.pd 3 x q i - c.mount.vel q i| ≤ ε^10 :=
    (abs_apply_le_size _ i).trans (e.near_vel.trans (sm (by decide)))
  have m : mer U ≤ 3 := e.bound.trans (by karith)
  dsimp only
  rw [rg.port m, rg.frame m, Seat.frame, ← Matrix.mulVec_mulVec, tag, ← rg.pitch]
  obtain ⟨_, s⟩ := rg.belt
  refine Cmd.stamp s ((d.size_mer _).trans (m.trans (by karith))) rg.scale rg.small ?_
  intro F
  have id : d.rotᵀ * (Fᵀ * (g v).g (d.map U) * F) * d.rot = c.metric (g v) U := by
    rw [Setup.metric, rg.port m, rg.frame m, Seat.frame, Matrix.transpose_mul]
    simp only [mul_assoc, F]
  refine of_line d ⟨cold.1.le, cold.2⟩ h.ready.b (near 0) (near 1) ?_ ?_ <;> rw [id]
  · exact ((h.warm.bounds.slice v).metric (m.trans (by karith))).trans (sm (by decide))
  · exact (e.dual 3).trans (neg_zero (G := K))

public theorem stamp {v b} (hb : 0 < (wing c (g v)).chart.light b) :
    let x := (wing c (g v)).chart.pos b
    Stamp a x ((g v).g x) (tangentV (wing c (g v)) b) c.mount.b (9 * ε ^ 8) := by
  rw [h.tangent]
  exact (h.course rg (h.line hb) v).1

public theorem flies [Lens.Theory] (v) :
    Flies Net.gap (tag odd d.cell) (g v).g (wing c (g v)) where
  hit := h.hit v
  light hb := by rw [h.tangent]; exact (h.course rg (h.line hb) v).2
  stretch := h.stretch

end Travel

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd
