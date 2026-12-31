module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Feedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.AirAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Widths
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Jump sources including axial-divergence coefficients

* Jumps are the outer-minus-inner differences of potential and normal
velocity flux. We treat jumps as a **pair** for comparison across different
solutions. We check the symmetries needed by the world solver.
* For estimates, we often present a jump pair as a **source** with
three components: the PDE distinguishes potential and flux, and
we can write the latter as a remainder plus an axial derivative.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Set Filter Topology EmissionCurve.Shoal

/-! ## Jump pairs and symmetries -/
section
variable {s : Segment}

abbrev JumpPair (s : Segment) := Pair (TrigonometricField s.skin)

/-- Joint reading of all air fields at a rail point and height. -/
abbrev readAir (x : Face) (h : 𝓡) (a : s.Sky) : Air 𝓒 :=
  a.via (TrigonometricField.ev (x, h))

theorem airEq_iff {Z a b} : s.column.AirEq Z a b ↔
    ∀ x ∈ Z, ∀ h ∈ Column.heightTile.dom, readAir x h a = readAir x h b where
  mp H x hx h hh := Prod.ext (H.φ x hx h hh)
    (Prod.ext (H.r x hx h hh) (Prod.ext (H.z x hx h hh) (H.ang x hx h hh)))
  mpr H :=
    { φ := fun x hx h hh => congrArg Prod.fst (H x hx h hh)
      r := fun x hx h hh => congrArg (·.2.1) (H x hx h hh)
      z := fun x hx h hh => congrArg (·.2.2.1) (H x hx h hh)
      ang := fun x hx h hh => congrArg (·.2.2.2) (H x hx h hh) }

/-- Joint reading of the two jumps. -/
abbrev readPair (x : Face) (f : JumpPair s) := (f.1 x, f.2 x)

variable [EmissionCurve]

/-- Taking jumps. -/
def cut : s.Atmosphere →+ JumpPair s where
  toFun a := (s.jumpP a, s.jumpF a)
  map_zero' := Prod.ext (s.jumpP_through 0) (s.jumpF_through 0)
  map_add' a b := Prod.ext (s.jumpP_add a b) (s.jumpF_add a b)

section
variable [PagesTheory] {x : Face}

theorem cut_silent {a : s.Atmosphere} (hx : x ∈ s.skin.dom)
    (hh : ∀ i, readAir x 0 (a i) = 0) :
    readPair x (cut a) = 0 := by
  have hp (i) : s.pot (a i) x = 0 :=
    (Column.fld_tr _ _ _ _ hx).trans (congrArg Prod.fst (hh i))
  have hf (i) : s.flux (a i) x = 0 := by
    have hr : s.column.tr (a i).v.r x = 0 :=
      (Column.fld_tr _ _ _ _ hx).trans (congrArg (·.2.1) (hh i))
    have hz : s.column.tr (a i).v.z x = 0 :=
      (Column.fld_tr _ _ _ _ hx).trans (congrArg (·.2.2.1) (hh i))
    simp [Segment.flux_eq, hr, hz]
  exact Prod.ext (sub_eq_zero.mpr ((hp _).trans (hp _).symm))
    (sub_eq_zero.mpr ((hf _).trans (hf _).symm))

end

def sprays (f : JumpPair s) : s.Atmosphere := fun i => EmissionCurve.solve i f

theorem sprays_add (f g : JumpPair s) : sprays (f + g) = sprays f + sprays g :=
  funext fun i => map_add (EmissionCurve.solve i) _ _

theorem chord_round {l : ThroughLayer.Line} (h : Chord Face.ea l) (r : Segment) : Rounds (l r) := by
  refine ⟨h.periodic _, ?_⟩
  rw [show ((0, 2 * cpi) : Face) = (2 * cpi) • Face.ea by ext <;> simp [Face.ea]]
  exact fun _ hx hy => (h.trig _).periodic hx hy (by simpa using wave_periodic 0)

/-- A pair of jump lines obeying all needed symmetries. -/
structure Twin (f : ∀ r : Segment, JumpPair r) : Prop where
  j : Chord Face.ea fun r => (f r).1
  d : Chord Face.ea fun r => (f r).2

namespace Twin

variable {f : ∀ s : Segment, JumpPair s}

theorem real (h : Twin f) (r) : star (f r) = f r :=
  Prod.ext (h.j.real _) (h.d.real _)

theorem add {g} (h : Twin f) (k : Twin g) : Twin (f + g) :=
  ⟨h.j.add k.j, h.d.add k.d⟩

variable [Params] [EmissionCurve.Props]

/-- Jump solution on symmetric data has exactly the prescribed jumps. -/
theorem recovers (h : Twin f) (r : Segment) : cut (sprays (f r)) = f r :=
  Prod.ext (EmissionCurve.JumpSolver.potential_jump (f := f r) (chord_round h.j r))
    (EmissionCurve.JumpSolver.flux_jump (f := f r) (chord_round h.d r))

theorem rings (h : Twin f) (i) : PairedChord fun r => sprays (f r) i := by
  have R (r) : star (sprays (f r) i) = sprays (f r) i :=
    (EmissionCurve.JumpSolver.solve_star i (f r)).symm.trans (congrArg _ (real h _))
  have S (p : Face × 𝓡) (hp : p ∈ Segment.full.skin.sky.dom) (he : Early p.1.1.1) :
      readAir p.1 p.2 (sprays (f .pre) i) = readAir p.1 p.2 (sprays (f .full) i) := by
    have ht := (Segment.skin_mem _).mp hp.1
    exact EmissionCurve.solve_congr i (Segment.mem_pre ht he) ht
      (fun _ _ => h.j.sync _ ((Segment.skin_mem _).mpr ht) he)
      (fun _ _ => h.d.sync _ ((Segment.skin_mem _).mpr ht) he) _ _ hp.2
  have main (k : Air.Key) : Chord (Face.ea, 0) (fun r => k.get (sprays (f r) i)) :=
    { real r := (k.star_get _).trans (congrArg _ (R r))
      periodic r := (k.all (EmissionCurve.JumpSolver.rounds i (f r))).1
      sync p hp he :=
        (k.via (TrigonometricField.ev p) _).symm.trans
          ((congrArg k.get (S p hp he)).trans (k.via _ _))
      trig r := k.all (EmissionCurve.JumpSolver.trig i (h.j.trig r) (h.d.trig r)) }
  exact ⟨main .pot, main .r, main .z, main .a⟩

end Twin

section

variable [Params]

/-- Blank jumps during handoff. -/
def NullPatch (f : ∀ s : Segment, JumpPair s) : Prop :=
  ∀ (r : Segment), ∀ x ∈ r.skin.dom, Overlap x.1.1 → readPair x (f r) = 0

theorem rays_blank [EmissionCurve.Props] {f} (h : NullPatch f) (i) :
    AirBlank fun r => sprays (f r) i := by
  intro r
  rw [airEq_iff]
  intro x hx a ha
  have ht := (Segment.skin_mem _).mp hx.1
  have h' (y b) := h r ((x.1.1, y), b) ((Segment.skin_mem _).mpr ht) hx.2
  have h0 : (0 : r.Sky) = EmissionCurve.solve i 0 := (map_zero _).symm
  rw [h0]
  exact EmissionCurve.solve_congr i ht ht (fun _ _ => congrArg Prod.fst (h' _ _))
    (fun _ _ => congrArg Prod.snd (h' _ _)) _ _ ha

theorem chord_R [EmissionCurve.Props] : Chord Face.ea fun s => s.surface.R :=
  Chord.axial _ EmissionCurve.periodic_r (fun _ _ hx => (EmissionCurve.stamp_R _).apply hx)

private theorem chord_Z [EmissionCurve.Props] : Chord Face.ea fun s => s.surface.Z :=
  Chord.axial _ EmissionCurve.periodic_z (fun _ _ hx => (EmissionCurve.stamp_Z _).apply hx)

variable [PagesTheory]

theorem cut_twin [EmissionCurve.Props] {a : Atmosphere}
    (h : ∀ i, PairedChord fun s => a s i) :
    Twin fun s => cut (a s) := by
  have p (i) : Chord Face.ea fun s => s.pot (a s i) := (h i).φ.slice 0
  have f (i) : Chord Face.ea fun s => s.flux (a s i) := by
    simp_rw [Segment.flux_eq]
    exact chord_R.mul (((chord_Z.pd Face.ex).mul ((h i).r.slice 0)).sub
      ((chord_R.pd Face.ex).mul ((h i).z.slice 0)))
  exact ⟨(p _).sub (p _), (f _).sub (f _)⟩

end

variable [PagesTheory]
variable [ExRad] [Inflator]

theorem Inlet.nullPatch [InflateAPI] {d e} (h : Inlet d e) : NullPatch (patch d e) := by
  intro r x hx ho
  have h1 := h.ends.j.blank _ _ hx ho
  have h2 : e.d r x = 0 := by
    have hag : ⇑(r.surface.R * e.d1 r) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [r.skin.isOpen.mem_nhds hx,
        continuous_fst.fst.continuousAt ho.eventually] with y hy hy'
      rw [TrigonometricField.mul_apply, h.ends.d1.blank _ _ hy hy', mul_zero]
    rw [EchoEnd.d, TrigonometricField.add_apply, h.ends.d0.blank _ _ hx ho, zero_add]
    exact TrigonometricField.pd_germ_zero hx hag _
  have h3 : readPair x (cut (d.both r)) = 0 := cut_silent hx fun i =>
    airEq_iff.mp ((self_winds h.ready i).blank r) _ ⟨hx, ho⟩ _ Column.height_zero
  have h4 : r.jumpP (d.both r) x = 0 := congrArg Prod.fst h3
  have h5 : r.jumpF (d.both r) x = 0 := congrArg Prod.snd h3
  simp [readPair, patch, h1, h2, h4, h5]

variable {d : 𝓡 → Delta} {e : 𝓡 → EchoEnd}

omit [EmissionCurve] [PagesTheory] in
theorem self_disc {d : 𝓡 → Delta} (hd : Disc d) (side) :
    Disc (fun z => (d z).self side) := by
  have g := hd.apply side
  have p : Disc (fun z => (d z).total side) := g.fst.add g.snd
  exact Disc.pi fun s => ((p.fst.fst.apply s).prodMk (p.fst.snd.apply s)).cmap (inflate s)

theorem disc_patch (hd : Disc d) (he : Disc e) (r) :
    Disc fun z => patch (d z) (e z) r := by
  let a z := (d z).both r
  have g (i) : Disc fun z => a z i := (self_disc hd i).apply _
  have p (i) : Disc fun z => r.pot (a z i) := (g i).fst.cmap r.column.tr
  have f (i) : Disc fun z => r.flux (a z i) := by
    simp_rw [Segment.flux_eq]
    exact (Disc.const _).mul
      (((Disc.const _).mul ((g i).snd.fst.cmap _)).sub
        ((Disc.const _).mul ((g i).snd.snd.fst.cmap _)))
  have d' : Disc fun z => (e z).d r := (he.snd.fst.apply r).add
    (((Disc.const _).mul (he.snd.snd.apply r)).cmap _)
  exact (((Disc.const _).mul ((p _).sub (p _))).add
    ((Disc.const _).mul (he.fst.apply r))).prodMk
      (((Disc.const _).mul ((f _).sub (f _))).add ((Disc.const _).mul d'))

theorem disc_world (hd : Disc d) (he : Disc e) :
    Disc fun z => world (d z) (e z) :=
  Disc.pi fun r => Disc.pi fun i => (disc_patch hd he r).cmap (EmissionCurve.solve i)

end

/-!
## Sources

Represent the jumps as $(j,d_0+\partial_x(Rd_1))$. The local
radius $R$ can be very large near the ends. Control each track
$j$, $d_0$, $d_1$ individually.
-/

inductive Track
  | jump
  | rem
  | axial

abbrev Source := Track → ThroughLayer.Line

abbrev Plays [EmissionCurve] := Chord Face.ea (b := Segment.skin)

namespace Source

def triple (j l q : ThroughLayer.Line) : Source
  | .jump => j
  | .rem => l
  | .axial => q

variable {s : Segment} {c d : Source} {x : Face} {M N : ℝ} {D E : Set Face}

/-- Local data estimate with cylinder directions. -/
def Hums (c : Source) (s : Segment) (D : Set Face) (x : Face) (M : ℝ) : Prop :=
  ∀ k, JetBound D (c k s) x M

theorem Hums.nonneg (h : c.Hums s D x M) : 0 ≤ M := (h .jump).nonneg

theorem Hums.mono (h : c.Hums s D x M) (l : M ≤ N) : c.Hums s D x N :=
  fun k => (h k).mono l

theorem Hums.mono_set (h : c.Hums s D x M) (l : E ⊆ D) : c.Hums s E x M :=
  fun k => (h k).mono_set l

theorem Hums.add (h : c.Hums s D x M) (g : d.Hums s D x M) :
    (c + d).Hums s D x M :=
  fun k => ((h k).add (g k)).mono (max_le le_rfl le_rfl)

/-- Multiply each source by a weight (not the same as multiplying
both jumps by this weight). -/
def trim (b : ThroughLayer.Line) (c : Source) : Source := fun k s => b s * c k s

variable {b : ThroughLayer.Line}

theorem trim_split (b : ThroughLayer.Line) (c : Source) : c = trim (1 - b) c + trim b c := by
  rw [add_comm, eq_comm]
  funext k s
  change b s * c k s + (1 - b s) * _ = _
  rw [← add_mul, add_sub_cancel, one_mul]

theorem Hums.trim (h : c.Hums s D x M) (g : JetBound D (b s) x 1) :
    (trim b c).Hums s D x M :=
  fun k => (g.mul (h k)).mono (one_mul _).le

def Silent (c : Source) (s : Segment) (x : Face) : Prop :=
  ∀ k, ⇑(c k s) =ᶠ[𝓝 x] fun _ => 0

theorem silent_trim (c : Source) (hb : ⇑(b s) =ᶠ[𝓝 x] fun _ => 0) :
    (trim b c).Silent s x := by
  intro k
  filter_upwards [hb] with y hy
  exact mul_eq_zero_of_left hy _

theorem Silent.hums (h : c.Silent s x) (hM : 0 ≤ M) : c.Hums s D x M :=
  fun k => (JetBound.zero hM).congr (h k)

variable [EmissionCurve]

/-- The field differentiated in the axial-divergence term. -/
def current (c : Source) : ThroughLayer.Line := fun s => s.surface.R * c .axial s

/-- Jump pair induced by a source. -/
def pair (c : Source) (s : Segment) : JumpPair s :=
  (c .jump s, c .rem s + TrigonometricField.pd Face.ex (c.current s))

theorem pair_add (c d : Source) (s) : (c + d).pair s = c.pair s + d.pair s := by
  refine Prod.ext rfl ?_
  change c .rem s + d .rem s + TrigonometricField.pd Face.ex (s.surface.R * (c .axial s + _)) = _
  rw [mul_add, map_add, add_add_add_comm]
  rfl

theorem Silent.current (h : c.Silent s x) :
    ⇑(c.current s) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [h .axial] with y hy
  exact mul_eq_zero_of_right _ hy

theorem Silent.pair (h : c.Silent s x) (hx : x ∈ s.skin.dom) :
    readPair x (c.pair s) = 0 := by
  refine Prod.ext (h .jump).eq_of_nhds ?_
  have hl : c .rem s x = 0 := (h .rem).eq_of_nhds
  simp [Source.pair, hl, TrigonometricField.pd_germ_zero hx h.current]

def Tuned (c : Source) : Prop := ∀ k, Plays (c k)

theorem Tuned.add (h : c.Tuned) (g : d.Tuned) : (c + d).Tuned :=
  fun k => (h k).add (g k)

theorem Tuned.trim (h : c.Tuned) (g : Plays b) : (trim b c).Tuned :=
  fun k => g.mul (h k)

variable [Params] [EmissionCurve.Props]

theorem Tuned.current (h : c.Tuned) : Plays c.current := chord_R.mul (h .axial)

theorem Tuned.twin (h : c.Tuned) : Twin c.pair :=
  ⟨h .jump, (h .rem).add (h.current.pd Face.ex)⟩

/-- Solver budget about a fixed time; any fixed station width `W`
(will be applied to sources localized near a station). -/
abbrev Wallet (c : Source) (s : Segment) (t : 𝓡) (T : Set 𝓡) (W M : ℝ) : Prop :=
  Budget (c.pair s) (c .rem s) (c.current s) 0 t T W yaw M

theorem Tuned.wallet (h : c.Tuned) {t T W} (ht : t ∈ s.tile.dom)
    (rg : Range T W yaw)
    (j : ∀ x a, c.Hums s (box T W yaw) ((t, x), a) M) :
    c.Wallet s t T W M where
  widths := rg
  jump := chord_round (h .jump) _
  part0 := chord_round (h .rem) _
  partX := chord_round h.current _
  partA := chord_round .zero _
  eqn := by rw [map_zero, add_zero]; rfl
  jet_jump x a := j x a .jump
  jet0 x a := j x a .rem
  jetX x a := by
    have hr := (EmissionCurve.stamp_R _).jet ((s.skin_mem (x := ((t, x), a))).mpr ht)
    exact (hr.mono_set (fun _ k => le_trans k.1.2 rg.xlarge)).mul (j x a .axial)
  jetA x a := JetBound.zero (j x a).nonneg

end Source

/-! ## Low rates -/

variable {c : Source} {s : Segment} {M N : ℝ} {t : 𝓡}

variable [EmissionCurve]

abbrev pace (s : Segment) (x : Face) := arc s x.1.1 x.1.2
abbrev pulse (s : Segment) (t : 𝓡) := ball (beats s t)

/-- Low regularity scales into focusing. -/
structure Slow (c : Source) (M : ℝ) : Prop where
  tuned : c.Tuned
  hum (s : Segment) : ∀ x ∈ s.skin.dom, c.Hums s (pace s x) x M

theorem Slow.add {d} (h : Slow c M) (g : Slow d M) : Slow (c + d) M where
  tuned := h.tuned.add g.tuned
  hum _ _ hx := (h.hum _ _ hx).add (g.hum _ _ hx)

theorem Slow.mono (h : Slow c M) (l : M ≤ N) : Slow c N where
  tuned := h.tuned
  hum _ _ hx := (h.hum _ _ hx).mono l

omit [EmissionCurve] in
theorem pulse_zero (ht : t ∈ s.tile.dom) : 0 ∈ pulse s t :=
  norm_zero.trans_le (zero_le_one.trans (beats_one ht))

variable [Params] [FarApart]

omit [EmissionCurve] in
theorem ranges {T : Set 𝓡} {W} (ht : 0 ∈ T) (lo : yaw ≤ W) (hi : W ≤ buffer) :
    Range T W yaw :=
  ⟨ht, le_trans (by tfast) lo, hi.trans (by tfast), by tfast, by tfast⟩

omit [Params] [FarApart] in
theorem yaw_pace {x : Face} (hx : x ∈ s.skin.dom) :
    box (pulse s x.1.1) yaw yaw ⊆ pace s x :=
  fun _ h => ⟨⟨h.1.1, le_trans h.1.2 (le_trans (by tfast) (stride_one hx.1.1))⟩, h.2⟩

omit [Params] [FarApart] in
theorem Slow.base (h : Slow c M) (ht : t ∈ s.tile.dom) (x a) :
    c.Hums s (box (pulse s t) yaw yaw) ((t, x), a) M :=
  have hx : ((t, x), a) ∈ s.skin.dom := (s.skin_mem).mpr ht
  (h.hum s ((t, x), a) hx).mono_set
    (E := box (pulse s t) yaw yaw) (yaw_pace (x := ((t, x), a)) hx)

variable [EmissionCurve.Props]

theorem Slow.wallet (h : Slow c M) (ht : t ∈ s.tile.dom) :
    c.Wallet s t (pulse s t) yaw M :=
  h.tuned.wallet ht (ranges (pulse_zero ht) le_rfl (by tfast)) (h.base ht)

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
