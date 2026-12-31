module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Splice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Uniqueness
import OAI.Analysis.AsymptoticField.Flow.RoomAPI


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField HarmonicTransfer BufferedCylinder WindingPlacement Cadence Address Set
open Filter Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

/-- Converting the film-depth budget into the cadence depth. -/
lemma depth_eq [Scale] [Params] [Day] [DayOK] (i) : R₁ i = Deep.draw i := by
  rw [R₁, ← Deep.draw_sq, Real.sqrt_sq (Deep.draw_pos _).le]

/-!
## Playbacks in a common label disk

Through actual tension strength σ (in the disc, a nonlinear solution).
Aiming for `ReferenceMotion.Plate`; the momentum here is the full material one-form
before first variation, uncorrected.
-/

section

variable [Scale]

/-- Data for a screening interval.

Arguments: the pair of time and tension (`σ`, zero in the base evolution),
and the particle's label (`Address.disk`). -/
structure View where
  /-- Positions. -/
  Y : (𝓡 × 𝓡) × AsymptoticVector3 → AsymptoticVector3
  /-- Uncorrected momentum (a covector in labels). -/
  N : (𝓡 × 𝓡) × AsymptoticVector3 → AsymptoticVector3
  /-- Physical-space layer (vorticity, tangent, root weight). -/
  L : Vortex
  /-- Incident field. -/
  H : 𝓡 → AsymptoticVector3 → AsymptoticVector3

namespace View

variable (v : View)

/-- Frame. -/
abbrev F (z : 𝓡 × 𝓡) := jacobianWithin univ (fun x => v.Y (z, x))

/-- Positions at zero tension. -/
abbrev pos (z : 𝓡 × AsymptoticVector3) := v.Y ((z.1, 0), z.2)

/-- Eulerian velocity at physical stress. -/
def u (z : 𝓡 × 𝓡) := (v.L z).vel (v.H z.1) 1

variable [p : Params] [Address]

/-- Kinematic and geometric laws at one (time, tension). -/
structure Snapshot (z : 𝓡 × 𝓡) : Prop where
  confined : Function.support (v.L z) ⊆ closedBall 0 1
  div : ∀ x, cdiv univ (v.H z.1) x = 0
  inj : InjOn (fun x => v.Y (z, x)) disk
  cage : ∀ x ∈ disk, ‖v.Y (z, x)‖ ≤ 1
  speed : ∀ x ∈ disk, dirDerivWithin univ ((1, 0), 0) v.Y (z, x) = v.u z (v.Y (z, x))
  curl : ∀ x ∈ disk,
    v.F z x *ᵥ ccurl univ (fun p => v.N (z, p)) x = (v.F z x).det • (v.L z).ω (v.Y (z, x))
  dot : ∀ x ∈ disk,
    dirDerivWithin univ ((1, 0), 0) v.N (z, x) = z.2 • ((v.F z x)ᵀ *ᵥ (v.L z).force (v.Y (z, x)))
  pair : ∀ x y : AsymptoticVector3, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ‖v.u z x - v.u z y‖ ≤ Real.exp (p.S 211) * ‖x-y‖

/-- Laws which glue easily across collars. -/
structure Works (I : Set 𝓡) : Prop where
  evolve : v.L.Evolving (HyperfiniteJoining.scope I) (fun z => v.H z.1) Prod.snd
  room : ∃ C ≥ 1, Room (v.L.current v.H) v.H I 1 1 C
  y : RegularOn v.Y (HyperfiniteJoining.scope I ×ˢ disk)
  n : RegularOn v.N (HyperfiniteJoining.scope I ×ˢ disk)
  now {z} : z ∈ HyperfiniteJoining.scope I → Snapshot v z

/-- Seam at an instant. -/
structure SameAt (w : View) (t : 𝓡) : Prop where
  H : v.H t = w.H t
  L : ∀ σ, ‖σ‖ < Slot.tiny → v.L (t, σ) = w.L (t, σ)
  Y : ∀ σ, ‖σ‖ < Slot.tiny → ∀ x ∈ disk, v.Y ((t, σ), x) = w.Y ((t, σ), x)
  N : ∀ σ, ‖σ‖ < Slot.tiny → ∀ x ∈ disk, v.N ((t, σ), x) = w.N ((t, σ), x)

def Same (w : View) (I : Set 𝓡) := ∀ ⦃t⦄, t ∈ I → SameAt v w t

end View
end


section

variable [Scale] [p : Params]

open ReferenceMotion (fee)

/-- Fast-time and kinematic cost. -/
abbrev rate := Real.exp (p.S 211)

/-- Horizontal width cost. -/
abbrev cost := Real.exp (p.B 265)

/-- Narrow label directions. -/
abbrev rays (d : ℝ) := Geo.box d cost⁻¹

/-- Joint time, stress, space directions. -/
def angles (d : ℝ) : Set ((𝓡 × 𝓡) × AsymptoticVector3) :=
  (closedBall 0 rate⁻¹ ×ˢ closedBall 0 (cost⁻¹ / d ^ 2)) ×ˢ rays d

/-- Estimates at a point on the base motion. -/
structure View.Focus (v : View) (d : ℝ) (t : 𝓡) (x : AsymptoticVector3) : Prop where
  position : JetBound (angles d) v.Y ((t, 0), x) 1
  impulse : JetBound (angles d) v.N ((t, 0), x) (cost * d ^ 10)
  cols (j : Fin 3) : ‖v.F (t, 0) x *ᵥ asymptoticUnitVec j‖ ≤ rate * fee d j
  transverse {j : Fin 3} (h : j ≠ 2) (k : Fin 3) :
    ‖dirDerivWithin univ (asymptoticUnitVec j)
      (fun y => v.F (t, 0) y *ᵥ asymptoticUnitVec k) x‖ ≤ cost / d * fee d k

end

/-!
## The family through each possible entry gate

Shorthand API staging the kinematics, then the identification at parking.
-/

section

variable [Scale]

namespace View

variable (v : View)

/-- Tension variation of parcel position and material impulse. -/
abbrev δY (z : 𝓡 × AsymptoticVector3) := dirDerivWithin univ ((0, 1), 0) v.Y ((z.1, 0), z.2)
abbrev δN (z : 𝓡 × AsymptoticVector3) := dirDerivWithin univ ((0, 1), 0) v.N ((z.1, 0), z.2)

/-- Variation of position in the moving frame. -/
def slip (z : 𝓡 × AsymptoticVector3) := (v.F (z.1, 0) z.2).adjugate *ᵥ v.δY z

/-- Uncorrected impulse in labels, to zeroth order. -/
abbrev impulse (t : 𝓡) (x : AsymptoticVector3) := v.N ((t, 0), x)

/-- Planarity at a time. -/
structure Flat [Address] (t : 𝓡) : Prop where
  vertical : ∀ x ∈ disk, ReferenceMotion.line (v.impulse t x)
  tangent : ∀ x ∈ disk, ReferenceMotion.line (v.δN (t, x))
  slips : ∀ x ∈ disk, v.slip (t, x) 2 = 0

end View

variable [p : Params] [Day] [Hall] [Address]

/-- Launch of the shallowest play. -/
abbrev rootTime := t1.start t1.m
abbrev baseCost := Real.exp (p.B 270)

/-- The through-parking playback for each entry. Plays coincide exactly
on their common suffix, including a gate collar. -/
structure Programme (v : ℕ → View) : Prop where
  works {i} : i ≤ t1.m → (v i).Works (filmHours i)
  ambient {i} : i ≤ t1.m → EqOn (v i).H (LaunchDepth.Track.play t1 i).prog (filmHours i)
  rates {i} : i ≤ t1.m →
    ∀ t ∈ filmHours i, ∀ x ∈ disk, (v i).Focus (d₁ i t) t x
  replay {i} : i ≤ t1.m → (v i).Same (v 0)
    (LaunchDepth.Track.suffixBand t1 i ∩ (LaunchDepth.Track.early t1))
  entry {i} : i ≤ t1.m → ∀ x ∈ disk, (v i).pos (t1.start i, x) = gate₁ i x
  flat {i} : i ≤ t1.m → (v i).Flat (t1.start i)

/-- At the root time we can identify directly with data at
the cylinder seam, using the disk labels. -/
structure Opener (F : Deep.Film) (v : View) : Prop where
  layer {σ} : ‖σ‖ < Slot.tiny →
    v.L (rootTime, σ) = (F.root σ).read Deep.hub
  y {σ} : ‖σ‖ < Slot.tiny → ∀ x ∈ disk,
    v.Y ((rootTime, σ), x) = (F.root σ).motion Deep.hub false (q x)
  n {σ} : ‖σ‖ < Slot.tiny → ∀ x ∈ disk,
    v.N ((rootTime, σ), x) = (jacobianWithin univ q x)ᵀ *ᵥ (F.root σ).w.N false (q x)

/-- Screen any regular film. -/
class Broadcast : Prop where
  screen {F : Deep.Film} : F.Runs → ∃ v, Programme v ∧ Opener F (v t1.m) ∧
    EqOn (v 0).L F.layer (HyperfiniteJoining.scope (HyperfiniteJoining.stage Day.launch Day.park))

/-- Static compact, winding programme already selected. -/
class Album where
  k : Set AsymptoticVector3
  view : ℕ → View

open JoinedLayer Album

variable [Page] [Album]

abbrev origin := view t1.m

/-- Properties once we fix the successful seam data. -/
class Collection : Prop where
  programme : Programme view
  ambient : EqOn (view 0).H Page.v (ReferenceMotion.stage 0 ∩ Page.day)
  layer : EqOn (view 0).L Page.layer (HyperfiniteJoining.scope (ReferenceMotion.stage 0 ∩ Page.day))
  one : ∀ t ∈ ReferenceMotion.front, Page.gamma t = 1
  park : Day.park ∈ Page.day

  compact : KSet k
  sub : k ⊆ disk
  support {σ} : ‖σ‖ < Slot.tiny → ∀ x ∈ disk, x ∉ k →
    origin.N ((rootTime, σ), x) = 0 ∧
      origin.L (rootTime, σ) (origin.Y ((rootTime, σ), x)) = 0
  det {σ} : ‖σ‖ < Slot.tiny → ∀ x ∈ disk,
    (origin.F (rootTime, σ) x).det = 1
  straight : Material.Straight baseCost disk (fun x => origin.pos (rootTime, x))
    (origin.L.base rootTime)

/-- Parking chart used to recover the cores. -/
class Anchor [Material.Ground] : Prop where
  domain : Material.Ground.S = disk
  chart : Material.Ground.Y₀ = fun x => origin.pos (Day.park, x)

end

/-!
## Equivalence and splicing for views
-/

section

variable [Scale]

variable [Params]

lemma zero_tiny : ‖(0 : 𝓡)‖ < Slot.tiny :=
  (norm_zero).trans_lt (Real.exp_pos _)

lemma tiny_near : ∀ᶠ σ : 𝓡 in 𝓝 0, ‖σ‖ < Slot.tiny :=
  (isOpen_lt continuous_norm continuous_const).mem_nhds zero_tiny

variable {I J : Set 𝓡} {t σ : 𝓡} {z : 𝓡 × 𝓡} {x : AsymptoticVector3}

lemma slot (h : z ∈ HyperfiniteJoining.scope I) : ‖z.2‖ < Slot.tiny := mem_ball_zero_iff.mp h.2

lemma scope (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) : (t, σ) ∈ HyperfiniteJoining.scope I :=
  ⟨ht, mem_ball_zero_iff.mpr hs⟩

lemma scope_nhd (o : I ∈ 𝓝 z.1) (hs : ‖z.2‖ < Slot.tiny) : HyperfiniteJoining.scope I ∈ 𝓝 z :=
  prod_mem_nhds o (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hs))

variable [Address]

namespace View

variable {v w b : View}

lemma SameAt.refl (v : View) (t : 𝓡) : v.SameAt v t :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma SameAt.symm (e : v.SameAt w t) : w.SameAt v t :=
  ⟨e.H.symm, fun _ h => (e.L _ h).symm,
    fun _ h _ m => (e.Y _ h _ m).symm, fun _ h _ m => (e.N _ h _ m).symm⟩

lemma SameAt.trans (e : v.SameAt w t) (g : w.SameAt b t) : v.SameAt b t :=
  ⟨e.H.trans g.H, fun _ h => (e.L _ h).trans (g.L _ h),
    fun _ h _ m => (e.Y _ h _ m).trans (g.Y _ h _ m),
    fun _ h _ m => (e.N _ h _ m).trans (g.N _ h _ m)⟩

lemma SameAt.u (e : v.SameAt w t) (hs : ‖σ‖ < Slot.tiny) : v.u (t, σ) = w.u (t, σ) := by
  simp [View.u, e.H, e.L _ hs]

lemma SameAt.pos (e : v.SameAt w t) (hx : x ∈ disk) : v.pos (t, x) = w.pos (t, x) :=
  e.Y _ zero_tiny _ hx

lemma Same.refl (v : View) (I : Set 𝓡) : v.Same v I := fun _ _ => .refl ..

lemma Same.mono (e : v.Same w I) (h : J ⊆ I) : v.Same w J := fun _ ht => e (h ht)

lemma Same.symm (e : v.Same w I) : w.Same v I := fun _ ht => (e ht).symm

lemma Same.trans (e : v.Same w I) (g : w.Same b I) : v.Same b I :=
  fun _ ht => (e ht).trans (g ht)

lemma Same.layer (e : v.Same w I) : EqOn v.L w.L (HyperfiniteJoining.scope I) :=
  fun _ hz => (e hz.1).L _ (slot hz)

lemma Same.y (e : v.Same w I) : EqOn v.Y w.Y (HyperfiniteJoining.scope I ×ˢ disk) :=
  fun _ hz => (e hz.1.1).Y _ (slot hz.1) _ hz.2

lemma Same.n (e : v.Same w I) : EqOn v.N w.N (HyperfiniteJoining.scope I ×ˢ disk) :=
  fun _ hz => (e hz.1.1).N _ (slot hz.1) _ hz.2

variable [Hall] [AddressOK]

lemma disk_nhd (hx : x ∈ disk) : disk ∈ 𝓝 x := AddressOK.region.isOpen.mem_nhds hx

lemma SameAt.F (e : v.SameAt w t) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    v.F (t, σ) x = w.F (t, σ) x :=
  jacobianWithin_congr (eventually_of_mem (disk_nhd hx) fun _ => e.Y _ hs _)

section
variable (e : v.Same w I) (o : I ∈ 𝓝 t)
include e o

lemma Same.y_nhd (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    v.Y =ᶠ[𝓝 ((t, σ), x)] w.Y :=
  eventually_of_mem (prod_mem_nhds (scope_nhd o hs) (disk_nhd hx)) fun _ h => e.y h

lemma Same.n_nhd (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    v.N =ᶠ[𝓝 ((t, σ), x)] w.N :=
  eventually_of_mem (prod_mem_nhds (scope_nhd o hs) (disk_nhd hx)) fun _ h => e.n h

lemma Same.snap (hs : ‖σ‖ < Slot.tiny) (g : w.Snapshot (t, σ)) : v.Snapshot (t, σ) := by
  have p := e (mem_of_mem_nhds o)
  constructor
  · rw [p.L _ hs]; exact g.confined
  · change ∀ x, cdiv univ (v.H t) x = 0
    rw [p.H]; exact g.div
  · exact fun _ hx _ hy h => g.inj hx hy
      (((p.Y _ hs _ hx).symm.trans h).trans (p.Y _ hs _ hy))
  · intro x hx
    rw [p.Y _ hs _ hx]; exact g.cage x hx
  · intro x hx
    rw [p.u hs, p.Y _ hs _ hx, dirDerivWithin_congr_near (e.y_nhd o hs hx)]
    exact g.speed _ hx
  · intro x hx
    rw [p.F hs hx, p.Y _ hs _ hx, p.L _ hs]
    rw [ccurl_congr (g := fun q => w.N ((t, σ), q)) (eventually_of_mem (disk_nhd hx)
      (fun _ => p.N _ hs _))]
    exact g.curl _ hx
  · intro x hx
    rw [p.F hs hx, p.Y _ hs _ hx, p.L _ hs, dirDerivWithin_congr_near (e.n_nhd o hs hx)]
    exact g.dot _ hx
  · rw [p.u hs]; exact g.pair

lemma Same.δN (hx : x ∈ disk) : v.δN (t, x) = w.δN (t, x) :=
  dirDerivWithin_congr_near (e.n_nhd o zero_tiny hx) _

lemma Same.slip (hx : x ∈ disk) : v.slip (t, x) = w.slip (t, x) := by
  have h : v.δY (t, x) = w.δY (t, x) := dirDerivWithin_congr_near (e.y_nhd o zero_tiny hx) _
  simp [View.slip, h, (e (mem_of_mem_nhds o)).F zero_tiny hx]

lemma Same.flat (h : w.Flat t) : v.Flat t where
  vertical _ hx := by
    rw [impulse, (e (mem_of_mem_nhds o)).N _ zero_tiny _ hx]
    exact h.vertical _ hx
  tangent _ hx := (e.δN o hx).symm ▸ h.tangent _ hx
  slips _ hx := by rw [e.slip o hx, h.slips _ hx]

lemma Same.focus (hx : x ∈ disk) {d : ℝ} (h : w.Focus d t x) : v.Focus d t x := by
  have p := e (mem_of_mem_nhds o)
  have n := disk_nhd hx
  constructor
  · exact h.position.congr (e.y_nhd o zero_tiny hx)
  · exact h.impulse.congr (e.n_nhd o zero_tiny hx)
  · rw [p.F zero_tiny hx]; exact h.cols
  · intro j hj k
    rw [dirDerivWithin_congr_near
      (g := fun y => w.F (t, 0) y *ᵥ asymptoticUnitVec k) (eventually_of_mem n
      (fun y hy => by rw [p.F zero_tiny hy]))]
    exact h.transverse hj k

end

/-! ### Splicing on overlapping intervals -/

omit [Hall] [AddressOK] in
lemma Works.open' (g : v.Works I) : IsOpen I := by
  have h := g.evolve.isOpen.preimage (continuous_id'.prodMk (continuous_const (y := (0:𝓡))))
  exact (show (fun t => (t, 0)) ⁻¹' HyperfiniteJoining.scope I = I from ext fun _ =>
    ⟨And.left, fun h => scope h zero_tiny⟩) ▸ h

lemma Same.works (e : v.Same w I) (g : w.Works I) : v.Works I where
  evolve := g.evolve.congr (fun _ hz => (e hz.1).H.symm) (fun _ _ => rfl) e.layer.symm
  room := by
    obtain ⟨C, hC, r⟩ := g.room
    exact ⟨C, hC, r.congr (fun _ ht => (e ht).u zero_tiny) (fun _ ht => (e ht).H)⟩
  y := g.y.congr e.y
  n := g.n.congr e.n
  now hz := e.snap (g.open'.mem_nhds hz.1) (slot hz) (g.now hz)

omit [Hall] [AddressOK] in
lemma Works.mono (g : v.Works I) (o : IsOpen J) (h : J ⊆ I) : v.Works J := by
  obtain ⟨C, hC, r⟩ := g.room
  have a : HyperfiniteJoining.scope J ⊆ HyperfiniteJoining.scope I := prod_mono h Subset.rfl
  exact ⟨g.evolve.mono (o.prod isOpen_ball) a, ⟨C, hC, r.mono h⟩,
    g.y.mono (prod_mono a Subset.rfl), g.n.mono (prod_mono a Subset.rfl), fun hz => g.now (a hz)⟩

private lemma Works.union (g : v.Works I) (f : v.Works J) (o : OpenRep I) (p : OpenRep J)
    (l : J ∩ Iic t ⊆ I) (r : I ∩ Ici t ⊆ J) : v.Works (I ∪ J) := by
  have e : HyperfiniteJoining.scope (I ∪ J) =
    HyperfiniteJoining.scope I ∪ HyperfiniteJoining.scope J := union_prod
  have a := HyperfiniteJoining.openScope o
  have b := HyperfiniteJoining.openScope p
  constructor
  · rw [e]; exact g.evolve.union f.evolve a b
  · obtain ⟨C, hC, g⟩ := g.room
    obtain ⟨D, hD, f⟩ := f.room
    exact ⟨_, one_le_mul_of_one_le_of_one_le hC hD, g.cut f le_rfl hC hD (b := t)
      (fun _ ht => ht.1.elim id (fun h => l ⟨h, ht.2⟩))
      (fun _ ht => ht.1.elim (fun h => r ⟨h, ht.2⟩) id)⟩
  · rw [e, union_prod]
    exact g.y.union f.y (a.prod AddressOK.region) (b.prod AddressOK.region)
  · rw [e, union_prod]
    exact g.n.union f.n (a.prod AddressOK.region) (b.prod AddressOK.region)
  · rw [e]
    exact fun hz => hz.elim (fun h => g.now h) (fun h => f.now h)

/-- Sample a view according to its own time (diagonal). -/
def sample (u : 𝓡 → View) : View where
  Y z := (u z.1.1).Y z
  N z := (u z.1.1).N z
  L z := (u z.1).L z
  H t := (u t).H t

omit [Hall] [AddressOK] in
lemma reads (u : 𝓡 → View) (t : 𝓡) : (sample u).SameAt (u t) t :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Splice left and right plays at a seam of agreement.
The cut hypotheses `l`, `r` are for trajectory control (`room`). -/
lemma Works.join (g : v.Works I) (f : w.Works J) (o : OpenRep I) (p : OpenRep J)
    (l : J ∩ Iic t ⊆ I) (r : I ∩ Ici t ⊆ J)
    (e : v.Same w (I ∩ J)) : ∃ u : View, u.Works (I ∪ J) ∧ u.Same v I ∧ u.Same w J := by
  classical
  let u s := if s ∈ I then v else w
  have a : (sample u).Same v I := by
    intro s hs
    exact (show u s = v from ite_eq_left hs) ▸ reads u s
  have b : (sample u).Same w J := by
    intro s hs
    by_cases h : s ∈ I
    · exact (a h).trans (e ⟨h, hs⟩)
    exact (show u s = w from ite_eq_right h) ▸ reads u s
  exact ⟨sample u, (a.works g).union (b.works f) o p l r, a, b⟩

end View
end

/-!
## Programme guide

Replay prices near park.
-/

section

variable [Scale] [Params]

variable {t : 𝓡} {v : View} {z : 𝓡 × 𝓡} {I : Set 𝓡} {x : AsymptoticVector3}

lemma View.Works.placement [Address] (h : v.Works I) (hz : z ∈ HyperfiniteJoining.scope I) :
    RegularOn (fun x => v.Y (z, x)) disk :=
  h.y.comp ((RegularOn.const z).prod .id) fun _ hx => ⟨hz, hx⟩

variable [FarApart]

private lemma base_map (t) (x) :
    PositiveOrderJetBound (closedBall 0 baseCost⁻¹) (fun y => ((t, 0), y)) x (angles 1) := by
  have h : closedBall 0 baseCost⁻¹ ⊆ rays 1 := by
    intro y hy
    exact ⟨(mem_closedBall_zero_iff.mp hy).trans (by tfast),
      (norm_le_pi_norm y 2).trans ((mem_closedBall_zero_iff.mp hy).trans (by tfast))⟩
  apply PositiveOrderJetBound.prod
  · exact .const _ ⟨mem_closedBall_self (by tfast), mem_closedBall_self (by tfast)⟩
  · exact .id (h (mem_closedBall_self (by tfast))) h

lemma View.Focus.simple_price (h : v.Focus 1 t x) :
    JetBound (closedBall 0 baseCost⁻¹) (fun y => v.pos (t, y)) x baseCost :=
  (h.position.comp (base_map t x)).mono (by tfast)

lemma View.Focus.initial_price (h : v.Focus 1 t x) :
    JetBound (closedBall 0 baseCost⁻¹) (v.impulse t) x baseCost :=
  (h.impulse.comp (base_map t x)).mono (by tfast)

end

/-!
## Extending seams to collars

If two views agree at a seam, they do so even through the collar,
by small-curl uniqueness (with common incident field) for every σ;
then follow the parcel trajectory and label impulse evolution.
-/

section

variable [Scale]

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀] {I : Set 𝓡} {a t : 𝓡}

lemma constant {f : 𝓡 → X} (hf : NearlyInternalOn f I)
    (df : ∀ t ∈ I, HasDerivAt f 0 t) (s : uIcc a t ⊆ I) : f t = f a :=
  (hf.mono s).eq_of_deriv_zero fun _ ht => (df _ (s ht)).hasDerivWithinAt

end

lemma stress_dirDerivWithin {f : (𝓡 × 𝓡) × AsymptoticVector3 → AsymptoticVector3}
    {t σ : 𝓡} {x : AsymptoticVector3}
    (r : RegularAt f ((t, σ), x)) :
    HasRegularDerivAlongAt σ 1 (fun z => f ((t, z), x))
      (dirDerivWithin univ ((0, 1), 0) f ((t, σ), x)) :=
  (((HasRegularDerivAlongAt.const t).prod .id).prod (.const x)).after f r

lemma atstress {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Params]
    {I : Set 𝓡} {D : Set AsymptoticVector3} {σ : 𝓡} (hs : ‖σ‖ < Slot.tiny)
    {f : (𝓡 × 𝓡) × AsymptoticVector3 → X} (r : RegularOn f (HyperfiniteJoining.scope I ×ˢ D)) :
    RegularOn (fun p => f ((p.1, σ), p.2)) (I ×ˢ D) :=
  r.comp ((RegularOn.id.fst.prod (.const σ)).prod RegularOn.id.snd)
    fun _ h => ⟨scope h.1 hs, h.2⟩

variable [p : Params] [Address] [Hall] [AddressOK]
  {I : Set 𝓡} {a t σ : 𝓡} {x : AsymptoticVector3}

omit [Hall] [AddressOK] in
lemma slice_reg {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : (𝓡 × 𝓡) × AsymptoticVector3 → X}
    (hf : RegularOn f (HyperfiniteJoining.scope I ×ˢ disk)) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    RegularOn (fun t => f ((t, σ), x)) I :=
  hf.comp ((RegularOn.id.prod (.const _)).prod (.const _)) fun _ ht => ⟨scope ht hs, hx⟩

lemma slice_der {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : (𝓡 × 𝓡) × AsymptoticVector3 → X}
    (hf : RegularOn f (HyperfiniteJoining.scope I ×ˢ disk))
      (ht : I ∈ 𝓝 t) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    HasDerivAt (fun s => f ((s, σ), x)) (dirDerivWithin univ ((1, 0), 0) f ((t, σ), x)) t :=
  (((HasRegularDerivAlongAt.id.prod (.const σ)).prod (.const x)).after f
    (hf.regAt (prod_mem_nhds (scope_nhd ht hs) (View.disk_nhd hx)))).hasDerivAt

namespace View

variable {v w : View}

lemma Works.traceY (h : v.Works I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    HasDerivAt (fun s => v.Y ((s, σ), x)) (v.u (t, σ) (v.Y ((t, σ), x))) t :=
  (h.now (scope ht hs)).speed x hx ▸ slice_der h.y (h.open'.mem_nhds ht) hs hx

lemma Works.traceN (h : v.Works I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    HasDerivAt (fun s => v.N ((s, σ), x))
      (σ • ((v.F (t, σ) x)ᵀ *ᵥ (v.L (t, σ)).force (v.Y ((t, σ), x)))) t := by
  have d := slice_der h.n (h.open'.mem_nhds ht) hs hx
  rw [(h.now (scope ht hs)).dot x hx] at d
  exact d

/-- Extra quantitative information near a seam. -/
structure Edge (v : View) (I : Set 𝓡) : Prop extends v.Works I where
  window : ∀ z ∈ HyperfiniteJoining.scope I, Raw.Window HyperfiniteJoining.deep (v.L z)
  small : ∀ z ∈ HyperfiniteJoining.scope I, ∀ x, ‖(v.L z).ω x‖ ≤ Deep.delta
  tight {σ : 𝓡} : ‖σ‖ < Slot.tiny →
    Raw.Tight I (fun t => v.u (t, σ)) (dn 1e-25 ^ 2)

omit [Hall] [AddressOK] in
lemma Works.command (h : v.Works I) : RegularOn (Function.uncurry v.H) (I ×ˢ univ) :=
  atstress zero_tiny h.evolve.ambient

omit [Hall] [AddressOK] in
lemma Edge.picture (h : v.Edge I) {H} (e : EqOn H v.H I) (hs : ‖σ‖ < Slot.tiny) :
    Raw.Picture I H (fun _ => 1) (fun _ => σ) HyperfiniteJoining.deep (fun t => v.L (t, σ)) where
  reg := atstress hs h.evolve.reg
  window _ ht := h.window _ (scope ht hs)
  eqn _ ht := by rw [e ht]; exact h.evolve.shader _ (scope ht hs)

/-- Seam agreement propagates through a collar. -/
lemma Edge.same [NearlyInternal.ColKernelTheory] [FarApart]
    (h : v.Edge I) (k : w.Edge I) (e : v.SameAt w a) (p : EqOn v.H w.H I)
    (s : ∀ t ∈ I, uIcc a t ⊆ I) (m : ∀ t ∈ I, ‖t - a‖ < Cadence.collar) :
    v.Same w I := by
  have l (σ) (hs : ‖σ‖ < Slot.tiny) (t) (ht : t ∈ I) : v.L (t, σ) = w.L (t, σ) :=
    Raw.Proof.small_unique h.open' h.command (.const _) (.const _) (fun _ _ => norm_one.le)
      (show Slot.tiny < HyperfiniteJoining.deep⁻¹ ^ 32 by tfast) (fun _ _ => hs.le)
      (h.picture (fun _ _ => rfl) hs) (k.picture p hs)
      (fun _ ht => (h.now (scope ht hs)).confined)
      (fun _ ht => (k.now (scope ht hs)).confined)
      (by tfast) (by tfast) (h.tight hs)
      (fun _ ht => k.small _ (scope ht hs)) (by tfast)
      (s t ht) ((m t ht).le.trans (by tfast)) (e.L σ hs)
  have y (σ) (hs : ‖σ‖ < Slot.tiny) (x) (hx : x ∈ disk)
      (t) (ht : t ∈ I) : v.Y ((t, σ), x) = w.Y ((t, σ), x) := by
    have n := ((slice_reg h.y hs hx).ni.sub (slice_reg k.y hs hx).ni).mono (s t ht)
    let vel (b : View) (t) := b.u (t, σ) (b.Y ((t, σ), x))
    apply sub_eq_zero.mp
    rw [← norm_eq_zero]
    refine (n.norm_eq_of_deriv_le (f' := fun u => vel v u - vel w u)
      (fun _ hu => (h.traceY (s t ht hu) hs hx).sub (k.traceY (s t ht hu) hs hx))
      ?_ (show ‖a - t‖ < rate⁻¹ by rw [norm_sub_rev]; exact (m t ht).trans (by tfast))
      ).symm.trans (by rw [e.Y σ hs x hx, sub_self, norm_zero])
    intro u hu'
    have hu := s t ht hu'
    have d : v.u (u, σ) = w.u (u, σ) := by simp [View.u, p hu, l σ hs u hu]
    unfold vel
    rw [← d, div_inv_eq_mul, mul_comm]
    have b := scope hu hs
    exact (h.now b).pair _ _ ((h.now b).cage x hx) ((k.now b).cage x hx)
  intro t ht
  refine ⟨p ht, fun σ hs => l σ hs t ht, fun σ hs x hx => y σ hs x hx t ht, ?_⟩
  intro σ hs x hx
  have n := constant ((slice_reg h.n hs hx).ni.sub (slice_reg k.n hs hx).ni)
    (fun u hu => by
      have f : v.F (u, σ) x = w.F (u, σ) x :=
        jacobianWithin_congr (eventually_of_mem (disk_nhd hx) fun z hz => y σ hs z hz u hu)
      have d := (h.traceN hu hs hx).sub (k.traceN hu hs hx)
      rw [f, l σ hs u hu, y σ hs x hx u hu, sub_self] at d
      exact d) (s t ht)
  rwa [e.N σ hs x hx, sub_self, sub_eq_zero] at n

end View
end

end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
