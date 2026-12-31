module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Glue
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Itinerary
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus

/-!
# Transporting the plane field

Given the pointwise geometry checks (`Itinerary`), perform the real
transport, working on a belt of marks to facilitate extension of the
terminal slope. We construct compatible node shapes, especially charts
for the transported tangent planes. Then build the slope.

## Normal component test via probes

A probe pings the meridian area form on an input tangent. Here
we verify that it also certifies an undiminished component of
the box normal covector after transport to the Visit.
-/

open OAI.Analysis.AsymptoticField.ConormalBounds OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField Set Filter Topology
variable [Scale]

open scoped FastCol Matrix

lemma ping_bound {x da dz} (s : Spot x) (ha : ‖da‖ ≤ 1) (hz : ‖dz‖ ≤ 1)
    {v} (l : ‖v‖ ≤ 1) : ‖ping x da dz v‖ ≤ 1 := by
  have a i := (norm_le_pi_norm x i).trans s.norm_le
  have b i := (norm_le_pi_norm v i).trans l
  rw [ping, dArea]
  trop [ha, hz, a 0, a 1, b 0, b 1, b 2]

lemma ping_cross {x} (s : Spot x) (da dz) (v) :
    ping x da dz v = v ⬝ᵥ (Tip.radial x da dz ⨯₃ O2.spin x) := by
  simp [ping, dArea, Tip.radial, cross_apply, dotProduct, Fin.sum_univ_three]
  have d : 2 * area x ≠ 0 := by rw [← L_area]; exact pow_ne_zero _ s.horiz.ne'
  have e : da / (2 * area x) * (x 0 ^ 2 + x 1 ^ 2) = da := by
    rw [← two_mul_area, div_mul_cancel₀ _ d]
  linear_combination -v 2 * e

/-- Ping is proportional to any unit normal covector at input;
here only one inequality is needed. -/
lemma ping_le {x da dz} (s : Spot x) (ha : ‖da‖ ≤ 1) (hz : ‖dz‖ ≤ 1)
    (n : AsymptoticVector3 →L[𝓡] 𝓡)
    (rad : n (Tip.radial x da dz) = 0) (spin : n (O2.spin x) = 0)
    (one : ∃ w, ‖w‖ ≤ 1 ∧ n w = 1)
    (v) : ‖ping x da dz v‖ ≤ ‖n v‖ := by
  obtain ⟨w, l, u⟩ := one
  have r : n (v ⨯₃ w ⨯₃ (Tip.radial x da dz ⨯₃ O2.spin x)) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', map_sub, map_smul, map_smul, rad, spin]
    simp
  rw [cross_cross_eq_smul_sub_smul, map_sub, map_smul, map_smul,
    ← ping_cross s, ← ping_cross s, u, smul_eq_mul, mul_one, sub_eq_zero] at r
  rw [r, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ping_bound s ha hz l)

namespace Visit

/-- Physical normal covector at input. -/
def source (f : Feed) (x : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  f.belt.row x 0

/-- Physical normal covector after transport. -/
def wave (v : Visit) (f : Feed) (y : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  (source f (v.back y)).comp (fderivWithin 𝓡 v.back univ y)

lemma wave_apply (v : Visit) (f : Feed) (y w) :
    v.wave f y w = source f (v.back y) (dirDerivWithin univ w v.back y) := rfl

def belt (v : Visit) (f : Feed) (y : AsymptoticVector3) : Prop := f.belt.mark (v.back y)

variable [Params]

/-- Box model of the plane field; testing **norms** makes the
description canonical while allowing choice of local patch. -/
structure Chart (v : Visit) (f : Feed) (y : AsymptoticVector3) (p : Patch) : Prop where
  good : p.Good
  pivot : ‖len y p.i‖ = shortLen y
  read {z} : ‖z‖ < 1 → ∀ w, ‖p.n z ⬝ᵥ Sinv y w‖ = ‖v.wave f (pos y z) w‖

open Classical in
def patch (v : Visit) (f : Feed) (y : AsymptoticVector3) : Patch :=
  if v = initial then f.belt.patch y
  else if h : ∃ p, v.Chart f y p then h.choose
  else f.belt.patch y

/-- Node shape, also furnished with patches off the mark set. -/
def node (v : Visit) (f : Feed) : Shape where
  radius := f.belt.radius
  m := v.m
  mark y := f.mark (v.back y)
  cap y := v.cap (v.back y)
  patch := v.patch f

variable {v : Visit} {T : Turn} {f : Feed} {x y z : AsymptoticVector3}

lemma initial_node (F : f.Good T) : initial.node f = f.entry := by
  have a : f.belt.cap = (fun _ => False) := by ext; simp [F.safe]
  have b : initial.patch f = f.belt.patch := by funext; simp [patch]
  rw [node, b, Feed.entry, F.m, a]
  rfl

lemma Chart.center {p} (h : v.Chart f y p) (w) :
    ‖p.n 0 ⬝ᵥ Sinv y w‖ = ‖v.wave f y w‖ := by
  simpa using h.read (z := 0) (by simp) w

lemma source_pos (F : f.Good T) (hx : f.belt.mark x) (l : ‖z‖ < 1) (w) :
    ‖source f (pos x z) w‖ = ‖(f.belt.patch x).n z ⬝ᵥ Sinv x w‖ :=
  F.belt.row_pos hx (F.safe _) l w

lemma source_one (F : f.Good T) (hx : f.belt.mark x) :
    ∃ w, ‖w‖ ≤ 1 ∧ source f x w = 1 := by
  obtain ⟨z, l, u⟩ := ((F.belt.slope hx (F.safe _)).unitCov (v := 0) (by simp)).one
  have s := F.belt.box hx
  refine ⟨S x z, ((S x).le_opNorm z).trans (ProductBound.le_one
    ((norm_S_le x).trans s.long_le) (norm_nonneg _) l), ?_⟩
  rw [source, Shape.row_apply, s.Sinv_S]
  exact u

structure Runs (v : Visit) (f : Feed) (T : Turn) : Prop where
  R : T.Ready v
  F : f.Good T

namespace Runs
variable (h : v.Runs f T)
include h

lemma belt (hy : (v.node f).mark y) : v.belt f y :=
  h.F.outer (by rw [h.F.inner hy]; exact one_ne_zero)

lemma valid (hy : v.belt f y) : T.admits (v.back y) :=
  let ⟨_, _, _, b⟩ := h.F.bend hy
  ⟨_, _, b⟩

lemma post (hy : v.belt f y) : T.Post v.m y ((v.node f).cap y) := by
  simpa only [node, h.R.right] using h.R.post (h.valid hy)

lemma spot (hy : v.belt f y) : Spot y := (h.post hy).toSpot

lemma ret (hy : v.belt f y) : Returns (v.back y) y v.back := by
  simpa only [h.R.right] using h.R.ret (h.valid hy)

lemma read_row (hy : v.belt f y) (l : ‖z‖ < 1) (w) :
    ‖(f.belt.patch (v.back y)).row (boxMap (v.back y) y v.back) z ⬝ᵥ Sinv y w‖ =
      ‖v.wave f (pos y z) w‖ := by
  rw [Patch.row_dot, dirDerivWithin_boxMap h.R.reg, (h.spot hy).S_Sinv,
    ← source_pos h.F hy ((h.ret hy).maps l), boxMap, (h.F.belt.box hy).pos_coord]
  rfl

lemma hears (hy : v.belt f y) :
    ∃ da dz, T.Test (v.back y) da dz ∧
      ∀ w, Loud (v.back y) da dz v.back y w → 1 ≤ ‖v.wave f y w‖ := by
  obtain ⟨a, z, r, t⟩ := h.F.bend hy
  refine ⟨a, z, t, fun w q => ?_⟩
  exact le_trans q (ping_le (h.F.belt.box hy) t.da_le t.dz_le (source f _)
    r (h.F.belt.spin hy (h.F.safe _)) (source_one h.F hy) _)

section
variable [FarApart]

/-- There is a suitable plane chart at the given belt point.

Earlier pullback estimates make this easy once we check there is
an undiminished normal component in a short direction. That follows
by the probe test: expressing the transported input normal in
this box gives a row that hears the probes. -/
lemma exists_chart (hy : v.belt f y) (hc : ¬(v.node f).cap y) :
    ∃ p, v.Chart f y p := by
  obtain ⟨_, _, t, hear⟩ := h.hears hy
  have p := h.R.probe t hc
  rw [h.R.right] at p
  obtain ⟨w, l, u⟩ := p
  obtain ⟨_, j, k, e⟩ := (h.F.belt.slope hy (h.F.safe _)).exists_patch (h.ret hy).cheap l
    (by rw [h.read_row hy (by simp), pos_zero]; exact hear w u)
  refine ⟨_, j, e, fun {z} hz w => ?_⟩
  rw [← k.norm hz, ← Patch.row_dot, h.read_row hy hz]

lemma chart (hy : v.belt f y) (hc : ¬(v.node f).cap y) :
    v.Chart f y ((v.node f).patch y) := by
  change v.Chart f y (v.patch f y)
  rw [patch]
  split
  · subst v
    change f.belt.mark y at hy
    refine ⟨h.F.belt.slope hy (h.F.safe _), h.F.belt.pivot hy (h.F.safe _),
      fun {z} l w => ?_⟩
    simp [wave_apply, initial, dirDerivWithin, source_pos h.F hy l]
  · rw [dite_eq_left (h.exists_chart hy hc)]
    exact (h.exists_chart hy hc).choose_spec

end

/-!
## Geometry and consistency of node shapes
-/

lemma star (hx : v.belt f x) (hy : v.belt f y) :
    Neighbors x y ((v.node f).cap x) ((v.node f).cap y) := by
  have m := h.R.star (h.valid hx) (h.valid hy)
  rw [h.R.right, h.R.right] at m
  exact m

lemma belt_cell (hy : v.belt f y) (l : x ∈ cell y) : v.belt f x :=
  h.F.belt.mark_cell hy ((h.ret hy).cell_map (h.spot hy) l)

lemma belt_pos (hy : v.belt f y) (l : ‖z‖ < 1) : v.belt f (pos y z) :=
  h.belt_cell hy ((h.spot hy).pos_mem_cell.mpr l)

lemma belt_act (hy : v.belt f y) (g : O2) : v.belt f (g.act y) := by
  rw [Visit.belt, h.R.equiv]
  exact h.F.belt.equiv hy g

lemma open_belt : IsOpen {y | v.belt f y} :=
  h.F.belt.open_mark.preimage (differentiableOn_univ.mp h.R.reg.diff).continuous

lemma cap_pos (hy : v.belt f y) (l : ‖z‖ < 1) :
    (v.node f).cap (pos y z) ↔ (v.node f).cap y :=
  let s := h.spot hy
  (h.star hy (h.belt_pos hy l) (s.dist_lt (s.pos_mem_cell.mpr l))).2.2

lemma cap_act (y) (g : O2) :
    (v.node f).cap (g.act y) ↔ (v.node f).cap y := by
  simp [node, h.R.equiv, h.R.cap_equiv]

lemma full (hy : (v.node f).mark y) (l : ‖z‖ < 1) : (v.node f).mark (pos y z) := by
  have m := h.F.full hy ((h.ret (h.belt hy)).maps l)
  rw [boxMap, (h.F.belt.box (h.belt hy)).pos_coord] at m
  exact m

lemma equiv (hy : (v.node f).mark y) (g : O2) : (v.node f).mark (g.act y) := by
  change f.mark _
  rw [h.R.equiv]
  exact h.F.equiv hy g

lemma dirDerivWithin_act (g : O2) (y w) :
    dirDerivWithin univ (g.act w) v.back (g.act y) = g.act (dirDerivWithin univ w v.back y) := by
  have a : RegularAt (fun y => g.act y) y := RegularAt.id.clm _
  have d := h.R.reg.gcdr.dirDerivWithin_after a.cdr w
  rw [funext (h.R.equiv g), h.R.reg.gcdr.dirDerivWithin_clm, O2.dirDerivWithin_act] at d
  exact d.symm

lemma spin (hy : v.belt f y) : v.wave f y (O2.spin y) = 0 := by
  rw [wave_apply, O2.dirDerivWithin_spin_eq (h.R.reg.regAt univ_mem) (fun _ => h.R.equiv _ _)]
  exact h.F.belt.spin hy (h.F.safe _)

lemma wave_act (hy : v.belt f y) (g : O2) (w) :
    v.wave f (g.act y) (g.act w) = 0 ↔ v.wave f y w = 0 := by
  rw [wave_apply, wave_apply, h.dirDerivWithin_act, h.R.equiv]
  exact h.F.belt.tan_equiv hy (h.F.safe _) g _

variable [FarApart]

lemma tan (hy : v.belt f y) (hc : ¬(v.node f).cap y) (w) :
    (v.node f).tan y w ↔ v.wave f y w = 0 := by
  rw [Shape.tan, ← norm_eq_zero, (h.chart hy hc).center, norm_eq_zero]

/-- Restrict now to the actual marks. -/
lemma node_good : (v.node f).Good where
  radius_one := h.F.belt.radius_one
  radius_arch := h.F.belt.radius_arch
  m_pos := h.R.m_pos
  m_le := h.R.m_le
  m_ge := h.R.m_ge
  box _ hy := h.spot (h.belt hy)
  radius_bound _ hy := by
    simpa only [node, h.F.radius] using (h.post (h.belt hy)).bound
  L_ge _ hy := (h.post (h.belt hy)).L_ge
  K_ge _ hy := (h.post (h.belt hy)).K_ge
  full _ hy _ := h.full hy
  equiv _ := h.equiv
  reach _ hy := (h.post (h.belt hy)).reach
  near_disk _ hy := by
    simpa only [node, h.F.radius] using (h.post (h.belt hy)).near
  star _ _ hx hy := h.star (h.belt hx) (h.belt hy)
  cap_len _ hy := (h.post (h.belt hy)).short
  cap_equiv y _ := h.cap_act y
  slope _ hy hc := (h.chart (h.belt hy) hc).good
  pivot _ hy hc := (h.chart (h.belt hy) hc).pivot
  spin _ hy hc := (h.tan (h.belt hy) hc _).mpr (h.spin (h.belt hy))
  tan_pos _ hy hc _ l w := by
    have b := h.belt hy
    rw [h.tan (h.belt_pos b l) (mt (h.cap_pos b l).mp hc),
      ← norm_eq_zero, ← (h.chart b hc).read l, norm_eq_zero]
  tan_equiv _ hy hc g w := by
    have b := h.belt hy
    rw [h.tan b hc, h.tan (h.belt_act b g) (mt (h.cap_act _ g).mp hc), h.wave_act b]

end Runs
end Visit

/-- Data for one link. -/
structure Link [Params] (T : Turn) (f : Feed) (u v : Visit)
    (b : AsymptoticVector3 → AsymptoticVector3) : Prop where
  first : u.Runs f T
  last : v.Runs f T
  follows : T.Follows u v b

namespace Link

variable [Params] {T : Turn} {f : Feed} {u v : Visit} {b : AsymptoticVector3 → AsymptoticVector3}
  (h : Link T f u v b) {y : AsymptoticVector3}
include h

lemma center (hy : v.belt f y) : b y = u.posn (v.back y) := by
  simpa only [h.last.R.right] using (h.follows.ret (h.last.valid hy)).center

lemma ret (hy : v.belt f y) : Returns (b y) y b := by
  simpa only [h.last.R.right, ← h.center hy] using h.follows.ret (h.last.valid hy)

lemma comp (hy : v.belt f y) : u.back (b y) = v.back y := by rw [h.center hy, h.first.R.left]

lemma belt (hy : v.belt f y) : u.belt f (b y) := by
  rw [Visit.belt, h.comp hy]; exact hy

lemma mark (inj : Function.Injective b) (y) :
    (u.node f).mark (b y) ↔ (v.node f).mark y := by
  constructor
  · intro m
    have e := (h.follows.ret (h.first.valid (h.first.belt m))).center
    rw [h.first.R.right] at e
    rw [← inj e]
    change f.mark _
    rw [h.last.R.left]
    exact m
  · intro m
    change f.mark _
    rw [h.comp (h.last.belt m)]
    exact m

lemma cap (hy : v.belt f y) : (u.node f).cap (b y) → (v.node f).cap y := by
  change u.cap _ → _
  rw [h.comp hy]
  exact h.follows.cap (h.last.valid hy)

/-- Normal covectors are compatible along a segment (pullback equality). -/
lemma wave (hy : v.belt f y) (w) :
    u.wave f (b y) (dirDerivWithin univ w b y) = v.wave f y w := by
  have e : (fun x => u.back (b x)) =ᶠ[𝓝 y] v.back :=
    mem_of_superset (h.last.open_belt.mem_nhds hy) (fun _ => h.comp)
  rw [Visit.wave_apply, Visit.wave_apply, h.comp hy,
    ← h.first.R.reg.gcdr.dirDerivWithin_after (h.ret hy).reg.gcdr]
  simp [dirDerivWithin, e.fderiv_eq]

lemma trans {s : Visit} {c d : AsymptoticVector3 → AsymptoticVector3} (k : Link T f v s c)
    (l : Link T f u s d) (hy : s.belt f y) : d y = b (c y) := by
  rw [l.center hy, h.center (k.belt hy), k.comp hy]

lemma pull [FarApart] (hy : v.belt f y) :
    (u.node f).Pull (v.node f) (b y) y b where
  toLocal := (h.ret hy).cheap
  cap := h.cap hy
  transverse hc := by
    have ub := h.belt hy
    have uc := h.first.chart ub (mt (h.cap hy) hc)
    constructor
    intro z l w
    rw [dirDerivWithin_boxMap (h.ret hy).reg, uc.read ((h.ret hy).maps l),
      boxMap, (h.first.spot ub).pos_coord,
      h.wave (h.last.belt_pos hy l), ← (h.last.chart hy hc).read l,
      (h.last.spot hy).Sinv_S]

end Link

/-- The segment carries all the node shapes. The required pullback
equality on norms follows from the compatibility of `wave`. -/
lemma Track.carries [Params] [FarApart] {T : Turn} {g : Seg} {v} {f : Feed}
    (h : T.Track g v) (G : g.Good) (F : f.Good T) :
    g.Carries (fun i => (v i).node f) := by
  have r i : (v i).Runs f T := ⟨h.ready i, F⟩
  have l {i j} (ij : i ≤ j) : Link T f (v i) (v j) (g.back i j) :=
    ⟨r _, r _, h.follows ij⟩
  refine ⟨fun _ _ => F.radius.trans h.radius.symm, fun i _ => h.m i, fun i _ => (r i).node_good,
    fun i j ij hj => ?_, fun i j k ij jk _ _ m =>
      (l ij).trans (l jk) (l (ij.trans jk)) ((r k).belt m)⟩
  have b := G.maps ij hj
  refine ⟨b.regular_back, fun k y => b.left.injective ?_,
    (l ij).mark (Function.LeftInverse.injective b.right),
    fun _ m => (l ij).pull ((r j).belt m)⟩
  rw [b.equiv, b.right, b.right]

/-!
## The terminal meridian slope

Choose the slope as a multiple of the horizontal radius vector
`arm`. Its coefficient is a ratio of evaluations of a physical
normal covector. For near-internal regularity we compute that
ratio directly using the transported normal (`wave`); for conormal
estimates we compute locally, using the fact that the kernels agree.
-/

namespace Visit

def down : AsymptoticVector3 := mk3 0 (-1)

def leanCoeff (v : Visit) (f : Feed) (y : AsymptoticVector3) : 𝓡 :=
  v.wave f y down / v.wave f y (arm y)

def lit (v : Visit) (f : Feed) (y : AsymptoticVector3) : Prop :=
  v.belt f y ∧ |y 2| ≤ 0.95

variable [Params] {v : Visit} {T : Turn} {f : Feed} {y z : AsymptoticVector3}

lemma Runs.leanCoeff_act (h : v.Runs f T) (hy : v.belt f y) (g : O2) :
    v.leanCoeff f (g.act y) = v.leanCoeff f y := by
  have e := ratio_of_kernel ((v.wave f (g.act y)).comp g.act) (v.wave f y) (h.wave_act hy g)
    down (arm y)
  have a : arm (g.act y) = g.act (arm y) := by simp [arm]
  have d : g.act down = down := by simp [down]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, d, ← a] at e
  exact e

structure End (v : Visit) (f : Feed) (T : Turn) (ell : 𝓡 → 𝓡) : Prop
    extends v.Runs f T where
  W : Width ell
  A : T.Arrival v ell

namespace End

variable {ell} (h : v.End f T ell)
include h

lemma fits (hy : v.belt f y) :
    ell (y 2) ≤ f.belt.radius * L y ∧ L y ≤ f.belt.radius * ell (y 2) := by
  simpa only [h.R.right, h.F.radius] using h.A.fits (h.valid hy)

lemma size (hy : v.belt f y) : ‖L y‖ = ‖ell (y 2)‖ := by
  trop [norm_mono (L_nonneg y) (h.fits hy).2,
    norm_mono (h.W.pos _).le (h.fits hy).1, Arch.norm_le h.F.belt.radius_arch]

lemma gap (hy : v.belt f y) : ‖K y‖ = 1 := by
  simpa only [h.R.right] using h.A.gap (h.valid hy)

lemma bulk (hy : v.lit f y) {a z} (t : T.Test (v.back y) a z) :
    ¬ (v.node f).cap y ∧ LoudX (v.back y) a z v.back y := by
  have p := h.A.bulk t
  rw [h.R.right] at p
  exact p hy.2

lemma safe (hy : v.lit f y) : ¬(v.node f).cap y :=
  let ⟨_, _, t⟩ := h.valid hy.1
  (h.bulk hy t).1

variable [FarApart]

lemma lit_chart (hy : v.lit f y) : v.Chart f y ((v.node f).patch y) :=
  h.chart hy.1 (h.safe hy)

/-- Normalize against the radial probe. -/
lemma denom (hy : v.lit f y) : ‖v.wave f y (arm y)‖ = 1 := by
  have c := h.lit_chart hy
  obtain ⟨_, _, t, hear⟩ := h.hears hy.1
  refine le_antisymm ?_ (hear _ (h.bulk hy t).2)
  rw [← c.center]
  refine ((c.good.unitCov (by simp)).le _).trans ?_
  rw [norm_Sinv]
  simp [arm, ← norm_L, div_self (norm_ne_zero_iff.mpr (h.spot hy.1).horiz.ne')]

lemma denom_ne (hy : v.lit f y) : v.wave f y (arm y) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h.denom hy]; simp)

lemma wave_tan (hy : v.lit f y) :
    v.wave f y (mk3 (v.leanCoeff f y • hor y) 1) = 0 := by
  have e (a : 𝓡) : mk3 (a • hor y) 1 = a • arm y - down :=
    ext_hor (by simp [arm, down]) (by simp [arm, down])
  rw [e, map_sub, map_smul, leanCoeff, smul_eq_mul, div_mul_cancel₀ _ (h.denom_ne hy), sub_self]

lemma local_ratio (hy : v.lit f y) (l : ‖z‖ < 1) :
    let n := ((v.node f).patch y).n z
    v.leanCoeff f (pos y z) = (n ⬝ᵥ Sinv y down) / (n ⬝ᵥ Sinv y (arm (pos y z))) := by
  intro n
  apply ratio_of_kernel (v.wave f (pos y z)) ((dotBiLinear n).comp (Sinv y))
  intro w
  rw [← norm_eq_zero, ← (h.lit_chart hy).read l, norm_eq_zero]
  rfl

lemma patch_plus (hy : v.lit f y) (l : ‖z‖ < 1) (k) :
    Plus k ((v.node f).fields y) ((v.node f).patch y).n z 1 := by
  rw [Shape.fields_safe (h.safe hy)]
  exact (h.lit_chart hy).good.plus l k

lemma of_jet {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    (hy : v.lit f y) (l : ‖z‖ < 1) (k)
    {p : AsymptoticVector3 → Y} {A} (hp : JetBound {v | ‖v‖ ≤ 1} p z A) :
    Plus k ((v.node f).fields y) p z A :=
  Plus.from_jet (m := (v.node f).mask y) (fun j _ _ => (h.patch_plus hy l j).co) hp

omit h [Params] [FarApart] in
lemma arm_box (y) (l : ‖z‖ < 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun z => Sinv y (arm (pos y z))) z 1 := by
  have p := ((JetBound.const (L y)⁻¹).smul (jet_hor_pos y l)).mono
    (by trop : ‖(L y)⁻¹‖ * ‖L y‖ ≤ 1)
  refine (CJet.inj2 p).congr (Eventually.of_forall fun v => ?_)
  exact ext_hor (by simp [hor_Sinv, arm]) (by simp [Sinv_apply, arm])

/-- Conormal bound through order `k`, plus the same bound on one derivative. -/
lemma ratio_plus (hy : v.lit f y) (l : ‖z‖ < 1) (hz : v.lit f (pos y z)) (k) :
    Plus k ((v.node f).fields y) (fun z => v.leanCoeff f (pos y z)) z 1 := by
  have n := h.patch_plus hy l k
  have d := n.dot (h.of_jet hy l k (arm_box y l))
  have p : ‖Sinv y down‖ ≤ 1 := by
    simp [norm_Sinv, down, h.gap hy.1]
  have m := n.dot ((Plus.const _).mono p)
  have j := m.mul (d.unit_inv (by rw [(h.lit_chart hy).read l, h.denom hz]))
  apply (j.mono (mul_one _).le).congr
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_small.mpr l)] with a ha
  simpa only [div_eq_mul_inv] using h.local_ratio hy (mem_small.mp ha)

/-- Near-internal regularity on the whole lit region. -/
lemma ratio_reg : RegularOn (v.leanCoeff f) {y | v.lit f y} := by
  let S := {y | v.lit f y}
  have push {a : AsymptoticVector3 → AsymptoticVector3} (ha : RegularOn a S) :
    RegularOn (fun y => dirDerivWithin univ (a y) v.back y) S :=
    (h.R.reg.tangent uniqueDiffOn_univ).comp (RegularOn.id.prod ha) (fun _ _ => ⟨trivial, trivial⟩)
  have ra : RegularOn arm S := (RegularOn.id.clm hor).clm inj2
  refine (h.F.reg_ratio.comp
    ((h.R.reg.mono (subset_univ _)).prod ((push (.const down)).prod (push ra)))
    (fun _ hy => ⟨hy.1, h.denom_ne hy⟩)).congr ?_
  intro y hy
  simp only [leanCoeff, wave_apply, source, Shape.ratio]

end End
end Visit

/-!
## The exit cutoff and global slope

Transport the belt cutoff from the input and combine it with an
axial cutoff. The global slope is the local meridian slope, tapered
with a wider cutoff than the actual exit cutoff.

Both levels of cutoff use the `lamp`, which can be positive only
within the `lit` region, and which reaches 6 on the required core.
Use smooth level cutoffs with transition [2,3] (to define slope)
and [5,6] (exit cutoff). When lamp exceeds 5, the whole cell retains
lamp above 3, so the slope is tangent there and we have full cell
control in `Tilt`. Elsewhere we need less; first derivatives are
controlled globally by box jet estimates at lit points, local
vanishing elsewhere.
-/

namespace Visit

abbrev pitch : 𝓡 := 0.95 ^ 2 - 0.9 ^ 2
private lemma pitch_pos : 0 < pitch := by norm_num [pitch]
private lemma pitch_le : 1 ≤ ‖pitch‖ := by norm_num [pitch]

def lamp (v : Visit) (f : Feed) (y : AsymptoticVector3) : 𝓡 :=
  6 * f.cut (v.back y) * cramp (-0.95 ^ 2) pitch (-(y 2) ^ 2)

def level (v : Visit) (f : Feed) (c : 𝓡) (y : AsymptoticVector3) : 𝓡 :=
  cramp c 1 (v.lamp f y)

def slope (v : Visit) (f : Feed) (y : AsymptoticVector3) : AsymptoticVector2 :=
  (v.level f 2 y * v.leanCoeff f y) • hor y

def cut (v : Visit) (f : Feed) : AsymptoticVector3 → 𝓡 :=
  v.level f 5

variable {v : Visit} {f : Feed} {y z : AsymptoticVector3}

lemma level_low {c} (l : v.lamp f y ≤ c) :
    v.level f c y = 0 :=
  cramp.left zero_lt_one l

lemma level_high {c} (l : c + 1 ≤ v.lamp f y) : v.level f c y = 1 :=
  cramp.right zero_lt_one l

lemma slope_low (l : v.lamp f y ≤ 2) : v.slope f y = 0 := by simp [slope, level_low l]

lemma cut_lt (p : v.cut f y ≠ 0) : 5 < v.lamp f y :=
  lt_of_not_ge (fun l => p (level_low l))

lemma pos_cut (p : v.cut f y ≠ 0) : 0 < v.lamp f y := lt_trans (by norm_num) (cut_lt p)

variable [Params] {T : Turn}

namespace Runs
variable (h : v.Runs f T)
include h

lemma lit (p : 0 < v.lamp f y) : v.lit f y := by
  have nz := mul_ne_zero_iff.mp p.ne'
  refine ⟨h.F.outer (mul_ne_zero_iff.mp nz.1).2, ?_⟩
  by_contra! a
  apply nz.2
  apply cramp.left pitch_pos
  rw [neg_le_neg_iff, sq_le_sq, abs_of_pos (by norm_num : (0 : 𝓡) < 0.95)]
  exact a.le

lemma lit_high (l : 2 ≤ v.lamp f y) : v.lit f y := h.lit (lt_of_lt_of_le (by norm_num) l)

lemma covers (hy : (v.node f).mark y) (l : |y 2| ≤ 0.9) : v.cut f y = 1 := by
  apply level_high
  rw [lamp, h.F.inner hy, cramp.right pitch_pos]
  · norm_num
  · unfold pitch
    rw [← add_sub_assoc, neg_add_cancel, zero_sub, neg_le_neg_iff, sq_le_sq]
    exact l.trans (le_abs_self _)

lemma lamp_regular : Regular (v.lamp f) :=
  ((RegularOn.const _).mul (h.F.cut_regular.after h.R.reg)).mul
    ((cramp.reg _ _).after ((RegularOn.id.apply _).pow 2).neg)

lemma level_regular (c) : Regular (v.level f c) := (cramp.reg _ _).after h.lamp_regular

lemma lamp_cont : Continuous (v.lamp f) :=
  (differentiableOn_univ.mp h.lamp_regular.diff).continuous

lemma open_cold : IsOpen {y | v.lamp f y < 2} := isOpen_lt h.lamp_cont continuous_const

lemma lamp_act (g : O2) (y) : v.lamp f (g.act y) = v.lamp f y := by
  simp [lamp, h.R.equiv, h.F.cut_equiv]

lemma level_act (g : O2) (y c) : v.level f c (g.act y) = v.level f c y := by
  simp [level, h.lamp_act]

lemma slope_act (g : O2) (y) : v.slope f (g.act y) = g.act2 (v.slope f y) := by
  rcases le_or_gt (v.lamp f y) 2 with l | l
  · rw [slope_low l, slope_low (by rwa [h.lamp_act]), map_zero]
  · simp [slope, h.level_act, h.leanCoeff_act (h.lit_high l.le).1]

lemma back_box (hy : v.belt f y) (l : ‖z‖ < 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun z => v.back (pos y z)) z 1 := by
  have r := h.ret hy
  have s := h.F.belt.box hy
  simpa only [boxMap, s.pos_coord] using (s.jet_pos (r.maps l)).comp (r.jet l).map

lemma lamp_box (hy : v.belt f y) (l : ‖z‖ < 1) :
    JetBound {v | ‖v‖ ≤ 1} (fun z => v.lamp f (pos y z)) z 1 := by
  have j := (h.F.cut_cost _).comp (h.back_box hy l).map
  have k := ((((h.spot hy).jet_pos l).apply 2).pow 2).neg
  have a := (cramp.jetNorm (a := -0.95 ^ 2) pitch_le).comp (k.mono (by simp)).map
  exact (((JetBound.const _).mul j).mul a).mono (by trop)

lemma level_box (hy : v.belt f y) (l : ‖z‖ < 1) (c : 𝓡) :
    JetBound {v | ‖v‖ ≤ 1} (fun z => v.level f c (pos y z)) z 1 :=
  (cramp.jetNorm (by simp)).comp (h.lamp_box hy l).map

lemma bright_cell (p : v.cut f y ≠ 0) (l : ‖z‖ < 1) :
    2 + 1 ≤ v.lamp f (pos y z) := by
  have hy := (h.lit (pos_cut p)).1
  have r := (h.lamp_regular.after (regular_pos y)).mono (subset_univ small)
  have d := lip_origin_jet r (fun _ => h.lamp_box hy) l
  rw [pos_zero, norm_sub_rev] at d
  have b : v.lamp f y - v.lamp f (pos y z) < 1 := by
    ctrop (mode := fine) [d.trans_lt l]
  linarith only [b, cut_lt p]

end Runs

namespace End

variable {ell} (h : v.End f T ell)
include h

lemma cut_jet (y) :
    JetBound {w | ‖hor w‖ ≤ ‖ell (y 2)‖ ∧ ‖w 2‖ ≤ 1} (v.cut f) y 1 := by
  rcases lt_or_ge (v.lamp f y) 2 with l | p
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    filter_upwards [h.open_cold.mem_nhds l] with z m
    exact level_low (le_trans m.le (by norm_num))
  have hy := (h.lit_high p).1
  have s := h.spot hy
  have j := h.level_box hy (z := coord y y) (by simp) 5
  have g : PositiveOrderJetBound {w | ‖hor w‖ ≤ ‖ell (y 2)‖ ∧ ‖w 2‖ ≤ 1}
    (coord y) y {v | ‖v‖ ≤ 1} := by
    simp only [coord_eq, sub_eq_add_neg]
    refine .affine _ _ (show ‖(0 : AsymptoticVector3)‖ ≤ 1 by simp) ?_
    rintro w ⟨a, b⟩
    change ‖_‖ ≤ 1
    rw [norm_Sinv]
    trop [a, b, h.size hy, h.gap hy]
  simpa only [s.pos_coord, cut] using j.comp g

variable [FarApart]

lemma slope_regular : Regular (v.slope f) := by
  refine regularOn_split uniqueDiffOn_univ h.lamp_regular.ni h.lamp_cont.continuousOn
    (by norm_num : (0 : 𝓡) < 2) ((RegularOn.const 0).congr (fun _ l => slope_low l.2.le)) ?_
  exact (((h.level_regular 2).mono (subset_univ _)).mul
      (h.ratio_reg.mono (fun _ h' => h.lit h'.2))).smul (RegularOn.id.clm hor)

lemma slope_plus (hy : v.lit f y) (l : ‖z‖ < 1) (hz : v.lit f (pos y z)) (k) :
    Plus k ((v.node f).fields y) (fun z => v.slope f (pos y z)) z ‖L y‖ :=
  let a := h.of_jet hy l k (h.level_box hy.1 l 2)
  let n := h.ratio_plus hy l hz k
  ((a.mul n).smul (h.of_jet hy l k (jet_hor_pos y l))).mono (by simp)

lemma point_cost (y) :
    ‖v.slope f y‖ ≤ ‖ell (y 2)‖ ∧ ∀ w, ‖dirDerivWithin univ w (v.slope f) y‖ ≤ ‖w‖ := by
  rcases lt_or_ge (v.lamp f y) 2 with l | p
  · have e : v.slope f =ᶠ[𝓝 y] fun _ => 0 :=
      mem_of_superset (h.open_cold.mem_nhds l) (fun _ m => slope_low m.le)
    simp [dirDerivWithin, slope_low l.le, e.fderiv_eq]
  have hy := h.lit_high p
  have s := h.spot hy.1
  have j := h.slope_plus hy (z := 0) (by simp) (by rwa [pos_zero]) 0
  refine ⟨by simpa only [pos_zero, h.size hy.1] using j.co.le, fun w => ?_⟩
  have d := j.dirDerivWithin_le (Sinv y w)
  rw [h.slope_regular.gcdr.dirDerivWithin_after (regular_pos y).gcdr,
    pos_zero, dirDerivWithin_pos, s.S_Sinv] at d
  refine d.trans ?_
  rw [norm_Sinv]
  trop [norm_hor_le w, norm_le_pi_norm w 2, s.horiz_le, h.gap hy.1]

lemma tilt (p : v.cut f y ≠ 0) : Tilt (v.node f) (v.slope f) y := by
  have hy := h.lit (pos_cut p)
  have lit {z} (l : ‖z‖ < 1) : v.lit f (pos y z) :=
    h.lit ((by norm_num : (0 : 𝓡) < 2 + 1).trans_le (h.bright_cell p l))
  have c := h.lit_chart hy
  refine ⟨h.safe hy, fun z l => ?_, (h.slope_regular.after
    (regular_pos y)).mono (subset_univ _),
    fun _ l => coAt_iff_coLe.mpr (fun k => (h.slope_plus hy l (lit l) k).co)⟩
  have m : v.level f 2 (pos y z) = 1 :=
    level_high (h.bright_cell p l)
  rw [← norm_eq_zero, c.read l, slope, m, one_mul, h.wave_tan (lit l), norm_zero]

lemma buffered : Buffered (v.node f) ell (v.slope f) (v.cut f) where
  reg := h.slope_regular
  le y := (h.point_cost y).1
  diff y := (h.point_cost y).2
  equiv := h.slope_act
  regular_cut := h.level_regular _
  jet_cut := h.cut_jet
  equiv_cut g y := h.level_act g y _
  covers _ := h.covers
  box _ p := let b := (h.lit (pos_cut p)).1; ⟨h.spot b, h.size b, h.gap b⟩
  tilt _ := h.tilt

lemma nozzle : Nozzle (v.node f) ell where
  size _ m := h.size (h.belt m)
  gap _ m := h.gap (h.belt m)
  slope := ⟨_, _, h.buffered⟩

end End
end Visit

/-- **Itinerary criterion**: for a geometry satisfying our pointwise tests,
all the requirements (including for any good feed of marks and slopes)
follow. -/
theorem Itinerary.good [Params] [FarApart] {T : Turn} {g u v} (h : T.Itinerary g u v) :
    g.Good T where
  radius_h := h.h.radius
  radius_v := h.vtrack.radius
  horizontal := h.horizontal
  vertical := h.vertical
  width := h.width
  adaptable f F := ⟨_, _, h.h.carries h.horizontal.toGood F,
    h.vtrack.carries h.vertical.toGood F,
    by rw [h.entry, Visit.initial_node F],
    by rw [h.junction],
    Visit.End.nozzle ⟨⟨h.vtrack.ready _, F⟩, h.width, h.terminal⟩⟩

end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
