module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CorePrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreSeas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreMasked
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreIce
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Tooling

/-!
# Joint nonlinear split

For the PRS exactness step (III.F–I).
Here we combine the chamber mild solver (`Writes`), high-order linear
surjectivity (`Prism`), overlap divergence solver (`Rigger`), and auxiliary
injectivity mechanism (`Brick.Safe`). We prove exact correction, including
lifting connectors, in `Joint.correct`. This is at a single high regularity,
with smallness and estimates in the presence of losses (`Budget`). Only two
adjacent levels in the iteration are needed.

The equations here are tailored to our variation of the technique: instead
of the prepared-annulus launch of III.F, we use a chamber split of the residual
with a correcting seam tensor to keep each part conserved. As in III.I we
correct in a peeled form, using an inverse with moving principal symbol.
We can allow a derivative loss on variation of this inverse since we only
need continuous paths. After proving `Joint.correct`, the rest of the file
fills in the estimates and diagonalizes for all ordinary orders. Finally
delivers the `PriceAPI` and `CoreAPI`.

## Equations in shorthand

`Tape` has all parameters including approximate metric k and an input
path k+w of metrics (w small). At each point we seek (`Shot`):
* metric corrections uᵢ supported in their chambers, and gauge control vᵢ;
* overlap tensor J.

In formulas suppress chamber subscripts i; upper sign i=false. The target
g=k+w+Σu should be exact. E is Einstein density (`grav`), D divergence.

Write force on chamber
`e = Ku + H` (`part`), where K linearization at k updating principal
symbol to g (`update`), H a partition of E(g)−ΣKu by cutoffs, so
Σ e = E(g). Allow an auxiliary term Bc (=box.addCut at g, on a gauge
command c=mask(g,u)+v). Aim for
`e ± J + Bc = 0`,
`D(g) (e ± J) = 0`.
Then auxiliary injectivity yields c=0 so E(g)=0 on summing.

For the second equation at a high level, with R a right inverse of D(k), write
P = −R (D(g)e_false + (D(g)−D(k))J) (`patch`). Input is supported on
overlap: in particular D(g)e_false=−D(g)e_true by Bianchi. Impose
J = J₀ + P for some J₀ with D(k)J₀=0.

For the first equation, write
Ku + Bc = T(g)u + Vu + B₀v + penalty,
where T(g) the chamber mild operator matching principal part; V (`off`)
a zeroth order difference frozen at the station; B₀=B at k (`col`).
Penalty lower order (estimates assumed in `MaskLaw`). With M(g)
the high inverse of T(g) (`play`), our system becomes
```
u = M(g) (y − tax),  J = J₀ + P,
y + Vu + B₀ v ± J₀ = 0, D(k)J₀=0,
```
where tax = penalty + H ± P.

Unknowns
`x = (u − M(k)y, J − J₀)` in XVar,
`z = (y, v, J₀)` in ZVar.
High orders: metric corrections n+3, force y and J at n+2; low orders
one lower. For x both levels are important; z always high.
Equations fit `Liftable`:
* x = alter := (M(g) (y − tax) − M(k)y, P);
* sur z = returnRow alter.
Here sur z := (y + V M(k)y + B₀ v ± J₀, D(k)J₀); returnRow x := (−V x₁, 0).
The stationary linear surjectivity `Prism` yields bounded lifting for sur.

Key contraction estimate (`Joint.control`), suppressing budget subscripts:
compare two inputs in small high balls (x cost ≲ r, z cost ≺₀ r, with r tiny).
Measure distance at scale a, low level for x. Outputs of alter differ by
≺₀ a low, hence also returnRow of alter differs by ≺₀ a high since V is
zeroth order. Individually the outputs cost ≺₀ r high.

For this, using link/slip to do both kinds of estimates on tax: if inputs
form a link (variations of size ≲ r, distance ≲ a) at a given level while
still in their high balls, the patch and tax slip at that level (index
`j=n` low or `j=n+1` high). This uses in particular the cancellation
`Drift.ice` for D(g)Ku. We then conclude using `play_jump`, which controls
variation of M at the cost of one derivative by a left estimate applied
at just one of the two metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

noncomputable section
open scoped FilterAll

section

open Render Cyl Micro House Function Set Filter
open Ultra hiding Box
open scoped FastInstances Render.ModuleShortcut FDShortcut

attribute [local irreducible] GBound

local notation "I" => unitInterval

/-! ## Inverting the mild operators -/

variable {b : Budget} {ℓ : Lens b}

def readBack (p : Gauge Fabric) (T : Fabric → Fabric) (f : Fabric) : Fabric :=
  Classical.epsilon fun u => p.mem u ∧ T u = f

namespace Writes

variable {p : Hy ℕ} {d : Hy VField} {k g : Hy Fabric} {i : Bool} {n : ℕ}
variable {T : Hy (Fabric → Fabric → Fabric)}
local notation "W" => room p (wing i)

variable (h : Writes b p d k (wing i) n T) (hg : SmallMove b p k (n+2) g) (hn : 4 ≤ n)
include h hg hn

theorem left :
    Ev (∀ u, (W (n+2)).mem u → readBack (W (n+2)) (T g) (T g u) = u) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  let v : Hy Fabric := readBack (W (n+2)) (T g) (T g u)
  have hv : Ev ((W (n+2)).mem v ∧ T g v = T g u) := by
    filter_upwards [hu] with _ hu
    exact Classical.epsilon_spec (show ∃ v, (W (n+2)).mem v ∧ T g v = T g u
      from ⟨u, hu, rfl⟩)
  have h0 : Ev ((W (n+2)).mem (v - u) ∧ T g (v - u) = 0) := by
    filter_upwards [hu, hv, h.linear hg] with _ hu hv hl
    rw [hl.sub room_valid hv.1 hu, hv.2, sub_self]
    exact ⟨room_valid.sub_mem hv.1 hu, rfl⟩
  have hb := h.estimate (a := 0) hg (h0.mono And.left)
    (room_evValid.zero.congr (h0.mono fun h => h.2.symm))
  exact (room_evValid.zero_iff.mp hb).mono fun h =>
    sub_eq_zero.mp ((room_snug (by omega)).separated h)

local notation "M" => readBack (W (n+2)) (T g)

theorem right : Ev (∀ f, (W (n+1)).mem f → (W (n+2)).mem (M f) ∧ T g (M f) = f) := by
  refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
  obtain ⟨_, hf⟩ := ev_exists.mp hf
  obtain ⟨u, hu, he⟩ := h.solve hg (.of_ball hf)
  filter_upwards [hu.mem, he, h.left hg hn] with _ hu he hl
  rw [← he, hl _ hu]
  exact ⟨hu, rfl⟩

theorem runs : Runs b (W (n+1)) (W (n+2)) M where
  linear := by
    filter_upwards [h.left hg hn, h.right hg hn, h.linear hg] with _ hl hr h
    constructor
    · intro f u hf hu
      rw [← hl _ (room_valid.add_mem (hr _ hf).1 (hr _ hu).1),
        h.add (hr _ hf).1 (hr _ hu).1, (hr _ hf).2, (hr _ hu).2]
    · intro a f hf
      rw [← hl _ (room_valid.smul_mem a (hr _ hf).1), h.smul _ (hr _ hf).1, (hr _ hf).2]
  bound hf := by
    obtain ⟨u, hu, he⟩ := h.solve hg hf
    refine hu.congr ?_
    filter_upwards [he, hu.mem, h.left hg hn] with _ he hu hl
    rw [← he, hl _ hu]

omit hn in
theorem estimate_little {u : Hy Fabric} {a : Hy ℝ}
    (hu : Ev ((W (n+2)).mem u)) (ht : T g u ≺₀g[b, W n] a) :
    u ≺₀g[b, W (n+1)] a := by
  unfold GBound at ht
  obtain ⟨_, ht, ha⟩ := ht
  exact (h.estimate hg hu (.of_ball ht)).trans_rel ha

end Writes

/-! ## One-chamber interface -/

/-- Data at a station, including a pair of mild operators T, seam solver R
and a `mask` (used to set the gauge at moving principal symbol). Also has
the path perturbation w; we want to correct the path k + w. -/
structure Tape where
  p : ℕ
  d : VField
  k : Fabric
  box : Box
  mask : Fabric → Fabric → VField
  T : Bool → Fabric → Fabric → Fabric
  R : VField →ₗ[ℝ] Fabric
  w : I → Fabric

namespace Tape

variable (a : Tape)

def command (g u : Fabric) (v : VField) : VField := a.mask g u + v

def col : VField → Fabric := a.box.addCut a.d a.k

def off (i : Bool) (u : Fabric) : Fabric :=
  a.box.addBand a.d a.k u - a.T i a.k u

def penalty (i : Bool) (g u : Fabric) (v : VField) : Fabric :=
  update a.k g u + a.box.addCut a.d g (a.command g u v) -
    (a.T i g u + a.off i u + a.col v)

-- Index n of the proof. Writes at n+1: solutions n+3, forces n+2.

def play (n : ℕ) (i : Bool) (g : Fabric) : Fabric → Fabric :=
  readBack (room a.p (wing i) (n+3)) (a.T i g)

abbrev slot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Bool) (s : ℕ) : Gauge (V 4 → E) :=
  room a.p (wing i) s

end Tape

/-- A negligible motion from the station in high solution order. -/
abbrev Stir (b : Budget) (n : ℕ) (a : Hy Tape) (g : Hy Fabric) :=
  SmallMove b a.p a.k (n+3) g

/-- For Lipschitz estimates compare two metrics g₀, g₁ which are
high-small and also a link (relative to k) in a given solution order.
Used with j=n (low), j=n+1 (high).

Recall `Ice`: link = within cost bounds r (size), a (jump cost from one to
the other). Slip = negligible against each bound. Lens ℓ specifies a,r,
with r negligible throughout. -/
structure Travels (ℓ : Lens b) (n j : ℕ) (a : Hy Tape) (g : Hy (Bool → Fabric)) : Prop where
  stir (s : Bool) : Stir b n a (g s)
  link : Link ℓ (room a.p univ (j+2)) (fun s => g s - a.k)

/-- Interface at k with moving mild theory. `MaskLaw` is left separate
so we can assume it when proving the correction theorem and supply it
later with the chosen mask. -/
structure Front (b : Budget) (n : ℕ) (a : Hy Tape) : Prop where
  high : 1000000000 ≤ n
  price : Price b a.p a.d a.k
  amp : Amp b a.p a.box
  writes (i : Bool) : Writes b a.p a.d a.k (wing i) (n+1) (a.T i)

/-- The gauge command costs and Lipschitz estimates. For arguments
varying on the scale of links, penalty slips at force order. We also
record the effect of changing just T on a high input (slips at low
force order). -/
structure MaskLaw (b : Budget) (n : ℕ) (a : Hy Tape) : Prop where
  zero {g : Hy Fabric} : Stir b n a g →
    Ev (a.box.addCut a.d g 0 = 0 ∧ ∀ i, a.penalty i g 0 0 = 0)
  tax {ℓ : Lens b} {i : Bool} {j : ℕ} {g u : Hy (Bool → Fabric)} {v : Hy (Bool → VField)} :
    j = n ∨ j = n+1 → Travels ℓ n j a g →
    (∀ s, Ev ((a.slot i (n+3)).mem (u s))) →
    Link ℓ (a.slot i (j+2)) u → Link ℓ (a.slot i (j+2)) v →
    Slip ℓ (a.slot i (j+1)) (fun s => a.penalty i (g s) (u s) (v s)) ∧
      Link ℓ (a.slot i (j+1)) (fun s => a.command (g s) (u s) (v s))
  change_T {ℓ : Lens b} {i : Bool} {g u : Hy (Bool → Fabric)} :
    Travels ℓ n n a g → Link ℓ (a.slot i (n+3)) u →
    Slip ℓ (a.slot i (n+1)) (fun s => a.T i (g s) (u s) - a.T i a.k (u s))

/-- Putting the linear ingredients together with a simple cutoff pair
and the mask law. -/
structure Joint (b : Budget) (n : ℕ) (a : Hy Tape) : Prop extends Front b n a where
  law : MaskLaw b n a
  paint : Paint
  seam {j : ℕ} : j = n ∨ j = n+1 → Rigger b a.p a.k j a.R
  prism : Prism b a.p a.d a.k a.box
  aux {g : Hy Fabric} : Stir b n a g → Ev (Brick.Safe a.p a.d g a.box)

variable {n j : ℕ} {a : Hy Tape}

private theorem echo_move {p : Hy ℕ} {k g : Hy Fabric} (he : Ev (Echo p k))
    (hg : SmallMove b p k n g) : Ev (Echo p g) := by
  filter_upwards [(room_gbound.mp hg).1, he] with _ hg he x
  simpa only [Pi.sub_apply, he x, sub_left_inj] using hg x

theorem stir_refl : Stir b n a a.k := by
  simp only [Stir, SmallMove, sub_self]
  exact room_evValid.zero

namespace Front

variable (h : Front b n a)
include h

theorem five : 5 ≤ n := (by decide : 5 ≤ 1000000000).trans h.high

theorem drift {g : Hy (Bool → Fabric)} (hg : Travels ℓ n j a g) :
    Drift ℓ (j+2) a.k g :=
  ⟨h.price.health _, hg.link.h⟩

theorem echo {g : Hy Fabric} (hg : Stir b n a g) : Ev (Echo a.p g) :=
  echo_move h.price.echo hg

variable {g : Hy Fabric} (i : Bool)
local notation "W" => a.slot i

theorem T_zero (hg : Stir b n a g) : Ev (a.T i g 0 = 0) :=
  ((h.writes i).linear hg).mono fun hl => hl.zero room_valid

theorem play_runs (hg : Stir b n a g) : Runs b (W (n+2)) (W (n+3)) (a.play n i g) :=
  (h.writes i).runs hg (by have := h.five; omega)

theorem plays (hg : Stir b n a g) {f : Hy Fabric} (hf : Ev ((W (n+2)).mem f)) :
    Ev (a.T i g (a.play n i g f) = f) :=
  filter_all _ => ((¡((h.writes i).right hg (by have := h.five; omega))) _ ¡hf).2

variable [PriceAPI]

theorem col_runs : Runs b (W (n+3)) (W (n+2)) a.col :=
  (h.price.addCut h.amp (by have := h.five; omega) i).room

theorem off_low {u : Hy Fabric} {r : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (hm : Ev ((W (n+3)).mem u)) (hu : GBound R (W (n+2)) u r) :
    GBound R (W (n+2)) (a.off i u) r := by
  unfold GBound at hu
  obtain ⟨_, hu, hr⟩ := hu
  have hn : 4 ≤ n+1 := by have := h.five; omega
  have ha := (h.amp.run (t := n+2) i hn).room.bound
    ((h.price.lin hn (wing_ev i)).room.bound (.of_ball hu))
  refine ((room_evValid.sub ha ((h.writes i).offset hm (.of_ball hu))).trans_rel hr).congr
    (.of_forall ?_)
  intro
  rw [Tape.off, Box.addBand_eq]
  abel

theorem off_runs : Runs b (W (n+3)) (W (n+2)) (a.off i) where
  linear := by
    have hn : 4 ≤ n+1 := by have := h.five; omega
    filter_upwards [(h.price.addBand h.amp hn i).room.linear,
      (h.writes i).linear stir_refl] with _ hl ht
    exact {
      add := fun hx hy => by simp only [Tape.off, hl.add hx hy, ht.add hx hy, add_sub_add_comm]
      smul := fun c _ hx => by simp only [Tape.off, hl.smul c hx, ht.smul c hx, smul_sub]
    }
  bound hu := h.off_low i hu.mem (hu.room_lower (Nat.le_succ _))

end Front

namespace Tape

/-- Solution returned by the moving mild solver, minus its stationary answer. -/
def playDiff (a : Tape) (n : ℕ) (i : Bool) (g y f : Fabric) : Fabric :=
  a.play n i g (y - f) - a.play n i a.k y

end Tape

namespace Joint

variable (h : Joint b n a) {i : Bool}
include h
local notation "W" => a.slot i

theorem play_safe {r : Hy ℝ} {g y f : Hy Fabric}
    (hg : Stir b n a g) (hy : y ≺₀g[b, W (n+2)] r) (hf : f ≺₀g[b, W (n+2)] r) :
    a.playDiff n i g y f ≺₀g[b, W (n+3)] r :=
  room_evValid.sub ((h.play_runs i hg).pass (room_evValid.sub hy hf))
    ((h.play_runs i stir_refl).pass hy)

variable {g : Hy (Bool → Fabric)}

private theorem jump (hg : Travels ℓ n n a g) {w : Hy (Bool → Fabric)}
    (hw : ∀ s, w s ≲g[b, W (n+3)] ℓ.r)
    (ht : Slip ℓ (W (n+1)) (fun s => a.T i (g s) (w s))) :
    w true - w false ≺₀g[b, W (n+2)] ℓ.a := by
  have hj := (h.law.change_T hg (.const room_evValid (hw false))).jump
  simp only [sub_sub_sub_cancel_right] at hj
  refine (h.writes i).estimate_little (hg.stir true)
    (room_evValid.sub (hw true) (hw false)).mem ((room_evValid.sub ht.jump hj).congr ?_)
  filter_upwards [(h.writes i).linear (hg.stir true), (hw true).mem, (hw false).mem]
    with _ hl h1 h2
  rw [hl.sub room_valid h1 h2, sub_sub_sub_cancel_right]

/-- With y varying at the high level and f only slipping low (though small
at high), compare outputs M(g)(y−f)−M(k)y at the low level. First apply
T(g) to these quantities: get −f−(T(g)−T(k))M(k)y, slipping. Then changing
from one T to the other on the same output costs little since that output
is small-high (`jump`, using the low-level a priori estimate). -/
theorem play_jump (hg : Travels ℓ n n a g) {y f : Hy (Bool → Fabric)}
    (hy : Link ℓ (W (n+2)) y) (hf : Slip ℓ (W (n+1)) f)
    (hh : ∀ s, f s ≺₀g[b, W (n+2)] ℓ.r) :
    a.playDiff n i (g true) (y true) (f true) - a.playDiff n i (g false) (y false) (f false)
      ≺₀g[b, W (n+2)] ℓ.a := by
  have hv := (h.play_runs i stir_refl).pair hy room_evValid
  have hyf s := room_evValid.sub (hy.each s) (hh s).bound
  have hu s := (h.play_runs i (hg.stir s)).bound (hyf s)
  refine h.jump hg (w := fun s => a.playDiff n i (g s) (y s) (f s))
    (fun s => room_evValid.sub (hu s) (hv.each s))
    (((hf.neg room_evValid).sub (h.law.change_T hg hv) room_evValid).congr fun s => ?_)
  filter_upwards [(hu s).mem, hv.mem s, (h.writes i).linear (hg.stir s),
    h.plays i stir_refl (hy.mem s), h.plays i (hg.stir s) (hyf s).mem]
    with _ hu hv hl hy hf
  rw [Tape.playDiff, hl.sub room_valid hu hv, hy, hf]
  abel

end Joint

/-! ## Constructing the split -/

structure Shot where
  w : Fabric
  u : Bool → Fabric
  v : Bool → VField
  J : Fabric

namespace Tape

variable (a : Tape) (s : Shot)

def target : Fabric := a.k + (s.w + (s.u false + s.u true))

def up (i : Bool) : Fabric := update a.k (a.target s) (s.u i)

def rest : Fabric := grav (a.target s) - (a.up s false + a.up s true)

def part (i : Bool) : Fabric := a.up s i + paint i (a.rest s)

def leak : VField := divert (a.target s) (a.part s false)

def debt : VField := a.leak s + (divert (a.target s) s.J - divert a.k s.J)

def patch : Fabric := -a.R (a.debt s)

def tax (i : Bool) : Fabric :=
  a.penalty i (a.target s) (s.u i) (s.v i) + paint i (a.rest s) + swing i (a.patch s)

def c (i : Bool) : VField :=
  a.command (a.target s) (s.u i) (s.v i)

theorem part_sum (hp : Paint) : a.part s false + a.part s true = grav (a.target s) := by
  have h0 : a.rest s 0 = 0 := by simp [rest, up, update]
  rw [part, part, add_add_add_comm, hp.pair h0, rest, add_sub_cancel]

end Tape

open Tape

local notation "W" => a.slot
local notation "S" => room a.p overlap
local notation "U" => room a.p univ

/-- Testing two shots. Their u,v,J are links (`Ice`); for the metric term
we always keep a high bound on the individuals as well. Meanwhile w
itself varies negligibly (slip), at higher regularity again. -/
structure PairTest (ℓ : Lens b) (n j : ℕ) (a : Hy Tape) (s : Hy (Bool → Shot)) : Prop where
  stage : j = n ∨ j = n+1
  rest : grav a.k ≺₀g[b, h4 (n+2)] ℓ.r
  w : Slip ℓ (room a.p univ (n+4)) (fun t => (s t).w)
  u (i) : Link ℓ (a.slot i (j+2)) (fun t => (s t).u i)
  v (i) : Link ℓ (a.slot i (j+2)) (fun t => (s t).v i)
  J : Link ℓ (room a.p overlap (j+1)) (fun t => (s t).J)
  high (i t) : (s t).u i ≲g[b, a.slot i (n+3)] ℓ.r

variable {s : Hy (Bool → Shot)}

namespace PairTest

variable (t : PairTest ℓ n j a s)
include t

theorem le : j ≤ n+1 := by have := t.stage; omega

theorem travels : Travels ℓ n j a (fun k => a.target (s k)) where
  stir k := by
    have h i := (t.high i k).room_widen (T := univ) (.of_forall fun _ => trivial)
    simp only [Stir, SmallMove, target, add_sub_cancel_left]
    exact (room_evValid.add ((t.w.link.each k).room_lower (Nat.le_succ _))
      (room_evValid.add (h false) (h true))).trans_rel ℓ.tiny
  link := by
    simp only [target, add_sub_cancel_left]
    exact (t.w.link.room_lower (by have := t.le; omega)).add
      ((t.u false).univ.add (t.u true).univ room_evValid) room_evValid

end PairTest

theorem PairBound.swing {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {p : Hy ℕ} {m : ℕ} {x : Hy (Bool → V 4 → E)}
    (h : PairBound R ℓ (room p overlap m) x) (i : Bool) :
    PairBound R ℓ (room p (wing i) m) (fun k => swing i (x k)) := by
  have h' := h.widen (D := wing i) (.of_forall fun hx => overlap_sub i hx)
  cases i
  · exact h'
  · exact h'.neg room_evValid

private theorem grav_echo {p : ℕ} {g : Fabric} (hg : Echo p g) : Echo p (grav g) := by
  rw [← loops_field, Loops, scroll, ← grav_dilate (by positivity)]
  exact congrArg grav (funext hg)

namespace Joint

variable (h : Joint b n a) (t : PairTest ℓ n j a s)
include h t

private theorem step : 5 ≤ j := by have := t.stage; have := h.five; omega

theorem command (i) : Link ℓ (W i (j+1)) (fun k => a.c (s k) i) :=
  (h.law.tax t.stage t.travels (fun k => (t.high i k).mem) (t.u i) (t.v i)).2

variable [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI]

theorem up_link (i) : Link ℓ (W i j) (fun k => a.up (s k) i) :=
  (h.drift t.travels).update_link (by have := h.step t; omega) h.price.echo
    (fun k => h.echo (t.travels.stir k)) (wing_ev i) (t.u i)

theorem rest_slip : Slip ℓ (U (j+1)) (fun k => a.rest (s k)) := by
  have := t.le
  refine ((h.price.health _).residual (s := j+1) (g := fun k => a.target (s k))
    (by have := h.step t; omega) (t.rest.h4_lower (by omega))
    (t.w.h.lower (by omega)) (t.u false).h (t.u true).h
    (fun _ => .of_forall rfl)).in_room (fun k => ?_) (fun _ => .of_forall fun _ => trivial)
  filter_upwards [h.echo (t.travels.stir k), (h.up_link t false).echo k,
    (h.up_link t true).echo k] with _ hg hl hr x
  exact congrArg₂ (· - ·) (grav_echo hg x) (congrArg₂ (· + ·) (hl x) (hr x))

theorem ink (i) : Slip ℓ (W i (j+1)) (fun k => Exact.paint i (a.rest (s k))) :=
  (h.paint.runs i (by have := h.step t; omega)).pair (h.rest_slip t) room_evValid

theorem part_link (i) : Link ℓ (W i j) (fun k => a.part (s k) i) :=
  (h.up_link t i).add ((h.ink t i).link.room_lower (Nat.le_succ _)) room_evValid

theorem part_cd (i k) : Ev (IsCd 1 (a.part (s k) i)) :=
  ((h.part_link t i).h.each k).h4_isCd (k := 1) (by have := h.step t; omega)

variable [Gravity.API]

theorem part_div (i) :
    Slip ℓ (W i j) (fun k => divert (a.target (s k)) (a.part (s k) i)) := by
  have hj := h.step t
  have hd := h.drift t.travels
  have hd' := hd.lower (t := j+1) (Nat.le_succ _)
  have hw k := (hd'.at_i (by omega) k).works_divert (by omega)
    (h.echo (t.travels.stir k)) (wing_ev i)
  have hu := hd.ice hj (t.rest.h4_lower (by have := t.le; omega)) (t.u i).h
  have hi := h.ink t i
  refine PairBound.in_room ((hu.add (hd'.div_slip (by omega) hi.h) h4_ev).congr ?_)
    (fun k => filter_all _ => (¡((hw k).echo)) _ ¡((h.part_link t i).echo k))
    (fun k => filter_all _ => (¡((hw k).support)) _ ¡((h.part_link t i).support k))
  intro k
  have hu' := ((h.up_link t i).h.each k).h4_isCd (k := 1) (by omega)
  have hi' := (hi.h.each k).h4_isCd (k := 1) (by omega)
  exact filter_all _ => ((divert_linear _).add ¡hu' ¡hi').symm

omit [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] in
theorem conserved (k) :
    Ev (divert (a.target (s k)) (a.part (s k) false + a.part (s k) true) = 0) := by
  have hj := h.step t
  have hc := (h.drift t.travels).at_i (by omega) k
  filter_upwards [hc.good, hc.cost.h4_isCd (k := 3) (by omega)] with _ hg hc
  rw [part_sum _ _ h.paint, Gravity.API.bianchi hg hc]

theorem leak_slip : Slip ℓ (S j) (fun k => a.leak (s k)) :=
  let hl := h.part_div t false
  hl.h.in_room hl.echo (fun k =>
    filter_all _ => balance_support ¡(h.part_cd t false k) ¡(h.part_cd t true k)
      ¡(h.conserved t k) ¡(hl.support k) ¡((h.part_div t true).support k))

theorem debt_slip : Slip ℓ (S j) (fun k => a.debt (s k)) :=
  (h.leak_slip t).add (((h.drift t.travels).lower (Nat.le_succ _)).div_swipe_room
    (by have := h.step t; omega) h.price.echo (fun k => h.echo (t.travels.stir k))
    overlap_ev t.J) room_evValid

theorem patch_slip : Slip ℓ (S (j+1)) (fun k => a.patch (s k)) :=
  ((h.seam t.stage).runs.pair (h.debt_slip t) room_evValid).neg room_evValid

theorem tax_slip (i) : Slip ℓ (W i (j+1)) (fun k => a.tax (s k) i) :=
  ((h.law.tax t.stage t.travels (fun k => (t.high i k).mem) (t.u i) (t.v i)).1.add
    (h.ink t i) room_evValid).add ((h.patch_slip t).swing i) room_evValid

end Joint

/-! ## Unknowns and lift equations -/

abbrev XVar := (Bool → Fabric) × Fabric

abbrev ZVar := (Bool → Fabric) × (Bool → VField) × Fabric

abbrev YVar := (Bool → Fabric) × VField

namespace Tape

abbrev aisle (d : Tape) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Gauge (Bool → V 4 → E) := rack (fun i => d.slot i j)

def xG (d : Tape) (j : ℕ) : Gauge XVar :=
  (d.aisle (j+2)).prod (room d.p overlap (j+1))

def zG (d : Tape) (n : ℕ) : Gauge ZVar :=
  (d.aisle (n+2)).prod ((d.aisle (n+3)).prod (room d.p overlap (n+2)))

def yG (d : Tape) (n : ℕ) : Gauge YVar :=
  (d.aisle (n+2)).prod (room d.p overlap (n+1))

/-- Unknown `x` in XVar updated by moving mild solver; unknown `z` in
ZVar enters a linear constraint. This converts them into a `Shot` (the
probe for evaluating all residuals). -/
def shoot (d : Tape) (n : ℕ) (t : I) (x : XVar) (z : ZVar) : Shot where
  w := d.w t
  u i := x.1 i + d.play n i d.k (z.1 i)
  v := z.2.1
  J := z.2.2 + x.2

def row (d : Tape) (n : ℕ) (z : ZVar) (i : Bool) : Fabric :=
  z.1 i + d.off i (d.play n i d.k (z.1 i)) + d.col (z.2.1 i) + swing i z.2.2

def sur (d : Tape) (n : ℕ) (z : ZVar) : YVar :=
  (d.row n z, divert d.k z.2.2)

def returnRow (d : Tape) (x : XVar) : YVar :=
  (fun i => -d.off i (x.1 i), 0)

def alter (d : Tape) (n : ℕ) (t : I) (x : XVar) (z : ZVar) : XVar :=
  let s := d.shoot n t x z
  (fun i => d.playDiff n i (d.target s) (z.1 i) (d.tax s i), d.patch s)

def demand (d : Tape) (n : ℕ) (t : I) (x : XVar) (z : ZVar) : YVar :=
  d.returnRow (d.alter n t x z)

end Tape

local notation "X" => a.xG
local notation "Z" => a.zG
local notation "Y" => a.yG

/-! ## Product gauges -/

theorem xG_mono {d : Tape} {x : XVar} {r : ℝ}
    (hj : j ≤ n) (hx : d.xG n x r) : d.xG j x r :=
  ⟨fun i => room_mono (by omega) (hx.1 i), room_mono (by omega) hx.2⟩

private theorem xG_snug {d : Tape} (hn : 4 ≤ n) : Snug (d.xG n) :=
  .prod (rack_snug fun _ => room_snug (by omega)) (room_snug (by omega))

private theorem joint_rig (d : Tape) (hn : 4 ≤ n) :
    Rig (d.xG (n+1)) (d.xG n) (d.zG n) (d.yG n) :=
  have hx : Snug (d.xG n) := xG_snug hn
  have hz : Snug (d.zG n) := .prod
    (rack_snug fun _ => room_snug (by omega))
    (.prod (rack_snug fun _ => room_snug (by omega)) (room_snug (by omega)))
  have hy : Snug (d.yG n) := .prod
    (rack_snug fun _ => room_snug (by omega)) (room_snug (by omega))
  ⟨(xG_snug (by omega)).gate hx (fun _ _ => xG_mono (Nat.le_succ _)),
    hz.valid, hy.valid, hx.separated, hz.separated, hy.separated, hx.complete, hz.complete⟩

private theorem aisle_ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    EvValid (a.aisle (E := E) j) :=
  Ev.of_forall (rack_valid fun _ => room_valid)

private theorem extra_ev : EvValid ((a.aisle (n+3)).prod (S (n+2)) :
    Hy (Gauge ((Bool → VField) × Fabric))) :=
  Ev.of_forall ((rack_valid fun _ => room_valid).prod room_valid)

variable {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ}

private theorem xG_iff [GRel R b] {x : Hy XVar} :
    GBound R (X j) x r ↔
      (∀ i, GBound R (W i (j+2)) (x.1 i) r) ∧ GBound R (S (j+1)) x.2 r :=
  (aisle_ev.prod_iff room_evValid).trans
    (and_congr (rack_gbound fun _ => room_evValid) Iff.rfl)

private theorem yG_iff [GRel R b] {y : Hy YVar} :
    GBound R (Y n) y r ↔
      (∀ i, GBound R (W i (n+2)) (y.1 i) r) ∧ GBound R (S (n+1)) y.2 r :=
  (aisle_ev.prod_iff room_evValid).trans
    (and_congr (rack_gbound fun _ => room_evValid) Iff.rfl)

private theorem zG_iff [GRel R b] {z : Hy ZVar} :
    GBound R (Z n) z r ↔
      (∀ i, GBound R (W i (n+2)) (z.1 i) r) ∧
      (∀ i, GBound R (W i (n+3)) (z.2.1 i) r) ∧
      GBound R (S (n+2)) z.2.2 r :=
  (aisle_ev.prod_iff extra_ev).trans
    (and_congr (rack_gbound fun _ => room_evValid)
      ((aisle_ev.prod_iff room_evValid).trans
        (and_congr (rack_gbound fun _ => room_evValid) Iff.rfl)))

/-! ## The linear row -/

private theorem run_y (i : Bool) : Runs b (Z n) (W i (n+2)) (fun z => z.1 i) :=
  ⟨.of_forall ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun h => (zG_iff.mp h).1 i⟩

private theorem run_v (i : Bool) : Runs b (Z n) (W i (n+3)) (fun z => z.2.1 i) :=
  ⟨.of_forall ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun h => (zG_iff.mp h).2.1 i⟩

private theorem run_J : Runs b (Z n) (S (n+2)) (fun z => z.2.2) :=
  ⟨.of_forall ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun h => (zG_iff.mp h).2.2⟩

private theorem run_swing (i : Bool) :
    Runs b (S j) (W i j) (swing (E := Fabric) i) where
  linear := by
    cases i
    · exact .of_forall ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    · exact .of_forall ⟨fun _ _ => neg_add .., fun _ _ _ => (smul_neg ..).symm⟩
  bound hx := by
    have hy := hx.room_widen (T := wing i) (.of_forall fun hx => overlap_sub i hx)
    cases i
    · exact hy
    · exact room_evValid.neg hy

namespace Joint

variable (h : Joint b n a) [PriceAPI]
include h

private theorem run_row (i : Bool) : Runs b (Z n) (W i (n+2)) (fun z => a.row n z i) :=
  have hu := (h.off_runs i).comp ((h.play_runs i stir_refl).comp (run_y i))
  (((run_y i).add hu room_evValid).add
    ((h.col_runs i).comp (run_v i)) room_evValid).add ((run_swing i).comp run_J) room_evValid

theorem runs : Runs b (Z n) (Y n) (a.sur n) := by
  have hd := (h.price.divert (s := n+1) (by have := h.five; omega) overlap_ev).room.comp run_J
  refine ⟨?_, fun hx =>
    yG_iff.mpr ⟨fun i => (h.run_row i).bound hx, hd.bound hx⟩⟩
  filter_upwards [eventually_all.mpr (fun i => (h.run_row i).linear), hd.linear]
    with _ hl hd
  exact {
    add := fun hx hy => Prod.ext (funext fun i => (hl i).add hx hy) (hd.add hx hy)
    smul := fun c _ hx => Prod.ext (funext fun i => (hl i).smul c hx) (hd.smul c hx)
  }

/-- Lift using the joint linear system. Here T(k)u (would-be peeled
variable) may initially be too rough; use the equation and offset bounds
to pay for it. -/
theorem surj {y : Hy YVar} (hy : y ≲g[b, Y n] 1) :
    ∃ z : Hy ZVar, z ≲g[b, Z n] 1 ∧ Ev (a.sur n z = y) := by
  obtain ⟨hf, hd⟩ := yG_iff.mp hy
  obtain ⟨u, v, J, hu, hv, hj, he, hd⟩ := h.prism.real (n := n+1)
    (by have := h.high; omega) (f := y.1) hf hd
  let z : Hy ZVar := ((fun i => a.T i a.k (u i)), v, J)
  refine ⟨z, zG_iff.mpr ⟨fun i => ?_, hv, hj⟩, ?_⟩
  · refine (room_evValid.sub
      (room_evValid.sub (room_evValid.sub (hf i) ((run_swing i).bound hj))
        ((h.col_runs i).bound (hv i)))
      ((h.off_runs i).bound (hu i))).congr ?_
    filter_upwards [he] with _ he
    rw [← he, add_sub_cancel_right, col, add_sub_cancel_right, off, sub_sub_cancel]
  · have hu' (i) : Ev (a.play n i a.k (z.1 i) = u i) :=
      filter_all _ => (¡((h.writes i).left stir_refl (by have := h.five; omega))) _ ¡((hu i).mem)
    filter_upwards [eventually_all.mpr hu', he, hd] with _ hu he hd
    refine Prod.ext (funext fun i => ?_) hd
    change a.row n z i = _
    rw [row, hu i, off]
    change a.T i a.k (u i) + _ + _ + _ = y.1 i
    rw [add_sub_cancel, ← he]
    rfl

private theorem returnRow_tiny {x : Hy XVar} (hx : x ≺₀g[b, X (n+1)] r) :
    a.returnRow x ≺₀g[b, Y n] r :=
  yG_iff.mpr ⟨fun i => room_evValid.neg ((h.off_runs i).pass ((xG_iff.mp hx).1 i)),
    room_evValid.zero⟩

private theorem returnRow_jump {x y : Hy XVar} {r' : Hy ℝ}
    (hx : x ≺₀g[b, X (n+1)] r') (hy : y ≺₀g[b, X (n+1)] r')
    (hd : x - y ≺₀g[b, X n] r) : a.returnRow x - a.returnRow y ≺₀g[b, Y n] r := by
  refine yG_iff.mpr ⟨fun i => ?_, ?_⟩
  · have hx := (xG_iff.mp hx).1 i
    have hy := (xG_iff.mp hy).1 i
    refine (room_evValid.neg (h.off_low i (room_evValid.sub hx hy).mem
      ((xG_iff.mp hd).1 i))).congr ?_
    filter_upwards [hx.mem, hy.mem, (h.off_runs i).linear] with _ hx hy hl
    rw [hl.sub room_valid hx hy, neg_sub' _ _]
    rfl
  · simp only [Prod.snd_sub, returnRow, sub_self]
    exact room_evValid.zero

end Joint

/-! ## Nonlinear estimates -/

theorem zG_ev : EvValid (Z n) :=
  Ev.of_forall ((rack_valid fun _ => room_valid).prod
    ((rack_valid fun _ => room_valid).prod room_valid))

theorem xG_ev : EvValid (X n) :=
  Ev.of_forall ((rack_valid fun _ => room_valid).prod room_valid)

/-- One size test at a single input time, as preparatory to `Liftable.safe`. -/
structure Tick (ℓ : Lens b) (n : ℕ) (a : Hy Tape) (t : Hy I) (x : Hy XVar)
    (z : Hy ZVar) : Prop where
  rest : grav a.k ≺₀g[b, h4 (n+2)] ℓ.r
  w : a.w t ≺₀g[b, room a.p univ (n+4)] ℓ.r
  x : x ≲g[b, a.xG (n+1)] ℓ.r
  z : z ≺₀g[b, a.zG n] ℓ.r

namespace Joint

variable (h : Joint b n a)
include h

variable {t : Hy I} {x : Hy XVar} {z : Hy ZVar}

theorem u_high (hc : Tick ℓ n a t x z) (i) :
    (a.shoot n t x z).u i ≲g[b, W i (n+3)] ℓ.r :=
  room_evValid.add ((xG_iff.mp hc.x).1 i)
    ((h.play_runs i stir_refl).bound ((zG_iff.mp hc.z.bound).1 i))

theorem test (hc : Tick ℓ n a t x z) :
    PairTest ℓ n (n+1) a (fun _ => a.shoot n t x z) where
  stage := .inr rfl
  rest := hc.rest
  w := .const room_evValid hc.w
  u i := .const room_evValid (h.u_high hc i)
  v i := .const room_evValid ((zG_iff.mp hc.z.bound).2.1 i)
  J := .const room_evValid (room_evValid.add (zG_iff.mp hc.z.bound).2.2
    (xG_iff.mp hc.x).2)
  high i _ := h.u_high hc i

variable [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] [Gravity.API]

theorem safe (hc : Tick ℓ n a t x z) :
    a.alter n t x z ≺₀g[b, X (n+1)] ℓ.r :=
  have ht := h.test hc
  xG_iff.mpr
    ⟨fun i => h.play_safe (ht.travels.stir true) ((zG_iff.mp hc.z).1 i)
      ((h.tax_slip ht i).each true), (h.patch_slip ht).each true⟩

theorem control {t : Hy (Bool → I)} {x : Hy (Bool → XVar)} {z : Hy (Bool → ZVar)}
    (hc : ∀ k, Tick ℓ n a (t k) (x k) (z k))
    (hw : a.w (t true) - a.w (t false) ≺₀g[b, U (n+4)] ℓ.a)
    (hx : x true - x false ≲g[b, X n] ℓ.a) (hz : z true - z false ≲g[b, Z n] ℓ.a) :
    a.alter n (t true) (x true) (z true) - a.alter n (t false) (x false) (z false)
      ≺₀g[b, X n] ℓ.a := by
  have hz : Link ℓ (Z n) z := ⟨fun k => (hc k).z.bound, hz⟩
  have hy i := (run_y i).pair hz zG_ev
  let s : Hy (Bool → Shot) := fun k => a.shoot n (t k) (x k) (z k)
  have ht : PairTest ℓ n n a s := by
    obtain ⟨h1, h2⟩ := xG_iff.mp hx
    have hd k := xG_iff.mp (hc k).x
    have hx1 (i) : Link ℓ (W i (n+2)) (fun k => (x k).1 i) :=
      ⟨fun k => ((hd k).1 i).room_lower (Nat.le_succ _), h1 i⟩
    have hx2 : Link ℓ (S (n+1)) (fun k => (x k).2) :=
      ⟨fun k => (hd k).2.room_lower (Nat.le_succ _), h2⟩
    exact {
      stage := .inl rfl
      rest := (hc true).rest
      w := ⟨fun k => (hc k).w, hw⟩
      u := fun i => (hx1 i).add
        (((h.play_runs i stir_refl).pair (hy i) room_evValid).room_lower (Nat.le_succ _))
        room_evValid
      v := fun i => ((run_v i).pair hz zG_ev).room_lower (Nat.le_succ _)
      J := ((run_J.pair hz zG_ev).room_lower (Nat.le_succ _)).add hx2 room_evValid
      high := fun i k => h.u_high (hc k) i
    }
  refine xG_iff.mpr ⟨fun i => ?_, (h.patch_slip ht).jump⟩
  have hi := h.play_jump ht.travels (hy i) (h.tax_slip ht i)
    (fun k => (h.tax_slip (h.test (hc k)) i).each true)
  exact hi

end Joint

/-! ## Applying the lift -/

/-- Smallness of the inputs (segment displacement and stationary
residual) compared to the radius; also Lipschitz smallness in t. -/
structure Gentle (b : Budget) (n : ℕ) (a : Hy Tape) (r : Hy ℝ) : Prop where
  positive : Ev (0 < r)
  tiny : r ≺₀[b] 1
  rest : grav a.k ≺₀g[b, h4 (n+2)] r
  size (t : Hy I) : a.w t ≺₀g[b, room a.p univ (n+4)] r
  lip {t u : Hy I} {d : Hy ℝ} : dist t u ≲[b] d → a.w t - a.w u ≺₀g[b, room a.p univ (n+4)] d
  trail : Ev (Trail (room a.p univ (n+4)) a.w)

section

variable [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] [Gravity.API]

private def both {E : Type} (x y : E) : Bool → E
  | true => x
  | false => y

theorem Joint.liftable (h : Joint b n a) (hg : Gentle b n a r) :
    Liftable b (X (n+1)) (X n) (Z n) (Y n) (a.alter n) (a.demand n) (a.sur n) r where
  geometry := .of_forall (joint_rig a (by have := h.five; omega))
  positive := hg.positive
  tiny := hg.tiny
  runs := h.runs
  surj := h.surj
  safe hx hz :=
    let hx := h.safe (ℓ := ⟨r, 0, hg.tiny⟩) ⟨hg.rest, hg.size _, hx, hz⟩
    ⟨hx, h.returnRow_tiny hx⟩
  lip {t u x y z w d} hx hy hz hw ht hxy hzw := by
    let lens : Lens b := ⟨r, d, hg.tiny⟩
    have hc : ∀ i, Tick lens n a (both t u i) (both x y i) (both z w i)
      | false => ⟨hg.rest, hg.size _, hy, hw⟩
      | true => ⟨hg.rest, hg.size _, hx, hz⟩
    have hf := h.control hc (hg.lip ht) hxy hzw
    exact ⟨hf, h.returnRow_jump (h.safe (hc true)) (h.safe (hc false)) hf⟩

end

/-! ## Recovering the exact equation -/

namespace Tape

private theorem swing_add (i : Bool) (x y : Fabric) :
    swing i (x+y) = swing i x + swing i y := by cases i <;> simp [add_comm]

variable {d : Tape} {s₀ : Shot}

private theorem paid_row {i : Bool} {J₀ y : Fabric}
    (hJ : s₀.J = J₀ + d.patch s₀)
    (hu : d.T i (d.target s₀) (s₀.u i) = y - d.tax s₀ i)
    (he : y + d.off i (s₀.u i) + d.col (s₀.v i) + swing i J₀ = 0) :
    d.part s₀ i + swing i s₀.J + d.box.addCut d.d (d.target s₀) (d.c s₀ i) = 0 := by
  rw [hJ, swing_add, part, c, up]
  rw [← sub_add_cancel y (d.tax s₀ i), ← hu, tax, penalty] at he
  rw [← he]
  abel

private theorem paid_div {J₀ : Fabric} (hJ : s₀.J = J₀ + d.patch s₀)
    (h0 : divert d.k J₀ = 0)
    (hc : IsCd 1 J₀) (hp : IsCd 1 (d.patch s₀))
    (hr : divert d.k (d.R (d.debt s₀)) = d.debt s₀) :
    d.leak s₀ + divert (d.target s₀) s₀.J = 0 := by
  have h : divert d.k s₀.J = -d.debt s₀ := by
    rw [hJ, (divert_linear _).add hc hp, h0, zero_add, patch, (divert_linear _).neg, hr]
  rwa [eq_neg_iff_add_eq_zero, debt, ← add_sub_assoc, add_sub_cancel] at h

variable {t : I} {x : XVar} {z : ZVar}

private theorem patch_eq (hx : d.alter n t x z = x) :
    (d.shoot n t x z).J = z.2.2 + d.patch (d.shoot n t x z) :=
  congrArg (z.2.2 + ·) (congrArg Prod.snd hx.symm)

private theorem fixed_row (hx : d.alter n t x z = x) (he : d.demand n t x z = d.sur n z)
    (i) (hs : s₀ = d.shoot n t x z)
    (hy : d.T i (d.target s₀)
      (d.play n i (d.target s₀) (z.1 i - d.tax s₀ i)) = z.1 i - d.tax s₀ i)
    (ho : d.off i (s₀.u i) = d.off i (x.1 i) + d.off i (d.play n i d.k (z.1 i))) :
    d.part s₀ i + swing i s₀.J + d.box.addCut d.d (d.target s₀) (d.c s₀ i) = 0 := by
  subst s₀
  refine paid_row (y := z.1 i) (patch_eq hx) ?_ ?_
  · have hu := congrFun (congrArg Prod.fst hx) i
    simp only [alter, playDiff, sub_eq_iff_eq_add] at hu
    rwa [hu] at hy
  · rw [demand, hx] at he
    have hl : -d.off i (x.1 i) = d.row n z i := congrFun (congrArg Prod.fst he) i
    rw [ho, add_left_comm, add_assoc (d.off i (x.1 i)), add_assoc]
    exact (congrArg (_ + ·) hl.symm).trans (add_neg_cancel _)

end Tape

namespace Joint

variable [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] [Gravity.API]
variable {t : Hy I} {x : Hy XVar} {z : Hy ZVar}
variable (h : Joint b n a) (hc : Tick ℓ n a t x z)
variable (he : Ev (a.alter n t x z = x ∧ a.demand n t x z = a.sur n z))
include h hc he

local notation "q" => a.shoot n t x z

private theorem row (i) :
    Ev (a.part q i + swing i (q).J + a.box.addCut a.d (a.target q) (a.c q i) = 0) := by
  have hy := (zG_iff.mp hc.z).1 i
  have ht := h.test hc
  have hu := h.plays i (ht.travels.stir true)
    (room_evValid.sub hy ((h.tax_slip ht i).each true)).mem
  filter_upwards [he, hu, (h.off_runs i).linear, ((xG_iff.mp hc.x).1 i).mem,
    ((h.play_runs i stir_refl).pass hy).mem] with _ he hu ho hx hy
  exact Tape.fixed_row he.1 he.2 _ rfl hu (ho.add hx hy)

private theorem div :
    Ev (a.leak q + divert (a.target q) (q).J = 0) := by
  have := h.five
  have ht := h.test hc
  have hj := (zG_iff.mp hc.z).2.2.room_loc.h4_isCd (k := 1) (by omega)
  have hp := ((h.patch_slip ht).h.each true).h4_isCd (k := 1) (by omega)
  filter_upwards [he, hj, hp, (h.seam ht.stage).solves, (h.debt_slip ht).mem true]
    with _ he hj hp hr hd
  exact Tape.paid_div (Tape.patch_eq he.1) (congrArg Prod.snd he.2.symm) hj hp (hr _ hd)

theorem recover : Ev (grav (a.target q) = 0) := by
  have ht := h.test hc
  have hs := ht.travels.stir true
  have := h.high
  have hj := (ht.J.h.each true).h4_isCd (k := 1) (by omega)
  filter_upwards [h.aux hs, h.law.zero hs, hj,
    eventually_all.mpr (fun i => h.part_cd ht i true),
    eventually_all.mpr (fun i => (h.command ht i).mem true),
    h.conserved ht true, h.div hc he, eventually_all.mpr (h.row hc he)]
    with _ ha hz hj hp hc hd hl heq
  rw [← Tape.part_sum _ _ h.paint]
  exact restore_echo ha hz.1 hp hj
    (fun i => (room_mem.mp (hc i)).1)
    (fun i => h4_isCd (k := 100) (by omega) (room_mem.mp (hc i)).2.2)
    (fun i => (room_mem.mp (hc i)).2.1) hd hl heq

end Joint

/-! ## Endpoint pinning -/

namespace Tape

private theorem target_zero {d : Tape} (t : I)
    (hk : ∀ i, d.play n i d.k 0 = 0) :
    d.target (d.shoot n t 0 0) = d.k + d.w t := by
  simp [target, shoot, hk]

private theorem still {d : Tape} {t : I} (hv : grav (d.k + d.w t) = 0)
    (hk : ∀ i, d.play n i d.k 0 = 0)
    (hg : ∀ i, d.play n i (d.k + d.w t) 0 = 0)
    (hp : ∀ i, d.penalty i (d.k + d.w t) 0 0 = 0)
    (ho : ∀ i, d.off i 0 = 0) :
    d.alter n t 0 0 = 0 ∧ d.demand n t 0 0 = 0 := by
  let s := d.shoot n t 0 0
  have ht : d.target s = d.k + d.w t := target_zero t hk
  have hu i : s.u i = 0 := by simp [s, shoot, hk]
  have hj : s.J = 0 := by simp [s, shoot]
  have hp' i : d.up s i = 0 := by rw [up, hu, (update_linear ..).zero]
  have hr : d.rest s = 0 := by rw [rest, ht, hv, hp', hp', add_zero, sub_zero]
  have hc i : paint i (d.rest s) = 0 := by rw [hr]; exact funext (fun _ => smul_zero _)
  have hb : d.patch s = 0 := by
    rw [patch, debt, hj, leak, part, hp', hc, add_zero, (divert_linear _).zero,
      (divert_linear _).zero, sub_zero, add_zero, map_zero, neg_zero]
  have hx : d.alter n t 0 0 = 0 := by
    refine Prod.ext (funext fun i => ?_) hb
    have hv : s.v i = 0 := rfl
    change d.playDiff n i (d.target s) 0 (d.tax s i) = 0
    rw [playDiff, tax, ht, hu, hv, hp, hc, hb, show swing i (0 : Fabric) = 0 by cases i <;> simp,
      add_zero, add_zero, sub_zero, hg, hk, sub_zero]
  refine ⟨hx, ?_⟩
  rw [demand, hx]
  refine Prod.ext (funext fun i => ?_) rfl
  change -d.off i 0 = 0
  rw [ho, neg_zero]

end Tape

private theorem Joint.pin [PriceAPI] (h : Joint b n a) (hg : Gentle b n a r)
    {t : Hy I} {x : Hy (I → XVar)} {z : Hy (I → ZVar)}
    (hj : Ev (Joined (X n) (Z n) (a.alter n) (a.demand n) (a.sur n) x z)) :
    Ev (grav (a.k + a.w t) = 0 →
      a.target (a.shoot n t (x t) (z t)) = a.k + a.w t) := by
  have hs : Stir b n a (a.k + a.w t) := by
    simp only [Stir, SmallMove, add_sub_cancel_left]
    exact ((hg.size t).bound.trans_rel hg.tiny).room_lower (Nat.le_succ _)
  have hm {g : Hy Fabric} (hs : Stir b n a g) : Ev (∀ i, a.play n i g 0 = 0) :=
    eventually_all.mpr fun i => (h.play_runs i hs).linear.mono (fun h => h.zero room_valid)
  have ho : Ev (∀ i, a.off i 0 = 0) :=
    eventually_all.mpr fun i => (h.off_runs i).linear.mono (fun h => h.zero room_valid)
  filter_upwards [hm hs, hm (g := a.k) stir_refl, ho, hj, h.law.zero hs] with _ hm hk ho hj hz hv
  have h := Tape.still hv hk hm hz.2 ho
  obtain ⟨hx, hz⟩ := hj.pinned t h.1 h.2
  rw [hx, hz, Tape.target_zero t hk]

/-! ## Putting the joint solve together -/

private theorem expand_aux (hp : Ev (0 < r)) (hr : r ≺₀[b] 1) :
    ∃ d : Hy ℝ, Ev (0 < d) ∧ d ≺₀[b] 1 ∧ r ≺₀[b] d := by
  have hnr : ¬ (1 ≲[b] r) := by
    rcases hr with h|h
    · obtain ⟨_, h, hp⟩ := (h.and hp).exists
      exact (hp.ne' h).elim
    exact h
  let d : Hy ℝ := Real.sqrt r
  have h : Ev (d * d = r) := hp.mono (fun h => Real.mul_self_sqrt h.le)
  have hd : d ≺₀[b] 1 := by
    right
    intro g
    have g2 := g.mul g
    simp only [one_mul] at g2
    exact hnr (g2.trans (.of_le (.of_forall (mul_self_nonneg _)) (h.mono Eq.le)))
  have hdd := GRel.mul_left hd (.refl d)
  simp only [one_mul] at hdd
  exact ⟨_, hp.mono (fun h => Real.sqrt_pos.mpr h), hd,
    GRel.pre (.of_le (hp.mono le_of_lt) (h.mono Eq.ge)) hdd⟩

theorem expand {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)} {x : Hy E}
    (hp : EvValid p) (hx : x ≺₀g[b, p] 1) (hr : r ≺₀[b] 1) (hpos : Ev (0 < r)) :
    ∃ d : Hy ℝ, Ev (0 < d) ∧ d ≺₀[b] 1 ∧ r ≲[b] d ∧ x ≺₀g[b, p] d := by
  unfold GBound at hx
  obtain ⟨c, h, hc⟩ := hx
  have h0 : Ev (0 ≤ c) := filter_all _ => (¡(hp.ev)).nonneg ¡h
  obtain ⟨d, hd, ht, hs⟩ := expand_aux
    (filter_all _ => add_pos_of_nonneg_of_pos ¡h0 ¡hpos) (GRel.add hc hr)
  exact ⟨d, hd, ht, GRel.bound (GRel.pre
    (.of_le (hpos.mono le_of_lt) (h0.mono fun h => le_add_of_nonneg_left h)) hs),
    (GBound.of_ball h).trans_rel (GRel.pre
      (.of_le h0 (hpos.mono fun h => le_add_of_nonneg_right h.le)) hs)⟩

-- The lift produces solutions of negligible size but not stated relative
-- to a particular radius. Enlarge the radius as needed to apply our tests;
-- for recovering exactness this needn't be uniform on the path.

private theorem Gentle.has_tick (hg : Gentle b n a r)
    {x : Hy XVar} {z : Hy ZVar} (hx : x ≺₀g[b, X (n+1)] 1)
    (hz : z ≺₀g[b, Z n] 1) (t : Hy I) :
    ∃ ℓ : Lens b, Tick ℓ n a t x z := by
  obtain ⟨d, hd, hd', hr, hx⟩ := expand xG_ev hx hg.tiny hg.positive
  obtain ⟨e, _, he, he', hz⟩ := expand zG_ev hz hd' hd
  exact ⟨⟨e, e, he⟩, hg.rest.trans (hr.trans he'), (hg.size t).trans (hr.trans he'),
    hx.bound.trans he', hz⟩

theorem Runs.trail {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Hy (Gauge E)} {q : Hy (Gauge F)} {L : Hy (E → F)} {x : Hy (I → E)}
    (h : Runs b p q L) (hp : EvValid p) (hq : EvValid q)
    (hx : Ev (Trail p x)) (hm : Ev (∀ t, p.mem (x t))) :
    Ev (Trail q (fun t => L (x t))) :=
  filter_all _ => fun t => (¡(h.linear)).tendsto ¡(hp.ev) ¡(hq.ev) ¡((h.op hp hq).mem)
    ((¡hx) t) ((¡hm) t)

open scoped Topology in
private theorem Joint.trail (h : Joint b n a) (hg : Gentle b n a r)
    {x : Hy (I → XVar)} {z : Hy (I → ZVar)}
    (hx : Ev (Trail (X n) x)) (hz : Ev (Trail (Z n) z)) (hm : Ev (∀ t, (Z n).mem (z t))) :
    Ev (Trail (h4 (n+2)) (fun t => a.target (a.shoot n t (x t) (z t)))) := by
  have hu (i) := ((h.play_runs i stir_refl).comp (run_y i)).trail zG_ev room_evValid hz hm
  filter_upwards [hx, hg.trail, eventually_all.mpr hu] with _ hx hw hu t
  let s := fun t => a.shoot n t (x t) (z t)
  let p : Gauge Fabric := h4 (n+2)
  have hp : p.Valid := loc_valid _
  have hc i : p.Tendsto (fun t => (s t).u i) (𝓝 t) ((s t).u i) := by
    refine Gauge.Tendsto.add (f := fun t => (x t).1 i) ?_ hp ?_
    · exact fun ε he => (hx t ε he).mono fun _ h => (h.1 i).2.2
    · exact fun ε he => (hu i t ε he).mono fun _ h => (room_mono (Nat.le_succ _) h).2.2
  have hw' : p.Tendsto a.w (𝓝 t) (a.w t) :=
    fun ε he => (hw t ε he).mono fun _ h => (room_mono (by omega : n+2 ≤ n+4) h).2.2
  exact (trail_const hp a.k t).add hp (hw'.add hp ((hc false).add hp (hc true)))

/-- Correction at a single station and single high regularity.
The resulting path passes through each already exact point of the input. -/
theorem Joint.correct [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] [Gravity.API]
    (h : Joint b n a) (hg : Gentle b n a r) :
    ∃ g : Hy (I → Fabric),
      Ev (Trail (h4 (n+2)) g) ∧
      (∀ t : Hy I, Stir b n a (g t)) ∧
      Ev (∀ t, grav (g t) = 0 ∧ (grav (a.k + a.w t) = 0 → g t = a.k + a.w t)) := by
  obtain ⟨x, z, hj, hx⟩ := (h.liftable hg).solve
  refine ⟨_, h.trail hg (hj.mono Joined.xc) (hj.mono Joined.zc)
    (ev_forall.mpr fun t => (hx t).2.mem), fun t => ?_, ev_forall.mpr fun t => ?_⟩
  · obtain ⟨_, hc⟩ := hg.has_tick (hx t).1 (hx t).2 t
    exact (h.test hc).travels.stir true
  · obtain ⟨_, hc⟩ := hg.has_tick (hx t).1 (hx t).2 t
    exact (h.recover hc (hj.mono fun h => h.fixed t)).and (h.pin hg hj)

end

/-!
# Supplying the mask and prices

The choice of gauge command has to move, but even so we need good regularity
of its coefficients. The preceding file `Masked` treats the splitting
formulas. Here we prove the estimates.
-/
section
open scoped VacuumCollapse.Extensions.Matrix

open House
open Cyl hiding cut
open Ultra Render Micro EAlg WJ Matrix Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut FDShortcut

attribute [local irreducible] GBound

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "JJ" => Jet1 (Jet1 G)

/-! ## Coefficients with echo -/

variable {b : Budget} {ℓ : Lens b} {p : Hy ℕ} {A : Hy (Set X)} {s t : ℕ}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Works.congr {L M : Hy ((X → E) → X → F)}
    (h : Works b p A s t L) (e : Ev (L = M)) :
    Works b p A s t M where
  runs := {
    linear := by
      filter_upwards [e, h.runs.linear] with _ e hl
      rwa [← e]
    bound := fun hu => (h.runs.bound hu).congr (e.mono fun e => congrFun e _)
  }
  commute := by
    filter_upwards [e, h.commute] with _ e hc
    rwa [← e]
  support := by
    filter_upwards [e, h.support] with _ e hc
    rwa [← e]

/-- Cloud of coefficients preserving echo. -/
structure EchoCloud (ℓ : Lens b) (p : Hy ℕ) (s : ℕ)
    (c : Hy (X → E)) (u : Hy (Bool → X → E)) : Prop where
  cloud : Cloud ℓ (h4 s) c u
  here : Ev (Echo p c)
  there (i : Bool) : Ev (Echo p (u i))

variable {c : Hy (X → E)} {u : Hy (Bool → X → E)}

namespace EchoCloud

theorem lower (h : EchoCloud ℓ p s c u) (ht : t ≤ s) : EchoCloud ℓ p t c u :=
  ⟨h.cloud.lower ht, h.here, h.there⟩

theorem const (hc : c ≲g[b, h4 s] 1) (he : Ev (Echo p c)) :
    EchoCloud ℓ p s c (fun _ => c) :=
  ⟨.const h4_ev hc, he, fun _ => he⟩

theorem cost (h : EchoCloud ℓ p s c u) (i) : u i ≲g[b, h4 s] 1 := by
  simpa only [sub_add_cancel] using h4_ev.add (h.cloud.link.tiny i).bound h.cloud.cost

theorem prod {d : Hy (X → F)} {v : Hy (Bool → X → F)}
    (h : EchoCloud ℓ p s c u) (g : EchoCloud ℓ p s d v) :
    EchoCloud ℓ p s (fun x => (c x, d x)) (fun i x => (u i x, v i x)) :=
  ⟨h.cloud.prod g.cloud, filter_all _ => fun x => Prod.ext ((¡(h.here)) x) ((¡(g.here)) x),
    fun i => filter_all _ => fun x => Prod.ext ((¡(h.there i)) x) ((¡(g.there i)) x)⟩

theorem clm (h : EchoCloud ℓ p s c u) (L : E →L[ℝ] F) :
    EchoCloud ℓ p s (fun x => L (c x)) (fun i x => L (u i x)) :=
  ⟨h.cloud.clm L, h.here.mono fun h x => congrArg L (h x),
    fun i => (h.there i).mono fun h x => congrArg L (h x)⟩

variable [DilationAPI] [FiniteDimensional ℝ E]

theorem jet (h : EchoCloud ℓ p (s+1) c u) (hs : 4 ≤ s) :
    EchoCloud ℓ p s (rj1 c) (fun i => rj1 (u i)) := by
  have we := (works_rj1 (E := E) (b := b) (p := p) (.of_forall .univ) hs).echo
  exact ⟨h.cloud.jet hs, filter_all _ => (¡we) _ ¡(h.here),
    fun i => filter_all _ => (¡we) _ ¡(h.there i)⟩

variable [TorBoxAPI] [FiniteDimensional ℝ F]

theorem mix {T : Hy (E → F)} (h : EchoCloud ℓ p s c u) (g : Steep b s T c) :
    EchoCloud ℓ p s (brew T c) (fun i => brew T (u i)) := by
  have he {v : Hy (X → E)} (hv : Ev (Echo p v)) : Ev (Echo p (brew T v)) := by
    filter_upwards [hv] with _ hv x
    by_cases hx : x = 0
    · rw [(dy_eq_zero _).mpr hx, hx]
    · rw [brew, puncture_eq _ ((dy_eq_zero _).not.mpr hx), puncture_eq _ hx, hv x]
  exact ⟨g.cloud h.cloud.link, he h.here, fun i => he (h.there i)⟩

variable {L : Hy (X → E →L[ℝ] F)} {M : Hy (Bool → X → E →L[ℝ] F)}

theorem times (h : EchoCloud ℓ p s L M) (hu : Link ℓ (room p A s) u) (hs : 4 ≤ s) :
    Link ℓ (room p A s) (fun i x => M i x (u i x)) :=
  (h.cloud.times hu.h hs (.id ..)).in_room_of_mem fun i =>
    ((works_coeff (h.cost i) (h.there i) hs).room.bound (hu.each i)).mem

theorem swipe (h : EchoCloud ℓ p s L M) (hu : Link ℓ (room p A s) u) (hs : 4 ≤ s) :
    Slip ℓ (room p A s) (fun i x => M i x (u i x) - L x (u i x)) :=
  ((h.times hu hs).sub ((works_coeff h.cloud.cost h.here hs).pair hu) room_evValid).up
    (h.cloud.swipe hu.h hs (.id ..))

theorem swipe' (h : EchoCloud ℓ p s L M) (hu : Link ℓ (room p A s) u)
    {v : Hy (Bool → X → E)} (hv : Slip ℓ (room p A s) (fun i => u i - v i))
    (hs : 4 ≤ s) :
    Slip ℓ (room p A s) (fun i x => M i x (u i x) - L x (v i x)) :=
  ((h.swipe hu hs).add ((works_coeff h.cloud.cost h.here hs).pair hv) room_evValid).congr
    fun _ => .of_forall (funext fun _ => by simp)

end EchoCloud

end

/-! ## Gauge fields and Lipschitz estimates -/

/-- Data to estimate the moving mask (d fixed, derivative slot from k,
metric value from g). Thus we price k one order higher. -/
structure Wrap (ℓ : Lens b) (p : Hy ℕ) (s : ℕ) (d : Hy VField) (k : Hy Fabric)
    (g : Hy (Bool → Fabric)) : Prop where
  base : Health b (s+1) k
  cost : d ≲g[b, h4 s] 1
  echo : Ev (Echo p d)
  stamp : EchoCloud ℓ p s k g

variable {d : Hy VField} {k : Hy Fabric} {g u : Hy (Bool → Fabric)}

namespace Wrap

theorem lower (h : Wrap ℓ p s d k g) (ht : t ≤ s) : Wrap ℓ p t d k g :=
  ⟨h.base.lower (by omega), h.cost.h4_lower ht, h.echo, h.stamp.lower ht⟩

theorem drift (h : Wrap ℓ p s d k g) : Drift ℓ s k g :=
  ⟨h.base.lower (Nat.le_succ _), h.stamp.cloud.link⟩

variable [WeatherAPI] [DilationAPI] [TorBoxAPI]

theorem roll (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) :
    EchoCloud ℓ p s (roller d k k) (fun i => roller d k (g i)) := by
  have hj := ((EchoCloud.const (ℓ := ℓ) h.base.cost h.stamp.here).jet hs).clm (.snd ..)
  have hz := (EchoCloud.const h.cost h.echo).prod (h.stamp.prod hj)
  have hc := hz.cloud.cost
  refine hz.mix (T := valve) ⟨hs, hc, fun x hx y hy => ?_⟩
  exact WeatherAPI.gaugeFiber_fderiv_all (hy.bound (hc.h4_eval hs x))
    (((h.base.sound hx).shift hy.snd.fst).up h.base.level)

theorem teeth (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) :
    EchoCloud ℓ p s (saw d k) (fun i => saw d (g i)) := by
  have h0 : EchoCloud ℓ p s (E := Jet1 X) 0 (fun _ => 0) :=
    .const .h4_zero (.of_forall fun _ => rfl)
  have hz := (EchoCloud.const (h4_dir s) (.of_forall (echo_dir p))).prod
    ((EchoCloud.const h.cost h.echo).prod (h.stamp.prod h0))
  have hc := hz.cloud.cost
  have ht : Steep b s chisel (fun x => (dir x, d x, k x, 0)) :=
    ⟨hs, hc, fun x hx _ hy => WeatherAPI.cutFiber_all (hy.bound (hc.h4_eval hs x))
      (((h.base.sound hx).shift hy.snd.snd.fst).up h.base.level)⟩
  exact (hz.mix ht.grad).clm shelf

theorem works_lin (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A)) :
    Works b p A (s+1) s (lin d k) := by
  simp only [← visor_here]
  have hr := h.roll hs
  exact (works_coeff hr.cloud.cost hr.here hs).comp (works_rj1 ha hs)

theorem works_cut (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A)) :
    Works b p A (s+1) s (cut d k) :=
  let ht := h.teeth hs
  ((works_coeff ht.cloud.cost ht.here hs).comp (works_rj1 ha hs)).congr
    (filter_all _ => (cut_eq d ¡(h.base.good)).symm)

theorem visor_link (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+1)) u) :
    Link ℓ (room p A s) (fun i => visor d k (g i) (u i)) :=
  (h.roll hs).times ((works_rj1 ha hs).pair hu) hs

theorem visor_slip (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+1)) u) :
    Slip ℓ (room p A s) (fun i => visor d k (g i) (u i) - visor d k k (u i)) :=
  (h.roll hs).swipe ((works_rj1 ha hs).pair hu) hs

theorem cut_slip (h : Wrap ℓ p s d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A))
    {v : Hy (Bool → VField)} (hv : Link ℓ (room p A (s+1)) v) :
    Slip ℓ (room p A s) (fun i => cut d (g i) (v i) - cut d k (v i)) :=
  ((h.teeth hs).swipe ((works_rj1 ha hs).pair hv) hs).congr fun i => by
    filter_upwards [h.base.good, (h.drift.at_i hs i).good] with _ hk hg
    rw [cut_eq d hk, cut_eq d hg]
    rfl

private theorem press_slip (h : Wrap ℓ p (s+1) d k g) (hs : 4 ≤ s)
    {w : Hy (Bool → X → JJ)} (hw : Link ℓ (room p A s) w) :
    Slip ℓ (room p A s) (fun i => press d k (g i) (w i) - press d k k (w i)) :=
  let hr := ((h.roll (by omega)).jet hs).clm spool
  ((h.lower (Nat.le_succ _)).teeth hs).swipe' (hr.times hw hs) (hr.swipe hw hs) hs

theorem trim_slip (h : Wrap ℓ p (s+1) d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+1)) u) :
    Slip ℓ (room p A s) (fun i => trim d k (g i) (u i) - trim d k k (u i)) :=
  let hj := (works_rj1 ha hs).pair hu
  let hc := (EchoCloud.const (ℓ := ℓ) (h4_dir s) (.of_forall (echo_dir p))).clm curl
  h.press_slip hs (((works_clm stock).pair hj).add (hc.times hj hs) room_evValid)

theorem nose_slip (h : Wrap ℓ p (s+1) d k g) (hs : 4 ≤ s) (ha : Ev (Boundary A))
    (hu : Link ℓ (room p A (s+2)) u) :
    Slip ℓ (room p A s) (fun i => nose (g i) (u i) - nose k (u i)) :=
  (h.press_slip hs ((works_clm tailSlot).pair ((works_rj2 ha hs).pair hu))).congr fun i => by
    filter_upwards [h.base.good, (h.drift.at_i (by omega) i).good] with _ hk hg
    exact congrArg₂ (· - ·)
      (funext fun _ => nose_eq d k (det_ne_of_good hg) _)
      (funext fun _ => nose_eq d k (det_ne_of_good hk) _)

theorem principal_slip [Gravity.UltraAPI] (h : Wrap ℓ p (s+1) d k g) (hs : 4 ≤ s)
    (ha : Ev (Boundary A)) (hu : Link ℓ (room p A (s+2)) u) :
    Slip ℓ (room p A s) (fun i => bandPrin (g i) (u i) - bandPrin k (u i)) :=
  let he := (h.drift.lower (Nat.le_succ _)).swipe_room hs h.stamp.here h.stamp.there ha hu
  (he.add (h.nose_slip hs ha hu) room_evValid).congr
    fun _ => .of_forall (sub_add_sub_comm ..)

end Wrap

/-! ## The penalty -/

namespace Tape

variable (a : Tape)

def rim (i : Bool) (g u : Fabric) := a.T i g u - bandPrin g u

private theorem cut_add {d : VField} {g : Fabric} (hg : Good g)
    {c v : VField} (hc : IsCd 1 c) (hv : IsCd 1 v) :
    cut d g (c + v) = cut d g c + cut d g v := by
  funext x
  simp only [cut_eq d hg, rj1_linear.add hc hv, Pi.add_apply, map_add]

theorem penalty_eq (i : Bool) (hm : a.mask = visor a.d a.k)
    {g u : Fabric} {v : VField} (hg : Good g) (hk : Good a.k)
    (hr : IsCd 1 (roller a.d a.k g)) (hr' : IsCd 1 (roller a.d a.k a.k))
    (hc : IsCd 1 (visor a.d a.k g u)) (hv : IsCd 1 v) (hu : IsCd 2 u) :
    a.penalty i g u v =
      (trim a.d a.k g u - trim a.d a.k a.k u) +
      (cut a.d g v - cut a.d a.k v) +
      a.box.act (visor a.d a.k g u - visor a.d a.k a.k u) -
      (a.rim i g u - a.rim i a.k u) := by
  rw [penalty, update, command, hm, off, col, House.Box.addBand,
    House.Box.addCut, House.Box.addCut, House.Box.addCut,
    cut_add hg hc hv, map_add, map_sub, ← visor_here,
    split_cut hg hr hu, split_cut hk hr' hu, rim, rim, bandPrin_eq, bandPrin_eq]
  abel

end Tape

namespace Front

variable {n j : ℕ} {a : Hy Tape} (h : Front b n a) {i : Bool}
include h

local notation "W" => a.slot i

theorem wrap (hg : Travels ℓ n j a g) :
    Wrap ℓ a.p (j+2) a.d a.k g :=
  ⟨h.price.health _, h.price.cost _, h.price.echo_d,
    ⟨(h.drift hg).cloud, h.price.echo, fun r => h.echo (hg.stir r)⟩⟩

theorem stir_good {g : Hy Fabric} (hg : Stir b n a g) : Ev (Good g) :=
  ((h.price.health (n+3)).shift (by have := h.five; omega)
    (room_gbound.mp hg).2.2).good

private theorem rim_sub {g u v : Hy Fabric} (hg : Stir b n a g)
    (hu : Ev ((W (n+3)).mem u)) (hv : Ev ((W (n+3)).mem v)) :
    Ev (a.rim i g (u-v) = a.rim i g u - a.rim i g v) := by
  have hn : 2+3 ≤ n+3 := by have := h.five; omega
  filter_upwards [h.stir_good hg, (h.writes i).linear hg, hu, hv] with _ hg hl hu hv
  rw [Tape.rim, hl.sub room_valid hu hv,
    bandPrin_sub hg (h4_isCd hn (room_mem.mp hu).2.2)
      (h4_isCd hn (room_mem.mp hv).2.2),
    sub_sub_sub_comm]
  rfl

/-- The lower-order change allowed in the writing head slips on link inputs. -/
theorem rim_slip (hj : j = n ∨ j = n+1) (hg : Travels ℓ n j a g)
    (hm : ∀ r, Ev ((W (n+3)).mem (u r))) (hu : Link ℓ (W (j+2)) u) :
    Slip ℓ (W (j+1)) (fun r => a.rim i (g r) (u r) - a.rim i a.k (u r)) := by
  have hj' : j+1 = n+1 ∨ j+1 = n+1+1 := by omega
  refine ⟨fun r => ((h.writes i).lower hj' (hg.stir r) stir_refl (hg.link.each r)
    (hm r) (hu.each r)).trans_rel (ℓ.gain _), ?_⟩
  have hz := (h.writes i).lower hj' (hg.stir true) stir_refl (hg.link.each true)
    (filter_all _ => room_valid.sub_mem ¡(hm true) ¡(hm false)) hu.jump
  have hjump := hg.link.jump
  simp only [sub_sub_sub_cancel_right] at hjump
  have hz' := (h.writes i).lower hj' (hg.stir true) (hg.stir false) hjump (hm false)
    (hu.each false)
  have hz' := hz'.trans (s := ℓ.r * ℓ.a) (.of_abs_le (.of_forall (by intro; rw [mul_comm])))
  refine ((room_evValid.add hz hz').trans_rel (ℓ.gain _)).congr ?_
  filter_upwards [h.rim_sub (hg.stir true) (hm true) (hm false),
    h.rim_sub stir_refl (hm true) (hm false)] with _ h k
  change a.rim i _ _ - a.rim i _ _ + (a.rim i _ _ - a.rim i _ _) = _
  rw [h, k]
  abel

variable [PriceAPI]

private theorem mask_zero {g : Hy Fabric} (hg : Stir b n a g) (hm : Ev (a.mask = visor a.d a.k)) :
    Ev (a.box.addCut a.d g 0 = 0 ∧ ∀ r, a.penalty r g 0 0 = 0) := by
  have hz : Ev (a.box.addCut a.d g 0 = 0) := by
    filter_upwards [h.stir_good hg] with _ hg
    rw [House.Box.addCut, map_zero, add_zero]
    funext x
    simp [cut_eq _ hg, rj1_linear.zero]
  refine hz.and (eventually_all.mpr fun r => ?_)
  filter_upwards [hz, hm, h.T_zero r hg, (h.off_runs r).linear, (h.col_runs r).linear]
    with _ hz hm ht ho hc
  have hm0 : visor a.d a.k g 0 = 0 := by funext x; simp [visor, rj1_linear.zero]
  rw [Tape.penalty, Tape.command, hm, hm0, (update_linear ..).zero, ht, ho.zero room_valid,
    hc.zero room_valid]
  simp [hz]

variable [WeatherAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI]

theorem masked (hm : Ev (a.mask = visor a.d a.k)) : MaskLaw b n a where
  zero hg := h.mask_zero hg hm
  tax {ℓ i j g u v} hj hg hs hu hv := by
    have hn := h.five
    have hj' : 4 ≤ j+1 := by omega
    have w := h.wrap hg
    have w' := w.lower (Nat.le_succ _)
    have hc := w'.visor_link hj' (wing_ev i) hu
    constructor
    · have hd := h.rim_slip hj hg hs hu
      have ht := w.trim_slip hj' (wing_ev i) hu
      have hv' := w'.cut_slip hj' (wing_ev i) hv
      have he := (h.amp.run (t := j+1) i hj').pair (w'.visor_slip hj' (wing_ev i) hu)
      refine (((ht.add hv' room_evValid).add he room_evValid).sub hd room_evValid).congr
        fun r => ?_
      have hr := w.roll (by omega)
      exact filter_all _ => (Tape.penalty_eq a i ¡hm ¡(h.stir_good (hg.stir r)) ¡(h.price.good)
        ¡((hr.cost r).h4_isCd (k := 1) (by omega))
        ¡(hr.cloud.cost.h4_isCd (k := 1) (by omega))
        ¡((hc.h.each r).h4_isCd (k := 1) (by omega))
        ¡((hv.h.each r).h4_isCd (k := 1) (by omega))
        ¡((hu.h.each r).h4_isCd (k := 2) (by omega))).symm
    · exact (hc.add (hv.room_lower (Nat.le_succ _)) room_evValid).congr fun _ =>
        hm.mono fun hm => by rw [Tape.command, hm]
  change_T {ℓ i g u} hg hu := by
    have hd := h.rim_slip (.inl rfl) hg hu.mem (hu.room_lower (Nat.le_succ _))
    have hp := (h.wrap hg).principal_slip (by have := h.five; omega) (wing_ev i) hu
    refine (hd.add hp room_evValid).congr fun _ => .of_forall ?_
    intro
    rw [Tape.rim, Tape.rim, sub_sub_sub_comm, sub_add_cancel]

end Front

/-! ## Station price list -/

theorem film_health {D : Desk} {k : Hy Fabric} (hf : D.Film b k) (s : ℕ) : Health b s k where
  level := hf.level
  cost := (hf.cost s).cd_loc
  sound hx y hy := hf.sound _ hx y (hy.imp id (mt fun h => h.mono hf.level))

theorem film_price [WeatherAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI]
    {D : Desk} {k : Hy Fabric} (hf : D.Film b k)
    (he : Ev (Echo p k)) (hd : Ev (Echo p D.d)) :
    Price b p D.d k := by
  let ℓ : Lens b := ⟨0, 0, .inl (.of_forall rfl)⟩
  have w (s) : Wrap ℓ p s D.d k (fun _ => k) :=
    ⟨film_health hf _, (hf.d _).cd_loc, hd, .const (film_health hf s).cost he⟩
  exact {
    health := film_health hf
    cost := fun s => (w s).cost
    echo := he
    echo_d := hd
    lin := (w _).works_lin
    cut := (w _).works_cut
    gravLin := fun hs => (film_health hf _).works_gravLin hs he
    divert := fun hs => (film_health hf _).works_divert hs he
  }

end

/-!
# Finishing the correction

Delivery of the correction interface for PRS. Correct a segment through
one high level by the joint split solve. This already gives exact solutions
there, since we can recover constraints at that regularity. Diagonalize to
get negligible agreement through all ordinary orders. The solver preserves
already exact inputs; hence both existence and path connectivity.
-/
section

open Render Cyl Micro House Function Set Filter
open Ultra hiding Box
open scoped Topology FastInstances Render.ModuleShortcut FDShortcut

attribute [local irreducible] GBound

local notation "I" => unitInterval

private def line (x y : Fabric) (t : I) : Fabric :=
  x + (t : ℝ) • (y - x)

private theorem delta (x y : Fabric) (t u : I) :
    line x y t - line x y u = ((t : ℝ) - u) • (y - x) := by
  rw [line, line, add_sub_add_left_eq_sub, sub_smul]

private theorem trail_line {p : Gauge Fabric} {x y : Fabric} (hp : p.Valid) (h : p.mem (y - x)) :
    Trail p (line x y) := by
  obtain ⟨r, h⟩ := h
  intro t ε he
  have hs : Tendsto (fun u : I => |(u : ℝ) - t| * r) (𝓝 t) (𝓝 0) := by
    simpa using (((continuous_subtype_val.tendsto t).sub_const (t : ℝ)).abs.mul_const r)
  filter_upwards [hs.eventually (ge_mem_nhds he)] with u hu
  rw [delta]
  exact hp.mono (hp.smul _ h) hu

private theorem start (b : Budget) : ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≺₀[b] 1 := by
  obtain ⟨C, hp, hc⟩ := b.proper'
  refine ⟨C⁻¹, hp.mono inv_pos.mpr, Or.inr (fun h => hc (b.bound_one.mp ?_))⟩
  have h' := h.mul (.refl C)
  simp only [one_mul] at h'
  exact h'.trans (.of_abs_le (hp.mono fun hp => by rw [inv_mul_cancel₀ hp.ne']))

private theorem gentle {b : Budget} {n : ℕ} {a : Hy Tape} {x y : Hy Fabric}
    (hx : x ≺₀g[b, room a.p univ (n+4)] 1) (hy : y ≺₀g[b, room a.p univ (n+4)] 1)
    (hk : grav a.k ≺₀g[b, h4 (n+2)] 1) (hw : Ev (a.w = line x y)) :
    ∃ r, Gentle b n a r := by
  have hs := room_evValid.sub hy hx
  obtain ⟨_, hp, ht⟩ := start b
  obtain ⟨_, hp, ht, -, hk⟩ := expand (loc_evValid _) hk ht hp
  obtain ⟨_, hp, ht, h1, hx⟩ := expand room_evValid hx ht hp
  obtain ⟨_, hp, ht, h2, hs'⟩ := expand room_evValid hs ht hp
  refine ⟨_, hp, ht, hk.trans (h1.trans h2), fun t => ?_, ?_, ?_⟩
  · have h : Subtype.val t ≲[b] 1 :=
      .of_le (.of_forall (unitInterval.nonneg t)) (.of_forall (unitInterval.le_one t))
    have hz := room_evValid.smul h hs'
    simp only [one_mul] at hz
    exact (room_evValid.add (hx.trans h2) hz).congr (hw.mono fun e => by rw [e]; rfl)
  · intro t u d hd
    have h : (t : ℝ) - u ≲[b] d :=
      Budget.Bound.trans (.of_abs_le (.of_forall (by intro; rw [abs_dist]; exact le_rfl))) hd
    have hz := room_evValid.smul h hs
    simp only [mul_one] at hz
    exact hz.congr (hw.mono fun e => by rw [e, delta])
  · filter_upwards [hw, hs.mem] with _ hw hs
    rw [hw]
    exact trail_line room_valid hs

private theorem trail_cd {n j : ℕ} (hj : j+3 ≤ n) {g : I → Fabric}
    (h : Trail (h4 n) g) : Trail (cdGauge j) g := by
  have hj' : (j : ℝ) + (↑(4 : ℕ) : ℝ) / 2 < n :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hj)
  obtain ⟨C, hp, hb⟩ := loc_cd_bound (E := EAlg.Ten ℝ) hj'
  intro t ε he
  filter_upwards [h t (ε/C) (div_pos he hp)] with u hu
  simpa only [mul_div_cancel₀ _ hp.ne'] using! hb hu

namespace Ready

variable {D : Desk} {k : Hy Fabric} {R : Bool → Hy (V 4 → ℝ)} {B : Hy Box}
variable (h : Ready D k R B)

local notation "b" => Budget.poly 0 D.K

private def Close (K : Hy ℝ) (p : Hy ℕ) (x : Hy Fabric) :=
  CdNegl K x ∧ Ev (Echo p x)

private theorem Close.room {K : Hy ℝ} {p : Hy ℕ} {x : Hy Fabric} (h : Close K p x) (m : ℕ) :
    x ≺₀g[Budget.poly 0 K, room p univ m] 1 :=
  room_gbound.mpr ⟨h.2, .of_forall fun _ => trivial, (h.1 m).cd_loc⟩

include h

omit h in
private theorem center : CdNegl D.K (k-k) := by
  simp only [sub_self]
  exact fun j => (cdGauge_valid j).evValid.zero

private theorem echo {n : ℕ} {g : Hy Fabric} (hg : SmallMove b D.p k n g) :
    Ev (Echo D.p g) :=
  echo_move h.gust.echo hg

private theorem close {A : Hy Fabric} (ha : NearVac D.K D.p k A) : Close D.K D.p (A-k) :=
  ⟨ha.close, filter_all _ => fun x => congrArg₂ (· - ·) ((¡(ha.echo)) x) ((¡(h.gust.echo)) x)⟩

variable [WeatherAPI]

private theorem aux_move {n : ℕ} (hn : 1000000000 ≤ n) {g : Hy Fabric}
    (hg : SmallMove b D.p k (n+3) g) : Ev (Brick.Safe D.p D.d g B) := by
  have hd := (room_gbound.mp hg).2.2
  apply h.aux (h.raw.report.gustLow_transfer h.cover h.gust.toGustLow (h.echo hg)
    ((hd.h4_cd (by omega)).little_mono (Budget.subpow_le_poly _ _)))
  have hm := (loc_evValid _).add hd.bound (h.gust.poly (n+3)).cd_loc
  simp only [sub_add_cancel] at hm
  exact hm.h4_isCd (k := 500000) (by omega)

variable [Brick.Sense]

private theorem amp' : Amp b D.p B :=
  amp h.raw.p_std h.std h.playing (h.raw.report.gust h.gust).level

variable [PriceAPI] [DilationAPI] [TorBoxAPI] [Gravity.API]

private theorem intrinsic {A : Hy Fabric} (ha : NearVac D.K D.p k A) :
    Ev (Intrinsic 2 D.p A) := by
  have hg := h.raw.report.gust_transfer h.cover h.gust ha.echo ha.close
  have hp := PriceAPI.gust h.raw hg
  exact (h.prism ha.close hg).intrinsic hp h.amp'
    (h.aux hg.toGustLow ((hp.health (500000+3)).cost.h4_isCd le_rfl))
    ha.vacuum getPaint (h.raw.two_le_p.mono fun h => lt_of_lt_of_le (by decide) h) _

variable [Gravity.UltraAPI]

private def mark (p : ℕ) (k x y : Fabric) (g : I → Fabric) :=
  ∀ t, Echo p (g t) ∧ grav (g t) = 0 ∧
    (grav (k + line x y t) = 0 → g t = k + line x y t)

private theorem run {n : ℕ} (hn : 1000000000 ≤ n)
    {x y : Hy Fabric} (hx : Close D.K D.p x) (hy : Close D.K D.p y) :
    ∃ g : Hy (I → Fabric), Ev (mark D.p k x y g) ∧ Ev (Trail (h4 (n+2)) g) ∧
      ∀ t : Hy I, g t - k ≺₀g[b, h4 (n+3)] 1 := by
  obtain ⟨U, hu⟩ := h.scribe false (n+1) (by omega)
  obtain ⟨V, hv⟩ := h.scribe true (n+1) (by omega)
  obtain ⟨L, hL⟩ := h.seas (n+1)
  let a : Hy Tape :=
    ⟨D.p, D.d, k, B, visor D.d k, (fun i => if i then V else U), L, line x y⟩
  have hf : Front b n a :=
    ⟨hn, PriceAPI.gust h.raw h.gust, h.amp', fun | false => hu | true => hv⟩
  have hj : Joint b n a :=
    ⟨hf, hf.masked (.of_forall rfl), getPaint,
      fun hj => hL _ (by omega) (by omega),
      h.prism center h.gust, h.aux_move hn⟩
  obtain ⟨_, hr⟩ := gentle (a := a) (n := n)
    (hx.room _) (hy.room _) (h.residual _).cd_loc (.of_forall rfl)
  obtain ⟨g, ht, hg, he⟩ := hj.correct hr
  exact ⟨g, ev_forall.mpr fun t => (h.echo (hg t)).and (he.mono fun he => he t),
    ht, fun t => (room_gbound.mp (hg t)).2.2⟩

private def checkAt (K : ℝ) (k : Fabric) (j m : ℕ) (g : I → Fabric) : Prop :=
  Trail (cdGauge j) g ∧ ∀ t, cdGauge j (g t - k) (K ^ (-(m : ℝ)))

/-- Diagonalize: exactness plus a countable list of continuity
and accuracy conditions. Each finite prefix is within reach of a
single high order `n`. -/
private theorem through {x y : Hy Fabric} (hx : Close D.K D.p x) (hy : Close D.K D.p y) :
    ∃ g : Hy (I → Fabric), Ev (mark D.p k x y g) ∧
      (∀ t : Hy I, NearVac D.K D.p k (g t)) ∧ ∀ j : ℕ, Ev (Trail (cdGauge j) g) := by
  let q : Hy (ℕ → (I → Fabric) → Prop) := fun s g =>
    mark D.p k x y g ∧ ∀ j ≤ s, ∀ m ≤ s, checkAt D.K k j m g
  have hk := h.raw.huge.of_level (Nat.zero_le _)
  have hq (l : ℕ) : Ev (∃ g, ∀ s ≤ l, q s g) := by
    let n := l + 1000000000
    obtain ⟨g, he, hc, hg⟩ := h.run (n := n) (by omega) hx hy
    refine ev_exists.mpr ⟨g, (eventually_all_finite (finite_Iic l)).mpr fun s hs => he.and ?_⟩
    change s ≤ l at hs
    refine (eventually_all_finite (finite_Iic s)).mpr fun j hj =>
      (eventually_all_finite (finite_Iic s)).mpr fun m _ => ?_
    change j ≤ s at hj
    exact (hc.mono (trail_cd (by omega))).and (ev_forall.mpr fun t =>
      (Brick.negl_iff hk (cdGauge_valid j)).mp ((hg t).h4_cd (by omega)) m)
  obtain ⟨g, hg⟩ := sat q hq
  have he := (hg 0).mono And.left
  have hu (j m : ℕ) : Ev (checkAt D.K k j m g) :=
    (hg (max j m)).mono fun h => h.2 j (le_max_left ..) m (le_max_right ..)
  exact ⟨g, he,
    fun t => ⟨fun j => (Brick.negl_iff hk (cdGauge_valid j)).mpr fun m =>
      (hu j m).mono fun h => h.2 t, he.mono fun h => (h t).1, he.mono fun h => (h t).2.1⟩,
    fun j => (hu j 0).mono And.left⟩

private theorem deliver : Safe D.K D.p k where
  exists_near := by
    have hz : Close D.K D.p (k-k) :=
      ⟨center, by simp only [sub_self]; exact .of_forall fun _ => rfl⟩
    obtain ⟨g, -, h, -⟩ := h.through hz hz
    exact ⟨g 0, h 0⟩
  join A C ha hc := by
    obtain ⟨g, he, hg, ht⟩ := h.through (h.close ha) (h.close hc)
    refine ⟨g, ?_, hg, ht⟩
    filter_upwards [he, ha.vacuum, hc.vacuum] with _ he ha hc
    have h0 := (he 0).2.2
    have h1 := (he 1).2.2
    simp [line] at h0 h1
    exact ⟨h0 ha, h1 hc⟩
  intrinsic _ := h.intrinsic

end Ready

/-! ## Delivery -/

public theorem makePrice [WeatherAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI] :
    PriceAPI where
  gust hr _ _ hg := film_price (hr.report.gust hg) hg.echo hr.echo_d
  wing i := boundary_zone i _

public theorem makeCore [WeatherAPI] [DilationAPI] [TorBoxAPI] [Gravity.UltraAPI]
    [Gravity.API] [PriceAPI] [Brick.Sense] :
    CoreAPI where
  safe h := h.deliver

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance]
  SmoothBranching.PRS.Outward.Exact.makePrice SmoothBranching.PRS.Outward.Exact.makeCore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
