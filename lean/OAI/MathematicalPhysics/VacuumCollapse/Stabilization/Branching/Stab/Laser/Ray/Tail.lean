module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Rays in comoving coordinates

Along an incoming lane (a fundamental ray, not one of its echoes)
we can use either

* label coordinates `(t,s,a)`, where `(s,a)` is the lane label,
* comoving coordinates `(t,z)` (Eulerian to aligned by the slots,
  then unroll; **not** exact optical coordinates).

Here `t` is station time. As `t → -∞`, the map `A` from label to comoving
agrees to high accuracy with a *page* chart: `z = σ(s,a)` (the limiting
comoving position). We use both directions, e.g. to transfer leading
profiles in lane coordinates to prescribed incoming data on the tape.

See `Tail` and `Trip`, including error estimates through all standard jets.

Cf. [V] H5, K.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set SmoothBranching.Ultra Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {n : ℕ} {θ : Turf}

section
variable (τ : Take θ)

/-- Eulerian to comoving. -/
def unwind : V 4 → V 4 :=
  τ.rates.unroll 0 ∘ Frame.unchart (fun t => (τ.slots t).frame)

def rewind : V 4 → V 4 :=
  Frame.chart (fun t => (τ.slots t).frame) ∘ τ.rates.roll 0

end

namespace Fleet
open SmoothBranching.Stab.Laser.Ray.Fleet

section
variable (f : Fleet n) (τ : Take θ) (i : Fin n)

/-- A slightly larger ball of labels, for the limit chart. -/
def tags : Set Label := {l | f.size l < 17}

def σ (l : Label) : V 3 :=
  (Frame.label f.g τ.rates (fun t => (τ.slots t).frame)
    (f.sky i l).t (f.sky i l).phase).1

def page : Set (V 3) := f.σ τ i '' f.tags

def ofPage (z : V 3) : Label :=
  Classical.epsilon fun l => l ∈ f.tags ∧ f.σ τ i l = z

/-- Label to comoving. -/
def A : V 4 → V 4 := unwind τ ∘ f.map i

/-- Comoving to label, through the *fleet* chart (no node index). -/
def B : V 4 → V 4 := f.inv ∘ rewind τ

def A₀ (y : V 4) : V 4 := tx (y 0) (f.σ τ i (Label.unpack y))

def B₀ (z : V 4) : V 4 := (f.ofPage τ i (sp z)).pack (z 0)

/-- Reading on a fundamental lane in three coordinate systems.
All formulas are for past tails (infinitesimal d). -/
structure Trip (i : Hy (Fin n)) (y x z : Hy (V 4)) : Prop where
  tiny : τ.rates.d 0 (y 0) ≺ 1
  on_ : Ev (f.On i .back (Label.unpack y) x)
  time : Ev (x 0 = y 0 ∧ z 0 = y 0)
  unwind : Ev (unwind τ x = z)
  rewind : Ev (rewind τ z = x)
  map : Ev (f.map i y = x)
  inv : Ev (f.inv x = y)
  through : Ev (sp z ∈ f.page τ i)
  -- error estimates at respective points
  jet_A : AllJetAt .base 1 (sp ∘ f.A τ i) y
  jet_B : AllJetAt .base 1 (sp ∘ f.B τ) z
  err_A : AllJetAt .base ((τ.rates.d 0 (y 0)) ^ (0.4 * θ.α))
    (f.A τ i - f.A₀ τ i) y
  err_B : AllJetAt .base ((τ.rates.d 0 (z 0)) ^ (0.4 * θ.α))
    (f.B τ - f.B₀ τ i) z
  -- transversality of the phase to the longitudinal direction
  pos : Ev (0 < pd 1 (f.B τ) z 1)
  lower : 1 ≲ pd 1 (f.B τ) z 1
  -- scale comparison near the red ray
  rho : τ.view.ρ x ≲ τ.rates.d 0 (x 0)
  scale : τ.rates.d 0 (x 0) ≲ τ.view.ρ x

/-- Page geometry for a node. -/
structure Paged (C : ℝ) : Prop where
  isOpen : IsOpen (f.page τ i)
  box : closure (f.page τ i) ⊆ Page.box C
  angle {z} (hz : z ∈ f.page τ i) : sp z ≠ 0
  ratio {z} (hz : z ∈ f.page τ i) :
    |z 0| ≤ (C - 10) * τ.rates.rho (sp z)
  σ_cd {l} (hl : l ∈ f.tags) : ContDiffAt ℝ ∞ (f.σ τ i) l
  ofPage_cd {z} (hz : z ∈ f.page τ i) : ContDiffAt ℝ ∞ (f.ofPage τ i) z
  bij : BijOn (f.σ τ i) f.tags (f.page τ i)
  wav {l} (hl : l ∈ f.tags) :
    Frame.Label f.g τ.rates (fun t => (τ.slots t).frame) (f.sky i l).t (f.sky i l).phase
      (f.σ τ i l, grad (fun z => (f.ofPage τ i z).1) (f.σ τ i l))
  vertical {z} (hz : z ∈ f.page τ i) : 0 < (pd 0 (f.ofPage τ i) z).1

/-- Tail chart properties. In addition to the `Trip` estimates:
a fundamental ray gets close to the red curve only in the far past;
the comoving pages are disjoint modulo their dilations by periods;
and actual lane coverage when reading on a slightly smaller page. -/
structure Tail (C : ℝ) : Prop where
  cost : 10 < C
  paged (i : Fin n) : f.Paged τ i C
  unique {i j : Fin n} {z} (k : ℤ) :
    z ∈ f.page τ i → τ.rates.dil (k * f.P) * z ∈ f.page τ j → k = 0 ∧ i = j
  tiny_iff {i : Hy (Fin n)} {h : Hy Half} {l : Hy Label} {x : Hy (V 4)}
      (hx : Ev (f.On i h l x)) :
    ‖τ.view.coord x‖ ≺ 1 ↔ τ.rates.d 0 (x 0) ≺ 1
  back {i : Hy (Fin n)} {h : Hy Half} {l : Hy Label} {x : Hy (V 4)}
      (hx : Ev (f.On i h l x)) (hd : τ.rates.d 0 (x 0) ≺ 1) :
    Ev (h = .back) ∧ f.Trip τ i (f.inv x) x (unwind τ x)
  forward (i : Hy (Fin n)) {y : Hy (V 4)} (hy : Ev (Label.unpack y ∈ f.labels))
      (hd : τ.rates.d 0 (y 0) ≺ 1) :
    f.Trip τ i y (f.map i y) (f.A τ i y)
  read {i : Hy (Fin n)} {z : Hy (V 4)}
      (hz : Ev (sp z ∈ f.page τ i)) (small : Ev (f.size (f.ofPage τ i (sp z)) ≤ 15))
      (hd : τ.rates.d 0 (z 0) ≺ 1) :
    f.Trip τ i (f.B τ z) (rewind τ z) z

end

variable {f : Fleet n} {τ : Take θ} {i : Fin n} {z : V 3} {l : Label} {C : ℝ}

lemma tags_of (hl : l ∈ f.labels) : l ∈ f.tags :=
  (show f.size l < 16 from hl).trans (by norm_num)

lemma σ_page (hl : l ∈ f.tags) : f.σ τ i l ∈ f.page τ i :=
  mem_image_of_mem _ hl

lemma ofPage_spec (hz : z ∈ f.page τ i) :
    f.ofPage τ i z ∈ f.tags ∧ f.σ τ i (f.ofPage τ i z) = z :=
  Classical.epsilon_spec hz

lemma Paged.ofPage_σ (P : f.Paged τ i C) (hl : l ∈ f.tags) :
    f.ofPage τ i (f.σ τ i l) = l := by
  obtain ⟨h, h'⟩ := ofPage_spec (σ_page (τ := τ) (i := i) hl)
  exact P.bij.injOn h hl h'

section Times

variable (f : Fleet n) (τ : Take θ) (i : Fin n)

@[simp] lemma A_time (y) : f.A τ i y 0 = y 0 := by
  change f.map i y 0 = _
  exact place_time ..

@[simp] lemma B_time (z) : f.B τ z 0 = z 0 := rfl
@[simp] lemma A₀_time (y) : f.A₀ τ i y 0 = y 0 := rfl
@[simp] lemma B₀_time (z) : f.B₀ τ i z 0 = z 0 := rfl

end Times

section Trip
variable {i : Hy (Fin n)} {x y z : Hy (V 4)}

lemma Trip.A_eq (t : f.Trip τ i y x z) : Ev (f.A τ i y = z) := by
  filter_upwards [t.unwind, t.map] with _ h h'
  rw [A, Function.comp_apply, h', h]

lemma Trip.B_eq (t : f.Trip τ i y x z) : Ev (f.B τ z = y) := by
  filter_upwards [t.rewind, t.inv] with _ h h'
  rw [B, Function.comp_apply, h, h']

lemma Trip.labels (t : f.Trip τ i y x z) :
    Ev (Label.unpack y ∈ f.labels) :=
  t.on_.mono fun h => h.small

end Trip

end Fleet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
