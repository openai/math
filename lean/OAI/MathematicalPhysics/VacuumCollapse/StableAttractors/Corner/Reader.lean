module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Plate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.DiagonalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Dilation

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ER.PolyRel.Tactic

/-!
# Passing conditions through the pencil

The coil pencil and all its equations are polynomial in **scaled**
derivatives, if we also multiply the restored (inner) equation by
`p`. `Pass.read` reduces a property not just through the algebraic
equation formulas (via `PolyRel`), but through the whole computation:
it suffices that

* the fixed auxiliary fields (`Atom`) have the property;
* the property is closed under addition and multiplication,
  conormal derivatives (`vec`) and circle derivative (`angDer`);
* the coil fields have the property. For background fields on the
  inner face this is **after** taking spatial Taylor series.

These properties can also be relations, between faces or solutions
for instance; we use families for this. Here:

* polyhomogeneity (both versions, see `Expansion`);
* matching on rectangles of indices (the key crossing calculation);
* locality: equality on open sets; absence of fast harmonics on
  open sets; absence to all powers in open sectors.

Later applications include real projection (`Project`) and
superposition of variations (`Resonance`).

See `Coil` for notation, `Spec` for the solution conditions. Most calculations here are ordinary
(for use inside `Ev`); the nonstandard setting enters in the polyhomogeneity
estimates.
-/

open ER Veil Focus Focus.Rows Filter Topology
open scoped Accelerate

/-! ## Framework -/

/-- Restored equation with additional p factor. -/
def reinstate {R : Type*} [CommRing R] [Algebra ℚ R] (P : Pencil R) : Ten R :=
  P.p • P.wave + (Raw.det P.g ^ 2) • (P.eik • P.ddot)

theorem reinstate.polyrel {ι R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (B : PolyRel ι R S) (P : ι → Pencil R) (Q : Pencil S)
    (h : ∀ i, B.rel 0 (fun j => P j i) (Q i)) (l : IdS) :
    B.rel 0 (fun j => reinstate (P j) l) (reinstate Q l) := by
  unfold reinstate
  polyrel

inductive Atom
  | scale | p | B (i : Fin 3) (s : Fin 4) | grad (i : Fin 3) | cut | rat (q : ℚ)

def Face.atom (f : Face) (h : Hub) : Atom → Sheet
  | .scale => f.scale
  | .p => f.p
  | .B i s => f.B h i s
  | .grad i => Face.const (pd i.succ f.radius)
  | .cut => Face.const (f.cut h)
  | .rat q => algebraMap ℚ Sheet q

/-- The actual pencil using the interpolated phase. -/
def Coil.pen (c : Coil) (h : Hub) (f : Face) : Pencil Sheet := c.ink h f (c.mix h f)

/-- Some sheet computations to pass conditions through. -/
inductive Read
  | atom (a : Atom) | mix | pen (s : Slot) | det | nil | eik (B : Branch) | wave (l : IdS)
  | reinst (l : IdS)
  | bg (b : BG) | front (l : Front)

/-- Readout. `wave`: with deletion; `nil`: eikonal residual on
the interpolated phase (needed for restoration); `eik`: eikonal residual
on a branch. -/
def Coil.read (c : Coil) (h : Hub) (f : Face) : Read → Sheet
  | .atom a => f.atom h a
  | .mix => c.mix h f
  | .pen s => c.pen h f s
  | .det => Raw.det (Pencil.g (c.pen h f))
  | .nil => Pencil.eik (c.pen h f)
  | .eik B => c.eik h f B
  | .wave l => Pencil.wave (c.pen h f) l
  | .reinst l => reinstate (c.pen h f) l
  | .bg b => f.ofSmooth (c (.bg b))
  | .front l => c (.front f l)

/-- Time derivative or radius-weighted spatial derivative. -/
def Face.vec (f : Face) (i : Fin 4) (u : Sheet) : Sheet :=
  ⟨fun a => Z f.radius i (coef a u)⟩

variable {ι : Type} {h : Hub} {f : Face}

theorem coef_vec (i : Fin 4) (u : Sheet) (a : Tone) :
    coef a (f.vec i u) = Z f.radius i (coef a u) := rfl

theorem Face.D_vec (s : Fin 4) (u : Sheet) :
    f.D h s u = (if s = 0 then f.scale * f.vec 0 u else 0) +
      ∑ i, f.B h i s * f.vec i.succ u := by
  have a : Focus.sdiff 0 u = f.vec 0 u := by
    ext; simp [coef_vec, Z, fee]
  have b (i : Fin 3) : Face.const f.radius * Focus.sdiff i.succ u = f.vec i.succ u := by
    ext; simp [Face.const, coef_C_mul, coef_vec, Z, fee]
  simp only [Face.D, a, b]

/-- Conditions for propagation of a predicate on sheets (possibly a
family of sheets, e.g. the two faces). -/
structure Pass (h : Hub) (g : ι → Face) (P : (ι → Sheet) → Prop) : Prop where
  atom (a : Atom) : P (fun j => (g j).atom h a)
  add {u v} : P u → P v → P (fun j => u j + v j)
  mul {u v} : P u → P v → P (fun j => u j * v j)
  vec (i : Fin 4) {u} : P u → P (fun j => (g j).vec i (u j))
  ang {u} : P u → P (fun j => angDer (u j))

namespace Pass

variable {g : ι → Face} {P : (ι → Sheet) → Prop}
  (p : Pass h g P) {u v : ι → Sheet}
include p

theorem rat (q : ℚ) : P (fun _ => algebraMap ℚ Sheet q) := p.atom (.rat q)
theorem zero : P (fun _ => 0) := by simpa only [map_zero] using p.rat 0
theorem one : P (fun _ => 1) := by simpa only [map_one] using p.rat 1

/-- For propagating `P` (through families), the RHS of `PolyRel` is a dummy. -/
def poly : PolyRel ι Sheet ℚ where
  rel _ a _ := P a
  zero _ := p.zero
  rat := p.rat
  add := p.add
  mul := p.mul

theorem sub (a : P u) (b : P v) : P (fun j => u j - v j) :=
  p.poly.sub (d := 0) (a := 0) (b := 0) a b

theorem pow (a : P u) (n : ℕ) : P (fun j => u j ^ n) :=
  p.poly.pow (d := 0) (a := 0) n a

theorem sum {α : Type*} {s : Finset α} {w : ι → α → Sheet} (a : ∀ i, P (fun j => w j i)) :
    P (fun j => ∑ i ∈ s, w j i) :=
  p.poly.sum s (d := 0) (A := 0) (F := fun i j => w j i) a

theorem ds (s : Fin 4) : P (fun j => (g j).ds h s) :=
  p.sum fun i => p.mul (p.atom (.B i s)) (p.atom (.grad i))

theorem D (s : Fin 4) (a : P u) : P (fun j => (g j).D h s (u j)) := by
  simp only [Face.D_vec]
  apply p.add _ (p.sum fun i => p.mul (p.atom (.B i s)) (p.vec _ a))
  split
  · exact p.mul (p.atom .scale) (p.vec _ a)
  · exact p.zero

theorem q (a : P u) (s : Fin 4) :
    P (fun j => axisQ ((g j).D h) ((g j).ds h) (u j) s) := by
  apply p.add (p.add _ (p.mul (p.ds s) a)) (p.D s a)
  split
  · exact p.one
  · exact p.zero

variable (c : ι → Coil)

theorem mix (a : ∀ B, P fun j => (c j).chi (g j) B) : P (fun j => (c j).mix h (g j)) :=
  p.add (p.mul (p.atom .cut) (a _)) (p.mul (p.sub p.one (p.atom .cut)) (a _))

theorem eik (a : P u) (b : ∀ l, P fun j => (c j).slow (g j) l) :
    P (fun j => Pencil.eik ((c j).ink h (g j) (u j))) :=
  Raw.quad.polyrel p.poly 0 0 _ _ (Raw.adj.polyrel p.poly _ 0 b) _ 0 (p.q a)

variable (bg : ∀ b, P (fun j => (g j).ofSmooth (c j (.bg b))))
  (fr : ∀ l, P (fun j => c j (.front (g j) l)))
include bg fr

theorem slow (l : IdS) : P (fun j => (c j).slow (g j) l) :=
  p.add (bg (.bulk l)) (fr (.sing l))

theorem ink (a : P u) (s : Slot) : P (fun j => (c j).ink h (g j) (u j) s) :=
  pencil.polyrel p.poly (fun j => (g j).D h) 0 (fun s => p.D s) _ 0 p.ds (fun _ => angDer) 0
    p.ang _ 0 (p.atom .p) _ 0
    (fun l => p.mul (p.pow (p.atom .scale) _) (bg (.port l)))
    _ 0 (p.slow c bg fr) _ 0 (p.q a) _ 0 (fun l => fr (.amp l)) s

/-- Propagate through any readout. -/
theorem read (r : Read) : P (fun j => (c j).read h (g j) r) := by
  have m := p.mix c (fun B => fr (.chi B))
  have pen := p.ink c bg fr m
  cases r with
  | atom a => exact p.atom a
  | mix => exact m
  | pen s => exact pen s
  | det => exact Raw.det.polyrel p.poly _ _ (Pencil.g.polyrel p.poly _ 0 pen)
  | nil => exact Pencil.eik.polyrel p.poly _ 0 pen
  | eik B => exact p.eik c (fr (.chi B)) (p.slow c bg fr)
  | wave l => exact Pencil.wave.polyrel p.poly _ 0 pen l
  | reinst l => exact reinstate.polyrel p.poly _ 0 pen l
  | bg b => exact bg b
  | front l => exact fr l

end Pass

theorem reinstate_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : Pencil R) (b : R) (hb : P.p * b = 1) : reinstate P = P.p • P.full b := by
  rw [P.full_eq hb, reinstate, smul_add, smul_smul, smul_smul]
  rw [← mul_assoc, ← mul_assoc, hb, one_mul, mul_comm P.eik]

theorem rho_mul_staticP : complexify rho * Face.inner.staticP = 1 := by
  ext x
  simp [complexify, Face.staticP, (rho_pos x).ne']

theorem inner_p_mul_rho : Face.inner.p * Face.const rho = 1 := by
  change C Face.inner.staticP * C (complexify rho) = _
  rw [mul_comm, ← map_mul, rho_mul_staticP, map_one]

theorem Coil.reinst_inner (c : Coil) (l : IdS) (i : Tone) (x : Pt) :
    coef i (c.read h .inner (.reinst l)) x =
      ((rho x)⁻¹ : ℝ) * coef i (c.innerWave h l) x := by
  unfold Coil.read
  rw [reinstate_mul _ (Face.const rho)]
  · exact congrFun (coef_C_mul i _ _) x
  · exact inner_p_mul_rho

/-! ## Sheet properties and spatial Taylor inset -/

open Finset

variable {S : Set Pt} {z : Tick} {i : Tone} {G : Gauge}
variable {n m : ℕ} {k : ℤ} {δ : Bool}

/-- Split according to existence of a tone with the specified data.
Usually followed by `cell_self` (a `cell` at a tone is a `coef`) or
`cell_nil` (at missing harmonic, it's zero). -/
theorem scheduled (n : ℕ) (k : ℤ) (δ : Bool) :
    (∃ i : Tone, n = i.n ∧ k = i.k ∧ δ = i.δ) ∨ ¬ Tone.Admits n k :=
  (em _).imp_left fun p => ⟨_, (Tone.n_ofNK p _).symm, (Tone.k_ofNK p _).symm, rfl⟩

theorem cell_nil {R : Type*} [Zero R] (ha : ¬ Tone.Admits n k) (u : Rows R) :
    cell n k δ u = 0 := ite_eq_right ha

theorem forbidden_opp (ha : ¬ Tone.Admits n k) : ¬ Tone.Admits n (-k) := by
  unfold Tone.Admits at *
  omega

theorem cell_opp_self {R : Type*} [Zero R] (i : Tone) (u : Rows R) :
    cell i.n (-i.k) i.δ u = coef i.opp u := by simpa using cell_self i.opp u

theorem down (p : Tick.mk n δ ≤ z) (h : m ≤ n) : Tick.mk m δ ≤ z :=
  le_trans (b := ⟨n, δ⟩) ⟨h, le_rfl⟩ p

/-- Polyhomogeneous through a tick (external estimates). -/
def Coat (G : Gauge) (h : Hub) (f : Face) (z : Tick) (u : ℋ Sheet) :=
  ∀ i : Tone, i.tick ≤ z → PH G h f i.n (coef i u)

/-- Ordinary polyhomogeneity (through a tick). -/
def Row (h : Hub) (f : Face) (z : Tick) (u : Sheet) :=
  ∀ i : Tone, i.tick ≤ z → Plain h f i.n (coef i u)

/-- Regularity through a tick (use for fields without axial singularity). -/
def Silk (G : Gauge) (S : Set Pt) (z : Tick) (u : ℋ Sheet) :=
  ∀ i : Tone, i.tick ≤ z → Regular G S (coef i u)

/-- Ordinary regularity through a tick. -/
def Tame (S : Set Pt) (z : Tick) (u : Sheet) :=
  ∀ i : Tone, i.tick ≤ z → Regular ordinary S (coef i u)

/-- Smoothness through a tick (no bounds). -/
def Soft (S : Set Pt) (z : Tick) (u : Sheet) :=
  ∀ i : Tone, i.tick ≤ z → COn ⊤ (coef i u) S

/-- Agree through a tick on `S`. -/
def Same (S : Set Pt) (z : Tick) (u v : Sheet) :=
  ∀ i : Tone, i.tick ≤ z → Set.EqOn (coef i u) (coef i v) S

/-- Real (conjugate symmetry) through a tick on `S`. -/
def TrueTo (S : Set Pt) (z : Tick) (u : Sheet) :=
  ∀ i : Tone, i.tick ≤ z → RealTone S u i

/-- Quiet at selected tones. -/
def Muted (S : Set Pt) (z : Tick) (m : ℤ → Bool → Prop) (u : Sheet) :=
  ∀ i : Tone, i.tick ≤ z → m i.k i.δ → Vanishes S u i

theorem gather_set {s : Set ι} (hs : s.Finite) {p : ℋ (ι → Prop)}
    (hp : ∀ i ∈ s, Ev (p i)) : Ev (∀ i ∈ s, p i) :=
  (Filter.eventually_all_finite hs).mpr hp

theorem gather {p : ℋ (Tone → Prop)}
    (hp : ∀ i : Tone, i.tick ≤ z → Ev (p i)) : Ev (∀ i : Tone, i.tick ≤ z → p i) :=
  gather_set (s := {i : Tone | i.tick ≤ z})
    (z.through.finite_toSet.subset (fun _ h => Tick.mem_through.mpr h)) hp

theorem Coat.row {u : ℋ Sheet} (hu : Coat G h f z u) : Ev (Row h f z u) :=
  gather fun i hi => (hu i hi).plain

theorem Row.coat {u : Sheet} (hu : Row h f z u) : Coat ordinary h f z u :=
  fun i hi => (hu i hi).series.ph

theorem Silk.cellwise {u : ℋ Sheet} (hu : Silk G S z u) (hz : Tick.mk n δ ≤ z) :
    Regular G S (cell n k δ u) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|a
  · simp_rw [cell_self]; exact hu i hz
  · simp_rw [cell_nil a]; exact .zero

theorem Row.cellwise {u : Sheet} (hu : Row h f z u) (hz : Tick.mk n δ ≤ z) :
    Plain h f n (cell n k δ u) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|a
  · rw [cell_self]; exact hu i hz
  · rw [cell_nil a]; exact .zero

theorem Row.soft {u : Sheet} (hu : Row h f z u) : Soft (f.zone h) z u :=
  fun i hi => (hu i hi).smooth

theorem Silk.lift (hh : h.Good) {u : ℋ Sheet} (hu : Silk G h.dom z u) (f : Face) :
    Coat G h f z (f.ofSmooth u) := by
  intro i hi
  cases f with
  | outer => exact ((hu i hi).outer hh).ph.later hh _
  | inner =>
    simp_rw [← cell_self]
    exact (inset_series hh (fun n p => hu.cellwise (down hi p))).ph

theorem Tame.lift (hh : h.Good) {u : Sheet} (hu : Tame h.dom z u) (f : Face) :
    Row h f z (f.ofSmooth u) :=
  Ev.const_iff.mp (Silk.lift hh hu f).row

variable {u v : Sheet} {mask : ℤ → Bool → Prop}

theorem Muted.cellwise (hu : Muted S z mask u) (hz : Tick.mk n δ ≤ z) (mk : mask k δ) :
    Set.EqOn (cell n k δ u) 0 S := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|a
  · rw [cell_self]; exact fun x hx => hu i hz mk x hx
  · rw [cell_nil a]; exact fun _ _ => rfl

theorem TrueTo.cellwise (hu : TrueTo S z u) (hz : Tick.mk n δ ≤ z) :
    Set.EqOn (cell n (-k) δ u) (star (cell n k δ u)) S := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|a
  · rw [cell_self, cell_opp_self]; exact fun x hx => hu i hz x hx
  · rw [cell_nil a, star_zero, cell_nil (forbidden_opp a)]
    exact fun _ _ => rfl

theorem Same.cellwise (he : Same S z u v) (hz : Tick.mk n δ ≤ z) :
    Set.EqOn (cell n k δ u) (cell n k δ v) S := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|a
  · rw [cell_self, cell_self]; exact he i hz
  · rw [cell_nil a, cell_nil a]; exact fun _ _ => rfl

theorem Muted.lift (hu : Muted h.dom z mask u) (f : Face) :
    Muted (f.zone h) z mask (f.ofSmooth u) := by
  intro i hi mk x hx
  cases f with
  | outer => exact hu i hi mk x hx.1
  | inner =>
    rw [← cell_self]
    exact inset_zero (fun _ p => hu.cellwise (down hi p) mk) hx

theorem TrueTo.lift (hu : TrueTo h.dom z u) (f : Face) :
    TrueTo (f.zone h) z (f.ofSmooth u) := by
  intro i hi x hx
  cases f with
  | outer => exact hu i hi x hx.1
  | inner =>
    rw [← cell_opp_self, ← cell_self]
    exact inset_real (fun _ p => hu.cellwise (down hi p)) hx

theorem Same.lift (he : Same h.dom z u v) (f : Face) :
    Same (f.zone h) z (f.ofSmooth u) (f.ofSmooth v) := by
  intro i hi x hx
  cases f with
  | outer => exact he i hi hx.1
  | inner =>
    rw [← cell_self, ← cell_self]
    exact inset_congr (fun _ p => he.cellwise (down hi p)) hx

theorem Silk.tame {u : ℋ Sheet} (hu : Silk G S z u) : Ev (Tame S z u) :=
  gather fun i hi => (hu i hi).smooth.mono fun p => p.regular

theorem cellOne (j : Tone) (a : W) :
    cell n k δ (oneAt j a) = if n = j.n ∧ k = j.k ∧ δ = j.δ then a else 0 := by
  split
  next h =>
    rcases h with ⟨rfl, rfl, rfl⟩; simp [cell_self, coef_oneAt]
  next h =>
    rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
    · rw [cell_self, coef_oneAt, ite_eq_right]
      rintro rfl; simp at h
    · exact cell_nil bad _

/-! ## Properties of all the atoms -/

def fast (k : ℤ) (_ : Bool) := k ≠ 0
def excited (k : ℤ) (δ : Bool) := k ≠ 0 ∨ δ

/-- Real, no fast harmonics or variation. -/
structure Calm (S : Set Pt) (z : Tick) (u : Sheet) : Prop where
  truth : TrueTo S z u
  hush : Muted S z excited u

theorem Calm.lift (hu : Calm h.dom z u) (f : Face) :
    Calm (f.zone h) z (f.ofSmooth u) :=
  ⟨hu.truth.lift f, hu.hush.lift f⟩

theorem Calm.one {i : Tone} (hi : i.k = 0) (di : i.δ = false) (x : Pt → ℝ) :
    Calm S z (oneAt i (complexify x)) := by
  refine ⟨?_, ?_⟩
  · intro j hj y hy; rw [coef_oneAt, coef_oneAt]
    have ji : j.opp = i ↔ j = i := by
      constructor
      · intro e; rw [← Tone.opp_opp j, e]; exact Tone.opp_eq_self.mpr hi
      · rintro rfl; exact Tone.opp_eq_self.mpr hi
    simp only [ji]
    split <;> simp [complexify]
  · intro j hj bad y hy
    rw [coef_oneAt, ite_eq_right]
    · rfl
    · rintro rfl; simp [excited, hi, di] at bad

/-- Face pair with the properties required of all atoms (including matching through all orders). -/
structure Twin (h : Hub) (u : Face → Sheet) : Prop where
  calm (f : Face) (z : Tick) : Calm (f.zone h) z (u f)
  coat (G : Gauge) (f : Face) (z : Tick) : Coat G h f z (u f)
  cross {a : ℝ} : 0 < a → ∀ n j k δ,
    Cross h a n j (cell n k δ (u .outer)) (cell j k δ (u .inner))

theorem Twin.lift (hh : h.Good) {x : Pt → ℝ}
    (hu : ∀ G, Regular G h.dom (complexify x)) :
    Twin h (fun f => f.ofSmooth (Face.const x)) := by
  have silk (G : Gauge) z : Silk G h.dom z (Face.const x) := by
    intro i hi
    simp only [Face.const, coef_C]
    by_cases e : i = 0
    · simp only [ite_eq_left e]; exact hu G
    · simp only [ite_eq_right e]; exact .zero
  refine ⟨fun f z => (Calm.one (i := 0) rfl rfl x).lift f, fun G f z => (silk G z).lift hh f, ?_⟩
  intro a ha n j k δ
  exact Ev.const_iff.mp (inset_cross hh (Ev.all ha) (j := j)
    (fun l _ => (silk ordinary _).cellwise le_rfl) ((silk ordinary _).cellwise le_rfl))

def Face.other : Face → Face
  | .outer => .inner
  | .inner => .outer

set_option backward.isDefEq.respectTransparency.types false in
/-- One tone on each face, with a single expansion term at opposite order. -/
theorem Twin.one (t : Face → Tone) (hk : ∀ f, (t f).k = 0) (hd : ∀ f, (t f).δ = false)
    (x : Face → Pt → ℝ) (y : W)
    (exp : ∀ G f, Series G h f (t f).n (complexify (x f))
      (single (t f.other).n (chop h y)))
    (eq : ∀ a : ℝ, 0 < a → ∀ p ∈ h.cone,
      a ^ (t .outer).n • y (dilate (a^4) p) = a ^ (t .inner).n • y p) :
    Twin h (fun f => oneAt (t f) (complexify (x f))) := by
  refine ⟨fun f _ => Calm.one (hk f) (hd f) _, ?_, ?_⟩
  · intro G f z i hi
    by_cases e : i = t f
    · subst i
      simp only [coef_oneAt, ite_true]
      exact (exp G f).ph
    · simp only [coef_oneAt, ite_eq_right e]
      exact .zero
  · intro a ha n j k δ p
    have key (f : Face) n j :
        term h f n (cell n k δ (oneAt (t f) (complexify (x f)))) j =
        if (n = (t f).n ∧ k = 0 ∧ δ = false) ∧ j = (t f.other).n then chop h y else 0 := by
      rw [cellOne, hk, hd]
      split
      next a =>
        rcases a with ⟨rfl, rfl, rfl⟩
        rw [(exp ordinary f).std.term_eq]
        simp [single]
      next a =>
        rw [term_zero, ite_eq_right]
        · rfl
        · exact fun h => a h.1
    rw [key, key]
    simp only [Face.other]
    by_cases e : (n = (t Face.outer).n ∧ k = 0 ∧ δ = false) ∧ j = (t Face.inner).n
    · rcases e with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      simp only [and_self, ite_true]
      by_cases hp : p ∈ h.cone
      · rw [chop_mem hp, chop_mem ((Hub.dilate_cone (pow_pos ha 4)).mpr hp)]
        exact eq a ha p hp
      · simp [chop, Hub.dilate_cone (pow_pos ha 4), hp]
    · have e' : ¬ ((j = (t Face.inner).n ∧ k = 0 ∧ δ = false) ∧ n = (t Face.outer).n) :=
        fun ⟨⟨a, b, c⟩, d⟩ => e ⟨⟨d, b, c⟩, a⟩
      simp [e, e']

def fourth : Tone := ⟨2, 2, false⟩
@[simp] theorem fourth_n : fourth.n = 4 := rfl

theorem period_const (x : Pt → ℝ) :
    period * Face.const x = oneAt fourth (complexify x) := by
  rw [mul_comm]; ext
  rw [Face.const, coef_C_mul, period]
  rw [coef_oneAt, coef_oneAt, fourth]
  split <;> simp [complexify]

theorem scale_twin (hh : h.Good) : Twin h Face.scale := by
  let t : Face → Tone | .outer => 0 | .inner => fourth
  have e : Face.scale = fun f => oneAt (t f) (complexify f.radius) := by
    funext f; cases f
    · rfl
    · exact period_const _
  rw [e]
  refine Twin.one t (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    Face.radius (complexify rad) ?_ ?_
  · intro G f
    simpa only [Real.rpow_one] using!
      Series.radial (G := G) (f := f) (n := (t f).n) (j := (t f.other).n) hh 1
        (by cases f <;> norm_num [Face.power, Face.slope, t, Face.other])
        (by cases f <;> norm_num [t, Face.other])
  · intro a ha p hp; simp [complexify, rad_dilate (pow_pos ha 4).le, t]

theorem p_twin (hh : h.Good) : Twin h Face.p := by
  let t : Face → Tone | .outer => fourth | .inner => 0
  have e : Face.p = fun f => oneAt (t f) (complexify fun x => (f.radius x)⁻¹) := by
    funext f; cases f
    · exact period_const _
    · rfl
  rw [e]
  refine Twin.one t (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (fun f x => (f.radius x)⁻¹) (complexify fun x => (rad x)⁻¹) ?_ ?_
  · intro G f
    simpa only [Real.rpow_neg_one] using!
      Series.radial (G := G) (f := f) (n := (t f).n) (j := (t f.other).n) hh (-1)
        (by cases f <;> norm_num [Face.power, Face.slope, t, Face.other])
        (by cases f <;> norm_num [t, Face.other])
  · intro a ha p hp
    simp only [complexify, rad_dilate (pow_pos ha 4).le, t, fourth_n, Tone.n_zero,
      pow_zero, one_smul, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos ha 4).ne', one_mul]

theorem Twin.single (x : Face → Pt → ℝ) (y : Pt → ℝ)
    (exp : ∀ G f, Series G h f 0 (complexify (x f)) (Corner.single 0 (chop h (complexify y))))
    (eq : ∀ s : ℝ, 0 < s → ∀ p, y (dilate s p) = y p) :
    Twin h (fun f => Face.const (x f)) :=
  Twin.one (fun _ => 0) (fun _ => rfl) (fun _ => rfl) x _ exp
    (fun _ ha _ _ => by rw [complexify, eq _ (pow_pos ha 4)]; rfl)

theorem alg_rat (q : ℚ) :
    algebraMap ℚ Sheet q = Face.const (fun _ => q) := by
  change C (algebraMap ℚ W q) = C _
  rfl

theorem atom_twin (hh : h.Good) (r : Atom) : Twin h (fun f => f.atom h r) := by
  cases r with
  | scale => exact scale_twin hh
  | p => exact p_twin hh
  | B i s => exact Twin.lift hh (fun _ => hh.jac_reg i.succ s)
  | grad i =>
    exact Twin.single (fun f => pd i.succ f.radius) (fun x => dir x i)
      (fun _ _ => Series.radiusGrad hh i) (fun _ hs _ => by rw [dir_dilate hs])
  | cut =>
    exact Twin.single (fun f => f.cut h) (selector h) (fun _ _ => Series.cut hh)
      (fun _ hs _ => by unfold selector; rw [dir_dilate hs])
  | rat q =>
    simp only [Face.atom, alg_rat]
    exact Twin.single (fun _ _ => q) (fun _ => q)
      (fun _ _ => Series.const hh 0 (Gauge.Dom.const _)) (fun _ _ _ => rfl)

/-! ## Regularity of readouts -/

namespace Coat
variable {x y : ℋ Sheet}

theorem add (a : Coat G h f z x) (b : Coat G h f z y) : Coat G h f z (x+y) :=
  fun i hi => (a i hi).add (b i hi)

theorem mul (a : Coat G h f z x) (b : Coat G h f z y) (hh : h.Good) : Coat G h f z (x*y) := by
  intro i hi
  simp_rw [coef_mul]
  apply PH.sum
  intro p hp
  have m := Tone.mem_splits.mp hp
  rw [← m.n]
  exact (a _ (m.le_left.trans hi)).mul (b _ (m.le_right.trans hi)) hh

theorem vec (a : Coat G h f z x) (s : Fin 4) : Coat G h f z (f.vec s x) :=
  fun i hi => (a i hi).vec s

end Coat

def timesCLM (a : ℂ) : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ

theorem Coat.ang {x : ℋ Sheet} (a : Coat G h f z x) : Coat G h f z (angDer x) :=
  fun i hi => (a i hi).clm (timesCLM _)

theorem coat_pass (hh : h.Good) :
    Pass h (fun _ : Cur => f) (fun u => Coat G h f z (u inferInstance)) where
  atom r := (atom_twin hh r).coat G f z
  add := Coat.add
  mul p q := p.mul q hh
  vec s _ p := Coat.vec p s
  ang := Coat.ang

namespace Row

theorem atom (hh : h.Good) (r : Atom) : Row h f z (f.atom h r) :=
  Ev.const_iff.mp ((atom_twin hh r).coat ordinary f z).row

theorem add (a : Row h f z u) (b : Row h f z v) : Row h f z (u+v) :=
  Ev.const_iff.mp (a.coat.add b.coat).row

theorem mul (a : Row h f z u) (b : Row h f z v) (hh : h.Good) : Row h f z (u*v) :=
  Ev.const_iff.mp (a.coat.mul b.coat hh).row

theorem vec (a : Row h f z u) (s : Fin 4) : Row h f z (f.vec s u) :=
  Ev.const_iff.mp (a.coat.vec s).row

theorem ang (a : Row h f z u) : Row h f z (angDer u) :=
  Ev.const_iff.mp a.coat.ang.row

end Row

/-- Regularity of all coil fields through a tick on one face. -/
structure Fabric (G : Gauge) (h : Hub) (f : Face) (z : Tick) (c : ℋ Coil) : Prop where
  bg (b : BG) : Silk G h.dom z (c (.bg b))
  front (l : Front) : Coat G h f z (c (.front f l))

/-- Ordinary regularity through a tick. -/
structure Bare (h : Hub) (f : Face) (z : Tick) (c : Coil) : Prop where
  bg (b : BG) : Tame h.dom z (c (.bg b))
  front (l : Front) : Row h f z (c (.front f l))

theorem Fabric.bare {c : ℋ Coil} (hc : Fabric G h f z c) : Ev (Bare h f z c) := by
  evt [Ev.forall_finite.mpr fun b => (hc.bg b).tame, Ev.forall_finite.mpr fun l => (hc.front l).row]
    with a b
  exact ⟨a, b⟩

theorem Fabric.read {c : ℋ Coil} (hc : Fabric G h f z c) (hh : h.Good) (r : Read) :
    Coat G h f z (c.read h f r) :=
  (coat_pass hh).read (@c) (fun b => (hc.bg b).lift hh f) hc.front r

theorem Bare.fabric {c : Coil} (hc : Bare h f z c) : Fabric ordinary h f z c :=
  ⟨hc.bg, fun l => (hc.front l).coat⟩

theorem Bare.read {c : Coil} (hc : Bare h f z c) (hh : h.Good) (r : Read) :
    Row h f z (c.read h f r) :=
  Ev.const_iff.mp (hc.fabric.read hh r).row

theorem Z_soft {w : W} (p : COn ⊤ w (f.zone h)) (s : Fin 4) :
    COn ⊤ (Z f.radius s w) (f.zone h) := by
  intro x hx
  cases s using Fin.cases
  · rw [Z_time]
    exact (p x hx).pd _ le_top
  · rw [Z_space]
    exact (Face.cat_radius hx).smul ((p x hx).pd _ le_top)

namespace Soft

theorem atom (hh : h.Good) (r : Atom) : Soft (f.zone h) z (f.atom h r) :=
  (Row.atom hh r).soft

theorem add (p : Soft S z u) (q : Soft S z v) : Soft S z (u+v) :=
  fun i t x hx => (p i t x hx).add (q i t x hx)

theorem mul (p : Soft S z u) (q : Soft S z v) : Soft S z (u*v) := by
  intro i t x hx
  rw [coef_mul, Finset.sum_fn]
  apply ContDiffAt.sum
  intro a ha
  have m := Tone.mem_splits.mp ha
  exact (p _ (m.le_left.trans t) x hx).mul (q _ (m.le_right.trans t) x hx)

theorem ang (p : Soft S z u) : Soft S z (angDer u) :=
  fun i t x hx => contDiffAt_const.mul (p i t x hx)

theorem vec (p : Soft (f.zone h) z u) (s : Fin 4) : Soft (f.zone h) z (f.vec s u) :=
  fun i t => Z_soft (p i t) s

end Soft

/-! ## Crossing

Matching propagates on rectangles: see `Lock.read`, which crucially
depends only on data through the two given ticks. -/

/-- Corner rectangle. -/
def Match (h : Hub) (a : ℝ) (z y : Tick) (u v : Sheet) :=
  ∀ ⦃n j δ⦄, Tick.mk n δ ≤ z → Tick.mk j δ ≤ y →
    ∀ k, Cross h a n j (cell n k δ u) (cell j k δ v)

/-- Ordinary polyhomogeneity through a tick on each face; matching on that rectangle. -/
structure Link (h : Hub) (a : ℝ) (z y : Tick) (u v : Sheet) : Prop where
  left : Row h .outer z u
  right : Row h .inner y v
  eq : Match h a z y u v

variable {a : ℝ} {y : Tick} {u' v' : Sheet}

theorem dilate_surj (ha : a ≠ 0) : Function.Surjective (dilate a) :=
  fun x => ⟨dilate a⁻¹ x, by rw [← dilate_mul, mul_inv_cancel₀ ha, dilate_one]⟩

section

variable {r s r' s' : W}

theorem Cross.zero_iff (e : Cross h a n m r s) (ha : 0 < a) :
    term h .outer n r m = 0 ↔ term h .inner m s n = 0 := by
  constructor
  · intro z; funext x
    have p := (e x).symm
    rwa [z, Pi.zero_apply, smul_zero, smul_eq_zero_iff_right (pow_pos ha m).ne'] at p
  · intro z; funext x
    obtain ⟨x, rfl⟩ := dilate_surj (pow_pos ha 4).ne' x
    have p := e x
    rwa [z, Pi.zero_apply, smul_zero, smul_eq_zero_iff_right (pow_pos ha n).ne'] at p

/-- Likewise at just one pair of orders. -/
structure Joint (h : Hub) (a : ℝ) (n m : ℕ) (r s : W) : Prop where
  left : Plain h .outer n r
  right : Plain h .inner m s
  cross : Cross h a n m r s

namespace Joint

theorem mk_zero (p : Plain h .outer n r) (q : Plain h .inner m s)
    (l : term h .outer n r m = 0) (t : term h .inner m s n = 0) : Joint h a n m r s :=
  ⟨p, q, fun x => by simp [l, t]⟩

theorem zero : Joint h a n m 0 0 :=
  mk_zero .zero .zero (by simp [term_zero]) (by simp [term_zero])

theorem add (p : Joint h a n m r s) (q : Joint h a n m r' s') :
    Joint h a n m (r+r') (s+s') :=
  ⟨p.left.add q.left, p.right.add q.right, fun x => by
    simp only [p.left.term_add q.left, p.right.term_add q.right, Pi.add_apply, smul_add,
      p.cross x, q.cross x]⟩

theorem congr (p : Joint h a n m r s)
    (e : Set.EqOn r r' h.punct) (d : Set.EqOn s s' h.cyl) : Joint h a n m r' s' :=
  ⟨p.left.congr e, p.right.congr d, by
    unfold Cross; rw [p.left.term_congr e, p.right.term_congr d]; exact p.cross⟩

theorem clm (p : Joint h a n m r s) (L : ℂ →L[ℝ] ℂ) :
    Joint h a n m (fun x => L (r x)) (fun x => L (s x)) :=
  ⟨p.left.clm L, p.right.clm L, fun x => by
    rw [p.left.term_clm, p.right.term_clm, ← map_smul, ← map_smul, p.cross x]⟩

theorem smul (p : Joint h a n m r s) (b : ℂ) : Joint h a n m (b • r) (b • s) :=
  p.clm (timesCLM b)

theorem rsmul (p : Joint h a n m r s) (b : ℝ) : Joint h a n m (b • r) (b • s) :=
  p.clm (b • ContinuousLinearMap.id _ _)

end Joint
end

theorem Link.joint (p : Link h a z y u v)
    (l : Tick.mk n δ ≤ z) (r : Tick.mk m δ ≤ y) (k : ℤ) :
    Joint h a n m (cell n k δ u) (cell m k δ v) :=
  ⟨p.left.cellwise l, p.right.cellwise r, p.eq l r k⟩

theorem cell_add : cell n k δ (u+v) = cell n k δ u + cell n k δ v := by
  unfold cell; split
  · rfl
  · rw [add_zero]

theorem Link.add (p : Link h a z y u v) (q : Link h a z y u' v') :
    Link h a z y (u+u') (v+v') := by
  refine ⟨p.left.add q.left, p.right.add q.right, ?_⟩
  intro n j δ hn hj k
  rw [cell_add, cell_add]
  exact ((p.joint hn hj k).add (q.joint hn hj k)).cross

theorem cell_ang :
    cell n k δ (angDer u) = (fun p => timesCLM (Complex.I * k) (cell n k δ u p)) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
  · simp_rw [cell_self]; rfl
  · rw [cell_nil bad, cell_nil bad]; exact funext fun _ => (map_zero _).symm

theorem Link.ang (p : Link h a z y u v) : Link h a z y (angDer u) (angDer v) := by
  refine ⟨p.left.ang, p.right.ang, ?_⟩
  intro n j δ hn hj k
  rw [cell_ang, cell_ang]
  exact ((p.joint hn hj k).clm _).cross

theorem cell_vec (s : Fin 4) : cell n k δ (f.vec s u) = Z f.radius s (cell n k δ u) := by
  unfold cell; split
  · rfl
  · rw [Z_zero]

theorem Z_eval (w : W) (r : Pt → ℝ) (s : Fin 4) (x : Pt) :
    Z r s w x = fderiv ℝ w x (fee r s x • axis Pt s) := (map_smul ..).symm

theorem Z_dilate {w : W} {x : Pt} (ha : 0 < a) (s : Fin 4) :
    Z rad s (w ∘ dilate a) x = Z rad s w (dilate a x) := by
  have p : fee rad s x * Dilation.factor a s = fee rad s (dilate a x) := by
    by_cases s = 0 <;> simp [fee, Dilation.factor, *, rad_dilate ha.le, mul_comm]
  rw [Z, Z, Dilation.pd_dilate ha.ne', smul_smul, p]

theorem Z_const_smul {w : W} {x : Pt} (b : ℝ) (r : Pt → ℝ) (s : Fin 4) :
    Z r s (b • w) x = b • Z r s w x := by
  rw [Z_eval, Z_eval, fderiv_const_smul_field]; rfl

/-- Conormal derivatives on terms commute with positive dilation, hence preserve matching. -/
theorem Link.vec (p : Link h a z y u v) (ha : 0 < a) (s : Fin 4) :
    Link h a z y (Face.outer.vec s u) (Face.inner.vec s v) := by
  refine ⟨p.left.vec s, p.right.vec s, ?_⟩
  intro n j δ hn hj k x
  have l := p.left.cellwise (k := k) hn
  have r := p.right.cellwise (k := k) hj
  rw [cell_vec, cell_vec, l.term_vec, r.term_vec]
  simp only [rimZ]
  have pos := pow_pos ha 4
  by_cases hx : x ∈ h.cone
  · have hy := (Hub.dilate_cone pos).mpr hx
    have eq : a ^ n • (term h .outer n _ j ∘ dilate (a^4)) = a ^ j • term h .inner j _ n :=
      funext (p.eq hn hj k)
    rw [chop_mem hx, chop_mem hy, ← Z_dilate pos, ← Z_const_smul, eq, Z_const_smul]
  · simp [chop, Hub.dilate_cone pos, hx]

/-! ### Multiplicativity on a matching rectangle

The sum for the product of sheets is indexed by splits of a tone, including the
harmonic and variation degree (`Mode`). To compare the faces we must use the
**same** splits of the mode, though each face has its own finite set of possible
splits. Pad both with zeros (using `cell` instead of `coef`), summing up to a
common bound `N`.
-/

/-- Index other than order. -/
structure Mode where
  k : ℤ
  δ : Bool
  deriving DecidableEq

def modeOf (i : Tone) : Mode := ⟨i.k, i.δ⟩

def modeSplits (N : ℕ) (k : ℤ) (δ : Bool) : Finset (Mode × Mode) :=
  let s := (Tone.through N).image modeOf
  {p ∈ s ×ˢ s | p.1.k + p.2.k = k ∧ p.1.δ.toNat + p.2.δ.toNat = δ.toNat}

private theorem admits_add {l : ℤ} (h : Tone.Admits n k) (g : Tone.Admits m l) :
    Tone.Admits (n+m) (k+l) := by
  unfold Tone.Admits at *
  omega

theorem cell_mul (N : ℕ) (le : n ≤ N) :
    cell n k δ (u*v) =
    ∑ p ∈ modeSplits N k δ, ∑ q ∈ antidiagonal n,
      cell q.1 p.1.k p.1.δ u * cell q.2 p.2.k p.2.δ v := by
  rw [← sum_product']
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
  · rw [cell_self, coef_mul]
    refine sum_of_injOn (fun (a, b) => ((modeOf a, modeOf b), (a.n, b.n))) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
      simp only [Prod.mk.injEq, modeOf, Mode.mk.injEq] at e ⊢
      exact ⟨Tone.ext' e.2.1 e.1.1.1 e.1.1.2, Tone.ext' e.2.2 e.1.2.1 e.1.2.2⟩
    · rintro ⟨a, b⟩ p
      have m : Tone.Mix a b i := Tone.mem_splits.mp p
      refine mem_product.mpr ⟨mem_filter.mpr ⟨?_, m.k, m.d⟩, mem_antidiagonal.mpr m.n⟩
      exact mem_product.mpr
        ⟨mem_image_of_mem _ (Tone.mem_through.mpr (m.le_left.1.trans le)),
          mem_image_of_mem _ (Tone.mem_through.mpr (m.le_right.1.trans le))⟩
    · -- Out of range of the injection: summand zero
      rintro ⟨⟨⟨k, d⟩, ⟨l, e⟩⟩, m, n⟩ p hne
      rcases scheduled m k d with ⟨a, rfl, rfl, rfl⟩|bad
      · rcases scheduled n l e with ⟨b, rfl, rfl, rfl⟩|bad
        · obtain ⟨s, q⟩ := mem_product.mp p
          obtain ⟨_, kd, dd⟩ := mem_filter.mp s
          exact (hne ⟨(a, b), Tone.mem_splits.mpr ⟨mem_antidiagonal.mp q, kd, dd⟩, rfl⟩).elim
        · rw [cell_nil bad, mul_zero]
      · rw [cell_nil bad, zero_mul]
    · exact fun _ _ => by unfold modeOf; rw [cell_self, cell_self]
  · -- Missing harmonic: LHS zero, also every summand
    rw [cell_nil bad]
    symm
    apply sum_eq_zero
    rintro ⟨⟨a, b⟩, m, n⟩ p
    obtain ⟨s, q⟩ := mem_product.mp p
    by_cases r : Tone.Admits m a.k
    · have t : ¬ Tone.Admits n b.k := fun t =>
        bad (by
          rw [← mem_antidiagonal.mp q, ← (mem_filter.mp s).2.1]
          exact admits_add r t)
      rw [cell_nil t, mul_zero]
    · rw [cell_nil r, zero_mul]

theorem modeSplits_down {N : ℕ} {p q}
    (hp : p ∈ modeSplits N k δ) (hq : q ∈ antidiagonal n) (hn : Tick.mk n δ ≤ z) :
    Tick.mk q.1 p.1.δ ≤ z ∧ Tick.mk q.2 p.2.δ ≤ z := by
  rw [mem_antidiagonal] at hq
  have m : Tick.Mix ⟨q.1, p.1.δ⟩ ⟨q.2, p.2.δ⟩ ⟨n, δ⟩ :=
    ⟨hq, (mem_filter.mp hp).2.2⟩
  exact ⟨m.le_left.trans hn, m.le_right.trans hn⟩

/-- Contribution at a corner (already includes the power of `a`). -/
def coin (h : Hub) (f : Face) (a : ℝ) (x : Pt) (u : Sheet) (n j : ℕ) (k : ℤ) (δ : Bool) : ℂ :=
  a^n • term h f n (cell n k δ u) j x

theorem coin_mul (hh : h.Good) (hu : Row h f z u) (hv : Row h f z v) (a : ℝ) (x : Pt)
    {j N : ℕ} (le : n ≤ N) (hn : Tick.mk n δ ≤ z) :
    coin h f a x (u*v) n j k δ =
      ∑ p ∈ modeSplits N k δ, ∑ q ∈ antidiagonal n, ∑ s ∈ antidiagonal j,
        coin h f a x u q.1 s.1 p.1.k p.1.δ *
        coin h f a x v q.2 s.2 p.2.k p.2.δ := by
  rw [coin, cell_mul N le, ← sum_product']
  rw [Plain.term_sum, sum_product]
  · simp only [Finset.sum_apply, smul_sum]
    refine sum_congr rfl (fun p hp => sum_congr rfl fun q hq => ?_)
    obtain ⟨l, r⟩ := modeSplits_down hp hq hn
    rw [← mem_antidiagonal.mp hq, (hu.cellwise l).term_mul (hv.cellwise r) hh,
        convolve, Finset.sum_apply, smul_sum, pow_add]
    simp only [Pi.mul_apply, coin, Complex.real_smul, Complex.ofReal_mul]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq⟩ := mem_product.mp hpq
    obtain ⟨l, r⟩ := modeSplits_down hp hq hn
    rw [← mem_antidiagonal.mp hq]
    exact (hu.cellwise l).mul (hv.cellwise r) hh

theorem Match.coin (e : Match h a z y u v)
    (hn : Tick.mk n δ ≤ z) (hj : Tick.mk m δ ≤ y) (x : Pt) :
    coin h .outer a (dilate (a^4) x) u n m k δ = coin h .inner a x v m n k δ :=
  e hn hj k x

theorem Link.mul (p : Link h a z y u v) (q : Link h a z y u' v') (hh : h.Good) :
    Link h a z y (u*u') (v*v') := by
  refine ⟨p.left.mul q.left hh, p.right.mul q.right hh, ?_⟩
  intro n j δ hn hj k x
  change coin .. = coin ..
  rw [coin_mul hh p.left q.left _ _ (le_max_left n j) hn,
    coin_mul hh p.right q.right _ _ (le_max_right n j) hj]
  refine sum_congr rfl fun e he => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
  obtain ⟨l, r⟩ := modeSplits_down he ht hn
  obtain ⟨l', r'⟩ := modeSplits_down he hs hj
  rw [p.eq.coin l l', q.eq.coin r r']

/-! ### Propagation on rectangles -/

theorem link_pass (hh : h.Good) (ha : 0 < a) :
    Pass h id (fun u => Link h a z y (u .outer) (u .inner)) where
  atom r := ⟨.atom hh r, .atom hh r, fun _ _ _ _ _ _ => (atom_twin hh r).cross ha _ _ _ _⟩
  add := Link.add
  mul p q := Link.mul p q hh
  vec _ _ p := Link.vec p ha _
  ang := Link.ang

theorem link_inset (hh : h.Good) (ha : 0 < a)
    (p : Tame h.dom z u) (q : Tame h.dom y u) : Link h a z y u (inset u) :=
  ⟨p.lift hh .outer, q.lift hh .inner, fun _ _ _ hn hj _ =>
    Ev.const_iff.mp (inset_cross hh (Ev.all ha)
      (fun _ le => Silk.cellwise q (down hj le)) (Silk.cellwise p hn))⟩

/-- Rectangle matching of all front fields. -/
def Lock (h : Hub) (a : ℝ) (z y : Tick) (c : Coil) :=
  ∀ l : Front, Match h a z y (c (.front .outer l)) (c (.front .inner l))

theorem Lock.read {c : Coil} (e : Lock h a z y c) (hh : h.Good) (ha : 0 < a)
    (p : Bare h .outer z c) (q : Bare h .inner y c) (r : Read) :
    Match h a z y (c.read h .outer r) (c.read h .inner r) :=
  ((link_pass hh ha).read (fun _ => c) (fun l => link_inset hh ha (p.bg l) (q.bg l))
    (fun l => ⟨p.front l, q.front l, e l⟩) r).eq

theorem Lock.link {c : Coil} (e : Lock h a z y c) (p : Bare h .outer z c) (q : Bare h .inner y c)
    (l : Front) : Link h a z y (c (.front .outer l)) (c (.front .inner l)) :=
  ⟨p.front l, q.front l, e l⟩

theorem gather_order {p : ℋ (ℕ → Prop)}
    (hp : ∀ n, Tick.mk n δ ≤ z → Ev (p n)) :
    Ev (∀ n, Tick.mk n δ ≤ z → p n) :=
  gather_set (s := {n | Tick.mk n δ ≤ z})
    ((Set.finite_Iic z.n).subset (fun _ hn => hn.1)) hp

theorem gather_match {a : ℋ ℝ} {u v : ℋ Sheet}
    (p : ∀ n m δ, Tick.mk n δ ≤ z → Tick.mk m δ ≤ y → ∀ k,
      Ev (Cross h a n m (cell n k δ u) (cell m k δ v))) :
    Ev (Match h a z y u v) := by
  suffices q : Ev (∀ δ n, Tick.mk n δ ≤ z → ∀ m, Tick.mk m δ ≤ y → ∀ k,
      Cross h a n m (cell n k δ u) (cell m k δ v)) from
    q.mono fun e _ _ _ l r => e _ _ l _ r
  refine Ev.forall_finite.mpr fun δ => gather_order fun n l => gather_order fun m r => ?_
  let S := Set.Icc (-(n : ℤ)) n ∪ Set.Icc (-(m : ℤ)) m
  have e : Ev (∀ k ∈ S, Cross h a n m (cell n k δ u) (cell m k δ v)) :=
    gather_set ((Set.finite_Icc ..).union (Set.finite_Icc ..)) (fun k _ => p n m δ l r k)
  evt [e] with e
  intro k
  by_cases hk : k ∈ S
  · exact e k hk
  · rw [cell_nil (fun h => hk (.inl ⟨h.1, h.2.1⟩)), cell_nil (fun h => hk (.inr ⟨h.1, h.2.1⟩))]
    exact Joint.zero.cross

/-! ## Locality -/

theorem eq_germ {x : Pt} {m n : W} (e : Set.EqOn m n S) (o : IsOpen S) (hx : x ∈ S) :
    m =ᶠ[𝓝 x] n :=
  e.eventuallyEq_of_mem (o.mem_nhds hx)

theorem Z_germ {w w' : W} {x : Pt} (e : w =ᶠ[𝓝 x] w') (r : Pt → ℝ) (s : Fin 4) :
    Z r s w x = Z r s w' x := by
  rw [Z, Z, pd_congr s e]

namespace Same

variable {w : Sheet}

theorem refl : Same S z u u := fun _ _ _ _ => rfl
theorem symm (e : Same S z u v) : Same S z v u := fun i hi _ hx => (e i hi hx).symm
theorem trans (e : Same S z u v) (d : Same S z v w) : Same S z u w :=
  fun i hi _ hx => (e i hi hx).trans (d i hi hx)
theorem sub {T : Set Pt} (e : Same S z u v) (t : T ⊆ S) : Same T z u v :=
  fun i hi _ hx => e i hi (t hx)

theorem add (e : Same S z u v) (d : Same S z u' v') : Same S z (u+u') (v+v') := by
  intro i hi x hx; simp [e i hi hx, d i hi hx]

theorem mul (e : Same S z u v) (d : Same S z u' v') : Same S z (u*u') (v*v') := by
  intro i hi x hx
  rw [← coef_atPt, ← coef_atPt, atPt_mul, atPt_mul]
  exact coef_mul_congr i (fun j p => e j (p.trans hi) hx) (fun j p => d j (p.trans hi) hx)

theorem ang (e : Same S z u v) : Same S z (angDer u) (angDer v) := by
  intro i hi x hx; simp [coef_angDer, e i hi hx]

theorem vec (e : Same S z u v) (o : IsOpen S) (s : Fin 4) :
    Same S z (f.vec s u) (f.vec s v) :=
  fun i hi _ hx => Z_germ (eq_germ (e i hi) o hx) _ s

end Same

theorem same_pass (o : IsOpen S) :
    Pass h (fun _ : Bool => f) (fun u => Same S z (u false) (u true)) where
  atom _ := .refl
  add := Same.add
  mul := Same.mul
  ang := Same.ang
  vec s _ e := Same.vec e o s

def pair {α : Type*} (a b : α) : Bool → α
  | false => a
  | true => b

variable {c d : Coil}

theorem same_read (o : IsOpen S)
    (b : ∀ l, Same S z (f.ofSmooth (c (.bg l))) (f.ofSmooth (d (.bg l))))
    (p : ∀ l, Same S z (c (.front f l)) (d (.front f l))) (r : Read) :
    Same S z (c.read h f r) (d.read h f r) :=
  (same_pass o).read (pair c d) b p r

/-- Agreement on one face through a tick. -/
structure Alike (h : Hub) (f : Face) (z : Tick) (c d : Coil) : Prop where
  bg (l : BG) : Same h.dom z (c (.bg l)) (d (.bg l))
  front (l : Front) : Same (f.zone h) z (c (.front f l)) (d (.front f l))

theorem Alike.read (p : Alike h f z c d) (r : Read) :
    Same (f.zone h) z (c.read h f r) (d.read h f r) :=
  same_read Face.open_zone (fun l => (p.bg l).lift f) p.front r

/-- No fast harmonics through a tick on `S`. -/
abbrev Slow (S : Set Pt) (z : Tick) := Muted S z fast

theorem Muted.sub {T : Set Pt} (e : Muted S z mask u) (t : T ⊆ S) :
    Muted T z mask u := fun i p m x hx => e i p m x (t hx)

theorem Calm.slow (e : Calm S z u) : Slow S z u :=
  fun i p m => e.hush i p (Or.inl m)

theorem coef_product_vanish {x : Pt}
    (e : ∀ a b, Tone.Mix a b i → coef a u x = 0 ∨ coef b v x = 0) :
    coef i (u*v) x = 0 := by
  rw [coef_mul, Finset.sum_apply]
  exact sum_eq_zero fun _ ht => mul_eq_zero.mpr (e _ _ (Tone.mem_splits.mp ht))

namespace Muted

theorem add (p : Muted S z mask u) (q : Muted S z mask v) : Muted S z mask (u+v) := by
  intro i hi k x hx
  simp [p i hi k x hx, q i hi k x hx]

theorem mul (p : Muted S z mask u) (q : Muted S z mask v)
    (split : ∀ a b i : Tone, Tone.Mix a b i → mask i.k i.δ → mask a.k a.δ ∨ mask b.k b.δ) :
    Muted S z mask (u*v) := by
  intro i hi k x hx
  exact coef_product_vanish fun _ _ m => (split _ _ _ m k).imp
    (fun l => p _ (m.le_left.trans hi) l x hx)
    (fun r => q _ (m.le_right.trans hi) r x hx)

theorem ang (p : Muted S z mask u) : Muted S z mask (angDer u) := by
  intro i hi k x hx
  simp [coef_angDer, p i hi k x hx]

theorem vec (p : Muted S z mask u) (s : Fin 4) (o : IsOpen S) :
    Muted S z mask (f.vec s u) := by
  intro i hi k x hx
  have e : Set.EqOn (coef i u) 0 S := fun _ => p i hi k _
  rw [coef_vec, Z_germ (eq_germ e o hx), Z_zero]
  rfl

end Muted

private theorem fast_split (a b i : Tone) (m : Tone.Mix a b i) (k : i.k ≠ 0) :
    a.k ≠ 0 ∨ b.k ≠ 0 := by
  rw [← m.k] at k
  exact not_and_or.mp fun ⟨p, q⟩ => k (by rw [p, q, add_zero])

theorem mute_pass (hh : h.Good) (o : IsOpen S) (sub : S ⊆ f.zone h) :
    Pass h (fun _ : Unit => f) (fun u => Slow S z (u ())) where
  atom r := ((atom_twin hh r).calm f z).slow.sub sub
  add := Muted.add
  mul p q := Muted.mul p q fast_split
  ang := Muted.ang
  vec s _ p := Muted.vec p s o

/-- All expansion terms vanish at x. -/
def EndAt (h : Hub) (f : Face) (n : ℕ) (x : Pt) (w : W) :=
  ∀ j, term h f n w j x = 0

variable {w w' : W} {x : Pt}

namespace EndAt

theorem rim (p : Plain h f n w) (e : Set.EqOn w 0 (f.rim h)) :
    EndAt h f n x w := fun j => congrFun (p.exp.zero_terms e j) _

theorem ray (p : Plain h f n w) (hx : x ∈ h.cone)
    (e : ∀ᶠ s in f.tip, w (dilate s x) = 0) : EndAt h f n x w := p.exp.ray_zero hx e

theorem add (e : EndAt h f n x w) (e' : EndAt h f n x w')
    (p : Plain h f n w) (q : Plain h f n w') : EndAt h f n x (w+w') := by
  intro j; simp [p.term_add q, e j, e' j]

theorem mul (e : EndAt h f n x w) (p : Plain h f n w) (q : Plain h f m w')
    (hh : h.Good) : EndAt h f (n+m) x (w*w') := by
  intro j; simp [p.term_mul q hh, convolve, Finset.sum_apply, e _]

theorem mul_right (e : EndAt h f m x w') (p : Plain h f n w) (q : Plain h f m w')
    (hh : h.Good) : EndAt h f (n+m) x (w*w') := by rw [add_comm, mul_comm]; exact e.mul q p hh

theorem clm (e : EndAt h f n x w) (p : Plain h f n w) (L : ℂ →L[ℝ] ℂ) :
    EndAt h f n x (fun y => L (w y)) := by
  intro j
  simp only [p.term_clm, e j, map_zero]

/-- At any given x: terms vanish if at every split one factor has vanishing terms there. -/
theorem product (hh : h.Good) (p : Row h f z u) (q : Row h f z v)
    (hi : i.tick ≤ z)
    (e : ∀ a b, Tone.Mix a b i →
      EndAt h f a.n x (coef a u) ∨ EndAt h f b.n x (coef b v)) :
    EndAt h f i.n x (coef i (u*v)) := by
  intro j
  rw [coef_mul, Plain.term_sum, Finset.sum_apply, Finset.sum_apply]
  · apply sum_eq_zero
    intro t ht
    have m := Tone.mem_splits.mp ht
    rw [← m.n]
    have l := p _ (m.le_left.trans hi)
    have r := q _ (m.le_right.trans hi)
    rcases e _ _ m with l'|r'
    · exact l'.mul l r hh j
    · exact r'.mul_right l r hh j
  · intro t ht
    have m := Tone.mem_splits.mp ht
    rw [← m.n]
    exact (p _ (m.le_left.trans hi)).mul (q _ (m.le_right.trans hi)) hh

end EndAt

/-- No fast harmonics to all powers (in a sector), through a tick. -/
structure Echo (h : Hub) (f : Face) (S : Set Pt) (z : Tick) (u : Sheet) : Prop where
  row : Row h f z u
  van (i : Tone) (_ : i.tick ≤ z) (_ : i.k ≠ 0) : ∀ x ∈ S, EndAt h f i.n x (coef i u)

theorem echo (p : Row h f z u) (q : Slow (f.zone h) z u) : Echo h f S z u :=
  ⟨p, fun i hi k _ _ => EndAt.rim (p i hi)
    (fun _ hx => q i hi k _ (Face.zone_of hx))⟩

theorem echo_pass (hh : h.Good) (o : IsOpen S) (sub : S ⊆ h.cone) :
    Pass h (fun _ : Unit => f) (fun u => Echo h f S z (u ())) where
  atom r := echo (.atom hh r) ((atom_twin hh r).calm f z).slow
  add p q := ⟨p.row.add q.row, fun i t k x hx =>
    (p.van i t k x hx).add (q.van i t k x hx) (p.row i t) (q.row i t)⟩
  ang p := ⟨p.row.ang, fun i t k x hx => (p.van i t k x hx).clm (p.row i t) (timesCLM _)⟩
  mul p q := ⟨p.row.mul q.row hh, fun i t k x hx => EndAt.product hh p.row q.row t fun a b m =>
    (fast_split a b i m k).imp (fun h => p.van a (m.le_left.trans t) h x hx)
      fun h => q.van b (m.le_right.trans t) h x hx⟩
  vec s u p := ⟨p.row.vec s, fun i t k x hx j => by
    have e : Set.EqOn (term h f _ (coef i (u ())) j) 0 S :=
      fun y hy => p.van i t k y hy j
    simp only [coef_vec, (p.row i t).term_vec, rimZ]
    rw [chop_mem (sub hx), Z_germ (eq_germ e o hx), Z_zero]
    rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
