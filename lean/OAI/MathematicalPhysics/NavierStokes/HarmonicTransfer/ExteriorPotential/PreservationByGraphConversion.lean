module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.NonlinearVacuumMapsOnGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Preservation by graph conversion

The nonlinear maps from the graph construction preserve many structures:
real fields, analytic families, envelope-rate conditions, exact agreement
on time intervals. To prove this once, take an arbitrary predicate of
families and check its stability under algebra operations, a few linear
operators (including derivatives and flat vacuum), and pointwise limits.

Families can even live on different tiles (needed for comparing two
solves on a time slice). We split off `TaylorInvariant`: neither time
differentiation nor flat vacuum preservation assumed. This already gives
incident operators. With preservation by the single flat potential
on one side, it also gives velocity, potential etc. on that side.
With time differentiation, also Bernoulli and pressure.
For homogeneous families (one common tile), `Invariant` collects the
full hypotheses; all outputs are preserved.

-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

variable [Scale]

section Heterogeneous

variable {ι : Type*} {τ : ι → Tile 𝓡}

abbrev SheetsOver (τ : ι → Tile 𝓡) := ∀ i, Sheet (τ i)

/-- Closure under a sheet operation. -/
abbrev PreservedBy (P : SheetsOver τ → Prop) (D : ∀ i, Sheet (τ i) → Sheet (τ i)) : Prop :=
  ∀ ⦃f⦄, P f → P (fun i => D i (f i))

/-- A property preserved by radial Taylor algebra.
The limiting arguments need only converge on the indicated parameter
range `S`, so inputs like `Valid y` are also needed there only. -/
structure TaylorInvariant (P : (SheetsOver τ) → Prop) (S : Set ι) : Prop where
  one : P (fun _ => 1)
  add {f g} : P f → P g → P (fun i => f i + g i)
  smul {f} (r : 𝓒) (hr : star r = r) : P f → P (fun i => r • f i)
  mul {f g} : P f → P g → P (fun i => f i * g i)
  dz {f} : P f → P (fun i => Packet.dz (f i))
  da {f} : P f → P (fun i => Packet.da (f i))
  gz {f} : P f → P (fun i => Packet.gz (f i))
  red {f} : P f → P (fun i => Packet.red (f i))
  lim (f : ℕ → SheetsOver τ) {g : SheetsOver τ} (hf : ∀ n, P (f n))
    (hg : ∀ i ∈ S, Tendsto (fun n => f n i) atTop (𝓝 (g i))) : P g

variable {P : (SheetsOver τ) → Prop} {S : Set ι}

namespace TaylorInvariant

variable (h : TaylorInvariant P S) {f g y : SheetsOver τ} {v : ∀ i, Dir → Sheet (τ i)}
include h

theorem neg (hf : P f) : P (fun i => -f i) := by
  simpa only [neg_one_smul] using h.smul (-1) (by simp) hf

theorem sub (hf : P f) (hg : P g) : P (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add hf (h.neg hg)

theorem zero : P (fun _ => 0) := by simpa only [sub_self] using h.sub h.one h.one

theorem pow (hf : P f) (n : ℕ) : P (fun i => f i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using h.one
  | succ n ih => simpa only [pow_succ] using h.mul ih hf

theorem two_mul (hf : P f) : P (fun i => 2 * f i) := by
  simpa only [_root_.two_mul] using h.add hf hf

theorem half : P (fun _ => ExteriorPotential.half) := h.smul _ (by simp) h.one

theorem fac (n : ℕ) (hf : P f) : P (fun i => (n + 1 : 𝓒)⁻¹ • f i) :=
  h.smul _ (by simp) hf

theorem of_sum (g : ∀ i, ℕ → Sheet (τ i)) (hg : ∀ n, P (fun i => g i n))
    (hf : ∀ i ∈ S, HasSum (g i) (f i)) : P f := by
  refine h.lim (fun n i => ∑ k ∈ Finset.range n, g i k) ?_
    (fun i hi => (hf i hi).tendsto_sum_nat)
  intro n
  induction n with
  | zero => simpa using h.zero
  | succ n ih => simpa only [Finset.sum_range_succ] using h.add ih (hg n)

theorem transport (time : PreservedBy P (fun _ => Packet.dt)) (hf : P f) :
    P (fun i => Packet.dt (f i) + (U : 𝓒) • Packet.dz (f i)) :=
  h.add (time hf) (h.smul _ (by simp) (h.dz hf))

theorem bernTerm (time : PreservedBy P (fun _ => Packet.dt))
    (hy : P y) (hv : ∀ d, P (fun i => v i d)) :
    P (fun i => ExteriorPotential.bernTerm (y i) (v i)) :=
  h.sub
    (h.sub (h.mul (hv .w) (h.transport time hy)) (h.mul h.half (h.pow (hv .z) 2)))
    (h.mul hy (h.add (h.pow (hv .a) 2) (h.pow (hv .w) 2)))

theorem taylor (hv : ∀ d, P (fun i => v i d)) (n d) : P (fun i => taylorFrom (v i) n d) := by
  induction n generalizing d with
  | zero => exact hv d
  | succ n ih =>
    cases d
    · exact h.fac n (h.dz (ih .w))
    · exact h.sub (h.fac n (h.da (ih .w))) (h.two_mul (ih .a))
    · exact h.sub (h.fac n (h.sub (h.neg (h.dz (ih .z))) (h.da (ih .a)))) (h.two_mul (ih .w))

private theorem inc' (hf : P f) (hg : P g) (d) : P (fun i => inc (f i) (g i) d) := by
  cases d
  · exact h.gz hf
  · exact h.da hf
  · exact hg

variable [∀ i, FrameCap ((τ i).prod zTile)]

theorem val (ok : ∀ i ∈ S, Valid (y i)) (hy : P y) (hv : ∀ d, P (fun i => v i d)) (d) :
    P (fun i => (balcony (y i)).val (v i) d) :=
  h.of_sum (fun i => (balcony (y i)).term (v i) d)
    (fun n => h.mul (h.pow (h.sub hy h.half) n) (h.taylor hv n d))
    (fun i hi => (ok i hi).reach.hasSum_val _ _)

theorem prim (ok : ∀ i ∈ S, Valid (y i)) (hy : P y) (hv : ∀ d, P (fun i => v i d)) (d) :
    P (fun i => (balcony (y i)).prim (v i) d) :=
  h.of_sum (fun i => (balcony (y i)).intTerm (v i) d)
    (fun n => h.fac n (h.mul (h.pow (h.sub hy h.half) (n + 1)) (h.taylor hv n d)))
    (fun i hi => (ok i hi).reach.hasSum_prim _ _)

variable (ok : ∀ i ∈ S, Valid (y i)) (hy : P y) (hf : P f) (hg : P g)
include ok hy hf hg

theorem incVel (d) : P (fun i => incVel (y i) (f i) (g i) d) :=
  h.val ok hy (h.inc' hf hg) d

theorem incInt (d) : P (fun i => incInt (y i) (f i) (g i) d) :=
  h.prim ok hy (h.inc' hf hg) d

theorem incPot : P (fun i => incPot (y i) (f i) (g i)) :=
  h.add hf (h.red (h.incInt ok hy hf hg _))

theorem incCorr : P (fun i => incCorr (y i) (f i) (g i)) :=
  h.add (h.gz (h.incInt ok hy hf hg _)) (h.da (h.incInt ok hy hf hg _))

end TaylorInvariant

variable [Vacuum]

namespace TaylorInvariant
variable (h : TaylorInvariant P S) {s : Side} {f : SheetsOver τ}
  (wall : PreservedBy P (fun _ => flatPot s))
include h wall

theorem flatVel (hf : P f) (d) : P (fun i => ExteriorPotential.flatVel s (f i) d) :=
  h.inc' (wall hf) (h.red hf) d

variable [∀ i, FrameCap ((τ i).prod zTile)] {y : SheetsOver τ}
  (ok : ∀ i ∈ S, Valid (y i)) (hy : P y)
include ok hy

theorem flatInt (hf : P f) (d) : P (fun i => ExteriorPotential.flatInt s (y i) (f i) d) :=
  h.prim ok hy (h.flatVel wall hf) d

variable [WallLaws] (hf : P f)
include hf

theorem cvt : P (fun i => ExteriorPotential.cvt s (y i) (f i)) := by
  refine h.lim (fun n i => (update s (y i) (f i))^[n] (f i)) ?_
    (fun i hi => tendsto_cvt s (ok i hi) _)
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have H := h.flatInt wall ok hy ih
    exact h.add (h.add hf (h.gz (H .z))) (h.da (H .a))

theorem vel (d) : P (fun i => vel s (y i) (f i) d) := by
  simp only [vel_series]
  exact h.val ok hy (h.flatVel wall (h.cvt wall ok hy hf)) d

theorem intVel (d) : P (fun i => intVel s (y i) (f i) d) := by
  simp only [intVel_series]
  exact h.flatInt wall ok hy (h.cvt wall ok hy hf) d

theorem pot : P (fun i => pot s (y i) (f i)) := by
  simp only [pot_eq]
  exact h.add (wall (h.cvt wall ok hy hf)) (h.red (h.intVel wall ok hy hf .w))

variable (time : PreservedBy P (fun _ => Packet.dt))
include time

theorem bern : P (fun i => bern s (y i) (f i)) :=
  h.bernTerm time hy (h.vel wall ok hy hf)

theorem pressure : P (fun i => pressure s (y i) (f i)) := by
  simp only [pressure_eq]
  exact h.add (h.neg (h.transport time (h.pot wall ok hy hf))) (h.red (h.bern wall ok hy hf time))

end TaylorInvariant

end Heterogeneous

variable {τ : Tile 𝓡} {ι : Type*} {P : (ι → Sheet τ) → Prop} {S : Set ι}

theorem TaylorInvariant.incOutputs
    [FrameCap (τ.prod zTile)] (h : TaylorInvariant P S) {y f g : ι → Sheet τ}
    (ok : ∀ i ∈ S, Valid (y i)) (hy : P y) (hf : P f) (hg : P g) :
    IncOutputs fun k => P (fun i => k (y i) (f i) (g i)) where
  incVel := h.incVel ok hy hf hg
  incInt := h.incInt ok hy hf hg
  incPot := h.incPot ok hy hf hg
  incCorr := h.incCorr ok hy hf hg

section
variable [Vacuum]

/-- Full preservation. -/
structure Invariant (P : (ι → Sheet τ) → Prop) (S : Set ι) : Prop extends TaylorInvariant P S where
  dt ⦃f⦄ : P f → P (fun i => Packet.dt (f i))
  flatPot (s) ⦃f⦄ : P f → P (fun i => ExteriorPotential.flatPot s (f i))
  flatPotOut {f} : P f → P (fun i => ExteriorPotential.flatPotOut (f i))

theorem Invariant.outputs [FrameCap (τ.prod zTile)] [WallLaws]
    (h : Invariant P S) {y f : ι → Sheet τ}
    (ok : ∀ i ∈ S, Valid (y i)) (hy : P y) (hf : P f) :
    Outputs fun g => P (fun i => g (y i) (f i)) := by
  have ho : P (fun i => potOut (y i) (f i)) := by
    simp only [potOut_eq]
    exact h.add (h.flatPotOut (h.cvt (h.flatPot _) ok hy hf)) (h.intVel (h.flatPot _) ok hy hf .w)
  exact {
    cvt := fun s => h.cvt (h.flatPot s) ok hy hf
    vel := fun s => h.vel (h.flatPot s) ok hy hf
    intVel := fun s => h.intVel (h.flatPot s) ok hy hf
    pot := fun s => h.pot (h.flatPot s) ok hy hf
    potOut := ho
    bern := fun s => h.bern (h.flatPot s) ok hy hf h.dt
    pressure := fun s => h.pressure (h.flatPot s) ok hy hf h.dt
    pressureOut := by
      simp only [pressureOut_eq]
      exact h.add (h.neg (h.transport h.dt ho)) (h.bern (h.flatPot _) ok hy hf h.dt)
    flatPot := fun s => h.flatPot s hf
    flatPotOut := h.flatPotOut hf
    flatVel := fun s => h.flatVel (h.flatPot s) hf
  }

end

/-! ## Analytic discs and reality -/

theorem taylorInvariant_disc : TaylorInvariant (τ := fun _ => τ) Disc {t : 𝓡 | ‖t‖ < 1} where
  one := Disc.const 1
  add := Disc.add
  smul r _ := Disc.smul (Disc.const r)
  mul := Disc.mul
  dz hf := hf.cmap dz
  da hf := hf.cmap da
  gz hf := hf.cmap gz
  red hf := hf.cmap red
  lim _ _ hf hg := Disc.of_tendsto hf hg

theorem taylorInvariant_real :
    TaylorInvariant (fun f : Unit → Sheet τ => star (f ()) = f ()) univ where
  one := star_one _
  add hf hg := by rw [star_add, hf, hg]
  smul r hr hf := by rw [star_smul, hr, hf]
  mul hf hg := by rw [star_mul, hf, hg, mul_comm]
  dz hf := by rw [dz, ← pd_star, hf]
  da hf := by rw [← da_star, hf]
  gz hf := by rw [← gz_star, hf]
  red hf := by rw [← red_star, hf]
  lim _ _ hf hg := (isClosed_eq continuous_star continuous_id).mem_of_tendsto
    (hg () trivial) (.of_forall hf)

theorem bernTerm_disc {y : 𝓡 → Sheet τ} {v : 𝓡 → Dir → Sheet τ} (dy : Disc y)
    (dv : ∀ d, Disc (fun z => v z d)) : Disc (fun z => bernTerm (y z) (v z)) :=
  taylorInvariant_disc.bernTerm (fun _ hf => hf.cmap dt) dy dv

-- Template for combining any number of properties known on
-- the same set of outputs: start with (Inc)Outputs.core.imp.
lemma IncOutputs.core {τ : Tile 𝓡} :
    IncOutputs (τ := τ) (fun f => ∀ {P}, IncOutputs P → P f) where
  incVel d {_} h := h.incVel d
  incInt d {_} h := h.incInt d
  incPot {_} h := h.incPot
  incCorr {_} h := h.incCorr

section
variable [FrameCap (τ.prod zTile)]

theorem inc_real {y p w : Sheet τ} (h : Valid y)
    (hy : star y = y) (hp : star p = p) (hw : star w = w) :
    IncOutputs fun g => star (g y p w) = g y p w :=
  taylorInvariant_real.incOutputs (y := fun _ => y) (f := fun _ => p) (g := fun _ => w)
    (fun _ _ => h) hy hp hw

theorem inc_disc {y p w : 𝓡 → Sheet τ} (hy : Disc y) (hp : Disc p) (hw : Disc w)
    (h : ∀ t, ‖t‖ < 1 → Valid (y t)) :
    IncOutputs fun g => Disc fun t => g (y t) (p t) (w t) :=
  taylorInvariant_disc.incOutputs h hy hp hw

end

variable [Vacuum]

lemma Outputs.core {τ : Tile 𝓡} :
    Outputs (τ := τ) (fun f => ∀ {P}, Outputs P → P f) where
  cvt s {_} h := h.cvt s
  vel s d {_} h := h.vel s d
  intVel s d {_} h := h.intVel s d
  pot s {_} h := h.pot s
  potOut {_} h := h.potOut
  bern s {_} h := h.bern s
  pressure s {_} h := h.pressure s
  pressureOut {_} h := h.pressureOut
  flatPot s {_} h := h.flatPot s
  flatPotOut {_} h := h.flatPotOut
  flatVel s d {_} h := h.flatVel s d

private theorem invariant_disc : Invariant (τ := τ) Disc {t : 𝓡 | ‖t‖ < 1} where
  toTaylorInvariant := taylorInvariant_disc
  dt _ hf := hf.cmap dt
  flatPot s _ hf := hf.cmap (flatPot s)
  flatPotOut hf := hf.cmap flatPotOut

section
variable [FrameCap (τ.prod zTile)] [WallLaws]

private theorem invariant_real : Invariant (fun f : Unit → Sheet τ => star (f ()) = f ()) univ where
  toTaylorInvariant := taylorInvariant_real
  dt _ hf := by rw [dt, ← pd_star, hf]
  flatPot s _ hf := by rw [← WallLaws.flatPot_star, hf]
  flatPotOut hf := by rw [← WallLaws.flatPotOut_star, hf]

theorem all_real {y f : Sheet τ} (h : Valid y) (hy : star y = y) (hf : star f = f) :
    Outputs fun g => star (g y f) = g y f :=
  invariant_real.outputs (y := fun _ => y) (f := fun _ => f)
    (fun _ _ => h) hy hf

theorem all_disc {y f : 𝓡 → Sheet τ} (hy : Disc y) (hf : Disc f)
    (h : ∀ t, ‖t‖ < 1 → Valid (y t)) :
    Outputs fun g => Disc (fun t => g (y t) (f t)) :=
  invariant_disc.outputs h hy hf

theorem all_rigOn {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {y f : X → Sheet τ} {S : Set X} (hy : RigOn y S) (hf : RigOn f S)
    (h : ∀ x ∈ S, Valid (y x)) :
    Outputs fun g => RigOn (fun x => g (y x) (f x)) S :=
  Outputs.core.imp fun _ pick _ hp hs =>
    pick (all_disc (hy hp hs) (hf hp hs) fun t ht => h _ (hs t ht))

lemma fullPressure_disc (e) {y f p w : 𝓡 → Sheet τ}
    (dy : Disc y) (df : Disc f) (dp : Disc p) (dw : Disc w)
    (h : ∀ z, ‖z‖ < 1 → Valid (y z)) :
    Disc (fun z => fullPressure e (y z) (f z) (p z) (w z)) := by
  have u := all_disc dy df h
  have v := inc_disc dy dp dw h
  have pot : Disc (fun z => fullPot e (y z) (f z) (p z) (w z)) :=
    (u.pot e).add v.incPot
  have bern : Disc (fun z => fullBern e (y z) (f z) (p z) (w z)) :=
    bernTerm_disc dy (fun d => (u.vel e d).add (v.incVel d))
  exact (taylorInvariant_disc.transport (fun _ hf => hf.cmap dt) pot).neg.add (bern.cmap red)

end

/-- Basic properties, including preservation of horizontal structure and
startup agreement. -/
class API : Prop extends Global where
  all_macro {w} {y f : Skt} (h : Valid y) (hy : Macro w y) (hf : Macro w f) :
    Outputs fun g => Macro w (g y f)
  all_silent_sub {y f y' f' : Skt} (h : Valid y) (h' : Valid y')
    (hy : Silent (y - y')) (hf : Silent (f - f')) : Outputs fun g => Silent (g y f - g y' f')

export API (all_macro all_silent_sub)

theorem all_silent [API] {y f : Skt} (h : Valid y) (hf : Silent f) :
    Outputs fun g => Silent (g y f) := by
  have hy : Silent (y - y) := by rw [sub_self]; exact fun _ _ _ _ => rfl
  have s := all_silent_sub h h hy (show Silent (f - 0) by rwa [sub_zero])
  exact Outputs.core.imp fun g pick => by
    have hs := pick s
    rwa [pick (all_zero h), sub_zero] at hs

theorem all_good [API] {w} {y f : Skt} (h : Valid y)
    (hy : Macro w y) (ry : star y = y) (hf : Good w f) :
    Outputs fun g => Good w (g y f) :=
  Outputs.core.imp fun _ pick => ⟨pick (all_macro h hy hf.macro),
    pick (all_silent h hf.silent), pick (all_real h ry hf.real)⟩

end HarmonicTransfer.ExteriorPotential

end

end OAI.MathematicalPhysics.NavierStokes
