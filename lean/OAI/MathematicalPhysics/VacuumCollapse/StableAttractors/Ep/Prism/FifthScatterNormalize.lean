module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoreLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Scatter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamResponseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism.FifthScatterPrintPolar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI

/-!
# Scaling and principal formulas for bare operations

We work on an installed row driving a link or a print port.
We use general, much coarser, Cauchy estimates (including frequency-cap
bounds and causality) already proved by the Beam engine. In particular
they give the multilinear rules collected here. Scaling on each leaf
allows us to restrict the principal work to the case of inputs of
unit size. No scaling is built into the screen estimates; we scale
before stationary phase.

Thus we pass from CoreLaw to sharp estimates, using the row-integral
theory of Kernel:

* For links: split accuracy of the formula with phase; the approximation
  by the nominal formula without phase; stationary and central
  approximations and thin-label savings; localized insertion.
* For printing: polarization compares to a single matrix integral.
  The same helicity and stationary-phase reductions give the needed
  power accuracy on weak channels jointly with positive-channel detection.

Private implementation file for the final scatter assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism

set_option autoImplicit false
noncomputable section

open scoped Price Sat.Tactic

open Fifth Fifth.Scatter

variable {g : ℋ Gate} {k i : ℋ Addr} {u v : ℋ (Addr → Profile)}
variable {p q : ℝ}

local notation "R" => g.recipe.row k
local notation "I" => Far.Row.inputs R

theorem modt_product {zs : ℋ (Addr → ℂ)} {r : ℋ Far.Row}
    (hc : Ev (r.inputs.card = 3 ∨ r.inputs.card = 4))
    (hz : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → K.Modt (zs i)) :
    K.Modt (∏ i ∈ r.inputs, zs i) := by
  refine RowCost.product (fun _ => K.Modt) (K.const_bd _).modt ?_ ?_ hc (.zero hz)
  · rintro _ _ _ _ ⟨_, hx⟩ ⟨_, hy⟩; exact (hx.mul hy).modt
  · rintro _ _ _ _ ⟨_, hx⟩ _ e; exact (hx.congr e).modt

variable [Epoch]

-- We use cap 0.051 at full strength. Corresponding trace cap:

local notation "traceCap" => (0.051 - a)
local notation "Good" => LFGood 0.051 1.001
local notation "OK" => LeafOK g k traceCap

/-- Make the input costs uniform without tracking them. -/
theorem ripe (hu : OK u) : ∃ p, Ripe R 0.051 p u := by
  obtain ⟨b, hb⟩ := Scale.Modt.uniform (K := K) (f := fun iy : Addr × X 3 => u iy.1 iy.2)
    (P := fun iy => Ev (iy.1 ∈ I)) (by sati)
    (fun iy hi => (hu iy.1 hi).elim fun _ hr => (hr.pays iy.2).modt)
  refine ⟨-b, fun i hi => ?_⟩
  obtain ⟨_, hr⟩ := hu i hi
  exact hr.renew fun y => by rw [neg_neg]; exact .of_le (hb (i, y) hi)

/-! ## Multilinearity and rough rules

Compose the Beam row and leg rules at full cap; by the generic rules
the profiles remain rapid at *some* costs. The core rough bound at
unit input size then gives a useful actual cost after scaling.
-/

/-- Installed row with a working output. -/
structure Key (g : ℋ Gate) (k : ℋ Addr) : Prop where
  gate : OnBoard g
  key : Ev (k ∈ g.recipe.keys)
  drives : Ev ((g.recipe.row k).out ∈ g.links ∨ g.Printing (g.recipe.row k).out)

variable {e e' : ℋ LF} {n : ℋ ℤ}

section
variable [BeamOK]

theorem high (he : Good e) : BeamLF 0.051 e :=
  ⟨⟨by have : Ladder := inferInstance; price only, le_rfl⟩, he⟩

/-- Power dividing out the row price from launch and transit. -/
def factor [Cur] (g : Gate) (k : Addr) : ℝ :=
  K.val ^ (-(1-a + delay (g.shift (g.recipe.row k).out)))

namespace Key

variable (h : Key g k)
include h
local notation "o" => Far.Row.out R

theorem valid : RowValid g k := ⟨h.gate.valid, h.key⟩

theorem row (j : ℋ ℤ) (hn : Tone n) : RowLaw g j R n 0.051 :=
  rowLaw h.gate j (h.key.mono fun hk => ⟨_, hk, rfl⟩) hn _

omit [BeamOK] in
theorem cell (j : ℋ ℤ) : Ev (Cell.gate g j).Ok :=
  Ev.mono h.gate fun hg => Cell.gate_ok hg _

theorem output : Ev (o ∈ g.outs) :=
  h.valid.wf.mono fun w => w.out_mem

theorem working (j : ℋ ℤ) : Ev ((Cell.flight (g.port o) j).Ok) :=
  h.gate.flight_valid h.output j

theorem budget : K.Modt (factor g k) :=
  (Cv.mag_rpow K (cv_const.add (h.gate.flight_cv h.output 0)).neg).1.modt

theorem through (j : ℋ ℤ) (hn : Tone n) : Cell.PassLaw (Cell.flight (g.port o) j) o n 0.051 :=
  Cell.passLaw (h.working j)
    (by evt []; rw [Cell.inputs_flight]; exact Finset.mem_singleton_self _) hn _

theorem rapid (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) :
    ∃ p, K.Rapid traceCap p (g.rawBare e j k n u) := by
  obtain ⟨_, hu⟩ := ripe hu
  obtain ⟨_, b⟩ := h.budget
  exact ⟨_, ((h.through j hn).rapid (high he) ((h.row j hn).rapid (high he) hu)).smul b⟩

theorem sync (hn : Tone n) (he : Good e) (he' : Good e') (j : ℋ ℤ)
    (hu : OK u) (hv : OK v)
    {τ : RefTime} (ht : τ.has (mark (j + g.shift o)))
    (hh : τ.Agrees (rootView (.gate g.addr) j) e e')
    (hs : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Similar (u i) (v i)) :
    K.Similar (g.rawBare e j k n u) (g.rawBare e' (j + τ.epochs) k n v) := by
  obtain ⟨_, hu⟩ := ripe hu
  obtain ⟨_, hv⟩ := ripe hv
  have tt : τ.has (mark (Cell.flight (g.port o) j).outEp) :=
    ht.congr ((h.gate.flight_end o j).mono fun e => congrArg _ e.symm)
  have ts : τ.has (mark j) := Cell.earlier_epoch (h.working j) τ tt
  exact ((h.through j hn).sync (high he) (high he')
    ((h.row j hn).rapid (high he) hu)
    ((h.row (j + τ.epochs) hn).rapid (high he') hv) tt
    (fun x hx => hh x (Cell.view_rootView (h.working j) x hx).1)
    ((h.row j hn).sync (high he) (high he') hu hv ts
      (fun x hx => hh x (Cell.view_rootView (h.cell j) x hx).1) hs)).smul h.budget

omit h [BeamOK] in
theorem self (view : View K (X 4)) : RefTime.here.Agrees view e e :=
  RefTime.here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero

theorem congr (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) (hv : OK v)
    (hs : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Similar (u i) (v i)) :
    K.Similar (g.rawBare e j k n u) (g.rawBare e j k n v) := by
  simpa only [RefTime.here, add_zero] using
    h.sync hn he he j hu hv (RefTime.here_has _) (self _) hs

theorem plot (hn : Tone n) {m : PlotKind} {e : ℋ (ℝ → LF)}
    (he : ∀ t : ℋ ℝ, K.PlotDom m t → Good (e t)) (j : ℋ ℤ)
    {u : ℋ (ℝ → Addr → Profile)} (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Ripe R 0.051 p (u t))
    (pe : lfView.Plot m e)
    (pu : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Plots m (fun t => u t i)) :
    K.Plots m (fun t => g.rawBare (e t) j k n (u t)) := by
  have l := fun t ht => high (he t ht)
  exact ((h.through j hn).plot l
    (fun t ht => (h.row j hn).rapid (l t ht) (hu t ht))
    (fun x hx => pe x (Cell.view_sub _ x hx).1)
    ((h.row j hn).plot l hu (fun x hx => pe x (Cell.view_sub _ x hx).1) pu)).smul
    (.const h.budget)

/-! To prove multilinearity for `g.rawBare`: at launch we have the desired
rule from `RowLaw`, after possibly adjusting inputs by negligible amounts;
at receipt use congruence and linearity of `pass` to finish. -/

theorem launch (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) :
    ∃ p, K.Rapid traceCap p (rowOp e g j R n u) := by
  obtain ⟨_, hu⟩ := ripe hu
  exact ⟨_, (h.row j hn).rapid (high he) hu⟩

theorem launch_congr (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) (hv : OK v)
    (hs : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Similar (u i) (v i)) :
    K.Similar (rowOp e g j R n u) (rowOp e g j R n v) := by
  obtain ⟨_, hu⟩ := ripe hu
  obtain ⟨_, hv⟩ := ripe hv
  simpa only [RefTime.here, add_zero] using
    (h.row j hn).sync (high he) (high he) hu hv (RefTime.here_has _) (self _) hs

/-- Finish a comparison. `hm` at launch, `ht` on the through-map,
`heq` for combining the result with the scaling factor. -/
theorem land (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u)
    {F T G : ℋ Profile} (hf : K.Rapid traceCap p F)
    (hm : K.Similar (rowOp e g j R n u) F)
    (ht : K.Similar ((Cell.flight (g.port o) j).pass e o n F) T)
    (heq : Ev (factor g k • T = G)) :
    K.Similar (g.rawBare e j k n u) G := by
  obtain ⟨_, hr⟩ := h.launch hn he j hu
  have hs := (h.through j hn).sync (high he) (high he) hr hf (RefTime.here_has _) (self _) hm
  simp only [RefTime.here, Cell.shift_zero] at hs
  exact ((hs.trans ht).smul h.budget).trans (.of_eq heq)

theorem scale (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) (hv : OK v)
    {zs : ℋ (Addr → ℂ)} (hz : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Modt (zs i))
    (hs : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Similar (u i) (zs i • v i)) :
    K.Similar (g.rawBare e j k n u) ((∏ i ∈ I, zs i) • g.rawBare e j k n v) := by
  have zv : OK (fun i => zs i • v i) := by
    intro i hi
    obtain ⟨_, vv⟩ := hv i hi
    obtain ⟨_, zz⟩ := hz i hi
    exact ⟨_, vv.smul zz⟩
  obtain ⟨_, rv⟩ := ripe hv
  have hm := (h.launch_congr hn he j hu zv hs).trans ((h.row j hn).smul (high he) rv hz)
  obtain ⟨_, vv⟩ := h.launch hn he j hv
  obtain ⟨_, zz⟩ := modt_product h.valid.card hz
  exact h.land hn he j hu (vv.smul zz) hm
    (((h.through j hn).linear (high he)).smul vv zz.modt) (Ev.all (smul_comm ..))

theorem flip (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) (hv : OK v)
    (hs : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Similar (u i) (star (v i))) :
    K.Similar (g.rawBare e j k (-n) u) (star (g.rawBare e j k n v)) := by
  have zv : OK (star v) := fun i hi => (hv i hi).imp fun _ h => h.star
  obtain ⟨_, rv⟩ := ripe hv
  have hm := (h.launch_congr hn.neg he j hu zv hs).trans ((h.row j hn).flip (high he) rv)
  obtain ⟨_, vv⟩ := h.launch hn he j hv
  exact h.land hn.neg he j hu vv.star hm
    ((h.through j hn).flip (high he) vv) (Ev.all (star_smul ..).symm)

omit h [BeamOK] in
theorem update (hu : OK u) {y : ℋ Profile} (hy : K.Rapid traceCap p y) :
    OK (Function.update u i y) := by
  intro l hl
  by_cases e : Ev (l = i)
  · exact ⟨_, hy.congr (by evt [e]; simp [e])⟩
  exact (hu l hl).imp fun _ h => h.congr
    ((Ev.not_iff.mpr e).mono fun ne => (Function.update_of_ne ne ..).symm)

omit h [BeamOK] in
theorem plus {v w : ℋ Profile} (hv : K.Rapid traceCap p v) (hw : K.Rapid traceCap q w) :
    K.Rapid traceCap (min p q) (v+w) :=
  (hv.mono le_rfl (min_le_left ..)).add (hw.mono le_rfl (min_le_right ..))

theorem launch_update (hn : Tone n) (he : Good e) (j : ℋ ℤ) (hu : OK u) (hv : OK v)
    {y : ℋ Profile} (hy : K.Rapid traceCap p y) (ha : K.Similar (u i) y)
    (hs : ∀ l : ℋ Addr, Ev (l ∈ I) → Ev (l ≠ i) → K.Similar (u l) (v l)) :
    K.Similar (rowOp e g j R n u) (rowOp e g j R n (Function.update v i y)) := by
  apply h.launch_congr hn he j hu (update hv hy)
  intro l hl
  by_cases e : Ev (l = i)
  · exact ha.congr (by evt [e]; rw [e]) (by evt [e]; simp [e])
  have ne := Ev.not_iff.mpr e
  exact (hs l hl ne).congr (Ev.all rfl) (by evt [ne]; simp [ne])

theorem add (hn : Tone n) (he : Good e) (j : ℋ ℤ) {w : ℋ (Addr → Profile)}
    (hw : OK w) (hu : OK u) (hv : OK v) (hi : Ev (i ∈ I))
    (ha : K.Similar (w i) (u i + v i))
    (hs : ∀ l : ℋ Addr, Ev (l ∈ I) → Ev (l ≠ i) →
      K.Similar (w l) (u l) ∧ K.Similar (w l) (v l)) :
    K.Similar (g.rawBare e j k n w) (g.rawBare e j k n u + g.rawBare e j k n v) := by
  obtain ⟨_, ru⟩ := ripe hu
  obtain ⟨_, ri⟩ := hv i hi
  -- Update `u` by `u i + v i` or `v i`. These match `w` and `v`, respectively.
  have hs₁ := h.launch_update hn he j hw hu (plus (ru i hi) ri) ha
    (fun l hl ne => (hs l hl ne).1)
  have hs₂ := (h.launch_update hn he j hv hu ri .refl
    (fun l hl ne => (hs l hl ne).2.symm.trans (hs l hl ne).1)).symm
  have hm := hs₁.trans (((h.row j hn).add (high he) hi ru ri).trans (.add .refl hs₂))
  obtain ⟨_, uu⟩ := h.launch hn he j hu
  obtain ⟨_, vv⟩ := h.launch hn he j hv
  exact h.land hn he j hw (plus uu vv) hm
    (((h.through j hn).linear (high he)).add uu vv) (Ev.all (smul_add ..))

theorem scale_one (hn : Tone n) (he : Good e) (j : ℋ ℤ)
    (hu : OK u) (hv : OK v) (hi : Ev (i ∈ I))
    {z : ℋ ℂ} (hz : K.Modt z) (ha : K.Similar (u i) (z • v i))
    (hs : ∀ l : ℋ Addr, Ev (l ∈ I) → Ev (l ≠ i) → K.Similar (u l) (v l)) :
    K.Similar (g.rawBare e j k n u) (z • g.rawBare e j k n v) := by
  let zs : ℋ (Addr → ℂ) := fun l => if l = i then z else 1
  have leaf (l : ℋ Addr) (hl : Ev (l ∈ I)) :
      K.Modt (zs l) ∧ K.Similar (u l) (zs l • v l) := by
    by_cases e : Ev (l = i)
    · obtain ⟨_, hz⟩ := hz
      exact ⟨(hz.congr (by evt [e]; simp [zs, e])).modt,
        ha.congr (by evt [e]; rw [e]) (by evt [e]; simp [zs, e])⟩
    have ne := Ev.not_iff.mpr e
    exact ⟨((K.const_bd (1 : ℂ)).congr (by evt [ne]; simp [zs, ne])).modt,
      (hs l hl ne).congr (Ev.all rfl) (by evt [ne]; simp [zs, ne])⟩
  exact (h.scale hn he j hu hv (fun l hl => (leaf l hl).1) (fun l hl => (leaf l hl).2)).trans
    (.of_eq (by evt [hi]; simp [zs, hi]))

end Key

/-! ### Scaling to a target cost -/

/-- An input scaled on each leaf. -/
structure Rescale (r : ℋ Far.Row) (q : ℝ) (u v : ℋ (Addr → Profile))
    (z : ℋ (Addr → ℝ)) : Prop where
  eq : Ev (∀ i, u i = z i • v i)
  modt (i : ℋ Addr) : Ev (i ∈ r.inputs) → K.Modt (z i)
  prod : K.Bd q (∏ i ∈ r.inputs, z i)

omit [Epoch] [BeamOK] in
/-- Scale a `RowCost` input `u` at leaf of cost `b` as `K^(b-q) u`.
Typically the scaled leaf meets a unit-cost condition `Q`. Return the
scaled family and the inverse multipliers, including a bound on the
product (allowing a total loss `4*q` compared to scaling at `q=0`,
since at most four leaves). -/
theorem rescale {r : ℋ Far.Row} (hc : Ev (r.inputs.card = 3 ∨ r.inputs.card = 4))
    {P : (ℋ Addr) → ℝ → Prop} (hu : RowCost r p P) (hq : 0 ≤ q)
    (Q : (ℋ Addr) → (ℋ Profile) → Prop)
    (h : ∀ (i : ℋ Addr) (b : ℝ), P i b → ∀ t : ℋ ℝ, K.Bd (b-q) t → Q i (t • u i)) :
    ∃ (v : ℋ (Addr → Profile)) (z : ℋ (Addr → ℝ)),
      Rescale r (-p + 4*q) u v z ∧ ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → Q i (v i) := by
  obtain ⟨w, hw, hu⟩ := hu
  let z : ℋ (Addr → ℝ) := fun i => K.val ^ (q - w i)
  have hz (i : ℋ Addr) (b : ℝ) (e : Ev (w i = b)) : K.Mag (q-b) (z i) :=
    (K.pow_mag (q-b)).congr (by evt [e]; simp [z, e])
  refine ⟨fun i => (z i)⁻¹ • u i, z, ⟨?_, ?_, ?_⟩, ?_⟩
  · evt []; intro i
    exact (smul_inv_smul₀ (Real.rpow_pos_of_pos K.pos _).ne' _).symm
  · intro i hi
    obtain ⟨_, e, _⟩ := hu i hi
    exact (hz i _ e).1.modt
  · intro x hx
    evt [hc, hw]
    have ht := hw hc
    rw [← Real.rpow_sum_of_pos K.pos, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
    apply Real.rpow_le_rpow_of_exponent_le K.one_lt.le
    rcases hc with hc|hc <;> rw [hc] <;> push_cast <;> linarith only [hq, hx, ht]
  · intro i hi
    obtain ⟨_, e, hi⟩ := hu i hi
    exact h i _ hi _ ((hz i _ e).inv.1.mono (by price only))

omit [Epoch] [BeamOK] in
theorem cast_modt {x : ℋ ℝ} (h : K.Modt x) : K.Modt (Complex.ofReal x) := by
  obtain ⟨_, h⟩ := h
  exact (h.mono_left (Ev.all (Complex.norm_real _).le)).modt

/-- Arbitrary-cost version of the rough bound. Scale right to the
given costs since no unsplitting is required. -/
theorem rough [CoreLaw] (h : Key g k) (hn : Tone n) (he : Good e) (j : ℋ ℤ)
    (hu : RowCost R p (fun i c => K.Rapid traceCap c (u i))) :
    K.Rapid traceCap (p-0.0001) (g.rawBare e j k n u) := by
  obtain ⟨v, z, hz, hv⟩ := rescale (u := u) h.valid.card hu (q := 0) le_rfl
    (fun _ => K.Rapid traceCap 0) (fun _ _ h _ ht => (h.smul ht).mono le_rfl (by price only))
  have ou : OK u := fun _ hi => hu.extract hi
  have ov : OK v := fun i hi => ⟨_, hv i hi⟩
  have sim := h.scale hn he j ou ov (zs := fun i => z i) (fun i hi => cast_modt (hz.modt i hi))
    (fun i _ => .of_eq (by evt [hz.eq] with e; rw [Complex.coe_smul, e]))
  simp only [← Complex.ofReal_prod, Complex.coe_smul] at sim
  obtain ⟨_, uu⟩ := h.rapid hn he j ou
  have h₀ := CoreLaw.rough h.gate h.key h.drives he j hn hv
  exact uu.renew (((h₀.pays.smul hz.prod).of_similar sim.symm).mono (by price only))

/-! ### Last-leaf conjugation

Collect the rules both for `Gate.rawBare` (row inputs supplied
at the signed frequencies, complex multilinearity) and `Gate.bare`
(inputs supplied at +1, conjugating the last leaf).
-/

def cross (g : Gate) (k i : Addr) (z : Profile) : Bool → Profile
  | true => if (g.recipe.row k).tone 1 i < 0 then star z else z
  | false => z

variable (b' : Bool)
local notation "C" => fun i z => cross g k i z b'

section
omit [Epoch] [BeamOK]

theorem cases_cross (i : ℋ Addr) :
    Ev (∀ z, C i z = z) ∨ Ev (∀ z, C i z = star z) := by
  rw [← Ev.or_iff]
  evt []
  cases b'
  · exact .inl (fun _ => rfl)
  · by_cases e : (R).tone 1 i < 0
    · exact .inr (fun _ => ite_eq_left e)
    · exact .inl (fun _ => ite_eq_right e)

theorem cross_rapid {z : ℋ Profile} (hr : K.Rapid q p z) :
    K.Rapid q p (C i z) := by
  rcases cases_cross (g := g) (k := k) b' i with h|h
  · exact hr.congr (h.mono fun e => (e _).symm)
  · exact hr.star.congr (h.mono fun e => (e _).symm)

theorem cross_similar {z z' : ℋ Profile} (hr : K.Similar z z') :
    K.Similar (C i z) (C i z') := by
  rcases cases_cross (g := g) (k := k) b' i with h|h
  · exact hr.congr (h.mono fun e => (e _).symm) (h.mono fun e => (e _).symm)
  · exact hr.star.congr (h.mono fun e => (e _).symm) (h.mono fun e => (e _).symm)

theorem cross_plots {m : PlotKind} {z : ℋ (ℝ → Profile)} (hr : K.Plots m z) :
    K.Plots m (fun t => C i (z t)) := by
  rcases cases_cross (g := g) (k := k) b' i with h|h
  · exact hr.congr (fun _ _ => h.mono fun e => (e _).symm)
  · exact hr.star.congr (fun _ _ => h.mono fun e => (e _).symm)

theorem cross_scale {z : ℋ ℂ} {y y' : ℋ Profile} (hr : K.Similar y (z • y')) :
    K.Similar (C i y) (g.inputScalar b' k i z • C i y') := by
  refine (cross_similar b' hr).trans (.of_eq ?_)
  evt []
  cases b'
  · simp [cross, Gate.inputScalar]
  by_cases e : (R).tone 1 i < 0 <;> simp [cross, Gate.inputScalar, e, star_smul]

end

omit [BeamOK] in
theorem crossed (hu : OK u) : OK (fun i => C i (u i)) :=
  fun i hi => (hu i hi).imp fun _ h => cross_rapid b' h

omit [Epoch] [BeamOK] in
theorem scalar_modt {z : ℋ ℂ} (hz : K.Modt z) : K.Modt (g.inputScalar b' k i z) := by
  obtain ⟨_, hz⟩ := hz
  exact (hz.mono_left (by evt []; unfold Gate.inputScalar; split <;> simp)).modt

variable [CoreLaw]

theorem rules (h : Key g k) (hn : Tone n) :
    BareRules g k b' (fun e j u => g.rawBare e j k n (fun i => C i (u i))) where
  rough he j _ _ hu :=
    rough h hn he j (hu.map fun _ _ _ h => cross_rapid b' h)
  sync he he' j _ _ hu hv _ ht hh hs :=
    h.sync hn he he' j (crossed b' hu) (crossed b' hv) ht hh
      (fun i hi => cross_similar b' (hs i hi))
  congr he j _ _ hu hv hs :=
    h.congr hn he j (crossed b' hu) (crossed b' hv)
      (fun i hi => cross_similar b' (hs i hi))
  plots he j _ _ hu pe pu :=
    h.plot hn he j (fun t ht i hi => cross_rapid b' (hu t ht i hi))
      pe (fun i hi => cross_plots b' (pu i hi))
  add he j _ _ _ hw hu hv i hi ha hs := by
    refine h.add hn he j (crossed b' hw) (crossed b' hu) (crossed b' hv) hi ?_
      (fun l hl ne => ⟨cross_similar b' (hs l hl ne).1, cross_similar b' (hs l hl ne).2⟩)
    refine (cross_similar b' ha).trans (.of_eq ?_)
    rcases cases_cross (g := g) (k := k) b' i with e|e <;> evt [e] <;> simp [e]
  smul he j _ _ hu hv _ hi _ hz ha hs :=
    h.scale_one hn he j (crossed b' hu) (crossed b' hv) hi
      (scalar_modt b' hz) (cross_scale b' ha) (fun l hl ne => cross_similar b' (hs l hl ne))
  smul_all he j _ _ hu hv z hz hs :=
    h.scale hn he j (crossed b' hu) (crossed b' hv)
      (zs := fun i => g.inputScalar b' k i (z i)) (fun i hi => scalar_modt b' (hz i hi))
      (fun i hi => cross_scale b' (hs i hi))

theorem aux (h : Key g k) : BareAux g k where
  bare := rules true h Tone.one
  raw hn := rules false h hn
  flip he j _ hn _ _ hu hv hs := h.flip hn he j hu hv hs
  raw_to_bare he j _ _ hu hv hs :=
    h.congr Tone.one he j hu (crossed true hv) hs
  raw_to_bare_real he j v hu := by
    have valid (m : ℋ (Addr → ℤ)) : OK (fun i => v i (m i)) :=
      fun i hi => (hu i hi).imp fun _ h => h.1.rapid _
    refine h.congr Tone.one he j (valid ((R).tone 1)) (crossed true (valid (fun _ => 1))) ?_
    intro i hi
    obtain ⟨_, _, hr⟩ := hu i hi
    have t : Ev ((R).tone 1 i = 1 ∨ (R).tone 1 i = -1) := by
      evt [hi, h.valid.wf] with hi wf
      exact wf.tone_cases hi 1
    rcases Ev.or_iff.mp t with t | t
    · exact .of_eq (by evt [t]; simp [Far.Row.read, t])
    · exact (hr.similar.similar _).trans (.of_eq (by evt [t]; simp [HTrace.flip, t]))

end

/-! ## Reduction to unit-size inputs -/

variable {δ w c : ℝ} {j : ℋ ℤ}

/- For `Fit` at a given leaf, the loss in bounding the *whole*
   profile before splitting is at most 0.000001 relative to the
   leaf cost, so we scale the bare operation about this loss.
   The formulas from the core pay for the resulting loss on the
   *error*. In particular this is before passing the formulas
   to stationary phase at full cost on the main term. -/

/-- Scale through both the actual operation and the proposed formula. -/
structure Reduction (g : ℋ Gate) (k : ℋ Addr) (δ w c : ℝ) (e : ℋ LF) (j : ℋ ℤ)
    (u v : ℋ (Addr → Profile)) (Z : ℋ ℝ) : Prop where
  unit : UnitInput g k δ w v
  factor : K.Bd (-c + 0.000004) Z
  rapid : ∃ p, K.Rapid (0.051 - a) p (g.bare e j k u)
  rapid' : ∃ p, K.Rapid (0.051 - a) p (g.bare e j k v)
  sim : K.Similar (g.bare e j k u) (Z • g.bare e j k v)
  integral (ρ : ℋ (X 3 → X 3)) (W : ℋ (Weight (g.recipe.row k))) :
    Ev (lines g k ρ W (g.reads u) = Z • lines g k ρ W (g.reads v))

theorem reduction [BeamOK] [SplitGood] (h : Key g k) (hd : 0 ≤ δ) (hw : w ≤ traceCap)
    (he : Good e) (j : ℋ ℤ) (hu : Fits g k δ w c u) :
    ∃ (v : ℋ (Addr → Profile)) (Z : ℋ ℝ), Reduction g k δ w c e j u v Z := by
  let ok (i : ℋ Addr) (f : ℋ Profile) :=
    Split (g.consumes i) δ 0 f ∧ K.Rapid w 0 f
  obtain ⟨v, z, hz, hv⟩ := rescale (u := u) (q := 0.000001) h.valid.card hu (by price only) ok
    (fun i p h t ht =>
      ⟨(h.smul ht).mono_cost (by price only),
        ((h.rapid.renew (h.pays hd)).smul ht).mono le_rfl (by price only)⟩)
  have ou : OK u := by
    intro i hi; obtain ⟨_, f⟩ := hu.extract hi
    exact ⟨_, f.rapid.mono hw le_rfl⟩
  have ov : OK v := fun i hi => ⟨_, (hv i hi).2.mono hw le_rfl⟩
  refine ⟨v, ∏ i ∈ I, z i, hv, hz.prod.mono (by price only),
    h.rapid Tone.one he j (crossed true ou), h.rapid Tone.one he j (crossed true ov), ?_, ?_⟩
  · have hs := h.scale Tone.one he j (crossed true ou) (crossed true ov)
      (zs := fun i => z i) (fun i hi => cast_modt (hz.modt i hi)) (by
        intro i _
        refine .of_eq ?_
        evt [hz.eq] with e
        rw [e, Complex.coe_smul]
        simp only [cross]; split
        · rw [star_smul, star_trivial]
        · rfl)
    simp only [← Complex.ofReal_prod, Complex.coe_smul] at hs
    exact hs
  · intro ρ W
    evt [hz.eq, h.valid.wf] with e wf
    have : g.reads u = fun i => z i • g.reads v i := by
      funext i; unfold Gate.reads; rw [e, LinearMap.map_smul_of_tower]
    rw [this, lines_scale _ _ wf.inj]

theorem UnitInput.fits (h : UnitInput g k δ w u) : Fits g k δ w 0 u :=
  .zero fun i hi => ⟨(h i hi).1, (h i hi).2.mono le_rfl (by price only)⟩

theorem Weights.palette (h : Weights g k) : Paints R 0 (g.weight k) :=
  paints h.weight
    (h.weight_flip.mono fun e z => e z .pos)
    (h.weight_zero.mono fun e z => e z .pos)

/-! ## Link rule -/

local notation "W" => g.weight k

section

structure LinkKey (g : ℋ Gate) (k : ℋ Addr) : Prop where
  gate : OnBoard g
  key : Ev (k ∈ g.recipe.keys)
  link : Ev ((g.recipe.row k).out ∈ g.links)

namespace LinkKey

variable {m b cap : ℝ} {φ : ℋ (X 4 → ℝ)} {τ : ℋ (X 4)}

local notation "V" => central g k
local notation "s" => g.receiver k
local notation "ρ₀" => receipt g k
local notation "μ" => (0.0001 * a)

theorem bundle [Ladder] {r : ℋ Socket} {f : ℋ Profile} {v z : ℋ (X 3 → Amp)}
    (hb : μ ≤ b)
    (hf : Split r δ (c+b) (f - r.mount v)) (hv : Split r δ c (r.mount v))
    (hd : Split r δ (c+μ) (r.mount (v - z))) :
    RowComparison r δ c b f v z :=
  ⟨((hf.mono_cost (by price only [hb])).add hv).congr (Ev.all (sub_add_cancel ..)),
   hf, glue (hf.mono_cost (by price only [hb])) hd⟩

variable (h : LinkKey g k)
include h

theorem drives : Key g k := ⟨h.gate, h.key, h.link.mono Or.inl⟩

theorem valid [BeamOK] : RowValid g k := h.drives.valid

variable [CoreLaw]

theorem weights : Weights g k := CoreLaw.weight h.gate h.key

theorem nominal : Paints R 0 W := h.weights.palette

theorem rule : Link g k := CoreLaw.link h.gate h.key h.link

theorem close (v : ℋ (HV R)) (o : ℋ Hel) :
    K.Pays μ (fun z => W z v o - V z v o) :=
  (h.weights.weight_close v o).congr (by evt [h.link] with hl; simp [centralFactor, hl, central])

variable [BeamOK]

theorem basic : Paints R 0 V := by
  constructor
  · evt [h.gate.valid.clear.collisions_ok, h.key] with h hk
    intro v o hf z
    have : (g.collision k).coeff v o = 0 := by
      rcases hf with ⟨rfl, rfl⟩|rfl
      · exact (h k hk).coeff_flip .pos
      · exact (h k hk).coeff_zero .pos o
    rw [central, this, mul_zero]
  · exact Ev.all (fun _ _ => continuous_const)
  · intro v o z
    have : Ladder := inferInstance
    exact ((h.nominal.pays v o z).sub ((h.close v o z).mono (by price only))).congr
      (Ev.all (sub_sub_cancel ..))

theorem diff : Paints R μ (W - V) :=
  difference h.nominal h.basic h.close

variable [SplitGood]

/-- Apply the core formula; off the subpower range both sides are negligible. -/
theorem unit (hd : 0 ≤ δ) (hv : UnitInput g k δ w v)
    (hr : K.Rapid traceCap p (g.bare e j k v))
    (hc : Ev (Continuous φ)) (ha : Correct g k δ w e j φ) :
    Split s δ 0.008 (g.bare e j k v - (s).mount (g.integralWith k φ (g.reads v))) := by
  let f : ℋ Profile := g.bare e j k v - (s).mount (g.integralWith k φ (g.reads v))
  have ht : K.Pays (δ + 0.009) ((s).read f) := by
    simp only [f, map_sub, Socket.read_mount]
    intro y
    by_cases hy : K.Bd 0 y
    · exact (ha v hv y hy).1.mono (by price only)
    exact ((hr.read s).support y hy).sub
      (receipt_negl h.valid h.link (hv.fits.reads hd) (h.nominal.tinting hc) hy) _
  constructor
  · exact fun y => ((ht y).coord .pos).mono (by price only [hd])
  · exact fun y => ((ht y).coord .neg).mono (by price only)
  · simp only [map_sub, Socket.debris_mount, sub_zero]
    intro y
    by_cases hy : K.Bd 0 y
    · exact (ha v hv y hy).2.mono (by price only)
    exact (hr.debris s).support y hy _

/-- With the phase retained, formula errors are small at full aggregate cost. -/
theorem phased (hd : 0 ≤ δ) (hw : w ≤ traceCap) (he : Good e)
    (hc : Ev (Continuous φ)) (ha : Correct g k δ w e j φ)
    (hu : Fits g k δ w c u) :
    Split s δ (c + 0.007) (g.bare e j k u - (s).mount (lines g k ρ₀ (tint φ W) (g.reads u))) := by
  obtain ⟨v, Z, hz⟩ := reduction h.drives hd hw he j hu
  obtain ⟨_, hr⟩ := hz.rapid'
  apply Split.of_similar _ (hz.sim.symm.sub .refl)
  apply (((h.unit hd hz.unit hr hc ha).smul hz.factor).mono_cost (by price only)).congr
  evt [hz.integral ρ₀ (tint φ W)] with eq
  rw [eq, LinearMap.map_smul_of_tower, smul_sub]; rfl

/-- The phase can be dropped at a lesser precision. -/
theorem overall (hs : SharpAt δ cap w) (he : LFGood cap 1.001 e) (j : ℋ ℤ)
    (hu : Fits g k δ w c u) :
    Split s δ (c + 0.001) (g.bare e j k u - (s).mount (g.weighted k (g.reads u))) := by
  obtain ⟨φ, hc, hp, ha⟩ := h.rule.accuracy hs he j
  apply glue ((h.phased hs.nonneg hs.width (he.widen hs.lf) hc ha hu).mono_cost (by price only))
  have diff := line_diff (ρ := ρ₀) h.valid (hu.reads hs.nonneg) (h.nominal.tinting hc)
    h.nominal (tint_close h.nominal hc hp) (.inl rfl)
  rw [add_zero] at diff
  exact compare_mount _ diff

omit [SplitGood] in
/-- For sharp comparisons, including the thin rule, a precise
nominal approximation suffices. In particular all savings propagate
to the central comparison. -/
theorem sharp
    (hu : ColorInput R c w δ (g.reads u)) (hm : Gain g k ρ₀ m (g.reads u)) (hb : μ ≤ b)
    (hf : Split s δ (c+m+b) (g.bare e j k u - (s).mount (g.weighted k (g.reads u)))) :
    RowComparison s δ (c + m) b (g.bare e j k u)
      (g.weighted k (g.reads u)) (g.central k (g.reads u)) := by
  simp only [central_lines]
  exact bundle hb hf
    ((compare_mount _ (color_line h.valid hu h.nominal hm)).mono_cost (add_zero _).ge)
    (compare_mount _ (line_diff h.valid hu h.nominal h.basic h.diff hm))

/-- Screen comparisons after stationary phase. -/
theorem screen
    (hs : SharpAt δ cap w) (hw : w ≤ χ/4) (ht : SingleScreen (χ/4) g k τ)
    (he : LFGood cap 1.001 e) (j : ℋ ℤ) (hu : Fits g k δ w c u) :
    RowComparison s δ c (χ/2) (K.val ^ (χ/2) • g.bare e j k u)
      (g.weightedScreen k τ (g.reads u)) (g.onScreen k τ (g.reads u)) := by
  have : Ladder := inferInstance
  have col := widen (hu.reads hs.nonneg) hw
  simp only [central_points]
  apply bundle (by price only)
  · apply glue _ (compare_mount _
      (color_stationary h.valid (by price only) col ht h.nominal h.weights.weight ρ₀))
    simp only [LinearMap.map_smul_of_tower, ← smul_sub]
    have hr := (K.pow_mag (χ/2)).bd
    exact ((h.overall hs he j hu).smul hr).mono_cost (by price only)
  · exact (compare_mount _ (color_point h.valid col ht.toScreenOK h.nominal ρ₀)).mono_cost
      (add_zero _).ge
  · change Split _ _ _ ((s).mount
      (points g k ρ₀ τ W (g.reads u) - points g k ρ₀ τ V (g.reads u)))
    simp only [points_sub]
    exact compare_mount _ (color_point h.valid col ht.toScreenOK h.diff ρ₀)

theorem law : BareLaw g k :=
  have : Ladder := inferInstance
  {
    toBareAux := aux h.drives
    rough he j _ hn _ _ hu := ((aux h.drives).raw hn).rough he j hu
    sharp hs _ he j c u hu := by
      rw [← add_zero c]
      exact h.sharp (Fits.reads hu hs.nonneg) (.inl rfl) (by price only)
        ((h.overall hs he j hu).mono_cost (by price only))
    sharp_zero hs j c u hu := by
      rw [← add_zero c]
      apply h.sharp (Fits.reads hu hs.nonneg) (.inl rfl) (by price only)
      have e [Cur] : tint 0 W = W := by funext z v o; simp [tint]
      have hf := h.phased (φ := 0) hs.nonneg hs.width .zero (Ev.all continuous_const)
        (h.rule.exact_phase hs j) hu
      simp only [e] at hf
      exact hf.mono_cost (by price only)
    screen hs hw _ ht _ he j _ _ hu := h.screen hs hw ht he j hu
    weight := h.weights.weight
    weight_close := h.close
    weight_flip := h.weights.weight_flip
    weight_zero := h.weights.weight_zero
    sharp_thin hs hm _ he j _ _ hu ht :=
      h.sharp (Fits.reads hu hs.nonneg) (.inr ⟨Ev.all rfl, reads_thin ht⟩) (by price only)
        ((h.overall hs he j hu).mono_cost (by price only [hm]))
    color_weighted := by
      intro c cap δ u hu
      simpa only [add_zero] using! color_line (ρ := ρ₀) h.valid hu h.nominal (.inl rfl)
    color_central := by
      intro c cap δ u hu
      simp only [central_lines]
      simpa only [add_zero] using! color_line (ρ := ρ₀) h.valid hu h.basic (.inl rfl)
    color_weightedScreen ht := by
      intro c cap δ u hu
      simpa only [add_zero] using! color_point h.valid hu ht h.nominal ρ₀
    color_onScreen ht := by
      intro c cap δ u hu
      simp only [central_points]
      simpa only [add_zero] using! color_point h.valid hu ht h.basic ρ₀
    color_thin hu ht := by
      simp only [central_lines]
      constructor
      · simpa only [add_zero] using! color_line h.valid hu h.nominal (.inr ⟨Ev.all rfl, ht⟩)
      · simpa only [add_zero] using! color_line h.valid hu h.basic (.inr ⟨Ev.all rfl, ht⟩)
  }

end LinkKey

variable [BeamOK] [CoreLaw] [SplitGood]

public theorem toScatter : ScatterLaw where
  printing hg _ hk hp := aux ⟨hg, hk, hp.mono Or.inr⟩
  link hg _ hk hl := LinkKey.law ⟨hg, hk, hl⟩

public theorem toInsertion : InsertionLaw where
  variation {g} hg {k} hk hl j {e} he hs {_ _} hu := by
    have h : LinkKey g k := ⟨hg, hk, hl⟩
    obtain ⟨M, hc, hp, hz, ha⟩ := h.rule.insertion j he hs
    refine ⟨M, hc, hp, hz, Scatter.first h.valid h.nominal hc hp (fun t ht => ?_) hu⟩
    have : Ladder := inferInstance
    have good : Good (t • e) :=
      ((he.widen (by price only)).const_smul ht).grow (by price only)
    exact h.phased (by price only) (by price only) good
      (hc.mono fun h => h.const_smul _) (ha t ht) hu

end

/-! ## Printing

Measure the boosted fundamental on the print patch in a polarization
frame. First extend the polarized integral approximation to arbitrary
cost by scaling as for links, here also through the print response.
Then derive:

* crude whole-tensor bound;
* sharp helicity bounds, using the same screen approximation as for
  links and tracking negative-channel costs throughout;
* for the cubic case and positive channel, a lower bound by the
  single-color rule, the point evaluation and cubic nonvanishing ---
  all errors save a power so the lower bound transfers.
-/

variable {Z : ℋ ℝ} {x : ℋ (X 4)}

theorem response {r : ℋ Cell} (law : Cell.ResponseLaw r i 1 0.051)
    (he : BeamLF 0.051 e) (hx : (Cell.view r).has x)
    {F G : ℋ Profile} (hf : K.Rapid traceCap p F) (hg : K.Rapid traceCap q G)
    (hz : K.Modt Z) (hs : K.Similar F (Z • G)) :
    K.Negl (r.response e i 1 F x - Z • r.response e i 1 G x) := by
  obtain ⟨_, hz⟩ := hz
  have a := RefTime.here_agrees.mp (law.sync he he hf (hg.smul hz) (Key.self _) (fun _ => hs)) x hx
  simp only [RefTime.here, Cell.shift_zero] at a
  have b := law.smul he hg (cast_modt hz.modt)
  simp only [Complex.coe_smul] at b
  intro p
  exact ((a p).add (View.Bd.bare_val (d := Cell.view r) (b.bd p) x hx)).congr
    (Ev.all (sub_add_sub_cancel ..))

omit [Epoch] in
theorem print_negl {E : ℋ Canon.PolFrame} (he : K.Bd 0 (E.e x))
    {y y' : ℋ (ER.Ten ℂ)} (hy : K.Negl (y - Z • y')) :
    K.Negl (printPol E x y - Z • printPol E x y') := by
  intro p
  refine (((detector_bd he).clm_apply (hy p)).mono (zero_add p).le).congr ?_
  evt []
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  rfl

variable {page : ℋ Bool} {port : ℋ Port}
local notation "plate" => Cell.print page j
local notation "spot" => H.val • Duct.labels (duct port j) x
local notation "boost" => K.val ^ (χ/2)

theorem print_slot [BeamOK] (hp : Ev (board.Prints port page)) :
    Ev ((plate).slot port ∈ (plate).inputs) := by
  evt [hp, cellNet] with hp net
  have h : (plate).Has port := ⟨Board.at_print.mpr hp, .inl rfl⟩
  exact h.slot_input.mpr (.inr (by intro e; cases e))

/-- The integral comparison through the print-cell polarization. -/
def Image (g : ℋ Gate) (k : ℋ Addr) (u : ℋ (Addr → Profile)) (c : ℝ)
    (loc : ℋ (X 3)) (p : ℋ Amp) : Prop :=
  ∃ (φ : ℋ (X 4 → ℝ)) (z : ℋ ℂ),
    Ev (Continuous φ) ∧ K.Pays 0.001 φ ∧ K.Mag 0 z ∧
    K.Bd (-c - 0.917) (p - z • boost • printAmp g k φ (g.reads u) loc)

theorem imprint [BeamOK] [CoreLaw] [SplitGood]
    (hg : OnBoard g) (hk : Ev (k ∈ g.recipe.keys)) (hb : Ev (g.Prints (R).out page))
    (hp : Ev (g.port (R).out = port)) (he : LFGood (χ/4) 1.001 e)
    (hu : Fits g k 0.91 (χ/4) c u)
    {f : ℋ Profile} (hf : Ev (f = boost • g.bare e j k u))
    (hx : K.Bd (-z) (x - event (.print page) j)) :
    K.Bd (0.003 - c) ((plate).response e ((plate).slot port) 1 f x) ∧
    Image g k u c spot
      (printPol (printFrameAt port j) x ((plate).response e ((plate).slot port) 1 f x)) := by
  have : Ladder := inferInstance
  have h : Key g k := ⟨hg, hk, hb.mono (fun b => .inr ⟨page, b⟩)⟩
  have hp' : Ev (board.Prints port page) := by
    evt [cellNet, hp, hg, hb] with net hp hg hb
    rw [← hp]; exact (CellNet.wired.prints hg).mpr hb
  obtain ⟨fr, here, _⟩ := CoreLaw.frame hp' j hx
  have law := Cell.responseLaw (Ev.all (Cell.print_ok page j)) (print_slot hp') Tone.one 0.051
  have good := high (he.widen (by price only))
  obtain ⟨v, Z, hz⟩ := reduction h (by price only) (by price only) good.good j hu
  obtain ⟨_, ru⟩ := hz.rapid
  obtain ⟨_, rv⟩ := hz.rapid'
  have pow : K.Bd (χ/2) boost := (K.pow_mag _).bd
  -- `near` compares the response to Z times its unit-input version.
  have near := response law good here
    ((ru.smul pow).congr (hf.mono Eq.symm)) (rv.smul pow) hz.factor.modt
    ((hz.sim.smul pow.modt).congr (hf.mono Eq.symm) (Ev.all (smul_comm ..)))
  have model := CoreLaw.print hg hk hb hp he hz.unit j hx
  constructor
  · exact ((near _).add ((hz.factor.smul model.rough).mono (by price only))).congr
      (Ev.all (sub_add_cancel ..))
  obtain ⟨φ, t, hc, hp, ht, herr⟩ := model.tt
  refine ⟨φ, t, hc, hp, ht, ?_⟩
  have bd : K.Bd 0 ((printFrameAt port j).e x) := .of_dom (by simpa using! fr.e.bound [] le_top)
  apply ((print_negl bd near _).add ((hz.factor.smul herr).mono (by price only))).congr
  have eq : Ev (printAmp g k φ (g.reads u) spot = Z • printAmp g k φ (g.reads v) spot) :=
    (hz.integral id (tint φ W)).mono fun e => congrFun e _
  evt [eq]
  rw [smul_sub, sub_add_sub_cancel, eq, mul_smul, Complex.coe_smul,
    smul_comm Z t, smul_comm Z boost]

/-! ### Sharp lower bound for the correct helicity -/

omit [Epoch] in
theorem transfer {z y : ℋ ℂ} (hz : K.Lo 0 z) (hy : K.Bd p (y - z)) (hp : p < 0) :
    K.Lo 0 y :=
  (hz.add (Scale.not_lo_iff.mpr ⟨_, hp, hy⟩)).congr (Ev.all (add_sub_cancel ..))

theorem cubic (h : RowValid g k) (hc : Ev ((R).n = 3)) :
    K.Lo 0 ((g.collision k).coeff (white R) .pos) := by
  obtain ⟨leaf, e⟩ := Ev.exists_iff.mp (show Ev (∃ l, R = ⟨3, l, (R).out⟩) from by
    evt [hc]
    generalize R = r at hc ⊢
    cases r; cases hc; exact ⟨_, rfl⟩)
  apply ((h.valid.clear.collision h.key e).coeff_cubic_mag .pos).2.congr
  evt [e]
  conv_rhs => rw [Gate.collision, e]
  rfl

theorem white_lo [Ladder] (h : RowValid g k) (wt : Weights g k)
    (hc : Ev ((R).n = 3)) (hp : Ev ((R).out ∉ g.links)) (z : ℋ (X 4)) :
    K.Lo 0 (W z (white R) .pos) :=
  transfer (cubic h hc)
    ((wt.weight_close (white R) .pos z).congr (by evt [hp]; simp [centralFactor, hp]))
    (by price only)

omit [Epoch] in
theorem pair {z y : ℋ ℂ} (hz : K.Lo 0 z) (hy : K.Lo 0 y) : K.Lo 0 (z*y) :=
  (hz.mul hy).mono (add_zero _).ge

variable {τ : ℋ (X 4)} {w₀ : ℋ (X 3)}

theorem point_lo [Ladder] (h : RowValid g k) (wt : Weights g k)
    (hc : Ev ((R).n = 3)) (hp : Ev ((R).out ∉ g.links))
    (hs : ScreenOK g τ)
    (hl : ∀ i : ℋ Addr, Ev (i ∈ I) → K.Lo 0 (g.readPos u i (gateStamp g k τ i w₀))) :
    K.Lo 0 (spots g k id τ W (white R) .pos (g.readPos u) w₀) := by
  let z : ℋ (X 4) := ((g.label (R).out).screen τ).mv w₀
  apply pair (Label.screenCoeff_mag (screen_mag h hs)).2
  apply pair (pair (white_lo h wt hc hp z) ?_)
  · apply Scale.Lo.congr _ ((h.factors (g.readPos u)).mono fun e => (e z).symm)
    refine RowCost.product (fun _ => K.Lo 0) ?_ (fun a b => pair a b)
      (fun a _ e => a.congr e) h.card (.zero ?_)
    · exact (K.const_mag one_ne_zero).2
    · intro i hi
      apply (hl i hi).mono_left
      evt []
      change ‖_‖ ≤ ‖g.inputScalar true k i (g.readPos u i (gateStamp g k τ i w₀))‖
      unfold Gate.inputScalar; split <;> simp
  · exact ((K.const_mag (one_ne_zero' ℂ)).2).mono_left
      (by evt []; simp [Complex.norm_exp])

/-! ### Passing estimates to the print-frame amplitudes -/

/-- Cost in each helicity, with extra cost in negative helicity. -/
def FinePol (c : ℝ) (u : ℋ Amp) : Prop :=
  K.Bd (-c) (u .pos) ∧ K.Bd (-0.91 - c) (u .neg)

namespace FinePol
omit [Epoch]
variable {u v : ℋ Amp}

theorem add (hu : FinePol c u) (hv : FinePol c v) : FinePol c (u+v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem mono (hu : FinePol c u) (h : p ≤ c) : FinePol p u :=
  ⟨hu.1.mono (by price only [h]), hu.2.mono (by price only [h])⟩

theorem of_bd (hu : K.Bd p u) (hp : p ≤ -0.91 - c) : FinePol c u :=
  ⟨(hu.coord _).mono (by price only [hp]), (hu.coord _).mono hp⟩

theorem smul (hu : FinePol c u) {t : ℋ ℂ} (ht : K.Bd 0 t) : FinePol c (t • u) :=
  ⟨(ht.mul hu.1).mono (zero_add _).le, (ht.mul hu.2).mono (zero_add _).le⟩

theorem scale (hu : FinePol c u) (ht : K.Bd p Z) : FinePol (c-p) (Z • u) :=
  ⟨(ht.smul hu.1).mono (by price only), (ht.smul hu.2).mono (by price only)⟩

theorem congr (hu : FinePol c u) (h : Ev (u = v)) : FinePol c v :=
  ⟨hu.1.congr (by evt [h]; rw [h]), hu.2.congr (by evt [h]; rw [h])⟩

theorem of_compare {u : ℋ (X 3 → Amp)} {g : ℋ (X 3 → ℂ)}
    (h : ScalarComparison c 0.91 u g) (y : ℋ (X 3)) :
    FinePol c (u y) :=
  ⟨(h.1 y).coord _, (((h.2 y).coord .neg).mono (by price only)).congr (by evt []; simp)⟩

end FinePol

section
variable [Ladder] [SplitGood]

theorem sharp (h : RowValid g k) (wt : Weights g k)
    (hc : Ev ((R).n = 3)) (hp : Ev ((R).out ∉ g.links))
    (hs : SingleScreen (χ/4) g k τ)
    (hu : Fits g k 0.91 (χ/4) c u) {y : ℋ Amp}
    (hy : Image g k u c w₀ y) :
    FinePol c y ∧ (c = 0 →
      (∀ i : ℋ Addr, Ev (i ∈ I) → K.Lo 0 (g.readPos u i (gateStamp g k τ i w₀))) →
      K.Lo 0 (y .pos)) := by
  obtain ⟨φ, t, hφ, pm, ht, err⟩ := hy
  have col := hu.reads (by price only)
  let pt : ℋ Amp := points g k id τ W (g.reads u) w₀
  let lin : ℋ Amp := lines g k id W (g.reads u) w₀
  let src : ℋ Amp := printAmp g k φ (g.reads u) w₀
  have match_pt := color_point h col hs.toScreenOK wt.palette id
  rw [add_zero] at match_pt
  have approx : FinePol (c+χ/2) (y - t • pt) := by
    have diff := line_diff (ρ := id) h col (wt.palette.tinting hφ)
      wt.palette (tint_close wt.palette hφ pm) (.inl rfl)
    have rate : K.Bd (χ/2) boost := (K.pow_mag _).bd
    have st : FinePol (c+χ/2) (boost • lin - pt) :=
      FinePol.of_compare (color_stationary h (by price only) col hs wt.palette wt.weight id) w₀
    have a : FinePol (c+χ/2) (boost • src - pt) :=
      ((((FinePol.of_compare diff w₀).scale rate).mono (by price only)).add st).congr
        (by evt []; change _ • (src - lin) + _ = _; rw [smul_sub, sub_add_sub_cancel])
    exact ((FinePol.of_bd err (by price only)).add (a.smul ht.1)).congr
      (by evt []; rw [smul_sub]; exact sub_add_sub_cancel ..)
  constructor
  · exact ((approx.mono (by price only)).add ((FinePol.of_compare match_pt w₀).smul ht.1)).congr
      (Ev.all (sub_add_cancel ..))
  · rintro rfl hl
    have lo : K.Lo 0 (pt .pos) :=
      transfer (point_lo h wt hc hp hs.toScreenOK hl) ((match_pt.2 w₀).coord .pos) (by price only)
    exact transfer (pair ht.2 lo) approx.1 (by price only)

end

public theorem toPrinted [BeamOK] [CoreLaw] [SplitGood] : PrintedLaw where
  frame hp j _ hx := (CoreLaw.frame hp j hx).1
  tt hg _ hk hb hp hc _ hs _ he _ _ hu j _ hv _ hx := by
    obtain ⟨rough, im⟩ := imprint hg hk hb hp he hu hv hx
    obtain ⟨cost, lower⟩ := sharp ⟨hg.valid, hk⟩ (CoreLaw.weight hg hk) hc
      (hb.mono fun b => by
        intro h
        obtain ⟨_, h⟩ := Gate.mem_links.mp h
        rw [b.2] at h; cases h)
      hs hu im
    exact ⟨rough, cost.1, cost.2, fun eq _ => lower eq⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism
