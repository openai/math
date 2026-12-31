module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotMixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamAcc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamCellAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedgerAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw

-- internal

/-!
# Nilpotent extraction of the beam equation

Polarize in finitely many traces. At each point an **exact** equation results
in squarefree coefficients over the differential algebra of asymptotic jets.
There are two versions, for the corrected solution with comparison input zero
and for the raw solution. Mixed fields may all be scaled by a common factor
to the degree, e.g. to scale up after scaling inputs down to disk size.

Fields in spacetime (Eulerian chart, rescaled metric formulation, oscillation
included), as opposed to phase-removed envelopes. The
empty coefficient for the equation's unknown is the base sheet including the
LF input; only metric wave coefficients elsewhere. Source `R` takes the sign
such that F = −R at every nonempty coefficient.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth ER

variable [Epoch]

@[expose] public section

/-- The unperturbed jet in the equation. -/
def lfJet (x : ℋ (X 4)) (f : ℋ LF) : Sheet K.J4 :=
  K.jetR4 x ((frozen f).sheet (metric f))

variable {ι : Type} [Fintype ι]

open Classical in
/-- Nilpotent jet unknown. -/
def beamNil (x : ℋ (X 4)) (f : ℋ LF)
    (h : ℋ (Finset ι → CTenF)) : Sheet (Nil ι K.J4) :=
  fun i => ⟨fun s => if s = ∅ then lfJet x f i else Sheet.wave (K.jetC4 x (h s)) i⟩

structure NilBeamAt (x : ℋ (X 4)) (f : ℋ LF)
    (h R : ℋ (Finset ι → CTenF)) : Prop where
  base : Frozen.Lift K x (frozen f) (metric f) (lfJet x f)
  good : (beamNil x f h).Good
  fields (s : Finset ι) : K.CJ x (h s) (K.jetC4 x (h s))
  source (s : Finset ι) : K.CJ x (R s) (K.jetC4 x (R s))
  fields_empty : K.jetC4 x (h ∅) = 0
  source_empty : K.jetC4 x (R ∅) = 0
  eqn (s : Finset ι) (hs : s ≠ ∅) (j : IdS) :
    ((beamNil x f h).F K.diff4.nil j).coeff s = -K.jetC4 x (R s) j

variable [Cur]

def Cell.mixPage (c : Cell) (f : LF) (r : ℝ) (u : ι → Feed) (s : Finset ι) : Page :=
  r ^ s.card • K.mix (fun t => c.solve f (∑ i, t i • u i) 0) s

def Cell.mixRaw (c : Cell) (f : LF) (r : ℝ) (u : ι → Feed) (s : Finset ι) : Entry :=
  r ^ s.card • K.mix (fun t => c.raw f (∑ i, t i • u i)) s

end

-- begin internal

namespace NilPolar

section
omit [Epoch]
open Finset Scale

variable {ι : Type} [Fintype ι]
abbrev Par (ι : Type) [Fintype ι] := {t : ℋ (ι → ℝ) // K.Bd 0 t}

/-! ## Extraction relation

Correspondence of plotted scalar families with their mixed
coefficients in the asymptotic field. -/

/-- Single scalar: `x` are the scaled coefficients of family `X` (scale `c`). -/
def Values (c : K.A ℂ) (X : Par ι → K.A ℂ) (x : Finset ι → K.A ℂ) : Prop :=
  ∃ f : ℋ ((ι → ℝ) → ℂ), K.GridPlot f ∧ (∀ t : Par ι, K.asc (f t.val) = X t) ∧
    ∀ s : Finset ι, c ^ s.card * K.asc (K.mix f s) = x s

variable {c : K.A ℂ} {X Y : Par ι → K.A ℂ} {x y : Finset ι → K.A ℂ}

lemma Values.add (h : Values c X x) (k : Values c Y y) :
    Values c (X+Y) (x+y) := by
  obtain ⟨f, hf, pf, qf⟩ := h
  obtain ⟨g, hg, pg, qg⟩ := k
  refine ⟨fun t => f t + g t, fun _ _ u v => (hf _ _ u v).add (hg _ _ u v),
    fun t => ?_, fun s => ?_⟩
  · rw [asc_add (hf.modt t.property) (hg.modt t.property), pf, pg]; rfl
  simp only [mix_add]
  rw [asc_add (hf.mix_modt _) (hg.mix_modt _), mul_add, qf, qg]
  rfl

lemma Values.mul [DecidableEq ι] (h : Values c X x) (k : Values c Y y) :
    Values c (X*Y) (fun s => ∑ t ∈ s.powerset, x t * y (s \ t)) := by
  obtain ⟨f, hf, pf, qf⟩ := h
  obtain ⟨g, hg, pg, qg⟩ := k
  have hp : K.GridPlot (fun t => f t * g t) :=
    fun _ _ u v => (hf _ _ u v).mul (hg _ _ u v)
  refine ⟨_, hp, fun t => ?_, fun s => ?_⟩
  · rw [asc_mul (hf.modt t.property) (hg.modt t.property), pf, pg]; rfl
  have e := hf.mix_mul hg s
  have hm := (hp.mix_modt s).sub e.modt
  simp only [sub_sub_cancel] at hm
  rw [(asc_eq (hp.mix_modt s) hm).mpr e, asc_sum, Finset.mul_sum]
  · refine sum_congr rfl fun t ht => ?_
    rw [asc_mul (hf.mix_modt _) (hg.mix_modt _), ← qf, ← qg]
    conv_lhs =>
      lhs
      rw [← card_sdiff_add_card_eq_card (mem_powerset.mp ht), pow_add]
    ring
  exact fun t _ => (hf.mix_modt _).mul (hg.mix_modt _)

lemma Values.const [DecidableEq ι] (c z : K.A ℂ) :
    Values c (fun _ : Par ι => z) (fun s => if s = ∅ then z else 0) := by
  obtain ⟨b, hb, rfl⟩ := z.exists_asc
  refine ⟨fun _ => b, fun _ _ _ _ => Plot.const hb, fun _ => rfl, fun s => ?_⟩
  by_cases h : s = ∅ <;> simp [mix_const, h]

lemma Values.unique (h : Values c X x) (k : Values c X y) : x = y := by
  obtain ⟨f, hf, pf, qf⟩ := h
  obtain ⟨g, hg, pg, qg⟩ := k
  funext s
  rw [← qf, ← qg]
  congr 1
  refine (asc_eq (hf.mix_modt _) (hg.mix_modt _)).mpr (mix_congr_negl (fun t ht => ?_) s)
  exact (asc_eq (hf.modt ht) (hg.modt ht)).mp ((pf ⟨t, ht⟩).trans (pg _).symm)

/-! Lift this correspondence to jets. -/

def Holds (c : K.A ℂ) (a : Par ι → K.J4) (z : Nil ι K.J4) : Prop :=
  ∀ w, Values c (fun t => (a t).coeff w) (fun s => (z.coeff s).coeff w)

namespace Holds

variable {a b : Par ι → K.J4} {z v : Nil ι K.J4}

lemma unique (h : Holds c a z) (k : Holds c a v) : z = v := by
  ext s w
  exact congrFun ((h w).unique (k w)) s

lemma add (h : Holds c a z) (k : Holds c b v) :
    Holds c (a+b) (z+v) := fun w => (h w).add (k w)

lemma diff (h : Holds c a z) (i : Fin 4) :
    Holds c (fun t => K.diff4 i (a t)) (K.diff4.nil i z) :=
  fun w => h (w ++ [i])

lemma mul (h : Holds c a z) (k : Holds c b v) :
    Holds c (fun t => a t * b t) (z*v) := by
  classical
  intro w
  induction w using List.reverseRecOn generalizing a b z v with
  | nil =>
    simp only [Nil.coeff_mul, Jet.coeff_sum, Jet.coeff_mul_nil]
    exact (h []).mul (k [])
  | append_singleton w i ih =>
    change Values c (fun t => (K.diff4 i (a t * b t)).coeff w)
      (fun s => ((K.diff4.nil i (z*v)).coeff s).coeff w)
    simp only [Diff.mul]
    exact (ih (h.diff i) k).add (ih h (k.diff i))

lemma const (c : K.A ℂ) (p : K.J4) :
    Holds c (fun _ : Par ι => p) (Nil.C p) := by
  classical
  intro w
  simp only [Nil.coeff_C]
  convert Values.const (ι := ι) c (p.coeff w) using 1
  funext s; split <;> rfl

lemma zero : Holds c (fun _ : Par ι => 0) 0 := by simpa using const (ι := ι) c 0

end Holds

def extract (c : K.A ℂ) : PolyRel (Par ι) K.J4 (Nil ι K.J4) where
  rel _ := Holds c
  zero _ := Holds.zero
  add := Holds.add
  mul := Holds.mul
  rat _ := Holds.const c _

/-! Clear denominators to transfer exact acceleration values. -/

/-- If `x` corresponds to the values of the acceleration operator on `u`,
then it is the acceleration on the corresponding nilpotent sheet `v`. -/
lemma transfer {u : Par ι → Sheet K.J4} {v : Sheet (Nil ι K.J4)}
    (hu : ∀ t, (u t).Good) (hv : v.Good)
    (h : ∀ i : IdSheet, Holds c (fun t => u t i) (v i)) (i : IdS) {x}
    (hf : Holds c (fun t => (u t).F K.diff4 i) x) :
    v.F K.diff4.nil i = x := by
  let L := fun t => (u t).inp K.diff4
  let Q := v.inp K.diff4.nil
  have he : ∀ i, Holds c (fun t => L t i) (Q i)
    | .g j => h (.g j)
    | .p i j => (h (.g j)).diff i
    | .q i k j => ((h (.g j)).diff k).diff i
    | .data (.a j) => h (.a j)
    | .data (.da k j) => (h (.a j)).diff k
    | .data .lam => h .lam
    | .data (.f j) => h (.f j)
  have hn : Holds c (fun t => (L t).num i) (Q.num i) :=
    Inp.num.polyrel (extract c) 0 L Q he i
  have hd : Holds c (fun t => (L t).den) Q.den :=
    Inp.den.polyrel (extract c) 0 L Q he
  dsimp only [L, Q] at hn hd
  simp only [(hu _).num_eq_F] at hn
  apply (hv.den_unit _).mul_right_inj.mp
  rw [← hv.num_eq_F]
  exact hn.unique (hd.mul hf)

end

/-! ## From fields to jets -/

open Finset Scale

variable {ι : Type} [Fintype ι]
variable {x : ℋ (X 4)}

omit [Epoch] in
lemma inp_add (s t : Sheet K.J4) :
    (s+t).inp K.diff4 = s.inp K.diff4 + t.inp K.diff4 := by
  funext i
  cases i with
  | data j => cases j <;> rfl
  | _ => rfl

variable {v : View K (X 4)} {f : ℋ LF}

section Sheet
variable [BeamOK]

lemma baseLift (H : CanF v 1 f 0) (hx : v.has x) :
    Frozen.Lift K x (frozen f) (metric f) (lfJet x f) ∧
      K.CJ x (beamF f 0) ((lfJet x f).F K.diff4) := by
  have e : (fun [Cur] => beamInput f 0) =
      (fun [Cur] y i => Complex.ofReal ((frozen f).input (metric f) y i)) := by
    funext c y
    simp [beamInput, jetC_zero]
  have a := H.input_band
  rw [← H.bare, e] at a
  have hj : K.RJ x ((frozen f).sheet (metric f)) (lfJet x f) := by
    have q := CJ.of_sym (a.bare_sym zero_le_one x hx)
    intro i
    cases i with
    | g i => exact q (.g i)
    | a i => exact q (.data (.a i))
    | lam => exact q (.data .lam)
    | f i => exact q (.data (.f i))
  have hi : K.CJ x (beamInput f 0) ((lfJet x f).inp K.diff4) := by
    rw [e]
    exact Frozen.Lift.input_RJ hj
  have g := (Sheet.good_iff_den_nonneglect hi).mpr (H.den x hx).lo.not_negl
  exact ⟨⟨hj, g⟩, g.input_F hi⟩

lemma fieldLift (hl : Frozen.Lift K x (frozen f) (metric f) (lfJet x f))
    {h : ℋ CTenF} {j : Ten K.J4} (hj : K.CJ x h j)
    (H : CanF v 1 f h) (hx : v.has x) :
    (lfJet x f + Sheet.wave j).Good ∧
      K.CJ x (beamF f h) ((lfJet x f + Sheet.wave j).F K.diff4) := by
  have hi : K.CJ x (beamInput f h) ((lfJet x f + Sheet.wave j).inp K.diff4) := by
    rw [inp_add]
    exact fun i => (Frozen.Lift.input_RJ hl.jet i).add (wave_CJ hj i)
  have g := (Sheet.good_iff_den_nonneglect hi).mpr (H.den x hx).lo.not_negl
  exact ⟨g, g.input_F hi⟩
end Sheet

/-! ## Coefficient fields -/

section Paths
omit [Epoch]

/-- Candidate wave or source on the parameter disk. -/
structure Arc (x : ℋ (X 4)) (g : ℋ ((ι → ℝ) → CTenF)) : Prop where
  sym (t : ℋ (ι → ℝ)) (ht : K.Bd 0 t) : K.Sym 1 (-1) (g t) x
  plot (w : List (Fin 4)) : K.GridPlot (fun t => pds w (g t) x)
  zero (w : List (Fin 4)) : K.Negl (pds w (g 0) x)

def forms [Cur] (r : ℝ) (g : (ι → ℝ) → CTenF) (s : Finset ι) : CTenF :=
  r ^ s.card • K.mix g s

def record (x : ℋ (X 4)) (h : ℋ (Finset ι → CTenF)) : Ten (Nil ι K.J4) :=
  fun i => ⟨fun s => K.jetC4 x (h s) i⟩

variable {r : ℋ ℝ}

lemma scaledJet (hr : K.Modt r) (n : ℕ) :
    K.HasJet x (fun _ => Complex.ofReal (r ^ n))
      (Jet.const (K.asc (Complex.ofReal r) ^ n)) := by
  have hm : K.Modt (Complex.ofReal r) := by
    obtain ⟨a, h⟩ := hr
    exact ⟨a, by simpa only [Scale.Bd, Complex.norm_real]⟩
  simp only [Complex.ofReal_pow]
  change K.HasJet x _ (Jet.C _)
  rw [map_pow]
  exact (HasJet.const hm).pow n

lemma cjCoeff {p : ℋ CTenF} (h : K.Sym 1 (-1) p x) (i : IdS) (w : List (Fin 4)) :
    K.asc (pds w p x i) = (K.jetC4 x p i).coeff w := by
  rw [← (CJ.of_sym h i).asc]
  exact asc_congr ((h.uc _ le_top).mono fun hu => (pds_apply w hu i).symm)

namespace Arc

variable {g : ℋ ((ι → ℝ) → CTenF)} (h : Arc x g)
include h

lemma jet_forms (hr : K.Modt r) (s : Finset ι) :
    K.CJ x (forms r g s) (fun i =>
      (K.asc (Complex.ofReal r) ^ s.card) • (K.jetC4 x (K.mix g s) i)) := by
  intro i
  have e := (scaledJet hr s.card).mul (CJ.of_sym (sym_mix h.sym s) i)
  simpa only [Jet.const_mul, forms, Pi.smul_apply, Complex.real_smul] using e

lemma jet (hr : K.Modt r) (s : Finset ι) :
    K.CJ x (forms r g s) (K.jetC4 x (forms r g s)) := by
  intro i
  unfold jetC4
  rw [(h.jet_forms hr s i).eq]
  exact h.jet_forms hr s i

lemma empty (r : ℋ ℝ) :
    K.jetC4 x (forms r g ∅) = 0 := by
  simpa [forms] using (CJ.zero_iff (CJ.of_sym (h.sym _ Bd.zero))).mpr h.zero

/-- In particular, the jet relations use actual jets of the coefficient fields. -/
lemma holds (hr : K.Modt r) (i : IdS) :
    Holds (K.asc (Complex.ofReal r))
      (fun t : Par ι => K.jetC4 x (g t.val) i) (record x (forms r g) i) := by
  intro w
  refine ⟨fun t => pds w (g t) x i, ?_, fun t => cjCoeff (h.sym _ t.property) i w, fun s => ?_⟩
  · exact fun _ _ u v => (h.plot w _ _ u v).map (ContinuousLinearMap.proj i)
  · simp only [record, Nil.coeff_mk]
    have e := (h.jet hr s i).unique (h.jet_forms hr s i)
    rw [e, Jet.coeff_smul, smul_eq_mul, ← cjCoeff (sym_mix h.sym s)]
    congr 1
    apply asc_congr
    evt [pds_mix (fun t ht => (h.sym t ht).uc) s w le_top] with E
    rw [E, mix_apply]

end Arc
end Paths

/-! ## General extraction -/

/-- Extract the equation for general plotted families. -/
lemma equation [BeamOK] {r : ℋ ℝ} (hr : K.Modt r) (hx : v.has x)
    (hf : CanF v 1 f 0)
    {h R : ℋ ((ι → ℝ) → CTenF)}
    (ah : Arc x h) (ar : Arc x R)
    (cf : ∀ t : ℋ (ι → ℝ), K.Bd 0 t → CanF v 1 f (h t))
    (eqn : ∀ t : ℋ (ι → ℝ), K.Bd 0 t → ∀ w : List (Fin 4),
      K.Negl (pds w (beamF f (h t) - beamF f 0 + R t) x)) :
    NilBeamAt x f (forms r h) (forms r R) := by
  classical
  let j := lfJet x f
  let U := fun t : Par ι => j + Sheet.wave (K.jetC4 x (h t.val))
  let V := beamNil x f (forms r h)
  obtain ⟨l, lj⟩ := baseLift hf hx
  have ag : V.Good := by
    rw [Sheet.good_nil, show coeffV V ∅ = j by funext i; simp [V, coeffV, beamNil, j]]
    exact l.good
  refine ⟨l, ag, ah.jet hr, ar.jet hr, ah.empty _, ar.empty _, fun s hs i => ?_⟩
  -- Equation at each parameter in the jet ring
  have source (t : Par ι) : (U t).Good ∧
      (U t).F K.diff4 = j.F K.diff4 - K.jetC4 x (R t.val) := by
    obtain ⟨g, b⟩ := fieldLift l (CJ.of_sym (ah.sym _ t.property)) (cf _ t.property) hx
    refine ⟨g, ?_⟩
    have rr := CJ.of_sym (ar.sym _ t.property)
    have a : K.CJ x (beamF f (h t.val) - beamF f 0 + R t.val)
        ((U t).F K.diff4 - j.F K.diff4 + K.jetC4 x (R t.val)) :=
      fun k => ((b k).sub (lj k)).add (rr k)
    rw [← sub_eq_zero, ← sub_add]
    exact (CJ.zero_iff a).mpr (eqn _ t.property)
  -- Transfer through coefficient extraction
  let c := K.asc (Complex.ofReal r)
  have relate (m : IdSheet) : Holds c (fun t => U t m) (V m) := by
    have e : V m = Nil.C (j m) + Sheet.wave (record x (forms r h)) m := by
      apply Nil.ext
      intro q
      by_cases b : q = ∅ <;> cases m <;>
        simp [V, beamNil, j, b, Sheet.wave, Sheet.mk, record, ah.empty]
    rw [e]
    refine (Holds.const c _).add ?_
    cases m with
    | g k => exact ah.holds hr k
    | _ => exact Holds.zero
  have final : Holds c (fun t => (U t).F K.diff4 i)
      (Nil.C (j.F K.diff4 i) - record x (forms r R) i) := by
    simp only [(source _).2]
    exact (extract c).sub (d := 0) (Holds.const c _) (ar.holds hr i)
  have e := transfer (fun t => (source t).1) ag relate i final
  rw [e, Nil.coeff_sub, Nil.coeff_C, ite_eq_right hs, zero_sub]
  rfl

/-! ## On cells -/

open Cell

variable [BeamOK] {c : ℋ Cell}

omit [BeamOK] in
lemma nullJet {p : ℋ CTenF} (h : (view c).Null p) (hx : (view c).has x) (w : List (Fin 4)) :
    K.Negl (pds w p x) := by
  intro b
  have e : K.Sym 0 b p x := View.Null.bare_sym (d := view c) h x hx 0 b
  simpa using e.kword w

lemma arc_of_band (hx : (view c).has x) {g : ℋ ((ι → ℝ) → CTenF)}
    (hb : ∀ t : ℋ (ι → ℝ), K.Bd 0 t → (view c).Band 0 1 (-1) (g t))
    (hp : ∀ u v : ℋ (ι → ℝ), K.Bd 0 u → K.Bd 0 v →
      (view c).Plot .arc (fun t => g (u + t • v)))
    (hz : (view c).Null (g 0)) :
    Arc x g := by
  have rough (t : ℋ (ι → ℝ)) (ht : K.Bd 0 t) :=
    View.Band.bare_sym (d := view c) (hb t ht) zero_le_one
  refine ⟨fun t ht => rough t ht x hx, ?_, nullJet hz hx⟩
  -- Spatial derivatives inherit plots.
  intro w u v hu hv
  refine plot_local_pds (d := a)
    (fun t ht y hy => rough _ (hu.add ?_) y (view_ball hx hy.bd))
    (fun y hy => hp u v hu hv y (view_ball hx hy.bd)) w
  simpa using Bd.smul ht hv

variable {d : ℝ} {r : ℋ ℝ} {u : ℋ (ι → Feed)}

lemma cf (hf : BeamLF d f) {g : ℋ CTenF} (hb : (view c).Band 0 1 (-1) g) :
    CanF (view c) 1 f g :=
  ⟨hf.cap.eps.trans hf.cap.one, le_rfl, view_sub _, rfl,
    (hf.band c).mono le_rfl hf.cap.one (by norm_num), hb⟩

lemma plot_f (hf : BeamLF d f) (c : ℋ Cell) :
    (view c).Plot .arc (fun _ => f) := by
  intro x hx
  have e := View.Band.bare_sym (d := view c) (hf.band c) hf.cap.pos.le x hx
  exact Plot.const e.kval.modt

lemma small_wave (hd : BeamCap d) {z : ℋ Entry} (hz : Bounds c d 20 z) :
    (view c).Band 0 1 (-1) z.wave :=
  (hz.env.wave hd.one).mono le_rfl le_rfl (by norm_num)

lemma small_low (hd : BeamCap d) {z : ℋ Entry} (hz : Bounds c d 20 z) :
    (view c).Band 0 1 (-1) z.low :=
  hz.env.low.mono le_rfl hd.one (by norm_num)

def feed (u : ι → Feed) (t : ι → ℝ) : Feed := ∑ i, t i • u i

omit [BeamOK] in
lemma disk_feed (hu : ∀ i, disk c d (u i)) {t : ℋ (ι → ℝ)} (ht : K.Bd 0 t) :
    disk c d (feed u t) := by
  refine disk.sum _ fun i _ => (hu i).smul_zero ?_
  exact fun b hb => (ht b hb).mono fun h => (norm_le_pi_norm _ _).trans h

omit [BeamOK] in
lemma path_feed (hu : ∀ i, disk c d (u i)) {a b : ℋ (ι → ℝ)}
    (ha : K.Bd 0 a) (hb : K.Bd 0 b) :
    (∀ t : ℋ ℝ, K.PlotDom .arc t → disk c d (feed u (a + t • b))) ∧
      FedPlots c.inputs .arc (fun t => feed u (a + t • b)) := by
  refine ⟨fun _ h => disk_feed hu (ha.add ?_), ?_⟩
  · simpa using Bd.smul h hb
  · have e := (Plot.const ha.modt).add ((K.plot_id .arc).smul (Plot.const hb.modt))
    exact FedPlots.sum _ fun i _ =>
      (FedPlots.const (hu i).fed).smul (e.map (ContinuousLinearMap.proj i))

end NilPolar

-- end internal

namespace Cell

variable [BeamOK] {ι : Type} [Fintype ι] {c : ℋ Cell} {d : ℝ} {f : ℋ LF}
  {r : ℋ ℝ} {u : ℋ (ι → Feed)} {x : ℋ (X 4)}

open NilPolar -- internal

public theorem nil_raw (hc : Ev c.Ok) (hf : BeamLF d f) (hr : K.Modt r)
    (hu : ∀ i, disk c d (u i)) (hx : (view c).has x) :
    NilBeamAt x f (fun s => (c.mixRaw f r u s).wave) (fun s => (c.mixRaw f r u s).low) := /-impl-/ by
  let z : ℋ ((ι → ℝ) → Entry) := fun t => c.raw f (feed u t)
  have sol (t : ℋ (ι → ℝ)) (ht : K.Bd 0 t) :
      RawSolution c d 20 f (feed u t) (z t) :=
    raw_solution hc hf (disk_feed hu ht)
  have plot (a b : ℋ (ι → ℝ)) (ha : K.Bd 0 a) (hb : K.Bd 0 b) :
      EntryPlots (view c) .arc (fun t => z (a + t • b)) :=
    let ⟨p, q⟩ := path_feed hu ha hb
    raw_plots hc (fun _ _ => hf) p (plot_f hf c) q
  have zero : (view c).EnvNull carrier (z 0) := by simpa [z, feed] using raw_zero hc hf
  have wb := fun t ht => small_wave hf.cap (sol t ht).bounds
  have h : Arc x (fun t => (z t).wave) :=
    arc_of_band hx wb (fun a b ha hb => (plot a b ha hb).wave) zero.wave
  have r' : Arc x (fun t => (z t).low) :=
    arc_of_band hx (fun t ht => small_low hf.cap (sol t ht).bounds)
      (fun a b ha hb => (plot a b ha hb).low) zero.low
  simp only [mixRaw, Entry.wave_rsmul, Entry.wave_mix, Entry.low_rsmul, Entry.low_mix]
  refine equation hr hx (cf hf .zero) h r' (fun t ht => cf hf (wb t ht)) (fun t ht => ?_)
  exact nullJet (by simpa only [RawEq, zero_add, z, feed] using (sol t ht).eqn) hx

public theorem nil_solve (hc : Ev c.Ok) (hf : BeamLF d f) (hr : K.Modt r)
    (hu : ∀ i, disk c d (u i)) (hx : (view c).has x) :
    NilBeamAt x f
      (fun s => (c.mixPage f r u s .bound).low + (c.mixPage f r u s .act).wave)
      (fun s => (c.mixPage f r u s .rem).low) := /-impl-/ by
  let z : ℋ ((ι → ℝ) → Page) := fun t => c.solve f (feed u t) 0
  have sol (t : ℋ (ι → ℝ)) (ht : K.Bd 0 t) :
      Solution c d 20 f (feed u t) 0 (z t) :=
    solve_solution hc hf (disk_feed hu ht) .zero
  have plot (a b : ℋ (ι → ℝ)) (ha : K.Bd 0 a) (hb : K.Bd 0 b) (r : FieldTag) :
      EntryPlots (view c) .arc (fun t => z (a + t • b) r) :=
    let ⟨p, q⟩ := path_feed hu ha hb
    solve_plots hc (fun _ _ => hf) p (fun _ _ => .zero) (plot_f hf c) q .zero r
  have zero : (view c).EnvNull carrier (z 0 .act) ∧
      ∀ r : FieldTag, r.lowOnly → (view c).EnvNull carrier (z 0 r) := by
    obtain ⟨a, b⟩ := solve_self hc hf .zero
    simpa only [z, feed, Pi.zero_apply, zero_smul, Finset.sum_const_zero] using
      And.intro ((a.add (raw_zero hc hf)).congr (Ev.all (sub_add_cancel _ _))) b
  have hb (t : ℋ (ι → ℝ)) (ht : K.Bd 0 t) :=
    (small_low hf.cap ((sol t ht).bounds.at_field .bound)).add
      (small_wave hf.cap ((sol t ht).bounds.at_field .act))
  have h : Arc x (fun t => (z t .bound).low + (z t .act).wave) :=
    arc_of_band hx hb (fun a b ha hb =>
      (plot a b ha hb _).low.add (plot a b ha hb _).wave)
      ((zero.2 .bound trivial).low.add zero.1.wave)
  have r' : Arc x (fun t => (z t .rem).low) :=
    arc_of_band hx (fun t ht => small_low hf.cap ((sol t ht).bounds.at_field .rem))
      (fun a b ha hb => (plot a b ha hb _).low) (zero.2 .rem trivial).low
  have eqn (t : ℋ (ι → ℝ)) (ht : K.Bd 0 t) :
      (view c).Null (beamF f ((z t .bound).low + (z t .act).wave) - beamF f 0 + (z t .rem).low) := by
    have a := (sol t ht).eqns.identity
    have b : (view c).Null (z t .cmp).low := by
      simpa only [z, solve_cmp] using (raw_zero hc hf).low
    exact (a.sub b).congr (Ev.all (by intro; funext y; simp only [Pi.add_apply]; abel))
  have main := equation hr hx (cf hf .zero) h r' (fun t ht => cf hf (hb t ht))
    (fun t ht => nullJet (eqn t ht) hx)
  unfold forms at main
  simpa only [mixPage, Pi.smul_apply, Scale.mix_apply, Entry.wave_rsmul, Entry.wave_mix,
    Entry.low_rsmul, Entry.low_mix, z, feed, Scale.mix_add, smul_add] using main

end Cell

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
