module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Surface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Air -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeUncutLocalLaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore

-- internal

/-!
# Charging the plot law

Goal: `Bond.stamp`. A slow host (`Air`) includes both a regular part
and a shaped tail. Even before ribbons, apply the full plotted law.
The acceleration again has the right shape (on fresh tests); its
regular part is given by the local/frozen law on the regular field.
See `Surface` for the plotting vocabulary.

Three ingredients (the first two used again in `Balance`):

* A window calculus for frozen law Taylor estimates. In the offset
  window the Eulerian jet costs a depth loss for each derivative;
  regularity of jet expressions (`TaylorCost`, metric staying
  in the temporal region) keeps the composition loss a fixed
  power, independent of the number of plot derivatives.
* Feedback on the sensor patch (harmless perturbations included), via
  an extra plot parameter.
* Expansion of the law at fresh depths: retain the regular part,
  the linearized dust and the **linearized** beam contributions. Quadratic
  errors are cheap; pay for the latter contributions by quiet estimates,
  not by size before cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

noncomputable section

open scoped Dominance EvRW Price
open ER Wedge Packet Filter Topology Function
open scoped Accelerate -- internal

variable [Epoch]

-- As elsewhere in the weave, keep standing context for helper lemmas;
-- not every lemma needs Ladder, Buffer, Basis.

set_option linter.unusedSectionVars false
variable [Ladder] [Buffer] [Basis]
variable {m : Mode} {s : ℋ Strokes} {pc : ℋ Pay}
variable {x : ℋ Event}

-- begin internal

open Gauge

/-! ## Frozen settings

`day`: lab observation at slow cap.
`coldPlot`: constant settings for the frozen law.
`s.coldPlot`: with scale adjustment (compare using `s.sc`).
-/

abbrev day (m : Mode) (pc : ℋ Pay) (x : ℋ Event) :=
  flat ⊤ (pc (x 0)) (chart x) m.cap

section
variable [Cur]
def coldPlot : X 2 → Frozen := fun _ => (station.law .inner).base
def Strokes.coldPlot (s : Strokes) (q : X 2) := (s.law q).base
def Strokes.sc (s : Strokes) : Pic (Aux ℝ) :=
  fun q => scaleAux (s.atQ q).M
end

lemma Rigged.sc (h : Rigged m pc s) (x : ℋ Event) :
    Seen (day m pc x) s.sc (pay (-0.006)) :=
  h.healthy.aux (chart x)

lemma ice_day (hx : Full x) :
    Seen (day m pc x) (fun q => (coldPlot q).a) 1 := by
  apply Seen.of_slice
  apply Sym.of_fin
  intro n _
  apply Sym.cost _ fun _ => m.cap_big
  simpa [View.of] using! Basis.patch.base n _ hx.lab

lemma Rigged.ice_day (h : Rigged m pc s) (hx : Full x) :
    Seen (day m pc x) (fun q => (s.coldPlot q).a) 1 :=
  (Resolver.ice_day hx).add ((h.sc x).mono (by dominance only))

/-! ## Slot assembly -/

section
variable {ι D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D ι]
  {z : ℋ D} {M : Mask ι} {w : ℋ ℝ} {c : ℋ (ι → ℝ)}
  {p : ℋ (D → P)} {y : ℋ (D → Event)} {f : ℋ (P → TenF)} {T : ℋ (P → Frozen)}

lemma slot_sym
    (hf : K.g.Sym ⊤ (fun t => f (p t) (y t)) z c w M)
    (hp : ∀ j, K.g.Sym ⊤ (fun t => pd j (f (p t)) (y t)) z c w M)
    (hq : ∀ i j, K.g.Sym ⊤ (fun t => pd i (pd j (f (p t))) (y t)) z c w M)
    (ha : K.g.Sym ⊤ (fun t => (T (p t)).a (y t)) z c w M)
    (hd : ∀ j, K.g.Sym ⊤ (fun t => pd j (T (p t)).a (y t)) z c w M)
    (hl : K.g.Sym ⊤ (fun t => (T (p t)).lam (y t)) z c w M)
    (he : K.g.Sym ⊤ (fun t => (T (p t)).f (y t)) z c w M) :
    K.g.Sym ⊤ (fun t => (T (p t)).input (f (p t)) (y t)) z c w M := by
  apply Sym.pi
  rintro (i | ⟨j, i⟩ | ⟨j, k, i⟩ | i)
  · exact hf.clm (ContinuousLinearMap.proj i)
  · exact (hp j).clm (ContinuousLinearMap.proj i)
  · exact (hq j k).clm (ContinuousLinearMap.proj i)
  · cases i with
    | a i => exact ha.clm (ContinuousLinearMap.proj i)
    | da j i => exact (hd j).clm (ContinuousLinearMap.proj i)
    | lam => exact hl
    | f i => exact he.clm (ContinuousLinearMap.proj i)
end

/-! ## Frozen Taylor estimates

A window where Eulerian differentiation costs at most L. A law jet is
budgeted at L² and Taylor coefficients on that jet at (L²)^N. This
crude cost (even on regular fields at comoving windows) is cheap:
N tiny compared with root for quadratic terms; for linear terms one
trades fixed powers of fresh depth for a tiny power of K where possible
(and uses better cancellations from the inputs).

`Lens G x L`: such a window G targeting lab point x.
`Checked`: settings T and field f estimated here, good metric base.
`Checked.step`, `Checked.replace_aux`: prepare a `Pair` with small changes.
We get estimates for

* value, linearization, quadratic remainder,
* law difference, linearization difference across a pair.

Use `frozen_F` (similarly `frozen_C` later) to turn between the
field presentation and the law on jet slots. Though definitionally
equal, it is important for performance not to leave Lean to see
that at every use.
-/

namespace Frost

abbrev Setting := X 2 → Frozen

def input (T : Setting) (f : Film) : Pic (Inp ℝ) :=
  fun q => (T q).input (f q)

def law (T : Setting) (f : Film) : Film :=
  fun q => (T q).F (f q)

def lin (T : Setting) (f g : Film) : Film :=
  fun q => (T q).linF (f q) (g q)

def window (G : Glass) (T : ℋ Setting) (f : ℋ Film) : ℋ (Track → Inp ℝ) :=
  uncurry (pull (input T f) G.read)

structure Lens (G : Glass) (x : ℋ Event) (L : ℋ ℝ) : Prop where
  lo : K.g.Dom (1 : ℋ ℝ) L
  target : G.Targets x
  joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℋ (Pic E)} {w : ℋ ℝ} : Seen G f w → Joint f x
  partials {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ℋ (Pic E)} {w : ℋ ℝ} :
    Seen G f w → ∀ i : Fin 4, Seen G (fun q => pd i (f q)) (w * L)

variable {G : Glass} {T U : ℋ Setting} {L w : ℋ ℝ} {f g : ℋ Film} {N : ℕ}
open ER.Inp

lemma lens_flat {M : PM} {c : ℋ (X 2)} (hL : K.g.Dom (1 : ℋ ℝ) L) :
    Lens (flat M c x L) x L :=
  ⟨hL, target_flat, fun h => h.joint, fun h => h.pd⟩

lemma lens_nook (h : Rigged m pc s) (hp : Polar x) :
    Lens (nook m s ⊤ pc x) (chart x) (m.cap / ocean.ρ x) :=
  ⟨by dominance only [m.cap_big, hp.bd, hp.pos],
    h.nook_target, h.nook_joint hp, h.nook_pd hp⟩

structure SetAt (G : Glass) (T : ℋ Setting) (w : ℋ ℝ) : Prop where
  aux : Seen G (fun q => (T q).a) w
  lam : Seen G (fun q => (T q).lam) w
  force : Seen G (fun q => (T q).f) w

lemma SetAt.zero : SetAt G 0 w :=
  ⟨Seen.zero, Seen.zero, Seen.zero⟩

lemma settings (hs : Seen G (fun q => (s.coldPlot q).a) w) :
    SetAt G s.coldPlot w := by
  refine ⟨hs, Seen.zero.of_eq ?_, Seen.zero.of_eq ?_⟩
  · evt [Basis.patch.lam] with hl
    exact funext fun _ => hl
  · evt [Basis.patch.f] with hf
    exact funext fun _ => hf

structure Checked (G : Glass) (x : ℋ Event) (T : ℋ Setting) (f : ℋ Film) : Prop where
  setting : SetAt G T 1
  metric : Seen G f 1
  safe : SafeValue (f 0 x)

variable (a : Lens G x L)
include a

lemma slots (hs : SetAt G T w) (hf : Seen G f w) :
    Seen G (input T f) (w * L^2) := by
  have c : K.g.Dom w (w * L^2) := by dominance only [a.lo]
  have d : K.g.Dom (w * L) (w * L^2) := by dominance only [a.lo]
  refine slot_sym (p := Prod.fst) (y := uncurry G.read)
    (hf.mono c).sym
    (fun j => ((a.partials hf j).mono d).sym)
    (fun i j => ((a.partials (a.partials hf j) i).mono ?_).sym)
    (hs.aux.mono c).sym
    (fun j => ((a.partials hs.aux j).mono d).sym)
    (hs.lam.mono c).sym (hs.force.mono c).sym
  dominance only

lemma Checked.jet (h : Checked G x T f) :
    JetSym K.g ⊤ (window G T f) (0, G.x) G.cost (L^2) G.mask.left := by
  refine ⟨by dominance only [a.lo],
    ((slots a h.setting h.metric).mono ?_).sym, h.metric.sym, ?_⟩
  · dominance only
  · change SafeValue (f 0 (G.read 0 G.x))
    exact h.safe.congr (by evt [a.target.value] with e; rw [e])

omit a in
lemma frozen_F (T : Frozen) (f : TenF) (x : Event) :
    T.F f x = localF (T.input f x) := rfl

lemma Checked.law_seen (h : Checked G x T f) (d : TaylorCost Track localF N) :
    Seen G (law T f) ((L^2)^N) :=
  (d.single (h.jet a)).congr <| by
    evt []
    exact Eventually.of_forall fun z => frozen_F _ _ _

lemma Checked.lin_jet (h : Checked G x T f) (g : ℋ Film) :
    Ev (uncurry (pull (lin T f g) G.read) =ᶠ[𝓝 (0, G.x)]
      fun z => fderiv ℝ localF (window G T f z) (window G 0 g z)) := by
  evt [(h.jet a).good_nhds] with hg
  filter_upwards [hg] with z hz
  exact (fderiv_localF hz _).symm

lemma Checked.lin_seen (h : Checked G x T f) (hg : Seen G g w)
    (d : TaylorCost Track (fderiv ℝ localF) N) :
    Seen G (lin T f g) ((L^2)^N * (w * L^2)) :=
  ((d.single (h.jet a)).eval (slots a .zero hg).sym).congr (h.lin_jet a g)

/-- Two endpoints for the Taylor estimates; the jet difference costs
`w * L²`. -/
structure Pair (G : Glass) (x : ℋ Event) (L : ℋ ℝ) (T U : ℋ Setting)
    (f g : ℋ Film) (w : ℋ ℝ) : Prop where
  fst : Checked G x T f
  snd : Checked G x U g
  cv : Cv (g 0 x - f 0 x) 0
  inputs : Seen G (input U g - input T f) (w * L^2)

lemma Pair.near (h : Pair G x L T U f g w) :
    Cv ((window G U g (0, G.x)).g - (window G T f (0, G.x)).g) 0 := by
  change Cv (g 0 (G.read 0 G.x) - f 0 (G.read 0 G.x)) 0
  exact h.cv.congr_ev (by evt [a.target.value] with e; rw [e])

lemma Pair.diff (h : Pair G x L T U f g w) (d : TaylorCost Track localF N) :
    Seen G (law U g - law T f) (w * L^2 * (L^2)^N) := by
  refine (d.diff (h.fst.jet a) (h.snd.jet a) (h.near a) h.inputs.sym).congr ?_
  evt []
  exact Eventually.of_forall fun _ =>
    congrArg₂ (· - ·) (frozen_F _ _ _) (frozen_F _ _ _)

lemma Pair.lin_diff (h : Pair G x L T U f g w)
    {r : ℋ Film} {v : ℋ ℝ} (hr : Seen G r v)
    (d : TaylorCost Track (fderiv ℝ localF) N) :
    Seen G (lin U g r - lin T f r) ((w * L^2 * (L^2)^N) * (v * L^2)) := by
  refine ((d.diff (h.fst.jet a) (h.snd.jet a) (h.near a) h.inputs.sym).eval
    (slots a .zero hr).sym).congr ?_
  evt [h.snd.lin_jet a r, h.fst.lin_jet a r] with l k
  exact l.sub k

lemma input_step (h : Seen G f 1) (k : Seen G (g - f) w) :
    Like (input T g - input T f) (input 0 (g-f)) x := by
  evt [slice_smooth (a.joint h) 2, slice_smooth (a.joint k) 2] with l k
  filter_upwards [l, k] with z l k
  have e := Frozen.input_add (T z.1) l k
  rw [Pi.sub_apply, add_sub_cancel] at e
  exact sub_eq_of_eq_add' e

omit a in
lemma cv_tiny {r : ℋ (Ten ℝ)} (h : K.g.Dom r w) (hw : ¬ K.Lo 0 w) : Cv r 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  change Ev (dist r 0 < ε)
  simp only [dist_zero_right]
  dominance only [h, hw, he]

lemma Checked.step (h : Checked G x T f) (k : Seen G (g - f) w)
    (hw : ¬ K.Lo 0 w) : Pair G x L T T f g w := by
  have z := cv_tiny (k.value a.target) hw
  have kg : Seen G g 1 := by
    simpa only [add_sub_cancel] using h.metric.add (k.mono (by dominance only [hw]))
  exact ⟨h, ⟨h.setting, kg, h.safe.shift z⟩, z,
    (slots a .zero k).congr a.target (input_step a h.metric k)⟩

lemma Checked.quad (h : Checked G x T f) (k : Seen G (g - f) w)
    (hw : ¬ K.Lo 0 w) (d : TaylorCost Track localF N) :
    Seen G (law T g - law T f - lin T f (g - f)) ((w * L^2)^2 * (L^2)^N) := by
  have p := h.step a k hw
  refine (d.quad (h.jet a) (p.snd.jet a) (p.near a) p.inputs.sym).congr ?_
  evt [h.lin_jet a (g - f), (input_step (T := T) a h.metric k).pull a.target] with l e
  filter_upwards [l, e] with z l e
  change window G T g z - window G T f z = _ at e
  rw [e]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (frozen_F _ _ _) (frozen_F _ _ _)) l

def onlyAux (b : AuxF) : Frozen := ⟨b, 0, 0⟩

omit a in
lemma change_aux {A : Frozen} {b : AuxF} {x : Event}
    (ha : CAt 1 A.a x) (hb : CAt 1 b x) (f : TenF) :
    Frozen.input { A with a := A.a + b } f x - A.input f x =
      (onlyAux b).input 0 x := by
  simp only [Frozen.input, Frozen.data, grad4_add ha hb, grad4_zero, hes4_zero]
  funext i
  cases i with
  | data i =>
    cases i with
    | a | da => exact add_sub_cancel_left _ _
    | lam | f => exact sub_self _
  | g | p | q => exact sub_self _

lemma Checked.replace_aux (h : Checked G x T f)
    {b : ℋ (Pic (Aux ℝ))} (hb : Seen G b w) (hw : ¬ K.Lo 0 w)
    (k : Seen G (g-f) w) :
    Pair G x L T (fun q => { T q with a := (T q).a + b q }) f g w := by
  have p := h.step a k hw
  refine ⟨h, ⟨⟨h.setting.aux.add (hb.mono ?_), h.setting.lam, h.setting.force⟩,
    p.snd.metric, p.snd.safe⟩, p.cv, ?_⟩
  · dominance only [hw]
  · have z : SetAt G (fun q => onlyAux (b q)) w := ⟨hb, Seen.zero, Seen.zero⟩
    refine ((slots a z (.zero (E := Ten ℝ))).add p.inputs).congr a.target ?_
    evt [slice_smooth (a.joint h.setting.aux) 1, slice_smooth (a.joint hb) 1] with l r
    filter_upwards [l, r] with u l r
    change _ = (onlyAux (b u.1)).input 0 u.2 + _
    rw [← change_aux (A := T u.1) l r (g u.1)]
    exact (sub_add_sub_cancel _ ((T u.1).input (g u.1) u.2) _).symm

end Frost

/-! ## Feedback

Here we need the law even on the sensor patch. We work through an
extra parameter `r ∈ [0,1]` to interpolate negligible perturbations;
we can charge an arbitrarily negative power of K per r derivative.
The original plot charges remain unchanged. First `ia` on host with perturbation
(`force`+`aux`), then `ic` on the constraint `C` of that preliminary
freeze, then full `F`. For feedback we can keep testing near the
original bond time (`Spot`, preserved in `read`); `sprinkle` is the
perturbation itself there.

`macroF` uses `g=0`. `macroF_add` handles the gap perturbation
(by step in r), needed in `Balance`.
-/

namespace Patch

structure Test where
  m : Mode
  pc : ℋ Pay
  s : ℋ Strokes
  t : ℋ ℝ
  bond : Bond m pc s t
  g : ℋ TenF
  evap : ∀ y : ℋ Event, Ev (y ∈ readPatch) → Evap ⊤ g y
  b : ℝ
  nonpos : b ≤ 0
  r : ℋ ℝ
  segment : Ev (r ∈ Set.Icc 0 1)

abbrev P := X 2 × ℝ

lemma cap_fee (m : Mode) {n l : ℕ} (hn : (n : ℝ) ≤ Epoch.big 1000 + 5)
    (hl : (l : ℝ) ≤ Epoch.big 1000) :
    K.g.Dom (((m.cap^2)^n)^l) wool := by
  refine (((m.cap_solver.pow 2).pow _).pow _).trans ?_
  have : σSolver * 2 * n * l ≤ (0.001 : ℝ) := by
    apply le_trans (b := σSolver * 2 * (Epoch.big 1000 + 5) * Epoch.big 1000)
    · price only [hn, hl, show 0 < σSolver from Epoch.tiny_pos _]
    · unfold σSolver
      price only
  dominance only [this]

lemma cap_wool (m : Mode) {n : ℕ} (hn : (n : ℝ) ≤ Epoch.big 1000 + 5) :
    K.g.Dom ((m.cap^2)^n) wool := by
  simpa using cap_fee m hn (l := 1) (by price only)

namespace Test

variable (d : Test)

abbrev cost : ℋ (Fin 2 ⊕ Unit → ℝ) :=
  Sum.elim (d.pc d.t) fun _ => pay d.b

abbrev cap : ℋ (Fin 4 → ℝ) := fun _ => d.m.cap

abbrev atP : ℋ P := (0, d.r)

abbrev TestAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (P → Event → E)) (x : ℋ Event) (w : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry f) (d.atP, chart x) (Sum.elim d.cost d.cap) w

structure Spot (x : ℋ Event) : Prop where
  bay : Bay x
  time : Close (x 0) d.t
  dust : Evap ⊤ d.g (chart x)

lemma r_dom : K.g.Dom d.r 1 := by
  obtain ⟨_, _, h⟩ := exists_cv_mem isCompact_Icc d.segment
  exact h.dom.of_ordinary

lemma r_sym (x : ℋ Event) :
    d.TestAt (fun p _ => p.2) x (pay (-d.b)) := by
  apply Drift.sym
  · refine Drift.of_linear
      ((ContinuousLinearMap.snd ℝ (X 2) ℝ).comp
        (ContinuousLinearMap.fst ℝ P Event)) ?_
    rintro ((i | i) | i)
    · exact Dom.zero
    · change K.g.Dom (1 : ℋ ℝ) (pay (-d.b) * pay d.b)
      dominance only
    · exact Dom.zero
  · exact d.r_dom.trans (by dominance only [d.nonpos])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : ℋ ℝ}

lemma day_lift {f : ℋ (Pic E)}
    (hx : d.Spot x) (h : Seen (day d.m d.pc x) f w) :
    d.TestAt (fun p => f p.1) x w :=
  (h.zoom (.plot (d.bond.rig.near hx.time))).sym.insert d.r _

def field : ℋ (P → TenF) :=
  fun p => d.s.host p.1 + p.2 • d.g

lemma sprinkle (hx : d.Spot x) (a : ℝ) :
    d.TestAt (fun p => p.2 • d.g) x (pay a) := by
  have h := (evap_sym hx.dust (a + d.b)).cost (fun _ => d.m.cap_big)
  exact ((d.r_sym x).smul
    (h.comp (f := Prod.snd) (x := (d.atP, chart x)) .snd_proj)).mono (by dominance only)

lemma field_sym (hx : d.Spot x) :
    d.TestAt d.field x 1 :=
  (d.day_lift hx ((d.bond.at_time hx.time).warm hx.bay)).add
    ((d.sprinkle hx 0).mono (by dominance only))

lemma safe (hx : d.Spot x) : SafeValue (d.field d.atP (chart x)) := by
  refine (hx.bay.1.safe d.s).shift ?_
  simp only [field, Pi.add_apply, add_sub_cancel_left]
  exact Frost.cv_tiny (d.sprinkle hx (-1)).val (by dominance only)

lemma read {ι : Type} [Fintype ι] {L : ℋ ((Event → ι → ℝ) → Event → E)}
    (h : Reader K Δ readPatch L) {u : ℋ (P → Event → ι → ℝ)}
    (hu : ∀ x : ℋ Event, d.Spot x → d.TestAt u x w)
    (hx : d.Spot x) :
    d.TestAt (fun p => L (u p)) x w := by
  refine (h.param (u := u) (pc := d.cost) ?_).cost ?_
  · intro y hy
    have e : Ev (chart (chartInv y) = y) := chart_right.mono fun h => h _
    have hp : Ev (chart (chartInv y) ∈ readPatch) := by
      evt [hy, e]; rw [e]; exact hy.1
    have t : Close (chartInv y 0) (x 0) := by
      change ordinary.Dom (y 0 - x 0) 1
      have ht : Ev (|y 0 - x 0| ≤ Δ) := by
        evt [hy]
        obtain ⟨_, h₁, h₂⟩ := hy
        rw [chart_time] at h₁ h₂
        rw [abs_of_nonpos (sub_nonpos.mpr h₂), neg_sub]
        exact sub_le_comm.mp h₁
      exact (Dom.of_le (ht.mono fun h => h.trans (le_abs_self Δ))).trans (.const Δ)
    refine ⟨d.cap, ?_⟩
    have z := hu (chartInv y) ⟨port_bay hp, t.compose hx.time, d.evap _ hp⟩
    unfold TestAt at z
    evrw [e] at z
    exact z
  · rintro (i | i)
    · exact .refl
    · exact d.m.cap_big

lemma TestAt.pd {d : Test} {f : ℋ (P → Event → E)} (hf : d.TestAt f x w) (i : Fin 4) :
    d.TestAt (fun p => pd i (f p)) x (w * d.m.cap) :=
  Sym.pd_fiber (M := ⊤) hf i le_top

abbrev j (T : ℋ (P → Frozen)) : ℋ (Ramp → Inp ℝ) :=
  fun z => (T z.1).input (d.field z.1) z.2

abbrev Good (T : ℋ (P → Frozen)) (x : ℋ Event) (w : ℋ ℝ) :=
  Inp.JetSym K.g ⊤ (d.j T) (d.atP, chart x) (Sum.elim d.cost d.cap) w

lemma good {T : ℋ (P → Frozen)} (hx : d.Spot x) (hw : K.g.Dom (d.m.cap^2) w)
    (ha : d.TestAt (fun p => (T p).a) x 1)
    (hl : Ev ((fun p => (T p).lam) = 0))
    (hf : d.TestAt (fun p => (T p).f) x w) :
    d.Good T x w := by
  have z := d.field_sym hx
  have c := d.m.cap_big
  have b : K.g.Dom (1 : ℋ ℝ) w := by dominance only [hw, c]
  have v : K.g.Dom (1 * d.m.cap) w := by dominance only [hw, c]
  refine ⟨b, slot_sym (p := Prod.fst) (y := Prod.snd)
    (z.mono b) (fun i => (z.pd i).mono v)
    (fun i j => ((z.pd j).pd i).mono (by dominance only [hw]))
    (ha.mono b) (fun i => (ha.pd i).mono v) ?_ hf, z, d.safe hx⟩
  refine Sym.zero.congr ?_
  evt [hl]
  exact Eventually.of_forall fun z => congrFun (congrFun hl z.1) z.2

def laws : ℋ (P → Law) := fun p => d.s.law p.1

def pre : ℋ (P → Frozen) := fun p => (d.laws p).pre (d.field p)

lemma lam : Ev ((fun p => (d.pre p).lam) = 0) := by
  evt [Basis.patch.lam] with hl
  funext p x
  change (station.law .inner).base.lam x * _ = 0
  rw [hl, Pi.zero_apply, zero_mul]

lemma force (x : ℋ Event) : d.TestAt (fun p => (d.pre p).f) x w := by
  refine Sym.zero.congr ?_
  evt [Basis.patch.cap, Basis.patch.f] with hc hf
  refine Eventually.of_forall fun z => ?_
  change (station.law .inner).base.f z.2 + (station.law .inner).cap (d.field z.1) z.2 = 0
  rw [hc, hf, Pi.zero_apply, zero_add]
  rfl

lemma aux (hx : d.Spot x) : d.TestAt (fun p => (d.pre p).a) x 1 :=
  (d.day_lift hx (d.bond.rig.ice_day hx.bay.1.full)).add
    (d.read Basis.patch.ia (fun _ => d.field_sym) hx)

lemma good_pre (hx : d.Spot x) : d.Good d.pre x (d.m.cap^2) :=
  d.good hx .refl (d.aux hx) d.lam (d.force x)

open ER.Inp

lemma frozen_C (T : Frozen) (f : TenF) (x : Event) :
    T.C f x = localC (T.input f x) := rfl

lemma read_C {N : ℕ} (c : TaylorCost Ramp localC N) (hx : d.Spot x) :
    d.TestAt (fun p => (d.laws p).C (d.field p)) x ((d.m.cap^2)^N) := by
  refine (c.single (d.good_pre hx)).congr ?_
  evt []
  exact Eventually.of_forall fun z => frozen_C (d.pre z.1) (d.field z.1) _

lemma frozen {N : ℕ} (c : TaylorCost Ramp localC N) (hx : d.Spot x) :
    d.Good (fun p => (d.laws p).freeze (d.field p)) x ((d.m.cap^2)^(N+1)) :=
  d.good hx (by dominance only [d.m.cap_big]) (d.aux hx) d.lam
    ((d.force x).sub
      ((d.read Basis.patch.ic (fun _ => d.read_C c) hx).mono
        (by dominance only [d.m.cap_big])))

lemma full (hx : d.Spot x) :
    d.TestAt (fun p => (d.laws p).F (d.field p)) x wool := by
  obtain ⟨n, c, hn⟩ := Basis.rampC
  obtain ⟨m, f, hm⟩ := Basis.rampF
  refine ((f.single (d.frozen c hx)).mono ?_).congr ?_
  · exact cap_fee _ (by price only [hn]) hm.le
  · evt []
    exact Eventually.of_forall fun z => Frost.frozen_F ((d.laws z.1).freeze (d.field z.1)) _ _

end Test

/-- Reorder the interpolation parameter to the end. -/
lemma slide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Ramp → E)} {q : ℋ (X 2)} {c : ℋ (Unit → ℝ)} {L : ℋ Event}
    {w r : ℋ ℝ}
    (h : K.g.Sym ⊤ f ((0, r), x) (Sum.elim (Sum.elim q c) L) w) :
    K.g.Sym ⊤ (fun z : Track × ℝ => f ((z.1.1, z.2), z.1.2)) ((0, x), r)
      (Sum.elim (Sum.elim q L) c) w :=
  h.comp (x := ((0, x), r)) (f := fun z : Track × ℝ => ((z.1.1, z.2), z.1.2))
    (.prodMk (.prodMk Fits.fst_proj.fst .snd_proj) Fits.fst_proj.snd)

def scan [Cur] (s : Strokes) (g : TenF) : Track × ℝ → Ten ℝ :=
  fun z => (s.law z.1.1).F (s.host z.1.1 + z.2 • g) z.1.2

lemma scanning (h : Bond m pc s (x 0)) (hx : Bay x)
    {g : ℋ TenF} (hg : Harmless g x) {b : ℝ} (hb : b ≤ 0)
    {r : ℋ ℝ} (hr : Ev (r ∈ Set.Icc 0 1)) :
    K.g.Sym ⊤ (scan s g) ((0, chart x), r)
      (Sum.elim (day m pc x).cost (fun _ => pay b)) wool :=
  slide (Test.full ⟨m, pc, s, _, h, g, hg.patch, b, hb, r, hr⟩ ⟨hx, .refl _, hg.here⟩)

lemma fix_r {y : ℋ Track} {h : ℋ (Track × ℝ → Ten ℝ)}
    {q : ℋ (Fin 2 ⊕ Fin 4 → ℝ)} {c : ℋ (Unit → ℝ)} {w r : ℋ ℝ}
    (hh : K.g.Sym ⊤ h (y, r) (Sum.elim q c) w) :
    K.g.Sym ⊤ (fun z => h (z, r)) y q w :=
  hh.graph (.const _)

end Patch
open Patch

lemma Bond.macroF (h : Bond m pc s (x 0)) (hx : Bay x) :
    Seen (day m pc x) (fun q => (s.law q).F (s.host q)) wool := by
  refine (fix_r (scanning h hx (harmless_zero x) le_rfl
    (r := 0) (Ev.all (Set.left_mem_Icc.mpr zero_le_one)))).congr ?_
  evt []
  apply Eventually.of_forall
  intro z
  dsimp only [scan]
  rw [zero_smul, add_zero]
  rfl

lemma Bond.macroF_add (h : Bond m pc s (x 0)) (hx : Bay x)
    {g : ℋ TenF} (hg : Harmless g x) (b : ℝ) :
    Seen (day m pc x)
      (fun q => (s.law q).F (s.host q + g) - (s.law q).F (s.host q)) (pay b) := by
  refine (sym_step (scan s g) (m := ⊤) ?_ ?_).congr ?_
  · exact fun r hr => (scanning h hx hg le_rfl hr).uc
  · intro r hr
    have z := scanning h hx hg (min_le_right (b-1) _) hr
    simp only [← pd_real]
    exact (fix_r (Sym.pd_fiber (M := ⊤) z () le_top)).mono (by dominance only)
  · evt []
    refine Eventually.of_forall fun z => ?_
    dsimp only [scan]
    rw [one_smul, zero_smul, add_zero]
    rfl

/-! ## Off the patch -/

open Resolver.Frost

def forcing [Cur] (s : Strokes) (f : Film) : Film :=
  fun q => (s.law q).F (f q)

lemma force_off (s : ℋ Strokes) (f : ℋ Film) (hx : Ev (x ∉ readPatch)) :
    Like (forcing s f) (law s.coldPlot f) x := by
  evt [hx, Basis.patch.patched] with hx hp
  filter_upwards [continuous_snd.continuousAt.eventually
    (hp.closed.isOpen_compl.mem_nhds hx)] with z hz
  exact (hp.withAux (s.coldPlot z.1).a).F_off hz _

lemma Like.law {f g : ℋ Film} (e : Like f g x) (T : ℋ Setting) :
    Like (law T f) (law T g) x := by
  evt [e.thick] with e
  filter_upwards [e] with z ez
  change (T z.1).F _ _ = (T z.1).F _ _
  rw [frozen_F, frozen_F, frozen_germ ez (w := T z.1) .rfl rfl rfl]

/-- Locality at x and the patch, checking the patch in chart coordinates. -/
lemma force_local {f g : ℋ Film} (e : Like f g x)
    (patch : ∀ z : ℋ Event, Ev (chart z ∈ readPatch) → Like f g (chart z))
    (s : ℋ Strokes) :
    Like (forcing s f) (forcing s g) x := by
  have hp : Ev (∀ y ∈ readPatch, uncurry f =ᶠ[𝓝 (0, y)] uncurry g) := by
    refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr ?_
    evrw [← chart_right.mono (fun h => h y)]
    exact patch _
  evt [e, hp, Basis.patch.patched] with e hp h
  exact h.F_congr (fun q => (s.coldPlot q).a) hp e

lemma Rigged.day_reg (h : Rigged m pc s) (hx : Zoned x) :
    Checked (day m pc x) (chart x) s.coldPlot s.regular :=
  ⟨settings (h.ice_day hx.full), h.regular hx, hx.safe s⟩

lemma Frost.Checked.zoom {G H : Glass} {T : ℋ Setting} {f : ℋ Film}
    (h : Checked G x T f) (z : Zoom G H) : Checked H x T f :=
  ⟨⟨z h.setting.aux, z h.setting.lam, z h.setting.force⟩, z h.metric, h.safe⟩

lemma Rigged.cert (h : Rigged m pc s) (hx : Zoned x) :
    Seen (flat ⊤ (pc (x 0)) x m.cap) s.cert wool := by
  obtain ⟨n, f, hn⟩ := Basis.degreeF
  exact (((h.day_reg hx).law_seen (lens_flat m.cap_big) f).mono
    (cap_wool m (by price only [hn])) |>.zoom (h.zoom_in hx.full)).unthrough

/-! ## Law tail

Aim at the comoving shell (`nook`) estimate `bowl_tail`.
Linearize around the regular part.

* quadratic remainder: two depth-tail gains;
* linearization on `dust`: compare the operator at regular with
  the prior operator on the same dust field. Across this pair
  we have the tiny `-.006` gain; trade by freshness for the fixed
  losses of the Taylor bound. Use the prior `lin_dust` estimate
  itself;
* rest: per-beam cancellation (`quiet`).
-/

lemma Mid.cold_small (hx : Mid x) :
    ¬ K.Lo 0 (ocean.ρ x ^ density) := by
  dominance only [density_lo, hx.small, hx.1.pos]

namespace Bond

variable (h : Bond m pc s (x 0))
include h

lemma bowl_reg (hp : Polar x) :
    Checked (nook m s ⊤ pc x) (chart x) s.coldPlot s.regular :=
  (h.rig.day_reg hp.zoned).zoom (h.rig.nook_in hp)

lemma bowl_quad (hx : Mid x) :
    Seen (nook m s ⊤ pc x)
      (law s.coldPlot s.host - law s.coldPlot s.regular - s.lin (s.host - s.regular))
      (wool * ocean.ρ x ^ (nTail-1)) := by
  obtain ⟨n, f, hn⟩ := Basis.degreeF
  refine ((h.bowl_reg hx.1).quad (lens_nook h.rig hx.1) (h.polar hx.1) hx.cold_small f).mono ?_
  have c := cap_wool m (n := n+2) (by price only [hn])
  have v : K.g.Dom (ocean.ρ x ^ (2*density - 4 - 2*n)) (ocean.ρ x ^ (nTail-1)) := by
    have : nTail - 1 ≤ 2*density - 4 - 2*n := by
      price only [density_lo, nTail_eq, hn]
    dominance only [hx.1.pos, hx.1.bd, this]
  exact Dom.trans (by dominance only [hx.1.pos]) (c.mul v)

lemma bowl_prior (hp : Polar x) :
    Checked (nook m s ⊤ pc x) (chart x) coldPlot s.prior := by
  refine Checked.zoom ⟨⟨ice_day hp.zoned.full, Seen.zero.of_eq ?_, Seen.zero.of_eq ?_⟩,
    h.rig.prior hp.zoned, ?_⟩ (h.rig.nook_in hp)
  · evt [Basis.patch.lam] with l
    exact funext fun _ => l
  · evt [Basis.patch.f] with l
    exact funext fun _ => l
  · exact (hp.zoned.safe s).congr (by evt []; rw [Strokes.prior_zero])

lemma bowl_pair (hp : Polar x) :
    Pair (nook m s ⊤ pc x) (chart x) (m.cap / ocean.ρ x)
      coldPlot s.coldPlot s.prior s.regular (pay (-0.006)) :=
  (h.bowl_prior hp).replace_aux (lens_nook h.rig hp)
    ((h.rig.sc x).zoom (h.rig.nook_in hp)) (by dominance only)
    ((h.rig.prior_diff hp.zoned.full).zoom (h.rig.nook_in hp))

lemma bowl_dust_diff (hp : Polar x) (hf : Fresh x) :
    Seen (nook m s ⊤ pc x) (s.lin s.dust - lin coldPlot s.prior s.dust)
      (wool * ocean.ρ x ^ (nTail-1)) := by
  obtain ⟨n, d, hn⟩ := Basis.degreeD
  refine ((h.bowl_pair hp).lin_diff (lens_nook h.rig hp) (h.rig.dust hp) d).mono ?_
  have c := cap_wool m (n := n+2) (by price only [hn])
  have v : K.g.Dom (pay (-0.006)) (ocean.ρ x ^ (3 + 2*n : ℝ)) := by
    have z : K.Lo (-0.45*p) (ocean.ρ x) := by dominance only [hf, hp.size]
    have : -0.006 ≤ (-0.45*p) * (3 + 2*n) := by
      apply le_trans (b := (-0.45*p) * (3 + 2*Epoch.big 1000))
      · price only
      · price only [hn]
    dominance only [this, z, hp.pos]
  exact Dom.trans (by dominance only [hp.pos, v]) (c.mul .refl)

lemma bowl_dust (hp : Polar x) (hf : Fresh x) :
    Seen (nook m s ⊤ pc x) (s.lin s.dust) (wool * ocean.ρ x ^ (nTail-1)) := by
  refine ((h.bowl_dust_diff hp hf).add
    ((h.rig.lin_dust hp).mono (by dominance only))).of_eq ?_
  evt []
  exact (sub_add_cancel _ _).symm

lemma bowl_linear (hx : Mid x) (hf : Fresh x) :
    Seen (nook m s ⊤ pc x) (s.lin (s.host - s.regular))
      (wool * ocean.ρ x ^ (nTail-1)) := by
  have e : Like (s.host - s.regular)
      (s.dust + ∑ i ∈ slowLamps x, s.beam i) (chart x) := by
    refine ((h.expand hf hx.1.wet).sub .refl).trans (.of_eq ?_)
    evt []
    abel
  refine Seen.congr ?_ h.rig.nook_target
    (e.lin_add_sum (h.rig.nook_joint hx.1 (h.rig.dust hx.1))
      (fun _ hi => (h.quiet hx hi).1) s)
  exact (h.bowl_dust hx.1 hf).add (.sum (slow_card x) (fun _ hi => (h.quiet hx hi).2))

lemma bowl_tail (hx : Mid x) (hf : Fresh x) :
    Seen (nook m s ⊤ pc x) (forcing s s.host - law s.coldPlot s.regular)
      (wool * ocean.ρ x ^ (nTail-1)) := by
  refine Seen.congr ?_ h.rig.nook_target ((force_off s s.host hx.1.zoned.dry).sub .refl)
  simpa only [sub_add_cancel] using (h.bowl_quad hx).add (h.bowl_linear hx hf)

end Bond

-- end internal

/-- The slow host acceleration in varying alignment, with regular
part given by the frozen acceleration of the regular field there,
satisfies the `Stamp` estimates at tests under a local bond.
In particular on Mid Fresh the tail is charged with depth power
`nTail-1`. -/
public lemma Bond.stamp (h : Bond m pc s (x 0)) :
    Stamp m ⊤ (pc (x 0)) wool s.raw s.cert x := /-impl-/ {
  regular hx := h.rig.cert hx
  warm hx := ((h.macroF hx).zoom (h.rig.zoom_in hx.1.full)).unthrough
  cold hx hf := (h.bowl_tail hx hf).unthrough
  lower hb _ := ((force_off s s.host hb.zoned.dry).trans
    ((h.lower hb).law s.coldPlot)).pull (h.rig.arch x).aims }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
