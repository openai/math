module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIR
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Torus estimates and synthesis

* Use `Jets` to pass from spacetime classical jets and convergence to
  torus validity along a smooth extension (Lift).
* Residual calculus, locality for classical solutions.
* Lift.path_eq: the C² solution gives an energy path.
* SynthBd.synthesize: converse at high regularity. Quantitative in terms
  of SynthBd (a bound available uniformly under convergence).
* FIR.Model: representing cylinder fields by extensions, including
  the supported case.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Set Filter Torus
open scoped Topology Matrix.Norms.Elementwise

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
variable {t u : ℝ}

open FIR

/-! ## Some helpers, including reasoning about channel lists -/

namespace FIR
variable {α β γ : Type*} {R : α → β → Prop}

/-- Uniformity over a varying list: promotes a bound (eventually under F, then
eventually under Cur) proven separately on each convergent slot sequence. -/
lemma list_ev {S : (ℋ α) → β → Prop} {l : ℋ (List α)} {m : List β}
    (h : CvList S @l m) {F : Filter γ} (P : ℋ (γ → α → Prop))
    (he : ∀ (x : ℋ α), Ev (x ∈ l) → ∀ y ∈ m, S x y → ∀ᶠ c in F, Ev (P c x)) :
    ∀ᶠ c in F, Ev (∀ x ∈ l, P c x) := by
  induction h with
  | nil' hl =>
    exact .of_forall fun _ => hl.mono fun h => by simp [h]
  | @cons' x y ys xs l hxy _ hl ih =>
    have hx := he x (hl.mono fun h => by simp [h]) y (by simp) hxy
    have ht := ih fun z hz w hw =>
      he z ((hl.and hz).mono fun h => by simp [h.1, h.2]) w (List.mem_cons_of_mem _ hw)
    filter_upwards [hx, ht] with c hx ht
    evt [hl, hx, ht]
    simpa [hl, hx]

lemma list_trans {S : β → γ → Prop} {T : α → γ → Prop}
    (ht : ∀ a b c, R a b → S b c → T a c) {l m n}
    (h : List.Forall₂ R l m) (g : List.Forall₂ S m n) : List.Forall₂ T l n := by
  induction h generalizing n with
  | nil => cases g; exact .nil
  | cons h _ ih => cases g with | cons hg g => exact .cons (ht _ _ _ h hg) (ih g)

lemma list_left {l m} (h : List.Forall₂ R l m) {y} (hy : y ∈ m) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons h _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, h⟩
    obtain ⟨x, hx, h⟩ := ih hy
    exact ⟨x, by simp [hx], h⟩

lemma list_sum {A B : Type*} [AddMonoid A] [AddMonoid B] {f : α → A} {g : β → B}
    {l m} (h : List.Forall₂ R l m) (S : A → B → Prop) (hz : S 0 0)
    (ha : ∀ x ∈ l, ∀ y ∈ m, R x y → ∀ a b, S a b → S (f x + a) (g y + b)) :
    S (l.map f).sum (m.map g).sum := by
  induction h with
  | nil => exact hz
  | cons h _ ih =>
    simpa using ha _ (List.mem_cons_self) _ (List.mem_cons_self) h _ _
      (ih fun x hx y hy => ha x (by simp [hx]) y (by simp [hy]))

end FIR

namespace BlockMatch
omit [Fintype ι]
variable {a b c : LinearBlock ι} {W : Set (X 4)}

lemma refl (b : LinearBlock ι) : BlockMatch W b b :=
  ⟨fun _ _ => rfl, List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

lemma symm (h : BlockMatch W a b) : BlockMatch W b a :=
  ⟨h.eqn.symm, .flip (h.channels.imp (fun _ _ h => ⟨h.1.symm, h.2.symm⟩))⟩

lemma trans (h : BlockMatch W a b) (g : BlockMatch W b c) : BlockMatch W a c :=
  ⟨h.eqn.trans g.eqn, list_trans (h := h.channels) (g := g.channels)
    (fun _ _ _ h g => ⟨h.1.trans g.1, h.2.trans g.2⟩)⟩

end BlockMatch

/-! ## Transfer hypotheses to the extension -/

namespace LinearBlock
variable {b c : LinearBlock ι} {bc : Boundary} {D : Set (X 3)} {s : ℝ} {k : ℕ}

lemma Valid.cv {n : ℕ∞} {W : Set (X 4)} (h : b.Valid n W) : BlockCv n W b b :=
  ⟨.fixed h.eqnCD, CvList.const _ fun f hf =>
    ⟨.fixed fun _ _ => (h.channels f hf).sensorCD.contDiffAt, .fixed (h.channels f hf).actCD⟩⟩

/-- Valid cylinder problem and a smooth torus extension. -/
structure Lift (k : ℕ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (b c : LinearBlock ι) : Prop extends CylExt k bc D t u b c where
  high : 200 ≤ k
  problem : b.CylValid k bc D t u

namespace Lift

variable (h : Lift k bc D t u b c)
include h

lemma sensor_tsupport {f : LF ι} (hf : f ∈ c.channels) :
    tsupport f.sensor ⊆ interior (cyl D t u) := by
  obtain ⟨g, hg, he, _⟩ := list_left h.agree.channels hf
  rw [← he]
  exact (h.problem.channels _ hg).sensorSupp

lemma sensor_cube {f : LF ι} (hf : f ∈ c.channels) :
    tsupport f.sensor ⊆ cyl (interior (cube 3)) t u := by
  intro x hx
  obtain ⟨h1, h2⟩ := interior_subset (h.sensor_tsupport hf hx)
  exact ⟨h1, h.problem.domain.cube h2⟩

lemma dom (hs : 1 ≤ s) (hs' : s + 10 ≤ k) : c.DomValid s bc D t u := by
  refine ⟨⟨h.problem.lt.le, hs, ?_, ?_⟩, h.problem.domain, h.outflow, ?_, h.supp_act⟩
  · exact LinearEq.valid_of_COn ordConnected_Icc isCompact_Icc (Icc_nontrivial h.problem.lt)
      ((by decide : 5 ≤ 200).trans h.high) h.valid.eqnCD (fun r _ => h.per_eqn r)
      h.valid.good (by linarith only [hs, hs']) (by linarith only [hs, hs'])
  · intro f hf
    have hv := h.valid.channels f hf
    refine ⟨hv.sensorCD.continuous.continuousOn,
      fun _ _ hx => (h.sensor_cube hf (subset_tsupport _ hx)).2, hv.actCD.continuousOn, ?_,
      fun x y _ hx hy => hv.delay x (subset_tsupport _ hx) y hy⟩
    have hp : SPer (Icc t u) f.act := fun r _ => h.per_act f hf r
    obtain ⟨_, hb⟩ := (hp.ev_bd h.problem.lt hv.actCD).exists
    obtain ⟨_, _, hK⟩ := slice_bd (ι → ℝ) k
    exact ⟨_, fun r hr => (hK hp (hb.subset brick_sub) r hr).lower (by linarith only [hs'])⟩
  · intro f hf x _ hx
    have hm := h.sensor_tsupport hf (subset_tsupport _ hx)
    rw [interior_cyl] at hm
    exact hm.2

lemma dom_one : c.DomValid 1 bc D t u :=
  h.dom le_rfl (le_trans (by norm_num : (1 : ℝ) + 10 ≤ 200) (by exact_mod_cast h.high))

end Lift

lemma CylValid.lift (hb : b.CylValid k bc D t u) (hk : 200 ≤ k) :
    ∃ c, Lift k bc D t u b c := by
  obtain ⟨c, hc⟩ := hb.exists_ext
  exact ⟨c, hc, hk, hb⟩

lemma CylValid.lift_cv (hb : b.CylValid k bc D t u) (hk : 200 ≤ k)
    {a : ℋ (LinearBlock ι)} (ha : Ev (a.CylValid k bc D t u)) (hc : BlockCv k (cyl D t u) a b) :
    ∃ (a' : ℋ (LinearBlock ι)) (b' : LinearBlock ι),
      Ev (Lift k bc D t u a a') ∧ Lift k bc D t u b b' ∧ BlockCv k (strip t u) a' b' := by
  obtain ⟨a', b', ha', hb', hc'⟩ := hb.conv_ext ha hc
  exact ⟨a', b', (ha'.and ha).mono (fun h => ⟨h.1, hk, h.2⟩), ⟨hb', hk, hb⟩, hc'⟩

/-- Estimates for high-regularity solution synthesis. -/
structure SynthBd (k n : ℕ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (b c : LinearBlock ι) (C : ℝ) : Prop extends Lift k bc D t u b c where
  top : n + 10 ≤ k
  tor : c.TorBounds t u n C
  eqnBd : JetsBd k c.eqn (strip t u) C
  actBd : ∀ f ∈ c.channels, JetsBd k f.act (strip t u) C

variable {n : ℕ}

lemma SynthBd.dom {C : ℝ} (h : SynthBd k n bc D t u b c C) :
    c.DomValid n bc D t u :=
  h.toLift.dom h.tor.level (by exact_mod_cast h.top)

lemma synth_ev (htu : t < u) (hn' : n + 10 ≤ k)
    {a a' : ℋ (LinearBlock ι)} (ha : Ev (Lift k bc D t u a a'))
    (hc : BlockCv k (strip t u) a' c)
    (htor : ∀ᶠ C in atTop, Ev (a'.TorBounds t u n C)) :
    ∀ᶠ C in atTop, Ev (SynthBd k n bc D t u a a' C) := by
  have heqn := hc.eqn.ev_bd_slab htu (ha.mono fun h =>
    ⟨h.valid.eqnCD, fun r _ => h.per_eqn r⟩)
  have hact : ∀ᶠ C in atTop, Ev (∀ f ∈ a'.channels,
      JetsBd k f.act (strip t u) C) :=
    list_ev hc.channels (fun C f => JetsBd k f.act (strip t u) C)
      fun _ hf _ _ hh => hh.2.ev_bd_slab htu ((ha.and hf).mono fun h =>
        ⟨(h.1.valid.channels _ h.2).actCD, fun r _ => h.1.per_act _ h.2 _⟩)
  filter_upwards [htor, heqn, hact] with C ht he hf
  evt [ha, ht, he, hf]
  exact ⟨ha, hn', ht, he, hf⟩

lemma Lift.synth (h : Lift k bc D t u b c) (hn : 1 ≤ n) (hn' : n + 10 ≤ k) :
    ∃ C, SynthBd k n bc D t u b c C := by
  have hd := h.dom (s := n) (by exact_mod_cast hn) (by exact_mod_cast hn')
  obtain ⟨C, hC⟩ := (synth_ev h.problem.lt hn' (a := b) (a' := c) (Ev.const_iff.mpr h)
    h.valid.cv (hd.toTorValid.eventually_bounds.mono fun _ => Ev.const_iff.mpr)).exists
  exact ⟨C, Ev.const_iff.mp hC⟩

end LinearBlock

/-! ## Classical residual and locality -/

open MeasureTheory

variable {b c : LinearBlock ι} {bc : Boundary} {D : Set (X 3)}
  {k : ℕ∞} {h j : X 4 → ι → ℝ} {W : Set (X 4)}

namespace FIR

abbrev Jet2 (ι : Type) := Jet ι × (Fin 4 → Fin 4 → ι → ℝ)

def jet2 (h : X 4 → ι → ℝ) (x : X 4) : Jet2 ι :=
  (jet h (pd 0 h) x, fun i j => pds [i, j] h x)

lemma jet2_some (i : Fin 4) (x : X 4) : (jet2 h x).1 (some i) = pd i h x :=
  Fin.cases rfl (fun _ => rfl) i

lemma jet2_sub {x : X 4} (hh : CAt 2 h x) (hj : CAt 2 j x) :
    jet2 (h - j) x = jet2 h x - jet2 j x := by
  refine Prod.ext (funext ?_) (funext fun i => funext fun l => pds_sub [i, l] hh hj)
  rintro (_ | i)
  · rfl
  rw [Prod.fst_sub, Pi.sub_apply, jet2_some, jet2_some, jet2_some]
  exact pds_sub [i] (hh.lower (by norm_num)) (hj.lower (by norm_num))

lemma jet2_zero (x : X 4) : jet2 (ι := ι) 0 x = 0 := by
  have h : CAt 2 (0 : X 4 → ι → ℝ) x := contDiffAt_const
  simpa using jet2_sub h h

lemma jet2_ext {x y : X 4}
    (he : ∀ w : List (Fin 4), w.length ≤ 2 → pds w h x = pds w j y) :
    jet2 h x = jet2 j y := by
  refine Prod.ext (funext ?_) (funext fun i => funext fun l => he [i, l] le_rfl)
  rintro (_ | i)
  · exact he [] (by simp)
  rw [jet2_some, jet2_some]
  exact he [i] (by simp)

lemma jet2_cont (hh : COn 2 h W) : ContinuousOn (jet2 h) W :=
  (jet_cont (hh.lower (by decide)) ((hh.pd 0 (l := 0) (by decide)).continuousOn)).prodMk
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (hh.pds [i, j] (l := 0) (by simp)).continuousOn)

/-- Free residual as function of coefficients and second jet. -/
def freeResid (a : Coeff ι) (z : Jet2 ι) : ι → ℝ :=
  z.2 0 0 -
    (Cauchy.principal (ι → ℝ) a.1 (fun i => z.2 i.succ) + Cauchy.lower ℝ ι a.2 z.1)

lemma freeResid_sub (a : Coeff ι) (z w : Jet2 ι) :
    freeResid a (z - w) = freeResid a z - freeResid a w := by
  unfold freeResid
  rw [show (fun i : Fin 3 => (z - w).2 i.succ) =
        (fun i : Fin 3 => z.2 i.succ) - (fun i : Fin 3 => w.2 i.succ) from rfl,
    Prod.fst_sub, map_sub, map_sub, Prod.snd_sub, Pi.sub_apply, Pi.sub_apply,
    ← add_sub_add_comm, sub_sub_sub_comm]

lemma freeResid_zero (a : Coeff ι) : freeResid a 0 = 0 := by
  simpa using freeResid_sub a 0 0

lemma cont_freeResid : Continuous (fun z : Coeff ι × Jet2 ι => freeResid z.1 z.2) := by
  unfold freeResid
  fun_prop

/-- The classical feedback reading (as in `LF.read`, here with the actual velocity). -/
def hear (f : LF ι) (h : X 4 → ι → ℝ) : ℝ :=
  ∫ x, dot (f.sensor x) (jet2 h x).1

lemma hear_congr {f g : LF ι} (hv : f.Valid k W)
    (hs : f.sensor = g.sensor) (he : EqOn (jet2 h) (jet2 j) W) :
    hear f h = hear g j := by
  unfold hear
  congr 1
  funext x
  rw [← hs]
  by_cases hx : f.sensor x = 0
  · simp [hx, dot_zero]
  rw [he (interior_subset (hv.sensorSupp (subset_tsupport _ hx)))]

lemma hear_sub {f : LF ι} (hv : f.Valid k W) (hh : COn 2 h W) (hj : COn 2 j W) :
    hear f (h - j) = hear f h - hear f j := by
  have hi {h : X 4 → ι → ℝ} (hh : COn 2 h W) :=
    integrable_dot hv.sensorCD.continuous.continuousOn (jet2_cont hh).fst
      hv.sensorCompact (hv.sensorSupp.trans interior_subset)
  unfold hear
  rw [← integral_sub (hi hh) (hi hj)]
  congr 1
  funext x
  by_cases hx : f.sensor x = 0
  · simp [hx, dot_zero]
  have hw := interior_subset (hv.sensorSupp (subset_tsupport _ hx))
  rw [jet2_sub (hh _ hw) (hj _ hw)]
  simp [dot, mul_sub, Finset.sum_sub_distrib]

end FIR

namespace LinearBlock

/-- Feedback with arbitrary readings. -/
def signal (b : LinearBlock ι) (R : LF ι → ℝ) : X 4 → ι → ℝ :=
  ∑ i : b.Index, R (b.chan i) • (b.chan i).act

omit [Fintype ι] in
lemma signal_apply (R : LF ι → ℝ) (x : X 4) :
    b.signal R x = ∑ i : b.Index, R (b.chan i) • (b.chan i).act x := by
  simp [signal, Finset.sum_apply]

lemma resid_eq (x : X 4) : b.resid h x = freeResid (b.eqn x) (jet2 h x) -
    b.signal (fun f => hear f h) x := by
  have he : b.force h (pd 0 h) = b.signal (fun f => hear f h) := by
    rw [force, sum_list]
    refine Finset.sum_congr rfl fun i _ => funext fun x => funext fun j => mul_comm _ _
  rw [resid, Pi.sub_apply, acc, vel, he, sub_add_eq_sub_sub]
  rfl

omit [Fintype ι] in
lemma signal_list (R : LF ι → ℝ) (x : X 4) :
    b.signal R x = (b.channels.map fun f => R f • f.act x).sum := by
  rw [sum_list, signal_apply]; rfl

lemma Valid.resid_congr (hb : b.Valid k W) (hm : BlockMatch W b c)
    (he : EqOn (jet2 h) (jet2 j) W) : EqOn (b.resid h) (c.resid j) W := by
  intro x hx
  rw [resid_eq, resid_eq, hm.eqn hx, he hx, signal_list, signal_list]
  refine congrArg (_ - ·) (list_sum hm.channels Eq rfl ?_)
  intro f hf g _ hfg v w hvw
  rw [hvw, hear_congr (hb.channels _ hf) hfg.1 he, hfg.2 hx]

lemma Valid.resid_sub (hb : b.Valid k W) (hh : COn 2 h W) (hj : COn 2 j W) :
    EqOn (b.resid (h - j)) (b.resid h - b.resid j) W := by
  intro x hx
  rw [Pi.sub_apply, resid_eq, resid_eq, resid_eq, jet2_sub (hh _ hx) (hj _ hx), freeResid_sub]
  simp only [signal_apply, hear_sub (hb.channels _ (chan_mem b _)) hh hj, sub_smul,
    Finset.sum_sub_distrib]
  abel

lemma CylValid.resid_match (hb : b.CylValid k bc D t u) (hm : BlockMatch (cyl D t u) b c)
    (hh : COn 2 h (cyl D t u)) (hj : COn 2 j (cyl D t u)) (he : EqOn h j (cyl D t u)) :
    EqOn (b.resid h) (c.resid j) (cyl D t u) :=
  hb.toValid.resid_congr hm fun _ hx => jet2_ext fun _ hw =>
    hb.domain.pds_cyl hb.lt hh hj he (by exact_mod_cast hw) hx

lemma Valid.cont_signal (hb : b.Valid k W) (R : LF ι → ℝ) :
    ContinuousOn (b.signal R) W := by
  rw [funext (signal_apply R)]
  exact continuousOn_finsetSum Finset.univ (fun (i : b.Index) _ =>
      (hb.channels _ (b.chan_mem i)).actCD.continuousOn.const_smul (R (b.chan i)))

lemma Valid.cont_resid (hb : b.Valid k W) (hh : COn 2 h W) : ContinuousOn (b.resid h) W := by
  rw [funext resid_eq]
  exact (cont_freeResid.comp_continuousOn (hb.eqnCD.continuousOn.prodMk (jet2_cont hh))).sub
    (hb.cont_signal _)

end LinearBlock

/-! ## Classical consistency on the torus -/

namespace FIR

/-- A regular torus field. -/
structure TorField (k : ℕ∞) (t u : ℝ) (f : X 4 → ι → ℝ) : Prop where
  lt : t < u
  cd : COn k f (strip t u)
  per : SPer (Icc t u) f

def Supported (bc : Boundary) (D : Set (X 3)) (t u : ℝ) (f : X 4 → ι → ℝ) : Prop :=
  bc = .supp → ∀ x ∈ strip t u, x.tail ∉ orbit D → f x = 0

def path (h : X 4 → ι → ℝ) (r : ℝ) : State ι := (ydata h r).realState

lemma TorField.lower (hh : TorField k t u h) {l : ℕ∞} (hl : l ≤ k) : TorField l t u h :=
  ⟨hh.lt, hh.cd.lower hl, hh.per⟩

lemma TorField.pd (hh : TorField k t u h) (i : Fin 4) {l : ℕ∞} (hl : l + 1 ≤ k) :
    TorField l t u (pd i h) :=
  ⟨hh.lt, hh.cd.pd i hl,
    hh.per.pds hh.lt hh.cd (w := [i]) (le_trans (by simp) hl)⟩

lemma TorField.state {n : ℕ} (hh : TorField n t u h) (hn : 1 ≤ n) :
    (Y ι).ContOn n (path h) (Icc t u) :=
  (yPath_ydata hh.lt hn hh.cd hh.per).realState hn

lemma TorField.state₁ (hh : TorField 2 t u h) : (Y ι).ContOn 1 (path h) (Icc t u) := by
  simpa using (hh.lower (by decide)).state (n := 1) le_rfl

lemma TorField.per_jet (hh : TorField 2 t u h) : SPer (Icc t u) (jet2 h) :=
  fun _ hr x i => jet2_ext fun w hw =>
    hh.per.pds hh.lt hh.cd (w := w) (by exact_mod_cast hw) _ hr x i

lemma TorField.jet_zero (hh : TorField 2 t u h) (hs : Supported bc D t u h)
    (hd : CylDomain D) (hb : bc = .supp) {x : X 4} (hx : x ∈ strip t u)
    (ho : x.tail ∉ orbit D) : jet2 h x = 0 := by
  have he : h =ᶠ[𝓝[strip t u] x] 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (((isClosed_orbit hd.compact).isOpen_compl.preimage
        X.continuous_tail).mem_nhds ho)] with y hy hy'
    exact hs hb _ hy hy'
  rw [← jet2_zero x]
  exact jet2_ext fun w hw =>
    (jets_strip hh.lt hx (hh.cd _ hx) contDiffAt_const he).jets w (by exact_mod_cast hw)

end FIR

namespace LinearBlock.Lift

variable {m : ℕ} (hl : Lift m bc D t u b c)
include hl

lemma per_signal (R : LF ι → ℝ) : SPer (Icc t u) (c.signal R) := by
  intro r _ x i
  rw [slice, slice, signal_apply, signal_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·)
    (hl.per_act _ (c.chan_mem j) r x i)

lemma per_resid (hh : TorField 2 t u h) : SPer (Icc t u) (c.resid h) := by
  rw [funext resid_eq]
  exact fun r hr => ((hl.per_eqn r).map₂ (hh.per_jet r hr) freeResid).sub (hl.per_signal _ r hr)

lemma supp_resid (hh : TorField 2 t u h) (hs : Supported bc D t u h) :
    Supported bc D t u (c.resid h) := by
  intro hb x hx ho
  rw [resid_eq, hh.jet_zero hs hl.problem.domain hb hx ho, freeResid_zero, signal_apply]
  simp [fun i => hl.supp_act hb _ (c.chan_mem i) _ hx ho]

lemma reading (hh : TorField 2 t u h) {f} (hf : f ∈ c.channels) :
    f.reading t u (path h) = hear f h :=
  have hv := hl.valid.channels f hf
  have hd := hh.pd 0 (l := 0) (by decide)
  LF.reading_eq (p := h) (v := pd 0 h) hh.lt.le hv.sensorCD.continuous hv.sensorCompact
    (hl.sensor_cube hf)
    (hh.cd.lower (by decide)) hd.cd.continuousOn (fun r hr => ⟨hh.per r hr, hd.per r hr⟩)

end LinearBlock.Lift

namespace LinearBlock.Lift

variable {m : ℕ} (hl : Lift m bc D t u b c)
include hl

lemma payload_signal (hh : ContinuousOn h (strip t u)) {v : ℝ → State ι} {R : LF ι → ℝ}
    (hr : ∀ f ∈ c.channels, f.reading t u v = R f) :
    EqOn (fun p => ofRealFields 0 (slice (h + c.signal R) p))
      (LF.load h + c.feed t u v) (Icc t u) := by
  intro p hp
  dsimp only
  rw [payload, load_add hh (hl.valid.cont_signal _) hp, Pi.add_apply, feed_apply, signal,
    load_sum _ _ hp]
  · simp [load_smul, hr _ (chan_mem c _)]
  · exact fun i => (hl.valid.channels _ (c.chan_mem i)).actCD.continuousOn.const_smul _

omit hl in
lemma pointwise {x : X 4} (R : LF ι → ℝ) (hr : ∀ f ∈ c.channels, R f = hear f h) :
    pds [0, 0] h x = (c.eqn x).acc h x + (j + c.signal R) x ↔ c.resid h x = j x := by
  rw [resid_eq, sub_eq_iff_eq_add, Pi.add_apply]
  have he : c.signal R x = c.signal (fun f => hear f h) x := by
    simp [signal_apply, hr _ (chan_mem c _)]
  rw [he, add_comm ((c.eqn x).acc h x), ← sub_eq_iff_eq_add]
  rfl

lemma int_resid (hh : TorField 2 t u h) :
    (Y ι).Intble 1 (LF.load (c.resid h)) (volume.restrict (Icc t u)) :=
  (cont_load (hl.valid.cont_resid hh.cd)).intble isCompact_Icc

/-- A C² torus field induces a level-one solution, forcing given by the residual. -/
lemma path_eq (hh : TorField 2 t u h) :
    EqOn (path h) (c.run t u (path h t) (LF.load (c.resid h))) (Icc t u) := by
  refine hl.dom_one.toTorValid.unique hh.state₁ ?_ (hl.int_resid hh)
  let R (f : LF ι) := hear f h
  have he (x : X 4) (_ : x ∈ strip t u) :=
    (pointwise (c := c) (h := h) (x := x) (j := c.resid h) R (fun _ _ => rfl)).mpr rfl
  exact (LinearEq.solves_real_of_classical hh.lt hl.valid.eqnCD.continuousOn
    (fun r _ => hl.per_eqn r) hh.cd hh.per he).congr_eqOn ordConnected_Icc
      (fun _ _ => rfl)
      (hl.payload_signal (hl.valid.cont_resid hh.cd) (fun _ hf => hl.reading hh hf)).symm

end LinearBlock.Lift

/-! ## Classical synthesis estimates on the torus -/

namespace LinearBlock.SynthBd

variable {m n : ℕ} {C B : ℝ}

lemma signal (hc : SynthBd m n bc D t u b c C)
    {v : ℝ → State ι} (hB : 0 ≤ B) (hv : ∀ r ∈ Icc t u, (Y ι).Bd n (v r) B)
    {R : LF ι → ℝ} (hr : ∀ f : LF ι, f.reading t u v = R f) :
    JetsBd m (c.signal R) (strip t u) (C * ((sensorCost ι * C * C * B) * C)) := by
  have hC := hc.tor.nn
  have hnn := sensorCost_nn (ι := ι)
  have he (i : c.Index) : ‖R (c.chan i)‖ ≤ sensorCost ι * C * C * B := by
    rw [← Complex.norm_real, ← hr]
    exact (hc.tor.channels _ (c.chan_mem i)).reading_le hc.tor.level hc.tor.le hc.tor.dur
      (hc.tor.sensor _ (c.chan_mem i)) hv
  refine (JetsBd.sum Finset.univ fun i =>
    ((hc.actBd _ (c.chan_mem i)).smul (R (c.chan i))).mono
      (mul_le_mul_of_nonneg_right (he i) hC)).mono ?_
  have hn : 0 ≤ (sensorCost ι * C * C * B) * C := by positivity
  simpa [Index] using mul_le_mul_of_nonneg_right hc.tor.length hn

variable (ι)

/-- Uniform synthesis from a high-level solution. -/
lemma synthesize (htu : t < u) (hn : 6 ≤ n) (hC : 0 ≤ C) :
    ∃ K > 0, ∀ {m bc D b c}, SynthBd (ι := ι) m n bc D t u b c C →
    ∀ {v : ℝ → State ι} {p B}, c.Solves t u v (LF.load p) →
      (Y ι).ContOn n v (Icc t u) → (∀ r ∈ Icc t u, (Y ι).bar (v r) = v r) →
      (∀ r ∈ Icc t u, (Y ι).Bd n (v r) B) →
      SPer (Icc t u) p → JetsBd n p (strip t u) B →
    ∃ h, SPer (Icc t u) h ∧ EqOn (path h) v (Icc t u) ∧
      JetsBd (n - 3 : ℕ) h (strip t u) (K * B) ∧ EqOn (c.resid h) p (strip t u) := by
  obtain ⟨F, hF, hs⟩ := LinearEq.synthesize_real ι htu hn (4 ^ n * C)
  let M := 4 ^ n * (1 + C * ((sensorCost ι * C * C) * C))
  have hM : 1 ≤ M := by
    have := sensorCost_nn (ι := ι)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (by positivity))
  refine ⟨F * M, by positivity, ?_⟩
  intro m bc D b c hc v p B hv hv' hvR hvB hp hpB
  have hl := hc.toLift
  have hB := (hvB _ (left_mem_Icc.mpr htu.le)).nonneg
  have hmn : (n : ℕ∞) ≤ m := by exact_mod_cast (Nat.le_add_right ..).trans hc.top
  -- Feed the real readings of v to the actuators; free solution agrees
  -- with v by construction. Use the free synthesis theorem.
  let R (f : LF ι) := (f.reading t u v).re
  have hr (f : LF ι) : f.reading t u v = R f :=
    (Complex.conj_eq_iff_re.mp ((f.conj_reading ..).trans
      (f.reading_congr (fun r hr _ => hvR r hr)))).symm
  have hw := LinearEq.Solves.congr_eqOn hv ordConnected_Icc (fun _ _ => rfl)
    (hl.payload_signal hpB.smooth.continuousOn (R := R) (fun f _ => hr f))
  obtain ⟨h, hsol, htr, hjets⟩ := hs
    (fun _ hx => ((hc.eqnBd.lower hmn).jetBound hx).lower (Nat.sub_le ..))
    (fun r _ => hl.per_eqn r) hw hv' hvR
    (fun r hr => (hvB r hr).norm_le.trans (le_mul_of_one_le_left hB hM))
    (fun _ hx => (((hpB.add ((hc.signal hB hvB hr).lower hmn)).jetBound hx).lower
      (Nat.sub_le ..)).mono (by unfold M; apply le_of_eq; ring))
    (fun r hr => (hp r hr).add (hl.per_signal R r hr))
  -- Check that this is indeed the feedback of the synthesized field,
  -- by compatibility of the classical and energy readings.
  have hh : TorField 2 t u h :=
    ⟨htu, hsol.smooth, fun r hr => (hsol.path.has r hr).1.per⟩
  rw [mul_assoc]
  refine ⟨h, hh.per, htr, .of_jetBound hjets, fun x hx => (Lift.pointwise R ?_).mp (hsol.eqn x hx)⟩
  intro f hf
  apply Complex.ofReal_injective
  rw [← hr, ← hl.reading hh hf]
  exact f.reading_congr fun r hr _ => (htr r hr).symm

end LinearBlock.SynthBd

section
variable {f : X 4 → E} {P : (X 4 → E) → X 4 → E}

lemma CylReg.lower (hf : CylReg k bc D t u f) {l : ℕ∞} (hl : l ≤ k) : CylReg l bc D t u f :=
  ⟨hf.smooth.lower hl, hf.supported⟩

lemma CylReg.zero : CylReg k bc D t u (0 : X 4 → E) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩

lemma ClassicalSol.cylReg (hf : ClassicalSol P k bc D t u f) : CylReg k bc D t u f :=
  ⟨hf.reg, hf.supported⟩

lemma ClassicalSol.lower (hf : ClassicalSol P k bc D t u f) {l : ℕ∞} (hl : l ≤ k) :
    ClassicalSol P l bc D t u f :=
  ⟨hf.reg.lower hl, hf.supported, hf.solves⟩

end

/-! ## Torus representatives of cylinder fields -/

namespace FIR

lemma cyl_cons {r : ℝ} (hr : r ∈ Icc t u) {x : X 3} (hx : x ∈ D) :
    X.cons r x ∈ cyl D t u :=
  ⟨by simpa, by simpa⟩

/-- Regular extension + agreement + supports. -/
structure Model (k : ℕ∞) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (h H : X 4 → ι → ℝ) : Prop extends TorField k t u H where
  reg : CylReg k bc D t u h
  support : Supported bc D t u H
  agree : EqOn h H (cyl D t u)
  domain : CylDomain D

namespace Model

variable {H : X 4 → ι → ℝ} (hh : Model k bc D t u h H)
include hh

lemma lower {l : ℕ∞} (hl : l ≤ k) : Model l bc D t u h H :=
  ⟨hh.toTorField.lower hl, hh.reg.lower hl, hh.support, hh.agree, hh.domain⟩

lemma cdCyl : COn k H (cyl D t u) := fun x hx => hh.cd x hx.1

lemma pds_eq {w : List (Fin 4)} (hw : w.length ≤ k) :
    EqOn (pds w h) (pds w H) (cyl D t u) :=
  hh.domain.pds_cyl hh.lt hh.reg.smooth hh.cdCyl hh.agree hw

lemma jetsBd {C : ℝ} (hb : JetsBd k H (strip t u) C) :
    JetsBd k h (cyl D t u) C :=
  ⟨hh.reg.smooth, fun w hw x hx => by rw [hh.pds_eq hw hx]; exact hb.bound w hw x hx.1⟩

omit hh

lemma zero (hd : CylDomain D) (htu : t < u) :
    Model k bc D t u (0 : X 4 → ι → ℝ) 0 :=
  ⟨⟨htu, fun _ _ => contDiffAt_const, fun _ _ => per_const _⟩, .zero, fun _ _ _ _ => rfl,
    fun _ _ => rfl, hd⟩

lemma crop (hf : TorField k t u H) (hs : Supported bc D t u H) (hd : CylDomain D) :
    ∃ h, Model k bc D t u h H := by
  let W := X.tail ⁻¹' interior (cube 3)
  have hW : IsOpen W := isOpen_interior.preimage X.continuous_tail
  have hw : cyl D t u ⊆ W := fun _ hx => hd.cube hx.2
  refine ⟨W.indicator H, hf, ⟨?_, ?_⟩, hs, (fun _ hx => indicator_of_mem (hw hx) _), hd⟩
  · exact fun x hx => (hf.cd x hx.1).congr
      ((eventually_mem_set.mpr (hW.mem_nhds (hw hx))).mono fun _ hy => indicator_of_mem hy _)
  · intro hb x hx
    by_cases hx' : x ∈ W
    · rw [indicator_of_mem hx']
      refine hs hb _ hx.1 fun ho => hx.2 ?_
      rw [← orbit_inter_cube (hd.cube.trans interior_subset)]
      exact ⟨ho, interior_subset hx'⟩
    · exact indicator_of_notMem hx' _

lemma resid {m : ℕ} (hh : Model 2 bc D t u h H)
    (hl : LinearBlock.Lift m bc D t u b c) :
    EqOn (b.resid h) (c.resid H) (cyl D t u) :=
  hl.problem.resid_match hl.agree hh.reg.smooth hh.cdCyl hh.agree

end Model
end FIR

lemma CylDomain.model_bd (hd : CylDomain D) (htu : t < u) (bc : Boundary) (n : ℕ) :
    ∃ K > 0, ∀ {h : X 4 → ι → ℝ}, CylReg n bc D t u h →
      ∃ H, Model n bc D t u h H ∧
        ∀ C ≥ 0, JetsBd n h (cyl D t u) C → JetsBd n H (strip t u) (K * C) := by
  obtain ⟨K, hK, he⟩ := hd.extend (E := ι → ℝ) htu bc n
  refine ⟨K, hK, fun {h} hh => ?_⟩
  obtain ⟨H, hF, hE, hp, hs, hb, _⟩ := he h hh
  exact ⟨H, ⟨⟨htu, hF, fun r _ => hp r⟩, hh, hs, hE.symm, hd⟩, hb⟩

lemma CylReg.model {n : ℕ} (hh : CylReg n bc D t u h) (hd : CylDomain D) (htu : t < u) :
    ∃ H, Model n bc D t u h H := by
  obtain ⟨_, _, he⟩ := hd.model_bd (ι := ι) htu bc n
  obtain ⟨H, hH, _⟩ := he hh
  exact ⟨H, hH⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
