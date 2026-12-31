module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Join
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.OrbitBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.PersistRim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAuxBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRPeriodAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRWindow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# ESlow.5: whole cylinder retarded estimates (metric, constraint)

Both stable recurrences are controlled using a nondecreasing envelope.
For bounds *within* a cycle, we can truncate the smooth global low-order
forcing at the observation **time** (not at the end of the cycle), by
half-space extension. Working throughout with generous derivative margins
costs nothing (sources for the low estimates have global extension).

For the constraint uniqueness estimate, we compare across two
outflow domains. Given negligible forcing on the smaller one (bay),
correct by a negligible solution obtained by periodic inversion
on the full cylinder. For a periodic field solving the homogeneous
equation on the bay, restrictions there agree on every future cycle
with the full homogeneous evolution (by local energy, using that sensors
are supported in the bay). Thus they decay and by periodicity vanish.
Note the stability margin remains true in a high-regularity neighborhood
(FIR robustness theorem); we need this for nearby metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Retard

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Source.Config
open Set

/-! ## Common truncation and envelope lemmas -/

section Envelope
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global force bounded by an exactly nondecreasing envelope. -/
structure Load (k : ℕ) (f : X 4 → E) (V : ℝ → ℝ) : Prop where
  reg (x : X 4) : CAt k f x
  mono : Monotone V
  nn (t : ℝ) : 0 ≤ V t
  bound (l : List (Fin 4)) (hl : l.length ≤ k) (x : X 4) : ‖pds l f x‖ ≤ V (x 0)

/-- Convert the symbol budget into an exactly monotone majorant. All future
values of the envelope already bound our cost (up to one uniform loss);
take their infimum. -/
theorem envelope {G : Gauge} {k : ℕ} {w : ℋ (ℝ → ℝ)} {f : ℋ (X 4 → E)}
    (hw : G.StepEnv w) (hf : ∀ x : ℋ (X 4), G.Sym k f x 1 (w (x 0))) :
    ∃ V : ℋ (ℝ → ℝ), Ev (Load k f V) ∧ ∀ t : ℋ ℝ, G.Dom (V t) (w t) := by
  obtain ⟨C, hC, h⟩ := Gauge.Dom.uniform (G := G)
    (x := fun tx : ℝ × X 4 => tape k f tx.2) (a := fun tx => w tx.1)
    (p := fun tx => tx.2 0 ≤ tx.1)
    (fun tx h => (hf tx.2).tape_dom.trans (hw.past h))
  have hr : Ev (∀ x, CAt k f x) := Ev.forall_iff.mpr fun x => (hf x).uc _ le_rfl
  let U : ℋ (ℝ → ℝ) := fun t => C * |w t|
  let V : ℋ (ℝ → ℝ) := fun t => sInf (U '' Ici t)
  have good : Ev (Load k f V ∧ ∀ t, V t ≤ U t) := by
    evt [hr, h]
    have low t : 0 ∈ lowerBounds (U '' Ici t) := by
      rintro _ ⟨_, _, rfl⟩
      exact mul_nonneg (zero_le_one.trans h.1) (abs_nonneg _)
    refine ⟨⟨hr, fun s t h => csInf_le_csInf ⟨_, low s⟩ (nonempty_Ici.image _)
      (image_mono (Ici_subset_Ici.mpr h)), fun t =>
      le_csInf (nonempty_Ici.image _) (fun _ h => low t h), ?_⟩, fun t =>
      csInf_le ⟨_, low t⟩ (mem_image_of_mem _ self_mem_Ici)⟩
    intro l hl x
    apply le_csInf (nonempty_Ici.image _)
    rintro _ ⟨t, ht, rfl⟩
    exact (norm_le_pi_norm (tape k f x) ⟨l, hl⟩).trans (h.2 (t, x) ht)
  refine ⟨V, good.mono (·.1), fun t => ?_⟩
  have e := hC.mul_right (w t)
  simp only [one_mul] at e
  apply e.mono_left
  evt [good, hw.pos] with g hp
  grw [Real.norm_of_nonneg (g.1.nn t), g.2]
  exact le_trans (by rw [← abs_of_pos (hp t)] : U t ≤ C * w t) (le_abs_self _)

def half (t : ℝ) : Set (X 4) := {x | x 0 ≤ t}

lemma cones (t : ℝ) : CKCones (half t) {w | w 0 < 0} 1 (1 / 4) := by
  have h : Aug.HCones univ 1 := fun _ => ⟨0, by simp, fun _ => by simp [InwardAt]⟩
  simpa [half] using h.ck_lower one_pos le_rfl (isLowerSet_Iic t)

variable {k : ℕ} {f : X 4 → E} {V : ℝ → ℝ}

lemma Load.shift (h : Load k f V) (y : X 4) :
    Load k (fun x => f (x + y)) (fun t => V (t + y 0)) where
  reg x := (h.reg _).comp x (by fun_prop)
  mono := fun _ _ h' => h.mono (by gcongr)
  nn _ := h.nn _
  bound l hl x := by rw [CBd.pds_translate]; exact h.bound l hl (x + y)

def toll (k : ℕ) := ckC 4 k * ((1 / 4 : ℝ)⁻¹) ^ (k + 4)

lemma toll_nn (k : ℕ) : 0 ≤ toll k :=
  mul_nonneg (ckC_pos _ _).le (by positivity)

variable [CompleteSpace E]

def cut (t : ℝ) : (X 4 → E) → X 4 → E :=
  ckExtend (half t) {w | w 0 < 0} 1 (1 / 4)

lemma cut_eq {t : ℝ} {x : X 4} (hx : x 0 ≤ t) :
    cut t f x = f x :=
  (cones t).ckExtend_eqOn f (subset_closure hx)

lemma Load.cut_bd (h : Load k f V) (t : ℝ) :
    CBd k (cut t f) (toll k * V t) := by
  have hb : CKBd k f (half t) (V t) := CKBd.of_cOn (h.nn _) (fun x _ => h.reg x)
    (fun l hl x hx => (h.bound l hl x).trans (h.mono (show x ∈ half t from interior_subset hx)))
  simpa only [cut, toll, inv_one, one_pow, mul_one] using (cones t).ckExtend_cb hb

end Envelope

open Ep in
/-- Any estimate constant depending only on station can be absorbed:
station selected from a sufficiently slowly varying library. -/
theorem small_cost [Epoch] (P : Station cfg → ℝ → Prop) (h : Ev (∃ C, P station C)) :
    ∃ C : ℋ ℝ, K.g.Dom C 1 ∧ Ev (P station C) :=
  ⟨Classical.epsilon (P station),
    Scale.Bd.zero_iff.mp (slow_bd 1 (fun i => Classical.epsilon (P (stationAt (i 0))))),
    h.mono (fun h => Classical.epsilon_spec h)⟩

theorem mul_dom {C V w : ℋ ℝ} {G : Gauge} (hc : G.Dom C 1) (hv : G.Dom V w) :
    G.Dom (C * V) w := by simpa using hc.mul hv

theorem sym_of {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {x : ℋ E} {s a : ℋ ℝ} {G : Gauge} {k : ℕ}
    (ha : G.Dom a s) (h : Ev (CAt k f x ∧ ∀ l : List ι, l.length ≤ k →
      ‖pds l f x‖ ≤ a)) :
    G.Sym k f x 1 s :=
  .of_one_cost (fun _ hl => h.mono fun h => h.1.lower hl) fun l hl _ =>
    ha.mono_left (h.mono fun h => (h.2 l (by exact_mod_cast hl)).trans (le_abs_self _))

lemma split {L : ℝ} (h : 0 < L) (t : ℝ) :
    ∃ i : ℤ, ∃ r ∈ Ioc 0 L, r + i * L = t := by
  obtain ⟨i, hi⟩ := (existsUnique_sub_zsmul_mem_Ioc h t 0).exists
  rw [zero_add, zsmul_eq_mul] at hi
  exact ⟨i, _, hi, sub_add_cancel ..⟩

open Wave.FIR in
lemma load_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E →L[ℂ] E} {L G : ℝ} {V : ℝ → ℝ}
    (hg : Gain M G) (hL : 0 < L) (hm : Monotone V) (hn : ∀ t, 0 ≤ V t) (i : ℤ) :
    Cost M (fun j => V (L + j * L)) i (G * V (i * L)) := by
  refine hg.cost i (hn _) (fun j hj => hm ?_)
  have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
  linarith only [mul_le_mul_of_nonneg_right this hL.le]

/-! ## Augmented metric equation -/

namespace Metric
open Aug
open Source (Config)
open ER (TenF)
variable {c : Config} {p : Play c} {k : ℕ}

lemma admits {f : TenF} {r : ℝ} (hf : CBd (k + 500) f r) :
    p.Admits k (.ofForce f) :=
  ⟨⟨Source.Valid.zero, _, hf⟩, .inl rfl⟩

lemma as_feed {f : TenF} {r : ℝ} (hf : CBd k f r) :
    Feed.Bound c ∅ k r (.ofForce f) :=
  ⟨norm_zero.le.trans hf.nonneg, tsupport_zero.subset, CBd.zero.mono hf.nonneg, hf⟩

lemma step_datum [c.Ready] (hp : p.Host) (hk : Working c k) {C : ℝ}
    (hc : p.Cost false ∅ k C) {f : TenF} {r : ℝ} (hf : CBd (k + 500) f r) :
    ∃ e : Space c k, e.val = p.stepR (.ofForce f) 0 ∧
      e ∈ ((level c).reality k).real ∧ ‖e‖ ≤ C * r := by
  have hu := admits (p := p) hf
  have hu' := hu.ofReal
  have hz : (0 : State c).Bd k r := (HScale.bd_zero _ _).mono hf.nonneg
  have hb' := (hc _ _ _ .step hp.stage.pos.le _ 0 _
    ⟨hu'.1.toReg, hu'.2.toReg⟩ (fun _ => rfl) (as_feed hf).ofReal hz).1
  refine ⟨⟨_, hb'.has⟩, rfl, HScale.Space.ext ?_, (HScale.bd_iff.mp hb').2⟩
  exact hp.stepR_real hk hu hz.has (HScale.bar_zero _)

open Wave.FIR in
/-- Stable response at seams by summing from the infinite past. -/
lemma seams [c.Ready] (hp : p.Host) (hk : Working c k) (hs : p.Stable) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V : ℝ → ℝ, Monotone V → (∀ t, 0 ≤ V t) →
      ∀ g : ℤ → TenF, (∀ i, CBd (k + 500) (g i) (V (p.L + i * p.L))) →
      ∃ v : ℤ → State c,
        (∀ i, (v i).Bd k (B * V (i * p.L))) ∧ (∀ i, (v i).Real) ∧
        (∀ i, p.stepR (.ofForce (g i)) (v i) = v (i + 1)) ∧
        ((∀ i, g i = g 0) → ∀ i, v i = v 0) := by
  obtain ⟨C, hC, hc⟩ := hp.cost Box.empty hk (move := false) (by simp)
  obtain ⟨G, hG, hg⟩ := gain_stable ((hp.stable_iff hk).mp hs)
  refine ⟨C * G, by positivity, fun V hm hn g hf => ?_⟩
  choose e he hr hb using fun i => step_datum hp hk hc (hf i)
  let R := (level c).reality k
  obtain ⟨x, hx, hd, hstep, hper⟩ :=
    recurrence hC.le hb (load_cost hg hp.stage.pos hm hn)
      R (fun x => (hp.mono_conj hk x).symm) hr
  refine ⟨fun i => (x i).val,
    fun i => HScale.bd_iff.mpr ⟨(x i).property, by rw [mul_assoc]; exact hd i⟩,
    fun i => congrArg HScale.Space.val (hx i),
    fun i => ?_, fun h i => ?_⟩
  · beta_reduce
    rw [hstep]
    change _ = (p.mono k (x i)).val + (e i).val
    rw [hp.mono_val hk, he, add_comm]
    exact hp.stepR_split hk (admits (hf i)) (x i).property
  · have hh := hper i (fun j => HScale.Space.ext (by rw [he, he, h (j + i), h j])) 0
    rw [zero_add] at hh
    exact congrArg _ hh

lemma echo {E : Type} {f : X 4 → E} {L : ℝ} (h : Cyl.Periodic f L) (i : ℤ) :
    ER.shift (i * L) f = f :=
  funext (h.int_mul i)

/-- A real global state describing this actual run there and affordable
at that observational time. `Holds` handles the restriction between
Hilbert data and actual data on the slice. -/
def Reads (p : Play c) (k : ℕ) (f : TenF) (x : Run c ℝ) (t r : ℝ) :=
  ∃ v, p.Holds k t (p.linSnap (.ofForce f) x t).ofReal v ∧ v.Bd k r ∧ v.Real

structure Walk (p : Play c) (f : TenF) (x : Run c ℝ) : Prop where
  lin : p.Lin univ (.ofForce f) x
  periodic : Cyl.Periodic f p.L → Cyl.Periodic x.g p.L ∧ Function.Periodic x.slots p.L

/-- Make one global run from steps. Feed each step a global extension,
cut at the end of that period; exact agreement to `f` on prefix.
Pass the seam states to `chain_full`. -/
lemma walk [c.Ready] (hp : p.Host) (hk : Working c k) (hs : p.Stable) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : TenF} {V}, Load (k + 500) f V →
      ∃ x, Walk p f x ∧ ∀ i : ℤ, Reads p k f x (i * p.L) (C * V (i * p.L)) := by
  obtain ⟨B, hB, h⟩ := seams hp hk hs
  have h0 := toll_nn (k + 500)
  refine ⟨B * toll (k + 500), by positivity, fun {f V} hf => ?_⟩
  let g (i : ℤ) := cut p.L (ER.shift (i * p.L) f)
  let U t := toll (k + 500) * V t
  have hg (i : ℤ) : CBd (k + 500) (g i) (U (p.L + i * p.L)) :=
    (hf.shift (X.cons (i * p.L) 0)).cut_bd p.L
  obtain ⟨v, hv, hr, he, hper⟩ := h U
    (fun _ _ ht => mul_le_mul_of_nonneg_left (hf.mono ht) h0)
    (fun t => mul_nonneg h0 (hf.nn t)) g hg
  have hw : 5 * c.W ≤ k + 500 := by budget c [hk]
  obtain ⟨x, hlin, hread, hper', -⟩ := hp.chain_full hk
    (u := .ofForce f) (w := fun i => .ofForce (g i))
    (fun x _ => (hf.reg x).lower (by exact_mod_cast hw))
    (fun i => (hv i).has) hr
    (fun i => ⟨admits (hg i), rfl, rfl, by
      rintro _ ⟨x, hx, rfl⟩
      exact cut_eq (show p.phi x 0 ≤ p.L from hx.2.2), he i⟩)
  refine ⟨x, ⟨hlin, fun hp' => ?_⟩, fun i => ⟨_, hread i, by rw [mul_assoc]; exact hv i, hr i⟩⟩
  have hgp (i) : g i = g 0 := by unfold g; rw [echo hp', echo hp']
  exact (hper' (fun i => congrArg _ (hgp i)) (hper hgp)).symm

/-- The weaker estimates needed to hand on to H3. -/
structure Observes (p : Play c) (k : ℕ) (f : TenF) (x : Run c ℝ) (t r : ℝ) : Prop where
  snap : ∃ v : State c,
    Snap.Agree (p.slice t) (p.linSnap (.ofForce f) x t).ofReal v.decode ∧ v.Bd k r
  slots (l : List Unit) (hl : l.length ≤ c.W) : ‖pds l x.slots t‖ ≤ r
  g (z : X 4) (hz : z ∈ p.lab {t}) (l : List (Fin 4)) (hl : l.length ≤ c.W) :
    ‖pds l x.g z‖ ≤ r

/-- Control based on *one* prefix of a block. -/
lemma intraday [c.Ready] (hp : p.Host) (hk : Working c k) :
    ∃ C : ℝ, ∀ {f g : TenF} {x}, Walk p f x → ∀ (i : ℤ), ∀ r ∈ Ioc 0 p.L,
      ∀ B, Reads p k f x (i * p.L) B → CBd (k + 500) g B →
      EqOn g f (half (r + i * p.L)) →
      Observes p k f x (r + i * p.L) (C * B) := by
  obtain ⟨C, -, hc⟩ := hp.blockCost Box.empty hk
  refine ⟨C, ?_⟩
  rintro f g x hx i r hr B ⟨v, hv, hb, hreal⟩ hg he
  let y := x.shift (i * p.L)
  let u := (Feed.ofForce g).shift (i * p.L)
  have snap (t) : p.linSnap u y t = p.linSnap (.ofForce f) x (t + i * p.L) :=
    hp.linSnap_shift i (.ofForce f) x t
  have init : p.Holds k 0 (p.linSnap u y 0).ofReal v := by
    rw [snap, zero_add]
    simpa only [Int.cast_neg, neg_mul, add_neg_cancel] using hv.shift hp.stage (-i)
  have lin : p.LinWith false (Icc 0 r) u y := by
    refine (hx.lin.shift hp i (fun _ _ => trivial)).change_feed rfl (fun z hz => he.symm ?_)
    exact add_le_add_left ((Play.Charts.lab _).mp hz).2.2 _
  have win : p.Window false 0 r := ⟨by rw [zero_add]; exact hr.2, fun _ => rfl⟩
  have bb := hc _ _ _ win hr.1 u y v B lin Source.Valid.zero rfl
    ((as_feed hg).shift _) init.agree hb hreal
  have hr' := right_mem_Icc.mpr hr.1.le
  refine ⟨?_, fun l hl => ?_, fun z hz l hl => ?_⟩
  · have hu : p.Admits k u := (admits hg).shift _
    have hold := hp.holds hk win hr.1 hu hb.has lin init.agree hr'
    rw [← snap]
    refine ⟨_, (hold.shift hp.stage i).agree, ?_⟩
    rw [← hold.encode_eq hp.stage hk.five]
    exact bb.state r hr'
  · rw [← CBd.pds_translate]
    exact bb.slots l hl _ hr'
  · obtain ⟨hz, ht⟩ := (Play.Charts.lab _).mp hz
    change z 0 = _ at ht
    let shift : X 4 := X.cons (i * p.L) 0
    have hz' : z - shift ∈ p.lab (Icc 0 r) := by
      refine (Play.Charts.lab _).mpr
        ⟨(hp.solves.charts.domain_shift hp.stage i).mp ?_, ?_⟩
      · rwa [show X.cons (i * p.L) 0 = shift from rfl, sub_add_cancel]
      · change z 0 - i * p.L ∈ _
        rwa [ht, add_sub_cancel_right]
    rw [← sub_add_cancel z shift, ← CBd.pds_translate]
    exact bb.g l hl _ hz'

def Solver (p : Play c) (k : ℕ) (C : ℝ) :=
  ∀ {f : TenF} {V}, Load (k + 500) f V →
    ∃ x, Walk p f x ∧ ∀ t, Observes p k f x t (C * V t)

lemma solver [c.Ready] (hp : p.Host) (hk : Working c k) (hs : p.Stable) :
    ∃ C, Solver p k C := by
  obtain ⟨D, hd, h⟩ := walk hp hk hs
  obtain ⟨C, hc⟩ := intraday hp hk
  let A := max D (toll (k + 500))
  refine ⟨C * A, fun hf => ?_⟩
  rename_i f V
  obtain ⟨x, hx, hr⟩ := h hf
  refine ⟨x, hx, fun t => ?_⟩
  rw [mul_assoc]
  obtain ⟨i, r, hr', rfl⟩ := split hp.stage.pos t
  obtain ⟨v, hv, hb, hreal⟩ := hr i
  exact hc hx i r hr' _ ⟨v, hv, hb.mono (mul_le_mul (le_max_left ..)
    (hf.mono (le_add_of_nonneg_left hr'.1.le)) (hf.nn _) (hd.trans (le_max_left ..))), hreal⟩
    ((hf.cut_bd _).mono (mul_le_mul_of_nonneg_right (le_max_right ..) (hf.nn _)))
    (fun _ h => cut_eq h)

open Ep Wedge

lemma history {G : Gauge} {p : ℋ (Play c)} {D : ℋ Drum}
    {w a : ℋ (ℝ → ℝ)} {f : ℋ TenF} {x : ℋ (Run c ℝ)}
    (h : Ev (Walk p f x ∧ ∀ t, Observes p (workHi c) f x t (a t)))
    (ha : ∀ t : ℋ ℝ, G.Dom (a t) (w t)) :
    Tail.History G D p univ w (.ofForce f) x where
  past := Ev.all ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  lin := h.mono fun h => h.1.lin
  speed := Ev.all rfl
  profile _ _ _ := Gauge.Sym.zero
  contained := by change Tail.Contained _ (0 : ℋ Source.Profile); constructor <;> simp
  valid := Ev.all Source.Valid.zero
  fits := Ev.all (fun _ hx => False.elim (notMem_empty _ (tsupport_zero.subset hx)))
  slots t _ := sym_of (ha t) (h.mono fun h =>
    ⟨h.1.lin.reg.slots _ trivial,
      (h.2 _).slots⟩)
  g y hy := sym_of (ha _) (by
    evt [h, hy] with h hy
    have hy' : y ∈ p.lab {y 0} :=
      (Play.Charts.lab _).mpr ⟨((Play.Charts.lab _).mp hy).1, rfl⟩
    exact ⟨h.1.lin.reg.g _ hy,
      (h.2 _).g _ hy'⟩)
  snap t _ := by
    obtain ⟨v, hv⟩ := Ev.exists_iff.mp (h.mono fun h => (h.2 t).snap)
    refine ⟨v, hv.mono fun h => ⟨h.1, h.2.has⟩, (ha t).mono_left (hv.mono fun h => ?_)⟩
    rw [Real.norm_of_nonneg ((level c).norm_nonneg ..)]
    exact (HScale.bd_iff.mp h.2).2.trans (le_abs_self _)

/-- Low-order metric inversion on the whole interior, with envelopes.
Periodic output for periodic forcing. -/
public theorem retarded [Epoch] [cfg.Ready]
    (hg : Ev station.Good) (hs : Ev station.Stable) (hp : Ev (station.L = Δ))
    {w : ℋ (ℝ → ℝ)} {f : ℋ TenF} (D : ℋ Drum) (hw : K.g.StepEnv w)
    (hf : ∀ x : ℋ (X 4), K.g.Sym (Ep.root + 15000) f x 1 (w (x 0))) :
    ∃ x : ℋ (Run cfg ℝ),
      Tail.History K.g D station.orbit univ w (.ofForce f) x ∧
      Ev (Cyl.Periodic f Δ → Cyl.Periodic x.g Δ ∧ Function.Periodic x.slots Δ) := by
  obtain ⟨C, hC, h⟩ := small_cost (fun S => Solver S.orbit (workHi cfg)) (by
    evt [hg, hs] with hg hs
    exact solver hg.host workHi_working hs)
  have hl : (↑(workHi cfg + 500) : ℕ∞) ≤ Ep.root + 15000 := by
    exact_mod_cast show Ep.root + 2000 + 500 ≤ Ep.root + 15000 by omega
  obtain ⟨V, hv, hd⟩ := envelope hw (fun x => (hf x).lower hl)
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp ((h.and hv).mono fun ⟨h, hv⟩ => h hv)
  refine ⟨x, history hx (fun t => mul_dom hC (hd t)), ?_⟩
  evt [hx, hp] with hx hp
  rw [← hp]
  exact hx.1.periodic

end Metric

/-! ## Constraint block -/

namespace Constraint
open Wave Wave.FIR
open Cyl (ball Periodic)
open ER
open Filter Topology

local notation "D" => ball 1
local notation "box" L => cyl D 0 L
local notation "room" => Cyl.tube 1

def sector (S : Set (X 4)) (r : ℝ) := S ∩ slab (Icc 0 r)

/-- Closed outflow subset within the lab cylinder, containing all sensor supports. -/
structure Bay (b : LinearBlock (Fin 4)) (L : ℝ) (S : Set (X 4)) : Prop where
  sub : S ⊆ room
  window : b.Subwindow D 0 L (sector (interior S) L)
  closure_sector : ∀ r, 0 < r → closure (sector (interior S) r) = sector S r

variable {b : LinearBlock (Fin 4)} {L : ℝ} {S : Set (X 4)} {r : ℝ} {h j : VecF}

lemma box_sub : (box L) ⊆ room := fun _ hx => hx.2

lemma bay_of_barrier {k : ℕ∞}
    (v : b.CylValid k .out D 0 L) (sub : S ⊆ room) (cl : IsClosed S)
    (reg : ∀ r, 0 < r → sector S r ⊆ closure (interior (sector S r)))
    (mem : ∀ f ∈ b.channels, tsupport f.sensor ⊆ interior S)
    (bar : ∀ x ∈ frontier S, x 0 ∈ Icc 0 L →
      Aug.Barrier (sector S L) (b.eqn.prin x).metric x) :
    Bay b L S := by
  have inc {r} : sector (interior S) r ⊆ sector S r :=
    fun _ h => ⟨interior_subset h.1, h.2⟩
  have hull r (hr : 0 < r) : closure (sector (interior S) r) = sector S r :=
    le_antisymm (closure_minimal inc (cl.inter (isClosed_Icc.preimage (continuous_apply _))))
      ((reg r hr).trans (closure_mono fun _ h =>
        ⟨interior_mono inter_subset_left h, (interior_subset h).2⟩))
  have dom : closure (sector (interior S) L) ⊆ box L := by
    rw [hull _ v.lt]
    exact fun _ h => ⟨h.2, sub h.1⟩
  refine ⟨sub, ⟨?_, Energy.Escapes.of_barrier ?_, dom, ?_⟩, hull⟩
  · exact ⟨inter_subset_right, fun x hx => inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx.1)) self_mem_nhdsWithin,
      (v.domain.compact_cyl ..).isBounded.subset (subset_closure.trans dom)⟩
  · intro x hx hn
    rw [hull _ v.lt] at hx
    have xf : x ∈ frontier S :=
      ⟨subset_closure hx.1, fun h => hn ⟨h, hx.2⟩⟩
    obtain ⟨f, df, hm, hp⟩ := bar x xf hx.2
    exact ⟨f, df, hm.filter_mono (nhdsWithin_mono _ inc),
      fun v hv => by rw [one_mul]; exact hp v hv⟩
  · exact fun f hf _ hx =>
      ⟨mem f hf hx, (interior_subset ((v.channels _ hf).sensorSupp hx)).1⟩

variable {k m : ℕ} {C : ℝ}

lemma sector_full : sector room r = box r := Set.ext fun _ => and_comm

lemma full (v : b.CylValid k .out D 0 L) : Bay b L room := by
  refine bay_of_barrier v .rfl (v.domain.compact.isClosed.preimage X.continuous_tail) ?_
    (fun _ hf => ((v.channels _ hf).sensorSupp).trans (interior_mono box_sub)) ?_
  · intro r hr
    rw [sector_full]
    exact (v.domain.regular_cyl hr).ge
  · rw [sector_full]
    exact fun x hx ht => v.barrier x ⟨ht, X.continuous_tail.frontier_preimage_subset D hx⟩

lemma full_unique (v : b.CylValid k .out D 0 L) (hk : 1 ≤ k) (hr : r ∈ Ioc 0 L)
    (hh : CylReg 2 .out D 0 L h) (hj : CylReg 2 .out D 0 L j)
    (he : EqOn (b.resid h) (b.resid j) (box r))
    (hz : cylTrace .out D h 0 = cylTrace .out D j 0) :
    EqOn h j (box r) := by
  have b' := full v
  have e : closure (sector (interior room) L ∩ slab (Icc 0 r)) = box r := by
    have sub : slab (Icc 0 r) ⊆ slab (Icc 0 L) := fun _ h => Icc_subset_Icc_right hr.2 h
    rw [sector, inter_assoc, inter_eq_right.mpr sub, ← sector, b'.closure_sector _ hr.1, sector_full]
  have hl := left_mem_Icc.mpr v.lt.le
  obtain ⟨p, q⟩ := (hh.eq_trace v.domain v.lt hl hj v.lt hl).mp hz
  have u := b'.window.unique v hk hh.smooth hj.smooth (Ioc_subset_Icc_self hr)
  rw [e] at u
  refine fun _ hx => congrFun (u he ?_ hx) none
  intro y hy ht
  have yd : y.tail ∈ D := show y ∈ room from interior_subset hy.1
  rw [← X.cons_tail y, ht]
  exact ⟨p yd, q yd⟩

section
local notation "N" => (m + 10 : ℕ)

/-- Cost of a prefix via extension of the source and uniqueness. -/
lemma intraday (d : b.Ready k m .out D 0 L C) (hr : r ∈ Ioc 0 L)
    {f : VecF} {V : ℝ → ℝ} (hf : Load N f V)
    {x : (Y (Fin 4)).Space N} (hx : ((Y (Fin 4)).reality N).conj x = x)
    (hh : CylReg m .out D 0 L h)
    (he : EqOn (b.resid h) f (box L))
    (hz : cylTrace .out D h 0 = Boundary.cut .out D x.val) :
    JetsBd m h (box r) (C * (‖x‖ + toll N * V r)) := by
  have bd := hf.cut_bd r
  have j : JetsBd N (cut r f) (box L) (toll N * V r) :=
    ⟨fun _ _ => bd.reg.contDiffAt, fun l hl x _ => bd.bound l (by exact_mod_cast hl) x⟩
  obtain ⟨_, _, _, hs⟩ := d.solver ⟨j.smooth, nofun⟩ bd.nonneg j
  obtain ⟨g, hg, bg, eg, zg, _⟩ := hs x hx
  have le : (m : ℕ∞) ≤ (N - 3 : ℕ) := by exact_mod_cast show m ≤ N - 3 by omega
  have sub : (box r) ⊆ box L := fun _ h => ⟨⟨h.1.1, h.1.2.trans hr.2⟩, h.2⟩
  have eq := full_unique d.toCylValid ((by decide : 1 ≤ 200).trans d.high) hr (hh.lower d.many')
    ((hg.lower le).lower d.many')
    (fun y hy => by rw [he (sub hy), eg (sub hy), cut_eq hy.1.2]) (hz.trans zg.symm)
  refine jets_match d.domain hr.1 ?_ (fun _ h => hh.smooth _ (sub h)) eq
  exact ⟨fun _ h => (hg.lower le).smooth _ (sub h),
    fun l hl _ h => (bg.lower le).bound l hl _ (sub h)⟩

/-- The low-order forced solve, including its cost up to intermediate times.
For uniqueness later we'll reuse this with a nearby equation and uniform cost. -/
def Solver (F : VecF → VecF) (L : ℝ) (m : ℕ) (A : ℝ) : Prop :=
  ∀ {f : VecF} {V}, Load (m + 10) f V →
    ∃ h : VecF, EqOn (F h) f room ∧ (Periodic f L → Periodic h L) ∧ COn m h room ∧
      ∀ x ∈ room, ∀ l : List (Fin 4), l.length ≤ m → ‖pds l h x‖ ≤ A * V (x 0)

lemma solver {Λ : LinearEq (Fin 4)} {F : VecF → VecF}
    (hc : Compiled k .out 1 0 L b Λ F) (d : b.Ready k m .out D 0 L C)
    {G : ℝ} (hp : 0 ≤ G) (hg : Gain (b.mono N .out D 0 L) G) :
    Solver F L m (C * (C * G + toll N)) := by
  intro f V hf
  have load (i : ℤ) : Load N (piece 0 L f i) (fun t => V (t + i * L)) := by
    rw [piece, sub_zero]
    exact hf.shift _
  have reg : Global N .out D f := ⟨fun _ _ => hf.reg _, nofun⟩
  have reg' := reg.lower (m := m) (by exact_mod_cast Nat.le_add_right m 10)
  have cost := load_cost hg d.lt hf.mono hf.nn
  obtain ⟨h, hh, he, hper⟩ := d.chain (reg.part 0 L)
    (fun i => ⟨hf.nn _, ⟨(reg.part _ _ i).smooth, fun l hl x hx =>
      ((load i).bound l (by exact_mod_cast hl) x).trans
        (hf.mono (add_le_add_left hx.1.2 _))⟩⟩)
    (fun i _ => piece_link reg'.smooth 0 L i) cost
  refine ⟨h, show EqOn (F h) f (Tube D) from piece_eq d.lt (fun i => ?_),
    fun per => ?_, hh.smooth, ?_⟩
  · have eq : piece 0 L (F h) i = F (piece 0 L h i) := hc.comm i h
    rw [eq]
    exact (hc.resid ((hh.lower d.many').part _ _ _).smooth).symm.trans (he i).2.1
  · have one : (↑(1 : ℤ) : ℝ) * (L - 0) = L := by simp
    have w := hper 1 (piece_period (by rw [one]; exact per))
    rw [one] at w
    exact w
  intro x hx l hl
  obtain ⟨i, z, hz, hz', rfl⟩ := locate d.lt (show x ∈ Tube D from hx)
  obtain ⟨_, sol, y, yr, yb, start⟩ := he i
  have hb := (intraday d ⟨hz', hz.1.2⟩ (load i) yr (hh.part _ _ _) sol start).bound l
    (by exact_mod_cast hl) z ⟨⟨hz'.le, le_rfl⟩, hz.2⟩
  rw [piece, pds_T] at hb
  refine hb.trans ?_
  change _ ≤ _ * V (z 0 + i * (L - 0))
  rw [sub_zero, mul_assoc C, add_mul, mul_assoc C G]
  have nn := d.pos.le
  exact mul_le_mul_of_nonneg_left (add_le_add_left (yb.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hf.mono (le_add_of_nonneg_left hz'.le)) hp) nn)) _) nn

end

variable {c : Source.Config} [c.Ready] {s : Station c}

lemma large (c : Source.Config) [c.Ready] : 10000 ≤ c.r := by budget c []

lemma base (h : s.Good) {k : ℕ} (hk : k ≤ Aug.mid c) :
    Piece k .out 1 0 s.L s.L (s.par .inner) (s.g .inner) := by
  have a := h.smooth .inner
  exact h.bg.piece_of_reg .inner (h.inner.lower (by exact_mod_cast hk))
    ⟨a.ell.lower (add_le_add_left le_top _), a.conn.lower le_top,
      a.T.lower le_top, a.b.lower le_top, a.f.lower le_top⟩

lemma base_stable (h : s.Good) {r : ℝ} (hk : 200 ≤ k)
    (v : ((s.par .inner).cBlock (s.g .inner)).Stage k .out D 0 s.L r) :
    ((s.par .inner).cBlock (s.g .inner)).Stable r .out D 0 s.L :=
  v.transfer (h.bg.c_decay ((by norm_num : (1 : ℝ) / 2 < 1).trans_le v.lower))
    (v.toCylValid.one hk) h.bg.c_stable

lemma stationary (h : s.Good) (hm : 2 ≤ m) (hm' : m + 200 ≤ Aug.mid c) :
    ∃ A, Solver ((s.law .inner).cF (s.g .inner)) s.L m A := by
  let k := m + 198
  have hk : 200 ≤ k := by omega
  have cp := (base h hm').c (l := k) (by exact_mod_cast show k + 2 ≤ m + 200 by omega)
  obtain ⟨_, d⟩ := cp.valid.ready hk hm (by omega)
    (cp.seam.lower (by exact_mod_cast (show m ≤ k by omega)))
  obtain ⟨_, hp, hg⟩ := gain_stable (base_stable h hk d.toStage)
  exact ⟨_, solver cp d hp.le hg⟩

open Ep in
/-- Low-order constraint inversion on the whole interior, with envelopes.
Periodic output for periodic forcing. -/
public theorem retarded [Epoch] [cfg.Ready] (hg : Ev station.Good) (hp : Ev (station.L = Δ))
    {w : ℋ (ℝ → ℝ)} {f : ℋ VecF} (hw : K.g.StepEnv w)
    (hf : ∀ x : ℋ (X 4), K.g.Sym (↑(50 * Ep.root / 100 : ℕ)) f x 1 (w (x 0))) :
    ∃ h : ℋ VecF,
      Ev (EqOn ((station.law .inner).cF (station.g .inner) h) f room) ∧
      Ev (Periodic f Δ → Periodic h Δ) ∧
      ∀ x : ℋ (X 4), Ev (x ∈ room) →
        K.g.Sym (↑(40 * Ep.root / 100 : ℕ)) h x 1 (w (x 0)) := by
  let m := 40 * Ep.root / 100
  have lo : 10000 ≤ Ep.root := large cfg
  have hl : (↑(m + 10) : ℕ∞) ≤ ↑(50 * Ep.root / 100 : ℕ) := by
    exact_mod_cast show m + 10 ≤ 50 * Ep.root / 100 by omega
  obtain ⟨C, hC, h⟩ := small_cost (fun S => Solver ((S.law .inner).cF (S.g .inner)) S.L m)
    (hg.mono fun h => stationary h (by omega) (by change _ ≤ 7 * Ep.root / 10; omega))
  obtain ⟨V, hv, hd⟩ := envelope hw (fun x => (hf x).lower hl)
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp ((h.and hv).mono fun ⟨h, hv⟩ => h hv)
  refine ⟨j, hj.mono (fun h => h.1), ?_, fun x hx => sym_of (mul_dom hC (hd _))
    ((hj.and hx).mono fun ⟨h, hx⟩ => ⟨h.2.2.1 _ hx, h.2.2.2 _ hx⟩)⟩
  evt [hj, hp] with hj hp
  rw [← hp]
  exact hj.2.1

/-! ## Constraint robustness and uniqueness -/

/-- The homogeneous equation on the bay + periodicity ⇒ zero there. -/
lemma bay_zero (w : b.CylValid k .out D 0 L) (hk : 200 ≤ k)
    (hs : b.Stable 10 .out D 0 L)
    (hb : Bay b L S) (hp : Periodic (· ∈ S) L)
    (hh : COn 10 h (box L)) (per : Periodic h L)
    (he : EqOn (b.resid h) 0 (sector S L)) :
    EqOn h 0 S := by
  have move y : X.cons L y = X.cons 0 y + dt L := by simpa using (FIR.step 0 L y).symm
  have d := hb.window.decay w hk hs (g := fun _ => h)
  rw [hb.closure_sector _ w.lt] at d
  have top y (hy : X.cons 0 y ∈ sector (interior S) L) : X.cons L y ∈ sector S L :=
    ⟨by rw [move]; exact (hp _).mpr (interior_subset hy.1), by simpa [slab] using w.lt.le⟩
  have e : T L h = h := funext per
  have dp : T L (pd 0 h) = pd 0 h := by rw [← pd_T, e]
  intro x hx
  obtain ⟨i, z, hz, _, rfl⟩ := locate w.lt (show x ∈ Tube D from hb.sub hx)
  rw [sub_zero] at hx ⊢
  have zm : z ∈ sector S L := ⟨(congrFun (Metric.echo hp i) z).mp hx, hz.1⟩
  refine (congrFun (Metric.echo per i) z).trans
    (tendsto_nhds_unique tendsto_const_nhds (d top (fun _ => hh) (fun _ => he) ?_ zm).1)
  intro n y _
  rw [move]
  exact ⟨per _, congrFun dp _⟩

/-- Periodic bay estimate. -/
def Control (F : VecF → VecF) (L : ℝ) (S : Set (X 4)) (A : ℝ) :=
  ∀ {h f : VecF} {V}, (Periodic h L ∧ Periodic f L ∧ COn 10 h room) →
    Load 20 f V → EqOn (F h) f S → ∀ x ∈ S, ‖h x‖ ≤ A * V (x 0)

lemma control {Λ : LinearEq (Fin 4)} {F : VecF → VecF} {A : ℝ}
    (cp : Compiled k .out 1 0 L b Λ F) (hk : 200 ≤ k)
    (hs : b.Stable (10 : ℕ) .out D 0 L)
    (solver : Solver F L 10 A)
    (hb : Bay b L S) (hp : Periodic (· ∈ S) L) :
    Control F L S A := by
  rintro h f V ⟨per, per', reg⟩ hf eq x hx
  obtain ⟨j, sol, jp, jr, cost⟩ := solver hf
  have r : COn 10 h (box L) := fun y hy => reg _ (box_sub hy)
  have r' : COn 10 j (box L) := fun y hy => jr _ (box_sub hy)
  have lo := r.lower (l := 2) (by decide)
  have lo' := r'.lower (l := 2) (by decide)
  have eq0 : EqOn (b.resid (h - j)) 0 (sector S L) := by
    intro y hy
    have hy' : y ∈ box L := ⟨hy.2, hb.sub hy.1⟩
    rw [cp.valid.toValid.resid_sub lo lo' hy', Pi.sub_apply,
        cp.resid lo hy', cp.resid lo' hy', eq hy.1, sol (box_sub hy')]
    exact sub_self _
  have z := bay_zero (h := h - j) cp.valid hk (by simpa using hs) hb hp
    (fun y hy => (r y hy).sub (r' y hy)) (Function.Periodic.sub per (jp per')) eq0 hx
  rw [show h x = j x from sub_eq_zero.mp z]
  exact cost x (hb.sub hx) [] (Nat.zero_le _)

/-- A region known to satisfy all the geometry and channel conditions from
which `Bay` follows. This form is convenient to pair with the FIR
block compiled at a nearby metric. -/
public structure Haven (L : ℝ) (S : Set (X 4)) (g : TenF) (p : Settings) : Prop where
  closed : IsClosed S
  sub : S ⊆ room
  echo : Periodic (· ∈ S) L
  barrier : ∀ x ∈ frontier S, Aug.Barrier S (tensor g x) x
  cones : ∃ δ : ℝ, 0 < δ ∧ Aug.HCones S δ
  channels : ∃ δ : ℝ, p.Channels ⊤ {x ∈ interior S | x 0 ∈ Ioo 0 L} δ

lemma Haven.bay {g : TenF} {p : Settings} (h : Haven L S g p)
    (pc : Piece 202 .out 1 0 L L p g) :
    Bay (p.cBlock g) L S := by
  refine bay_of_barrier (pc.c (l := 1) (by decide)).valid h.sub h.closed ?_ ?_ ?_
  · intro r hr
    obtain ⟨_, pos, hc⟩ := h.cones
    have lip : LipDomain (sector S r) := hc.lip_slab pos ordConnected_Icc
      (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
    rw [lip.closure_interior]
    exact subset_closure
  · intro f hf
    obtain ⟨_, hd⟩ := h.channels
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    exact fun x hx => ((hd.constraint a ha).sensorSupp (Frozen.cSensor_ts _ hx)).1
  · intro x hx _
    obtain ⟨a, da, max, pos⟩ := h.barrier x hx
    have ht := pc.temporal x (h.sub (h.closed.frontier_subset hx))
    exact ⟨a, da, max.filter_mono (nhdsWithin_mono _ inter_subset_left),
      fun v hv => pos v (ht.wpOf_timelike.mp hv)⟩

section Nearby
variable {p : Settings} {g₀ : TenF} (base : Piece 202 .out 1 0 L L p g₀)
include base

variable {g : ℋ TenF}

lemma piece_near (per : Ev (Periodic g L)) (hg : JetsCv 202 room g g₀) :
    Ev (Piece 202 .out 1 0 L L p g) := by
  have cv (x) hx y hy hxy := (hg x hx y hy hxy).val
  have t := E5.temporal_persists base.temporal base.pos per cv
  have r := base.rim.persists base.pos per cv
  have reg : Ev (COn 202 g room) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨_, _, j⟩ := (Cyl.PeriodCompact.tube base.pos 1).jet_limit per hg hx
    exact j.uc 202 le_rfl
  evt [t, r, reg, per]
  exact { base with field := reg, periodic_g := per, temporal := t, rim := r }

lemma cv (pcs : Ev (Piece 202 .out 1 0 L L p g)) (hg : JetsCv 202 room g g₀) :
    BlockCv 200 (box L) (p.cBlock g) (p.cBlock g₀) := by
  refine base.block.c_cv (by decide)
    ((base.c (l := 1) (by decide)).valid.domain.compact_cyl ..)
    (pcs.mono fun pc => pc.block) ?_ (hg.subset box_sub)
  have r := base.block
  exact ⟨Ev.all ⟨rfl, rfl, rfl, rfl⟩, tendsto_const_nhds,
    .fixed r.base.ell, .fixed r.base.conn, .fixed r.base.T, .fixed r.base.b, .fixed r.base.f⟩

end Nearby

lemma near_control (h : s.Good) {S : ℋ (Set (X 4))} {g : ℋ TenF}
    (hv : Ev (Haven s.L S g (s.par .inner))) (per : Ev (Periodic g s.L))
    (hg : JetsCv 202 room g (s.g .inner)) :
    ∃ A : ℝ, Ev (Control ((s.law .inner).cF g) s.L S A) := by
  have pc := base h (k := 202) (by have := large c; unfold Aug.mid; omega)
  have pcs := piece_near pc per hg
  have cv := cv pc pcs hg
  have sz : (↑(200 : ℕ) : ℕ∞) + 2 ≤ 202 := by decide
  have cp := pc.c sz
  have cps := pcs.mono fun pc => pc.c sz
  let p := s.par .inner
  let b := p.cBlock (s.g .inner)
  have ten : b.Stage 200 .out D 0 s.L (10 : ℕ) := by simpa using cp.valid.ten le_rfl
  have va := cps.mono fun c => c.valid
  have low := ten.quasi_at (h.bg.c_decay (by push_cast; norm_num)) va cv
  have stable : Ev ((p.cBlock g).Stable (10 : ℕ) .out D 0 s.L) :=
    low.eventually_isStable (base_stable h le_rfl ten)
  have sz' : 10 + 30 ≤ 200 := by decide
  have d := cp.valid.high_stage le_rfl sz'
  have hi := d.quasi_at (h.bg.c_decay (by push_cast; norm_num)) va cv
  obtain ⟨q, B, hq, hq', pos, bound⟩ := hi.uniform_exp_bound (base_stable h le_rfl d)
  obtain ⟨G, hG, gain⟩ := gain_rate (E := (Y (Fin 4)).Space (10 + 10 : ℕ)) hq hq' pos
  obtain ⟨C, _, ready⟩ := cp.valid.ready_at le_rfl (by decide) sz' va cv
    (cps.mono fun c => c.seam.lower (by decide))
  have gain' : Ev (Gain ((p.cBlock g).mono (10 + 10 : ℕ) .out D 0 s.L) G) :=
    bound.mono fun _ h => gain _ h
  refine ⟨C * (C * G + toll 20), ?_⟩
  evt [cps, stable, gain', ready, hv, pcs] with cp hs gain ready hv pc
  exact control cp le_rfl hs (solver cp ready hG.le gain) (hv.bay pc) hv.echo

/-- Low-order periodic constraint estimate on a bay: negligible
residual there implies negligible values there. Robust for nearby metric
and fixed channel settings. -/
public theorem unique (K : Scale) (hs : s.Good) {S : ℋ (Set (X 4))} {g : ℋ TenF}
    (hv : Ev (Haven s.L S g (s.par .inner))) (per : Ev (Periodic g s.L))
    (hg : JetsCv 202 room g (s.g .inner))
    {h f : ℋ VecF} (hr : Ev (Periodic h s.L ∧ Periodic f s.L ∧ COn 10 h room))
    (he : Ev (EqOn ((s.law .inner).cF g h) f S))
    (hf : ∀ x : ℋ (X 4), ∀ b : ℝ, K.g.Sym 20 f x 1 (K.val ^ b)) :
    ∀ x : ℋ (X 4), Ev (x ∈ S) → K.Negl (h x) := by
  obtain ⟨A, control⟩ := near_control hs hv per hg
  intro x hx b
  apply Scale.Bd.of_dom
  have w : K.g.StepEnv (fun _ => K.val ^ b) :=
    ⟨⟨Ev.all (fun _ => Real.rpow_pos_of_pos K.pos _), fun _ => .refl⟩, fun _ => .refl⟩
  obtain ⟨V, hV, hd⟩ := envelope (k := 20) w (fun x => hf x b)
  apply (mul_dom (.const A) (hd (x 0))).mono_left
  evt [control, hr, hV, he, hx] with control hr hV he hx
  exact (control hr hV he x hx).trans (le_abs_self _)

end Constraint

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Retard
