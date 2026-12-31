module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym

/-!
# On-shell reduction in angular division

We use the slot rule in its simplest case, and transpose the Laurent
decomposition from D1.4. This reduces affordability of Q to a scalar
test on three root charts. (`Case` says this scalar is `Free` — affordable
with arbitrary test multipliers.) It concerns kernel-polarized inputs
on all three ports; the frequencies fed into Q can still be off shell.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

open scoped Dominance Est

open Semi Parametrix Tay.Component
open Filter Topology Function Gauge
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces

variable [Run]

attribute [local instance] Root.matAxes
variable {b : Board}

/-! ### Masks and ordinary slot division -/

/-- Phase-space cutoff. -/
structure Window (ψ : ℋ (Desk → ℂ)) : Prop where
  terrain (z : ℋ Desk) : Live z ψ → Terrain False z
  fresh (z : ℋ Desk) : Fresh z ψ

/-- Freshness on a mask does not require support. -/
def Paint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℋ (Desk → ℂ)) (a : ℋ (Desk → E)) : Prop :=
  ∀ z : ℋ Desk, Live z ψ → Fresh z a

variable {ψ : ℋ (Desk → ℂ)}

lemma Window.narrow (h : Window ψ) {f : ℋ (Desk → ℝ)} (hf : Paint ψ f) :
    Window (fun z => f z • ψ z) := by
  have hl {z : ℋ Desk} (hz : Live z (fun x => f x • ψ x)) : Live z ψ :=
    hz.mono fun hz => tsupport_smul_subset_right _ _ hz
  exact ⟨fun z hz => h.terrain z (hl hz),
    fun z => Fresh.of_tsupport fun hz => (hf z (hl hz)).smul (h.fresh z)⟩

lemma Look.trivial (b : Board) (d : Prop) : Look b d (fun _ => 0) 1 where
  soft := Dom.refl
  lo := by dominance only [b.low_pos]
  fresh _ _ := .fixed _
  separates := Ev.all ⟨fun _ => 0, fun _ => 0, fun _ => (add_zero _).symm⟩

/-- Dyadic auxiliary cutoff; cap true for innermost piece. -/
def band (cap : Bool) (w : X 3) :=
  if cap then dome w else domeRing w

omit [Run] in
lemma band_loc {cap : Bool} {w : X 3} (h : band cap w ≠ 0) : ‖w‖ ≤ 2 := by
  cases cap
  · exact (domeRing_loc h).2
  · exact le_of_not_gt fun hw => h (dome_zero hw.le)

lemma band_f (cap : Bool) (w : ℋ (X 3)) : Fresh w (band cap) := by
  cases cap
  · exact domeRing_sym _
  · exact dome_sym _

def patch (ψ : Desk → ℂ) (cap : Bool) (a : Tri) (q : Lift) :=
  ψ q.1 • band cap q.2 • a q.1

structure Over (ψ : ℋ (Desk → ℂ)) (q : ℋ Lift) : Prop where
  base : Live q.1 ψ
  mild : Soft q.2

lemma Window.patch_wide (h : Window ψ) {a : ℋ Tri} (ha : Paint ψ a) (cap : Bool) :
    Wide (Over ψ) (patch ψ cap a) := by
  have hk (q : ℋ Lift) (hq : Live q (patch ψ cap a)) : Over ψ q := by
    constructor
    · exact hq.mono fun hq => tsupport_comp_subset_preimage ψ continuous_fst
        (tsupport_smul_subset_left _ _ hq)
    · have hw : Ev (‖q.2‖ ≤ 2) :=
        hq.mem (Ev.all (isClosed_le continuous_snd.norm continuous_const))
          fun _ hy => hy.mono fun h =>
            band_loc (cap := cap) fun he => h (by simp [patch, he])
      unfold Soft
      dominance only [hw]
  refine ⟨fun q => Fresh.of_tsupport fun hq => ?_, fun {q} => hk q⟩
  obtain ⟨hb, hm⟩ := hk q hq
  have hs := Fresh.id ((h.terrain _ hb).soft.prodMk hm)
  exact (hs.fst.thenDo (h.fresh q.1)).csmul
    ((hs.snd.thenDo (band_f cap q.2)).smul (hs.fst.thenDo (ha _ hb)))

/-- A put against ℓ is affordable even starting with an ordinary
(expense zero) symbol: the shift brings a frequency factor. -/
lemma Window.put (b : Board) (h : Window ψ) {a : ℋ Tri} (ha : Paint ψ a) (i : Port) :
    b.ok 0 (fun z => ψ z • put i (a z) (ell b.g i z)) := by
  have hm : N.Bd (fee b.p - 0) (b.t i)⁻¹ := by
    unfold fee
    dominance only [(b.bounds i).1, b.spread_nn, b.ht i]
  have hw : Wide (Base False) (patch ψ true a) :=
    (h.patch_wide ha true).mono fun _ hq => ⟨h.terrain _ hq.base, hq.mild⟩
  apply (((Look.trivial b False).slot hw i).scale hm).congr
  intro z
  evt [(b.ht i).2.ne_zero] with hn
  simp [run, baton, wind, probe, patch, band, dome_one, hn, put_right,
    show (0, 0) = (0 : Lift) from rfl]

/-! ### Coefficients on the central annulus -/

def Board.metric (b : Board) [Cur] (z : Desk) := b.g z.1

def radiusSq (z : Desk) := len z.1 ^ 2

def sign : Bool → ℝ
  | true => 1
  | false => -1

/-- Oriented frequency. On a root chart the sign
will correspond to the branch (chosen so oriented root is future). -/
def orient (s : Bool) (i : Port) (z : Desk) :=
  sign s • freqAt i z.2

section
omit [Run]

lemma ann_ne {x} (hx : x ∈ ann) : x ≠ 0 := by
  rintro rfl
  have h := hx.1
  norm_num at h

lemma ann_region {z : Desk} (hz : z.1 ∈ ann) :
    ∀ᶠ y in 𝓝 z, y.1 ≠ 0 ∧ radiusSq y ≠ 0 ∧
      Beam.torCell y.1 = y.1 ∧ DSS.χBig y.1 = 1 := by
  apply continuousAt_fst.eventually
    (p := fun x => x ≠ 0 ∧ len x ^ 2 ≠ 0 ∧ Beam.torCell x = x ∧ DSS.χBig x = 1)
  filter_upwards [eventually_ne_nhds (ann_ne hz),
    continuous_norm.continuousAt.eventually (gt_mem_nhds (ann_lt hz)),
    DSS.χBig_one (x := z.1) ⟨(by norm_num : (1:ℝ)/3 ≤ 1/2).trans hz.1,
      hz.2.trans (by norm_num)⟩] with x hx hn h
  exact ⟨hx, by simpa, Beam.torCell_eq (mem_cube_of_lt hn), h⟩

end

namespace Terrain
variable {d : Prop} {z : ℋ Desk} (hz : Terrain d z)
include hz

lemma radius_mag : N.Mag 0 (radiusSq z) := by
  unfold radiusSq
  dominance only [hz.here.mono And.left, hz.here.mono And.right]

lemma radius_f : Fresh z radiusSq := by
  unfold radiusSq
  simp only [len_sq_dot]
  exact (Fresh.id hz.soft).fst.dot (Fresh.id hz.soft).fst

lemma banked (b : Board) : InBank (b.metric z) :=
  b.climate.banked (hz.here.mono (ann_ne ·))

lemma metric_f (b : Board) : Fresh z b.metric := by
  apply (Fresh.id hz.soft).fst.thenDo
  refine (b.climate.metric z.1 (hz.here.mono (ann_ne ·))).cost ?_
  intro i
  dominance only [hz.here.mono And.left]

lemma freq_f (i : Port) : Fresh z (fun y => freqAt i y.2) :=
  (Fresh.id hz.soft).clm (freqAtL i)

lemma lens (b : Board) (s : Bool) (i : Port) : Lens z b.metric (orient s i) where
  banked := hz.banked b
  metric := hz.metric_f b
  cov := (Fresh.fixed (sign s)).smul (hz.freq_f i)
  mag := by
    cases s
    · simpa [orient, sign] using (hz.belt i).neg
    · simpa [orient, sign] using hz.belt i

lemma q_f (b : Board) :
    Fresh z (fun y => Tay.q (Tay.base (b.metric y))) :=
  (hz.metric_f b).thenDo ((hz.banked b).safe.sym fun _ he =>
    (Tay.q_smooth (Tay.det_base he.isMetric)).chain (Beam.Path.base_reg _))

end Terrain

def shortFreq (b : Board) [Cur] (i : Port) (z : Desk) :=
  (b.t i / b.T) • freqAt i z.2

lemma Board.ratio (b : Board) (i : Port) : Soft (b.t i / b.T) := by
  unfold Soft
  dominance only [b.ht i, b.hT, (b.bounds i).2]

/-- Principal Q contraction, with frequencies shortened by T for normalization. -/
def contract (b : Board) [Cur] (z : Desk) (H : Port → Mat 4) :=
  Tay.dot (H 2) (Tay.qsym (b.metric z)
    (shortFreq b 0 z) (H 0) (shortFreq b 1 z) (H 1))

/-- Tensor input at each port (columns indexed by key pairs of coordinates). -/
abbrev Pack := Port → Key → Mat 4

/-- Q symbol after pre-processing each slot by the given columns. -/
def book (b : Board) [Cur] (H : Desk → Pack) : Tri :=
  fun z p => contract b z (fun i => H z i (p i))

lemma paint_book (b : Board) (h : Window ψ)
    {H : ℋ (Desk → Pack)} (hH : Paint ψ H) :
    Paint ψ (book b H) := by
  intro z hz
  have t := h.terrain z hz
  have f (i) : Fresh z (shortFreq b i) :=
    (Fresh.const (b.ratio i)).smul (t.freq_f i)
  refine Fresh.pi _ (fun p => Fresh.ofReal ?_)
  simp only [contract, Tay.dot, Tay.qsym, Tay.quad, Tay.cx_real]
  have x (i) := fresh_expo (((hH z hz).apply i).apply (p i)) (f i)
  est [hH z hz, t.q_f b, x 0, x 1]

/-! ### Target on triple-root charts -/

/-- Triple-root chart context, including its mask. -/
structure Cone (b : Board) where
  mask : ℋ (Desk → ℂ)
  window : Window mask
  signs : Port → Bool
  east (z : ℋ Desk) : Live z mask → ∀ i, East z b.metric (orient (signs i) i)

namespace Cone
variable (c : Cone b)

abbrev Paint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℋ (Desk → E)) :=
  Division.Paint c.mask f

/-- Orient all three ports so the chosen branch is future. -/
def ζ (i : Port) := orient (c.signs i) i
def w [Cur] (i : Port) (z : Desk) := root (b.metric z) (c.ζ i z)

/-- Ideal condition: scalar expression `f` affordable with any test factor. -/
def Free (r : ℝ) (f : ℋ (Desk → ℝ)) :=
  ∀ a : ℋ Tri, c.Paint a →
    b.ok r (fun z => c.mask z • f z • a z)

def Kernel (H : ℋ (Desk → Port → Mat 4)) :=
  ∀ (z : ℋ Desk), Live z c.mask → ∀ i, Ev (Tay.lsym (b.metric z) (c.w i z) (H z i) = 0)

def Case :=
  ∀ H : ℋ (Desk → Port → Mat 4), c.Paint H → c.Kernel H →
    c.Free 0 (fun z => contract b z (H z))

private lemma finish (hc : c.Case) {H : ℋ (Desk → Pack)} (hp : c.Paint H)
    (hk : ∀ p : Ticket, c.Kernel (fun z i => H z i (p i))) :
    b.ok 0 (fun z => c.mask z • book b H z) := by
  have h (p : Ticket) :=
    hc _ (fun z hz => Fresh.pi _ fun i => ((hp z hz).apply i).apply (p i)) (hk p)
      (fun _ q => if p=q then 1 else 0) (fun _ _ => .fixed _)
  apply (Board.ok.sum h).congr
  intro z
  evt []
  funext q
  simp [Finset.sum_apply, book]

end Cone

/-! ### Transposing the Laurent splitting -/

/-- Column for transposed elliptic correction. -/
def curtainCol (e : Mat 4) (ξ : X 4) (k : Key) : Mat 4 :=
  fun a b => route e ξ (a, b) k.1 k.2

/-- Column for projection into root polarization. -/
def stageCol (e : Mat 4) (ξ : X 4) (k : Key) : Mat 4 :=
  let P := Beam.frame e ξ.tail
  ∑ j, secant e ξ (P j) k.1 k.2 • P j

section
omit [Run]

lemma stage_kernel {e : Mat 4} {ξ : X 4} (hc : Chart e ξ) (k : Key) :
    Tay.lsym e (root e ξ) (stageCol e ξ k) = 0 := by
  simp only [stageCol, (Tay.lsym_linear _ _).map_sum,
    (Tay.lsym_linear _ _).map_smul, hc.frame_ker, smul_zero, Finset.sum_const_zero]

lemma lsym_orient {e : Mat 4} (he : Temporal e) (s : Bool)
    (i : Port) (z : Desk) (v : Mat 4) :
    Tay.lsym e (orient s i z) v = Tay.lsym e (freqAt i z.2) v := by
  rw [orient, Tay.lsym_smul he.isMetric]
  cases s <;> simp [sign]

end

/-- The splitting per column. `action` gives a right solution modulo
polarization; transpose so we have the right ℓ-factor for a slot put. -/
lemma transpose {z : ℋ Desk} {s : Bool} {i : Port} (b : Board)
    (hz : Terrain False z) :
    Ev (∀ k,
      let e := b.metric z
      let ξ := orient s i z
      rise e ξ • unit k =
        (∑ j : Key, Tay.lsym e (freqAt i z.2) (unit k) j.1 j.2 • curtainCol e ξ j)
        + morning e ξ • stageCol e ξ k) := by
  evt [(hz.lens b s i).action, (hz.banked b).temporal] with h he
  intro k e ξ
  rw [← lsym_orient he s]
  funext m n
  have ha := congrFun (congrFun (h (m, n)) k.1) k.2
  have hb := Tay.dot_lsym he.isMetric ξ (unit k) (route e ξ (m, n))
  rw [dot_unit] at hb
  have hs : Tay.Linear ℝ (secant e ξ) := secant_linear _ _
  rw [hs.map_sum] at ha
  simp only [hs.map_smul, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
    smul_eq_mul, stageCol, curtainCol, Fintype.sum_prod_type] at ha ⊢
  rw [hb] at ha
  rw [show unit k m n = unit (m, n) k.1 k.2 by simp [unit, eq_comm]]
  rw [← ha]
  simp only [Tay.dot, e, ξ, mul_comm]

section
variable [Cur] (z : Desk) (i : Port)

private lemma contract_linear (H : Port → Mat 4) :
    Tay.Linear ℝ (fun v => contract b z (update H i v)) := by
  unfold contract
  have cases3 : ∀ m : Port, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;>
    simp (disch := decide) only [update_self, update_of_ne]
  · exact (Tay.dot_linear₂ _).comp (Tay.qsym_linear₁ ..)
  · exact (Tay.dot_linear₂ _).comp (Tay.qsym_linear₂ ..)
  · exact Tay.dot_linear₁ _

lemma book_replace (H : Desk → Pack) (p : Ticket) (C : Desk → Key → Mat 4)
    (k : Key) :
    book b (fun y => update (H y) i (C y)) z (update p i k) =
      contract b z (update (fun j => H z j (p j)) i (C z k)) := by
  unfold book
  congr 2
  funext j
  by_cases hj : j = i <;> simp [hj]

end

omit [Run] in
lemma ell_eq {z : Desk} (he : Beam.torCell z.1 = z.1) (hn : DSS.χBig z.1 = 1)
    (g : Met) (i : Port) (k l : Key) :
    ell g i z k l =
      ↑(radiusSq z * Tay.lsym (g z.1) (freqAt i z.2) (unit l) k.1 k.2) := by
  dsimp only [ell, symbol]
  rw [show ((sample i) z).1 = z.1 from rfl, he, hn, one_mul]
  rfl

section
variable (b : Board) (i : Port) (s : Bool)
  (H : ℋ (Desk → Pack))

def rises [Cur] (z : Desk) := rise (b.metric z) (orient s i z)

def light [Cur] (z : Desk) := morning (b.metric z) (orient s i z)

def corrected [Cur] (z : Desk) : Pack :=
  update (H z) i (curtainCol (b.metric z) (orient s i z))

def projected [Cur] (z : Desk) : Pack :=
  update (H z) i (stageCol (b.metric z) (orient s i z))

/-- One summand of root-chart decomposition on slot i, starting
with the standard unit columns there. -/
lemma book_step {z : ℋ Desk} (hz : Terrain False z) (hu : Ev (H z i = unit)) :
    Ev (
      rises b i s z • book b H z =
        put i ((radiusSq z)⁻¹ • book b (corrected b i s H) z) (ell b.g i z) +
        light b i s z • book b (projected b i s H) z) := by
  evt [transpose (s := s) (i := i) b hz, hu, hz.here] with he hu hx
  funext p
  specialize he (p i)
  have hl := contract_linear (b := b) z i (fun j => H z j (p j))
  dsimp only at he
  have ht := congrArg (fun v => contract b z (update (fun j => H z j (p j)) i v)) he
  rw [hl.map_add, hl.map_sum, hl.map_smul, hl.map_smul] at ht
  simp only [hl.map_smul] at ht
  rw [show update (fun j => H z j (p j)) i (unit (p i)) =
    fun j => H z j (p j) from by rw [← hu, update_eq_self]] at ht
  obtain ⟨-, hn, ha, hd⟩ := (ann_region hx).self_of_nhds
  have hp := book_replace (b := b) z i H p
    (fun y => stageCol (b.metric y) (orient s i y)) (p i)
  rw [update_eq_self] at hp
  simp only [Pi.add_apply, Pi.smul_apply, put, ell_eq ha hd]
  unfold corrected projected
  rw [hp]
  simp only [book_replace]
  simp only [Complex.real_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_sum, book, rises, light]
  congr 1
  refine ht.trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
  rw [mul_mul_mul_comm _ _ (radiusSq z), inv_mul_cancel₀ hn, one_mul]
  exact mul_comm ..

end

/-! ### Visiting all slots -/

lemma fresh_update {z : ℋ Desk} {H : ℋ (Desk → Pack)}
    {C : ℋ (Desk → Key → Mat 4)} (hH : Fresh z H) (hC : Fresh z C) (i : Port) :
    Fresh z (fun y => update (H y) i (C y)) := by
  refine Fresh.pi (fun j [Cur] y => update (H y) i (C y) j) ?_
  intro j
  by_cases hj : j = i
  · simpa only [hj, update_self] using hC
  · simpa only [update_of_ne hj] using hH.apply j

/-- Current mask and tensor inputs. Outside remaining set s we
already have projected to a root. -/
private structure Visit (b : Board) (s : Finset Port) (ψ : ℋ (Desk → ℂ))
    (H : ℋ (Desk → Pack)) : Prop where
  window : Window ψ
  paint : Paint ψ H
  todo (i) : i ∈ s → ∀ z : ℋ Desk, Live z ψ → Ev (H z i = unit)
  done (i) : i ∉ s → ∃ r : Bool, ∀ z : ℋ Desk, Live z ψ →
    East z b.metric (orient r i) ∧
    Ev (∀ k, Tay.lsym (b.metric z) (root (b.metric z) (orient r i z)) (H z i k) = 0)

section

variable {s : Finset Port} {i : Port} {H : ℋ (Desk → Pack)}

private lemma Visit.advance (h : Visit b (insert i s) ψ H) (hi : i ∉ s) (r : Bool) :
    Visit b s (fun z => light b i r z • ψ z) (projected b i r H) := by
  have hl {z : ℋ Desk} (hz : Live z (fun y => light b i r y • ψ y)) :
      Live z ψ ∧ East z b.metric (orient r i) := by
    have hψ : Live z ψ := hz.mono fun hz => tsupport_smul_subset_right _ _ hz
    refine ⟨hψ, ((h.window.terrain z hψ).lens b r i).morning_zone ?_⟩
    exact hz.mono fun hz => tsupport_smul_subset_left (light b i r) ψ hz
  constructor
  · exact h.window.narrow fun z hz => ((h.window.terrain z hz).lens b r i).morning_f
  · intro z hz
    obtain ⟨hψ, he⟩ := hl hz
    apply fresh_update (h.paint z hψ)
    have ht j := he.secant_f (he.frame_f.apply j)
    unfold stageCol
    refine Fresh.pi _ fun k => Fresh.sum _ fun j =>
      (((ht j).apply k.1).apply k.2).smul (he.frame_f.apply j)
  · intro j hj z hz
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    simp only [projected, update_of_ne hji]
    exact h.todo j (Finset.mem_insert_of_mem hj) z (hl hz).1
  intro j hj
  by_cases hji : j = i
  · subst j
    refine ⟨r, fun z hz => ⟨(hl hz).2, ?_⟩⟩
    simp only [projected, update_self]
    exact (hl hz).2.chart.mono (stage_kernel ·)
  simp only [projected, update_of_ne hji]
  obtain ⟨r', hr⟩ := h.done j (by simp [hji, hj])
  exact ⟨r', fun z hz => hr z (hl hz).1⟩

private lemma Visit.close (hc : ∀ c : Cone b, c.Case) (h : Visit b s ψ H) :
    b.ok 0 (fun z => ψ z • book b H z) := by
  induction s using Finset.induction generalizing ψ H with
  | empty =>
    choose signs hsigns using fun i => h.done i (Finset.notMem_empty i)
    let c : Cone b := ⟨ψ, h.window, signs, fun z hz i => (hsigns i z hz).1⟩
    exact c.finish (hc c) h.paint fun p z hz i => (hsigns i z hz).2.mono fun he => he (p i)
  | insert i s hi ih =>
    have hr (r : Bool) : b.ok 0 (fun z => ψ z • rises b i r z • book b H z) := by
      have hC : Paint ψ (corrected b i r H) := by
        intro z hz
        apply fresh_update (h.paint z hz)
        have hl := (h.window.terrain z hz).lens b r i
        unfold curtainCol
        exact Fresh.pi _ fun k => Fresh.pi _ fun m => Fresh.pi _ fun n =>
          ((hl.route_f (m, n)).apply k.1).apply k.2
      have ha : Paint ψ (fun z => (radiusSq z)⁻¹ • book b (corrected b i r H) z) := by
        intro z hz
        have t := h.window.terrain z hz
        exact (t.radius_f.inv t.radius_mag.2).smul (paint_book b h.window hC z hz)
      apply ((h.window.put b ha i).add (ih (h.advance hi r))).congr
      intro z
      by_cases hn : Ev (ψ z ≠ 0)
      · have hz := live_of_nz hn
        evt [book_step b i r H (h.window.terrain z hz)
          (h.todo i (Finset.mem_insert_self ..) z hz)] with he
        rw [he, smul_add, smul_assoc, smul_comm (light b i r z)]
      evt [Ev.not_iff.mpr hn] with hn
      simp [not_ne_iff.mp hn]
    apply ((hr true).add (hr false)).congr
    intro z
    evt []
    rw [← smul_add, ← add_smul]
    simp [rises, orient, sign, rise_pair]

end

lemma packed (hc : ∀ c : Cone b, c.Case) (h : Window ψ) :
    b.ok 0 (fun z => ψ z • book b (fun _ _ => unit) z) :=
  Visit.close (s := Finset.univ) hc
    ⟨h, fun _ _ => .fixed _, fun _ _ _ _ => Ev.all rfl, by simp⟩

/-- To establish `divide`, it suffices to handle each triple-root case. -/
theorem reduction (b : Board) (hc : ∀ c : Cone b, c.Case)
    {φ : ℋ (Desk → ℂ)} (h : Test φ) :
    b.Ω (source b.g b.t b.T φ) := by
  classical
  let f : ℋ (Desk → ℂ) := fun z => if z.1 ∈ Torus.cube 4 then φ z else 0
  have ht (z) (hz : Live z f) : Terrain False z := by
    refine hz.terrain continuous_id' ?_
    intro y hy
    have hn : Ev (y.1 ∈ Torus.cube 4 ∧ φ y ≠ 0) := by simpa [f] using hy
    refine ⟨?_, h.belt _ (hn.mono And.right), False.elim⟩
    evt [hn, h.ann] with hn ha
    simpa only [Beam.torCell_eq hn.1] using! ha y hn.2
  have hw : Window f := by
    refine ⟨ht, fun z => Fresh.of_tsupport fun hz =>
      ((breeze_zero _ _).mp (h.calm z)).congr ?_⟩
    evt [(ht _ hz).here] with hz'
    exact (continuousAt_fst.norm.eventually (gt_mem_nhds (ann_lt hz'))).mono
      fun y hy => ite_eq_left (mem_cube_of_lt hy)
  have hp := packed hc (hw.narrow (fun z hz => (ht z hz).radius_f)) 1 (by dominance only)
  simp only [one_smul] at hp
  apply b.rules.congr hp
  evt [h.per] with hp
  funext z p
  have he : φ (Beam.torCell z.1, z.2) = φ z := hp _ _ _
  simp only [roll, Pi.smul_apply, book, contract, dot_unit, f, Beam.torCell_cube,
    ite_true, he, source]
  rw [Complex.ofReal_mul, Complex.real_smul, smul_eq_mul, mul_comm _ (φ z), mul_assoc]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
