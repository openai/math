module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Allocate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Response
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Equation packet for exterior correction

* Splitting and secant linearization of the residual.
* Cutoff/commutator estimates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open Wave ER Filter Set MeasureTheory
open scoped Topology

/-! ### Split acceleration expressions -/

@[expose] public section

abbrev V := Ten ℝ

/-- Lower-order inputs (data and first jet). -/
abbrev Packet := Data ℝ × (Option (Fin 4) → V)

def Xop (v : V) := Wave.Cauchy.principal V (wp v)
def Yop (p : Packet) := qsym.low p

abbrev Temp (v : V) := Temporal (unpack v)

lemma Xop_apply (v : V) (u : TenF) (x : X 4) :
    Xop v (Hess u x) = (wp v).acc u x := rfl

end

public lemma temp_open : IsOpen {v | Temp v} :=
  isOpen_iff_mem_nhds.mpr (fun _ => temporal_eventually)

public lemma Xop_reg {v : V} (ht : Temp v) : CAt ⊤ Xop v :=
  (Wave.Cauchy.principal V).contDiff.contDiffAt.comp v (wp_cAt ht)

public lemma Yop_reg {p : Packet} (ht : Temp (p.2 none)) : CAt ⊤ Yop p :=
  (qsym_reg ht p.1).low _ rfl

namespace Split

def packet (j : Inp ℝ) : Packet := (j.data, Slot.lower j.slot)
def hess (j : Inp ℝ) := Slot.hess j.slot

lemma acc {j : Inp ℝ} (ht : Temp j.g) :
    Inp.localF j = j.q 0 0 - (Xop j.g (hess j) + Yop (packet j)) :=
  Inp.F_eq_rhs ht

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma line (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 :=
  (hasFDerivAt_id (𝕜 := ℝ) x).hasLineDerivAt v

lemma change {f : E → F} {x : E} (h : CAt ⊤ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  (h.diff le_top).hasFDerivAt.hasLineDerivAt v

end

-- Differentiate `acc` along a line of inputs.

lemma linear {j : Inp ℝ} (ht : Temp j.g) (d : Inp ℝ) :
    j.linF j.u j.r d =
      d.q 0 0 - Xop j.g (hess d) -
        (fderiv ℝ Xop j.g d.g (hess j) + fderiv ℝ Yop (packet j) (packet d)) := by
  have hg := Inp.good_of_temporal ht
  have hX := (change (Xop_reg ht) d.g).clm_apply (line (hess j) (hess d))
  simp only [zero_smul, add_zero] at hX
  have hY := change (Yop_reg (p := packet j) ht) (packet d)
  have h := (line (j.q 0 0) (d.q 0 0)).sub (hX.add hY)
  rw [← Inp.fderiv_localF hg]
  refine ((change (Inp.localF_cAt hg) d).unique (h.congr_of_eventuallyEq ?_)).trans (by abel)
  have he : ∀ᶠ t : ℝ in 𝓝 0, Temp (j.g + t • d.g) :=
    (line _ _).continuousAt (temp_open.mem_nhds (by simpa using ht))
  filter_upwards [he] with t ht'
  rw [acc (j := j+t•d) ht', hess, packet, Inp.slot_linear.map_add, Inp.slot_linear.map_smul]
  rfl

variable (s : Frozen) {x : X 4} {g : TenF}

lemma slot (hg : CAt 2 g x) :
    (s.input g x).slot = slots g (pd 0 g) x := slotOf_field hg

lemma Hess_eq (hg : CAt 2 g x) : hess (s.input g x) = Hess g x := by
  rw [hess, slot _ hg]
  funext i j
  cases j using Fin.cases <;> rfl

lemma packet_eq (hg : CAt 2 g x) : packet (s.input g x) = (s.data x, J g x) := by
  rw [packet, slot _ hg]; rfl

lemma F (ht : Temp (g x)) (hg : CAt 2 g x) :
    s.F g x = pds [0, 0] g x - Xop (g x) (Hess g x) - Yop (s.data x, J g x) := by
  rw [← packet_eq _ hg, ← Hess_eq s hg, sub_sub]
  exact acc (j := s.input g x) ht

lemma varF (ht : Temp (g x)) (hg : CAt 2 g x) (ds : Frozen) {u : TenF} (hu : CAt 2 u x) :
    s.varF g ds u x =
      pds [0, 0] u x - Xop (g x) (Hess u x) -
        (fderiv ℝ Xop (g x) (u x) (Hess g x) +
          fderiv ℝ Yop (s.data x, J g x) (ds.data x, J u x)) := by
  rw [← packet_eq _ hg, ← packet_eq _ hu, ← Hess_eq s hg, ← Hess_eq ds hu]
  exact linear (j := s.input g x) ht (ds.input u x)

lemma lo_eq (ht : Temp (g x)) (hg : CAt 2 g x) {u : TenF} (hu : CAt 2 u x) :
    Wave.Cauchy.lower ℝ IdS (Correct.lo (s.eWave g) x) (J u x) =
      fderiv ℝ Xop (g x) (u x) (Hess g x) + fderiv ℝ Yop (s.data x, J g x) (0, J u x) := by
  have h : s.linF g u x = err (s.eWave g) u x := s.linF_eq_acc ht hu
  rw [Frozen.linF, varF s ht hg _ hu, Frozen.data_zero, Pi.zero_apply, err_eq] at h
  change _ = _ - (Xop (g x) (Hess u x) + _) at h
  rw [sub_sub] at h
  simpa using h.symm

end Split

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Secant operator: average differential on [z.1,z.2]. -/
public def sec (f : E → F) (z : E × E) : E →L[ℝ] F :=
  slopeMap f (z.1, z.2-z.1)

lemma sec_self [CompleteSpace F] (f : E → F) (x : E) : sec f (x, x) = fderiv ℝ f x := by
  simp [sec, slopeMap_zero]

variable [CompleteSpace F] {f : E → F} {x y : E}

public lemma sec_reg (h : CAt ⊤ f x) : CAt ⊤ (sec f) (x, x) := by
  have hs : CAt ⊤ (slopeMap f) (x, x-x) :=
    contDiffAt_slopeMap fun _ _ => by simpa [CAt] using h
  exact hs.comp (f := fun z => (z.1, z.2-z.1)) (x, x)
    (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_fst))

lemma sec_act (h : ∀ t ∈ Icc (0:ℝ) 1, CAt ⊤ f (x + t • (y-x))) :
    sec f (x, y) (y-x) = f y - f x := by
  rw [sec]
  simp only
  rw [slopeMap_apply, add_sub_cancel]
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => (h _ ht).lower (by simp)

end

@[expose] public def Chord (x y : V) : Prop := ∀ t ∈ Icc (0:ℝ) 1, Temp (x + t • (y-x))

public lemma Chord.left {x y : V} (h : Chord x y) : Temp x := by simpa using h 0 (by simp)
lemma Chord.right {x y : V} (h : Chord x y) : Temp y := by simpa using h 1 (by simp)

public lemma chord_near {x : V} (hx : Temp x) : ∀ᶠ z in 𝓝 (x, x), Chord z.1 z.2 := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (temp_open.mem_nhds hx)
  have h := Metric.ball_mem_nhds x hr
  filter_upwards [prod_mem_nhds h h] with z hz t ht
  exact hs ((convex_ball x r).add_smul_sub_mem hz.1 hz.2 ht)

open Cyl

namespace Rig
open scoped Dominance Price

variable {b : Rig} {I : Set ℝ} {x : X 4}

/-! ### Equations -/

@[expose] public section
variable (b : Rig)

/-- Affine packet. Its linear part is `qjet`. -/
def Q (f : TenF) (x : X 4) : Packet := (b.data f x, J f x)

def qjet (u : TenF) (x : X 4) : Packet := (b.response u x, J u x)

/-- Principal part alone, normalized. -/
def wave (g u : TenF) : TenF := fun x => pds [0, 0] u x - Xop (g x) (Hess u x)

def DX (f g : TenF) (x : X 4) := sec Xop (f x, g x)
def DY (f g : TenF) (x : X 4) := sec Yop (b.Q f x, b.Q g x)

/-- Lower terms in the secant equation on u along [f,g]. -/
def Action (f g u : TenF) (x : X 4) :=
  DX f g x (u x) (Hess f x) + b.DY f g x (b.qjet u x)

/-- Replace the reference principal coefficients; keep reference lower order. -/
def vary (f : TenF) (x : X 4) : Coeff IdS :=
  (wp (f x), (b.ref x).low)

end

namespace Sound
variable (h : b.Sound)
include h
variable {f g u : TenF}

public section

omit h in
lemma F_eq (hf : CAt 2 f x) (ht : Temp (f x)) :
    b.law.F f x = wave f f x - Yop (b.Q f x) :=
  Split.F _ ht hf

lemma F_reg {n : ℕ∞} (hn : n ≤ b.q+200) (hx : x ∈ b.bufferSet)
    (hf : CAt (n+2) f x) (ht : Temp (f x)) : CAt n (b.law.F f) x :=
  Frozen.F_cAt hf ht ((h.data_reg f x hx).lower hn)

lemma linF_eq (hf : CAt 2 f x) (hu : CAt 2 u x) (ht : Temp (f x)) :
    b.law.linF f u x = wave f u x - b.Action f f u x := by
  rw [Law.linF, Split.varF _ ht hf _ hu, h.varData, Action, DX, DY, sec_self, sec_self]
  rfl

private lemma lower_ref (hu : CAt 2 u x) (hx : x ∈ b.bufferSet) :
    Wave.Cauchy.lower ℝ IdS (Correct.lo b.ref x) (J u x) =
      b.Action b.g b.g u x - b.DY b.g b.g x (b.response u x, 0) := by
  rw [Rig.ref, Split.lo_eq _ (h.temporal x hx) ((h.reg x hx).lower (by
    exact_mod_cast (show 2 ≤ b.q + 300 by omega))) hu, Action, add_sub_assoc,
    ← map_sub, qjet, Prod.mk_sub_mk, sub_self, sub_zero, DX, DY, sec_self, sec_self]
  rfl

lemma err_vary (hu : CAt 2 u x) (hx : x ∈ b.bufferSet) (f : TenF) :
    err (b.vary f) u x =
      wave f u x -
        (b.Action b.g b.g u x - b.DY b.g b.g x (b.response u x, 0)) := by
  rw [← h.lower_ref hu hx, err_eq, wave, sub_sub]
  rfl

lemma Q_sub (hi : Span I) (hx : x 0 ∈ I)
    (hf : ContinuousOn f (b.box I)) (hg : ContinuousOn g (b.box I))
    (h1 : CAt 1 f x) (h2 : CAt 1 g x) :
    b.Q g - b.Q f =ᶠ[𝓝 x] b.qjet (g-f) := by
  filter_upwards [h.data_sub hi hx hf hg, CAt.ev_nat (n := 1) h1, CAt.ev_nat (n := 1) h2]
    with y hy h1 h2
  exact Prod.ext hy (J_sub h2 h1).symm

lemma Q_affine (hi : Span I) (hx : x ∈ b.box I)
    (hf : b.Clear 1 I f) (hu : b.Clear 1 I u) {m : ℝ} (hg : g = f + m • u) :
    b.Q g - b.Q f =ᶠ[𝓝 x] m • b.qjet u := by
  have hg' : b.Clear 1 I g := hg.symm ▸ fun y hy => (hf y hy).add ((hu y hy).const_smul m)
  refine (h.Q_sub hi hx.1 hf.continuousOn hg'.continuousOn (hf x hx) (hg' x hx)).trans
    (EventuallyEq.of_eq ?_)
  rw [hg, add_sub_cancel_left]
  funext y
  simp only [qjet, response_smul, J_smul]
  rfl

lemma F_sub (hi : Span I) (hx : x ∈ b.box I)
    (hf : b.Clear 2 I f) (hu : b.Clear 2 I u) {m : ℝ}
    (hg : g = f + m • u) (ht : Chord (f x) (g x)) :
    b.law.F g x - b.law.F f x =
      m • (wave g u x - b.Action f g u x) := by
  have hm : CAt 2 (m • u) x := contDiffAt_const.smul (hu x hx)
  have hg' : CAt 2 g x := hg.symm ▸ (hf x hx).add hm
  have he : b.Q g x - b.Q f x = m • b.qjet u x :=
    (h.Q_affine hi hx (hf.lower (by decide)) (hu.lower (by decide)) hg).eq_of_nhds
  have hyd : m • b.DY f g x (b.qjet u x) = Yop (b.Q g x) - Yop (b.Q f x) := by
    rw [← map_smul, ← he, DY]
    exact sec_act fun t h' => Yop_reg (ht t h')
  have hxd : m • DX f g x (u x) = Xop (g x) - Xop (f x) := by
    rw [← map_smul, show m • u x = g x - f x by rw [hg]; simp, DX]
    exact sec_act fun t h' => Xop_reg (ht t h')
  have hxd' := congrArg (fun L => L (Hess f x)) hxd
  change m • (DX f g x (u x)) (Hess f x) = Xop (g x) (Hess f x) - Xop (f x) (Hess f x) at hxd'
  rw [F_eq hg' ht.right, F_eq (hf x hx) ht.left]
  unfold wave
  rw [Action, smul_sub, smul_sub, smul_add, hyd, hxd']
  rw [hg, Hess_add (hf x hx) hm, Hess_smul, map_add, Pi.smul_apply, map_smul]
  have hh : pds [0, 0] (f + m • u) x = pds [0, 0] f x + pds [0, 0] (m • u) x :=
    pds_add _ (hf x hx) hm
  rw [hh, pds_const_real_smul, Pi.smul_apply]
  abel

end
end Sound

/-! ### Fields on the slab -/

@[expose] public section

structure UnitRun (b : Rig) (k : ℕ) (s : ℝ) (I : Set ℝ) (u : TenF) : Prop where
  reg : COn (k+2) u (Wave.slab I)
  supp : Supported b.disk u
  energy : ∀ t ∈ I, Energy k s u t 1

end

public section

variable {k : ℕ} {s : ℝ} {u : TenF}

lemma UnitRun.atSlice (hu : b.UnitRun k s I u) {t : ℝ} (ht : t ∈ I) :
    AtSlice b.disk k u t :=
  ⟨fun y => (hu.reg _ (show X.cons t y 0 ∈ I by simpa)).lower
    (by simp), hu.supp⟩

lemma UnitRun.bounded (hu : b.UnitRun k s I u) (h : b.Sound) :
    b.Bounded I u 1 := by
  refine ⟨hu.reg.continuousOn.mono (fun _ hx => hx.1), fun t ht => ?_⟩
  rw [vol, ← n2_region _ h.shape.compact.measurableSet]
  · exact ((hu.atSlice ht).sliced h.shape).trans (hu.energy t ht).low
  · exact fun _ he => hu.supp _ (by simpa)

end

/-! ### Commutators for principal wave

Use also for transitioning in the carve collar. -/

section
variable {n : ℕ} {S : Scale} {d m : ℋ ℝ} {x : ℋ (X 4)}
  {u p : ℋ TenF} {f : ℋ (X 4 → ℝ)}
variable (hd : ordinary.Dom d (1 : ℋ ℝ)) (hf : Sym (n+2) f x d 1)
variable (hj : Sym (n+1) (J u) x S.val m)
include hd hf hj

public lemma comm_J :
    Sym (n+1) (J (f • u) - f • J u) x S.val (d*m) := by
  have hu := sym_J_none hj
  apply Gauge.Sym.pi
  rintro (_|i)
  · change Sym _ (fun y => (f • u) y - (f • u) y) _ _ _
    simp only [sub_self]
    exact .zero
  · refine ((((hf.pd i le_rfl).cost_iso (hd.trans S.one_dom)).smul hu).mono
      (by dominance only)).congr ?_
    evt [hf.uc 1 (by norm_cast0; omega), hu.uc 1 (by simp)] with hf hu
    filter_upwards [CAt.ev_nat hf, CAt.ev_nat hu] with y hf hu
    simp only [Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, J, jet_pd]
    exact sub_eq_of_eq_add (pd_smul i hf.diff1 hu.diff1)

variable (hr : Ev (CAt 2 u x))
include hr

lemma comm2 (i j : Fin 4) :
    Sym n (pd i (pd j (f • u)) - f • pd i (pd j u)) x S.val (d*m) := by
  have hj := hj.lower (l := n) (by simp)
  have hs : ordinary.Dom d S.val := hd.trans S.one_dom
  have hp k := (hf.pd k (l := n) (by norm_cast0; omega)).cost_iso hs
  have hq := ((hf.pd j le_rfl).pd i (l := n) le_rfl).cost_iso hs
  refine ((((hq.smul (sym_J_none hj)).mono (by dominance only [hd])).add
    (((hp j).smul (sym_J_some hj i)).mono (by dominance only))).add
    (((hp i).smul (sym_J_some hj j)).mono (by dominance only))).congr ?_
  evt [hf.uc 2 (by norm_cast0; omega), hr] with hf hu
  filter_upwards [CAt.ev_nat hf, CAt.ev_nat (n := 2) hu] with y hf hu
  exact sub_eq_of_eq_add (pd_pd_smul i j hf hu)

public lemma comm_wave (hx : Sym n (Xop ∘ p) x S.val 1) :
    Sym n (wave p (f • u) - f • wave p u) x S.val (d*m) := by
  have hh : Sym n (Hess (f • u) - f • Hess u) x S.val (d*m) :=
    .pi fun i => .pi fun j => comm2 hd hf hj hr i.succ j
  refine ((comm2 hd hf hj hr 0 0).sub ((hx.eval hh).mono (by dominance only))).congr ?_
  refine Ev.all (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply', wave, Function.comp_apply, map_sub, map_smul,
    smul_sub, pds_cons, pds_nil]
  abel

end

/-! ### Low retarded estimate -/

open Focus

/-- Terminal cutoff, varying at scale s. -/
def fade (s T : ℝ) (x : X 4) := envelope (s/2) T (x 0)

lemma fade_reg (s T : ℝ) (x : X 4) : CAt ⊤ (fade s T) x :=
  (envelope_reg _ _ _).comp _ (contDiffAt_apply _ _ _ _)

def trim (s T : ℝ) (u : TenF) (x : X 4) := fade s T x • u x

section
variable {s T : ℝ} {u : TenF}

lemma trim_reg {n : ℕ∞} (hu : CAt n u x) : CAt n (trim s T u) x :=
  ((fade_reg _ _ _).lower le_top).smul hu

lemma pd_trim (hu : CAt 1 u x) (i : Fin 4) :
    pd i (trim s T u) x = pd i (fade s T) x • u x + fade s T x • pd i u x :=
  pd_smul i ((fade_reg _ _ _).diff le_top) hu.diff1

lemma right_eq (hx : x 0 = T) : J (trim s T u) x = J u x := by
  have he := (continuous_apply 0).continuousAt (x := x)
    (show ∀ᶠ t in 𝓝 (x 0), envelope (s/2) T t = 1 from hx ▸ envelope_core _ _)
  have hu : trim s T u =ᶠ[𝓝 x] u := by
    filter_upwards [he] with y hy
    change envelope _ _ (y 0) = 1 at hy
    simp [trim, fade, hy]
  exact (J_germ hu).eq_of_nhds

lemma left_zero (hs : 0 < s) (start : ydata u 0 = 0 ∨ s ≤ T) (hx : x 0 = 0)
    (hu : CAt 1 u x) : trim s T u x = 0 ∧ pd 0 (trim s T u) x = 0 := by
  rcases start with h | h
  · have hz : u x = 0 ∧ pd 0 u x = 0 := by
      rw [← X.cons_tail x, hx]
      exact ⟨congrArg (fun y => y.1 x.tail) h, congrArg (fun y => y.2 x.tail) h⟩
    rw [pd_trim hu]
    simp [trim, hz]
  · have he : trim s T u =ᶠ[𝓝 x] 0 := by
      have e : x 0 < T-s/2 := by price
      filter_upwards [(continuous_apply 0).continuousAt (gt_mem_nhds e)] with y hy
      have hf : envelope (s/2) T (y 0) = 0 := by
        by_contra hn
        have hh := envelope_support (by positivity) hn
        rw [Real.dist_eq] at hh
        price only [hh, show y 0 < T-s/2 from hy]
      rw [trim, fade, hf, zero_smul]; rfl
    exact ⟨he.eq_of_nhds, (pd_congr 0 he).trans (by simp [pd])⟩

end

lemma Sound.trim_response (h : b.Sound) : ∃ C : ℝ,
    ∀ s T : ℝ, 0 < s → 0 < T → ∀ u : TenF, b.Bounded (Icc 0 T) u 1 →
      ∀ x : X 4, x 0 ∈ Icc 0 T →
        ‖b.law.cap (trim s T u) x - fade s T x • b.law.cap u x‖ ≤ C/s := by
  obtain ⟨d, hd, hm⟩ := h.memory
  obtain ⟨C, hC, hc⟩ := hm.comm
  have hp := h.cycle.period
  obtain ⟨D, hp', hd'⟩ := envelope_lip ℝ
  refine ⟨C * (D*2*b.L), ?_⟩
  intro s T hs ht u hu y hy
  have hi : Span (Icc 0 T) := .inr ⟨T, ht, rfl⟩
  refine (hc (envelope (s/2) T)
    (continuous_iff_continuousAt.mpr fun _ => (envelope_reg _ _ _).continuousAt) y u 1 zero_le_one
    (hu.cont.mono (cap_mem hi hd hy)) (hu.level hi hd hy)
    (D * ‖(s/2)⁻¹‖ * b.L) (by positivity) ?_).trans_eq ?_
  · rintro r ⟨hr, hl, _⟩
    exact (hd' ..).trans (mul_le_mul_of_nonneg_left (by price) (by positivity))
  · rw [Real.norm_of_nonneg (by positivity), inv_div]
    ring

section
variable {k : ℕ} {S : Scale} {T : ℋ ℝ} {u p : ℋ TenF} {x : ℋ (X 4)}

public structure LowInput (b : Rig) (S : Scale) (D : ℋ ℝ) (p u : ℋ TenF)
    (x : ℋ (X 4)) (w : ℋ ℝ) : Prop where
  jet : Sym 1 (J u) x S.val w
  reg : Ev (CAt 2 p x ∧ Temp (p x))
  X : Sym 0 (Xop ∘ p) x S.val 1
  Y : ordinary.Dom (b.DY p p x) 1
  small : Cv (D * ‖b.law.linF p u x‖ / w) 0

lemma trim_low (h : b.Sound) (ht : Ev (0 < T)) (run : Ev (b.UnitRun k S.val (Icc 0 T) u))
    {D : ℋ ℝ} (hD : Cv (D/S.val) 0)
    (hx : Ev (x 0 ∈ Icc 0 T)) {w : ℋ ℝ} (hw : Ev (1 ≤ w))
    (hi : LowInput b S D p u x w) :
    Cv (D * ‖b.law.linF p (trim S.val T u) x‖ / w) 0 := by
  have hu : Ev (CAt 2 u x) :=
    (run.and hx).mono fun he => (he.1.reg x he.2).lower (by norm_cast0; omega)
  let a : ℋ ℝ := fade S.val T x
  have hf0 : Sym 2 (fade S.val T) x (S.val⁻¹) 1 :=
    (envelope_along (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ) T x
      (fun _ => by dominance only)).lower le_top
  have hf : ordinary.Dom a 1 := hf0.val
  have hd : ordinary.Dom (S.val⁻¹) (1 : ℋ ℝ) := by dominance
  have hj := ((comm_J (n := 0) hd hf0 hi.jet).mono
    (show ordinary.Dom _ (w/S.val) from by dominance only)).val
  have hq : ordinary.Dom (b.qjet (trim S.val T u) x - a • b.qjet u x) (w/S.val) := by
    obtain ⟨C, hc⟩ := h.trim_response
    have hcap : ordinary.Dom (b.law.cap (trim S.val T u) x - a • b.law.cap u x) (w/S.val) := by
      have he : Ev (‖b.law.cap (trim S.val T u) x - a • b.law.cap u x‖ ≤ C/S.val) := by
        evt [ht, run, hx] with h₁ h₂ h₃
        exact hc _ _ S.pos h₁ _ (h₂.bounded h) _ h₃
      dominance only [he, hw]
    simpa only [map_sub, map_smul] using! (hcap.clm inject).prodMk hj
  have hc : ordinary.Dom (b.law.linF p (trim S.val T u) x - a • b.law.linF p u x) (w/S.val) := by
    have hY := hi.Y.eval hq
    simp only [one_mul] at hY
    have hw : ordinary.Dom (wave p (trim S.val T u) x - a • wave p u x) (w/S.val) :=
      ((comm_wave (n := 0) hd hf0 hi.jet hu hi.X).mono (by dominance only)).val
    refine (hw.sub hY).congr ?_
    evt [hi.reg, hu] with h₁ h₂
    rw [h.linF_eq h₁.1 (trim_reg h₂) h₁.2, h.linF_eq h₁.1 h₂ h₁.2,
      Action, Action, show trim S.val T u x = a • u x from rfl]
    simp only [map_sub, map_smul, smul_sub, smul_add, smul_apply]
    abel
  have he := hi.small
  rw [cv_zero_iff] at he hD ⊢
  dominance only [he, hD, hc, hf]

public theorem retarded_low (h : b.Sound) (ht : Ev (0 < T)) (hk : 18 ≤ k)
    (run : Ev (b.UnitRun k S.val (Icc 0 T) u))
    (start : Ev (ydata u 0 = 0 ∨ S.val ≤ T))
    {D : ℋ ℝ} (hd : Ev (0 < D)) (hs : Cv (D/S.val) 0) (hr : Ev (b.Retarded p D))
    (hl : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 T) →
      ∀ᶠ e in sites b.disk S t, LowInput b S D p u e.pt e.w) :
    Cv (bill u T []) 0 := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have ha : Ev (∀ t ∈ Icc 0 T, norm2 b.vol (slice (b.law.linF p (trim S.val T u)) t) ≤ ε/2/D) := by
    refine Ev.forall_iff.mpr (fun t => Ev.imp_iff.mpr fun ht' => ?_)
    obtain ⟨e, he, hp⟩ := probe h.shape.compact h.ne (hl t ht')
      (slice (b.law.linF p (trim S.val T u)) t)
    have hc := trim_low h ht run hs (by simpa only [Site.pt, X.cons_zero]) e.one he
    change ordinary.Dom (norm2 b.vol _) (‖b.law.linF p (trim S.val T u) e.pt‖ / e.w) at hp
    have hc' : Cv (D * norm2 b.vol (slice (b.law.linF p (trim S.val T u)) t)) 0 := by
      apply Gauge.Dom.cv_zero _ hc
      simp only [mul_div_assoc]
      exact Gauge.Dom.mul .refl hp
    evt [hd, hc'.ev (eventually_lt_nhds (half_pos hε))] with hd' hc''
    rw [le_div_iff₀ hd', mul_comm]
    exact hc''.le
  suffices Ev (dist (bill u T []) 0 < ε) from this
  evt [hd, ht, hr, run, start, ha] with hd' ht' hr' run' start' ha'
  have he : slice (J (trim S.val T u)) T = slice (J u) T := by
    funext y
    exact right_eq (X.cons_zero T y)
  rw [dist_zero_right]
  change ‖n2 (slice (J u) T)‖ < ε
  rw [Real.norm_of_nonneg (norm2_nonneg ..), ← he]
  refine (hr' T _ ht' (by positivity) (trim S.val T u)
    (fun y hy => trim_reg ((run'.reg y hy).lower (by norm_cast0; omega))) ?_ ?_ ha').trans_lt ?_
  · intro y _ hy
    rw [trim, run'.supp y (fun hh => not_lt.mpr hh hy), smul_zero]
  · intro y hy
    apply left_zero S.pos start' hy
    exact (run'.reg y (by simp [Wave.slab, hy, ht'.le])).lower (by norm_cast0; omega)
  · rw [mul_div_cancel₀ _ hd'.ne']
    exact half_lt_self hε

end

end Rig

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct
