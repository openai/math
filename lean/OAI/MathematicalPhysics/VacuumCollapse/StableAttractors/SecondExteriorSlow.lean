module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges

/-!
# Compactness modulo echoes, and slow jets

* `PeriodCompact`: periodicity lets us normalize to compact sets. In particular a
  periodic smooth fixed function has a symbol bound with unit costs and
  size; chart changes such as `out` and `back` have a drift bound.
* `Slow`: notation and API for the case of a symbol bound through a natural
  order, at gauge of the frequency `K`, unit costs and size `K^b`. Used when
  we need bounds in powers of K but no detailed cost model.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Surgery

open Set Filter
open scoped Topology

open Cyl ER

/-! ## Compactness modulo echoes -/

section
open StableAttractors.Extensions
variable {L R : ℝ} {x : ℋ (X 4)} {D : Set (X 4)}

/-- Translation in time by n periods. -/
@[expose] def tick (L : ℝ) (n : ℤ) (x : X 4) := x + X.cons (n*L) 0

lemma rad_tick (x) (n) : rad (tick L n x) = rad x :=
  rad_echo .inner (n*L) x

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.PeriodCompact.cv {E : Type} [TopologicalSpace E] {f : X 4 → E}
    (s : PeriodCompact L D) (hp : Periodic f L)
    (hc : ∀ y ∈ D, ContinuousAt f y) (hx : Ev (x ∈ D)) :
    ∃ y ∈ D, Cv (f x) (f y) := by
  have h := s.image hp fun y hy => (hc y hy).continuousWithinAt
  obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := exists_cv_mem h (hx.mono fun h => ⟨_, h, rfl⟩)
  exact ⟨y, hy, hz⟩

lemma per_pds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}
    (hp : Periodic f L) (w) : Periodic (pds w f) L :=
  Function.Periodic.pds hp w

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.PeriodCompact.dom_pds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E}
    (s : PeriodCompact L D) {k : ℕ∞} (hf : COn k f D)
    (w) (hw : ((w : List (Fin 4)).length : ℕ∞) ≤ k) (hx : Ev (x ∈ D))
    (hp : Periodic (pds w f) L) :
    ordinary.Dom (pds w f x) 1 := by
  obtain ⟨_, _, hc⟩ := s.cv hp
    (fun _ hy => ((hf _ hy).pds (l := 0) w (by simpa using hw)).continuousAt) hx
  exact hc.dom

/-- Quasi-periodic chart changes: nonempty derivatives are periodic too. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.PeriodCompact.drift (s : PeriodCompact L D) {φ : X 4 → X 4} {t : ℝ} {k : ℕ∞}
    (hp : ∀ y, φ (y + X.cons L 0) = φ y + X.cons t 0)
    (hf : COn k φ D) (hx : Ev (x ∈ D)) : ordinary.Drift k φ x 1 1 := by
  refine ⟨.of_ev (hx.mono (hf _)), fun w hn hw _ => ?_⟩
  simp only [Pi.one_def, List.prod_map_one, mul_one]
  refine s.dom_pds hf w hw hx ?_
  cases w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton v i =>
    rw [pds_append, pds_cons, pds_nil]
    exact per_pds (fun y => funext (fun j => congrFun (congrFun (jac_echo hp y) j) i)) _

lemma Rim.ann_closed (a b : ℝ) : IsClosed (ann a b) :=
  isClosed_Icc.preimage continuous_rad

lemma Rim.ann_periodCompact (a b : ℝ) (hl : 0 < L) : PeriodCompact L (ann a b) :=
  (PeriodCompact.tube hl b).subset (fun _ hx => hx.2) (ann_closed _ _)
    (fun _ => congrArg (· ∈ Icc a b) (rad_echo .inner _ _))

namespace Rim.Atlas

variable {c : Source.Config} {s : Station c} {r : Rim} (h : r.Atlas s)
include h

lemma collar_periodCompact : PeriodCompact s.L r.collar := ann_periodCompact _ _ h.pos

lemma near_closed : IsClosed r.near :=
  (tube_closed 1).isClosed_le
    (fun _ hx => (h.reg _ hx).continuousAt.continuousWithinAt) continuousOn_const

lemma near_periodCompact : PeriodCompact s.L r.near := by
  refine (PeriodCompact.tube h.pos 1).subset (fun _ hx => hx.1) h.near_closed ?_
  intro x
  exact congrArg₂ And ((PeriodCompact.tube h.pos 1).periodic x)
    (congrArg (fun u => u ≤ r.B) (h.periodic x))

lemma back_periodCompact : PeriodCompact s.L r.backSet := by
  rw [show r.backSet = ann 0.5 r.B by ext; exact and_comm]
  exact ann_periodCompact _ _ h.pos

lemma out_drift (hx : Ev (x ∈ r.near)) : ordinary.Drift ⊤ r.out x 1 1 :=
  h.near_periodCompact.drift h.echo_out h.reg_out hx

lemma back_drift (hx : Ev (x ∈ r.backSet)) : ordinary.Drift ⊤ r.back x 1 1 :=
  h.back_periodCompact.drift h.back_echo h.reg_back hx

lemma reg_Jback : COn ⊤ (jac r.back) r.backSet :=
  fun _ hy => jac_reg ((h.reg_back _ hy).lower le_top)

end Rim.Atlas

end

/-! ## Slow jets -/

variable {K : Scale} {n : ℕ} {x : ℋ (X 4)} {b : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transfer symbol across jet equality. -/
lemma sym_of_jeq {G : Gauge} {f g : ℋ (X 4 → E)} {k : ℕ∞} {s : ℋ ℝ}
    (h : G.Sym k f x 1 s) (he : Ev (JEq x k f g)) : G.Sym k g x 1 s :=
  ⟨.of_ev (he.mono fun e => e.right), fun w hw _ =>
    (h.bound w hw).congr (he.mono fun e => e.jets w hw)⟩

lemma sym_sub_pull {G : Gauge} {k : ℕ∞} {f g : ℋ TenF} {φ : ℋ (X 4 → X 4)} {s : ℋ ℝ}
    (hφ : ordinary.Drift ⊤ φ x 1 1)
    (hf : G.Sym k (f-g) (φ x) 1 s) :
    G.Sym k (pullTen φ f - pullTen φ g) x 1 s :=
  (hf.along_pull (.of_ordinary hφ) le_top).congr (Ev.all (.of_forall fun _ => by
    rw [Pi.sub_apply, pullTen_eq, pullTen_eq, pullTen_eq, Pi.sub_apply, map_sub]))

/-- Jet bound with no derivative costs and size `K^b`. -/
structure Slow (K : Scale) (b : ℝ) (n : ℕ) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) : Prop where
  reg : Ev (CAt n f x)
  bd (w : List (Fin 4)) : w.length ≤ n → K.Bd b (pds w f x)

namespace Slow

variable {f g : ℋ (X 4 → E)}

lemma sym (h : Slow K b n f x) : K.g.Sym n f x 1 (K.val^b) :=
  .of_one_cost (.of_ev h.reg) fun w hw _ => (h.bd w (by exact_mod_cast hw)).dom

lemma of_sym (h : K.g.Sym n f x 1 (K.val^b)) : Slow K b n f x :=
  ⟨h.uc.ev_nat, fun w hw => .of_dom (h.bound_one w (by exact_mod_cast hw))⟩

lemma val (h : Slow K b n f x) : K.Bd b (f x) := h.bd [] (Nat.zero_le _)

lemma mono (h : Slow K b n f x) {c : ℝ} (hle : b ≤ c) : Slow K c n f x :=
  ⟨h.reg, fun w hw => (h.bd w hw).mono hle⟩

lemma lower (h : Slow K b n f x) {m : ℕ} (hle : m ≤ n) : Slow K b m f x := by
  refine ⟨?_, fun w hw => h.bd w (hw.trans hle)⟩
  evt [h.reg] with hr
  exact hr.lower (by exact_mod_cast hle)

lemma jeq (h : Slow K b n f x) (he : Ev (JEq x n f g)) :
    Slow K b n g x := of_sym (sym_of_jeq h.sym he)

lemma congr (h : Slow K b n f x) (he : Ev (f =ᶠ[𝓝 x] g)) :
    Slow K b n g x := of_sym (h.sym.congr (he.mono fun e => e.symm))

private lemma pds_sub_ev (hf : Ev (CAt n f x)) (hg : Ev (CAt n g x))
    (w : List (Fin 4)) (hw : w.length ≤ n) :
    Ev (pds w (f-g) x = pds w f x - pds w g x) := by
  evt [hf, hg]
  have le : (w.length : ℕ∞) ≤ n := by exact_mod_cast hw
  exact pds_sub w (hf.lower le) (hg.lower le)

lemma sub_of (hf : Ev (CAt n f x)) (hg : Ev (CAt n g x))
    (hb : ∀ w : List (Fin 4), w.length ≤ n → K.Bd b (pds w f x - pds w g x)) :
    Slow K b n (f-g) x := by
  refine ⟨?_, fun w hw => (hb w hw).congr ?_⟩
  · evt [hf, hg]; exact hf.sub hg
  · exact (pds_sub_ev hf hg w hw).mono fun e => e.symm

lemma add (hf : Slow K b n f x) (hg : Slow K b n g x) :
    Slow K b n (f+g) x := of_sym (hf.sym.add hg.sym)

lemma sub_bd (hs : Slow K b n (f-g) x) (hf : Ev (CAt n f x)) (hg : Ev (CAt n g x))
    (w : List (Fin 4)) (hw : w.length ≤ n) :
    K.Bd b (pds w f x - pds w g x) :=
  (hs.bd w hw).congr (pds_sub_ev hf hg w hw)

lemma plus (hs : Slow K b n (f-g) x) (hg : Slow K b n g x) : Slow K b n f x :=
  (hs.add hg).congr (by evt []; exact .of_forall fun _ => sub_add_cancel _ _)

lemma of_poly (hr : Ev (CAt n f x))
    (hp : ∀ w : List (Fin 4), w.length ≤ n → K.Modt (pds w f x)) :
    ∃ b, Slow K b n f x := by
  have : Finite {w : List (Fin 4) // w.length ≤ n} := List.finite_length_le ..
  choose b hb using fun w : {w : List (Fin 4) // w.length ≤ n} => hp w.1 w.2
  obtain ⟨c, hc⟩ := (Set.finite_range b).bddAbove
  exact ⟨c, hr, fun w hw => (hb ⟨w, hw⟩).mono (hc (mem_range_self _))⟩

end Slow

end Surgery

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
