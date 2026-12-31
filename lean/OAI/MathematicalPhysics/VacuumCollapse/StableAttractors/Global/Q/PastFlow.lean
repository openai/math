module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityRound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Transport from the past endpoint

In the far region use compact time `p = (-u)^{-1/4}`. Assume:
* The angle flow ODE extends C¹ to p=0 with zero field.
* Section metric on the sphere tends to the unit round metric.

Then, labeling angles at p=0, the transported section metric is *exactly*
the unit round metric.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.PastFlow

set_option autoImplicit false

open Set Filter Topology
open Opt

@[expose] public section

def u (p : ℝ) := -(p^4)⁻¹
def rate (p : ℝ) : ℝ := if 0 < p then 4 / p^5 else 0

abbrev I := Ioo (0 : ℝ) 1
abbrev J := Ico (0 : ℝ) 1

abbrev sky (g : X 4 → Mat 4) : Sky := ⟨g, u, rate⟩

structure Asymptotic (g : X 4 → Mat 4) : Prop where
  spin {m} : m ≠ 0 → CAt 1 (Function.uncurry (sky g).spin) (0, m)
  pull {p : ℋ ℝ} {n v w : ℋ (X 3)} {m a b : X 3} :
    Cv p 0 → Ev (p ∈ I) → Cv n m → Cv v a → Cv w b →
    Ev (n ∈ shell 3 ∧ n ⬝ᵥ v = 0 ∧ n ⬝ᵥ w = 0) →
    Cv (sect ((sky g).point p n) (g ((sky g).point p n)) v w) (a ⬝ᵥ b)

end

variable {g : X 4 → Mat 4} {p : ℝ}

public lemma u_lt (h : p ∈ I) : u p < -1 :=
  neg_lt_neg ((one_lt_inv₀ (pow_pos h.1 4)).mpr (pow_lt_one₀ h.1.le h.2 (by decide)))

public lemma neg (h : p ∈ I) : u p < 0 := (u_lt h).trans (by norm_num)

public lemma clock (h : p ∈ I) : CAt 1 u p :=
  ((contDiffAt_id.pow _).inv (pow_ne_zero _ h.1.ne')).neg

lemma deriv (h : p ∈ I) : HasDerivAt u (rate p) p := by
  have hp := h.1.ne'
  apply (((hasDerivAt_id' p).pow 4).inv (pow_ne_zero _ hp)).neg.congr_deriv
  rw [rate, ite_eq_left h.1]
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma covers {t : ℝ} (h : t < -1) : ∃ p ∈ I, u p = t := by
  have ht : 1 < -t := lt_neg.mp h
  have ht0 := zero_lt_one.trans ht
  have lt : (-t)⁻¹ < 1 := (inv_lt_one₀ ht0).mpr ht
  have sq : Real.sqrt (-t)⁻¹ < 1 := by simpa using Real.sqrt_lt_sqrt (by positivity) lt
  refine ⟨Real.sqrt (Real.sqrt (-t)⁻¹), ⟨by positivity, ?_⟩, ?_⟩
  · simpa using Real.sqrt_lt_sqrt (by positivity) sq
  rw [u, show 4 = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), inv_inv, neg_neg]

lemma start : 0 ∈ J := ⟨le_rfl, zero_lt_one⟩

public abbrev Here (g : X 4 → Mat 4) : Prop :=
  ∀ ⦃x : X 4⦄, x 0 = 0 → ret x < -1 → (sky g).Here 1 x

lemma time_zero {n : X 3} : (sky g).point p n 0 = 0 := by
  change u p * 0 = 0
  exact mul_zero _

lemma time {n} (hp : p ∈ I) (hn : n ∈ shell 3) :
    ret ((sky g).point p n) = u p := ret_projectBasic (neg hp) hn

lemma ok (a : Asymptotic g) (h : Here g) : (sky g).OK 1 I J where
  high := le_rfl
  interval := ordConnected_Ioo
  larger := ordConnected_Ico
  sub := Ioo_subset_Ico_self
  neg := fun _ hp => neg hp
  clock := fun _ hp => clock hp
  rate := by
    intro p hp
    have hr : CAt 1 (fun q : ℝ => 4 / q^5) p := by
      unfold CAt
      fun_prop (disch := exact pow_ne_zero _ hp.1.ne')
    exact hr.congr <| (lt_mem_nhds hp.1).mono fun _ hy => ite_eq_left hy
  deriv := fun _ hp => deriv hp
  here := fun _ hp _ hn => h time_zero ((time hp hn).trans_lt (u_lt hp))
  extra := by
    intro p hp np
    obtain lt|eq := hp.1.lt_or_eq
    · exact (np ⟨lt, hp.2⟩).elim
    subst p
    exact ⟨ite_eq_right (lt_irrefl _), fun _ => a.spin⟩

open StableAttractors renaming ne_zero_of_mem_shell → ne0

local notation "S" => sky g

lemma bij (h : (S).OK 1 I J) (hp : p ∈ I) :
    BijOn ((S).cut 0 p) (shell 3) {x | x 0 = 0 ∧ ret x = u p} := by
  have rev {s t} (hs : s ∈ J) (ht : t ∈ J) : LeftInvOn ((S).turn t s) ((S).turn s t) (shell 3) :=
    fun _ hm => (h.inverse hs ht (ne0 hm)).trans (ang_of_mem hm)
  have turn : BijOn ((S).turn 0 p) (shell 3) (shell 3) := ⟨
    fun _ hm => h.unit start (h.sub hp) (ne0 hm), (rev start (h.sub hp)).injOn,
    fun n hn => ⟨_, h.unit (h.sub hp) start (ne0 hn), rev (h.sub hp) start hn⟩⟩
  have rev : LeftInvOn dir ((S).point p) (shell 3) := fun _ hn => dir_projectBasic (neg hp) hn
  refine BijOn.comp (g := (S).point p)
    ⟨fun _ hn => ⟨time_zero, time hp hn⟩, rev.injOn, ?_⟩ turn
  intro x hx
  have neg := hx.2.trans_lt (neg hp)
  have e := projectBasic_self neg
  rw [uncY, hx.1, zero_div, hx.2] at e
  exact ⟨_, len_dir neg, e⟩

public theorem round (a : Asymptotic g) (here : Here g) : RoundCuts g := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := covers ht
  have h := ok a here
  refine ⟨_, bij h hp, fun m hm => ⟨h.cut_reg start hp (ne0 hm), ?_⟩⟩
  intro v w hv hw
  change (S).pair 0 p m v w = _

  -- Move to infinitesimal positive time q.
  have ev : ∀ᶠ q in 𝓝[>] (0 : ℝ), q ∈ I := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨q, hq, i⟩ := exists_follows ev.frequently
  have cq : Cv q 0 := hq.mono_right nhdsWithin_le_nhds

  have joint := h.joint start start (ne0 hm)
  have cm : Cv ((S).turn 0 q m) ((S).turn 0 0 m) :=
    cq.post (f := fun r => (S).turn 0 r m)
      (joint.continuousAt.comp (f := fun r => (r, m))
        (continuousAt_id.prodMk_nhds continuousAt_const))

  have dj : CAt 0 (fun r => fderiv ℝ ((S).turn 0 r) m) 0 :=
    joint.fderiv (g := fun _ => m) contDiffAt_const (by simp)
  have cv (v) (hv : m ⬝ᵥ v = 0) : Cv (fderiv ℝ ((S).turn 0 q) m v) v := by
    have c := cq.post (dj.clm_apply (CAt.const v)).continuousAt
    rw [Sky.turn_self, fderiv_ang_of_mem hm, tanPart_of_dot hv] at c
    exact c

  have c := a.pull cq i cm (cv v hv) (cv w hw) (i.mono fun j =>
    ⟨h.unit start (h.sub j) (ne0 hm), h.tangent start j (ne0 hm) v, h.tangent start j (ne0 hm) w⟩)
  refine tendsto_nhds_unique cv_const (c.congr_ev (i.mono fun j => ?_))
  exact (h.pair_sect start j (ne0 hm) v w).symm.trans (h.preserve start j hp (ne0 hm) v w)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.PastFlow
