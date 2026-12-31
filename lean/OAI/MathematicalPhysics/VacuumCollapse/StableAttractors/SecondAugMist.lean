module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat

-- internal

/-!
# Off-ray actuators

Convenience API for using local equations near the source from an
augmented play. Quiet neighborhoods from actuator support hypotheses
and their consequences for frozen, nonlinear and linearized operators.
Doesn't need equation hypotheses. Key predicate: `Law.Mist` (actuators
invisible); key hypothesis factory: `Aug.Play.Settings.mist`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace ER
open Filter Topology

namespace Law

def Still (s : Law) (x : X 4) : Prop :=
  (∀ u, s.ia u x = 0) ∧ (∀ u, s.ilog u x = 0) ∧
  (∀ u, s.ic u x = 0) ∧ (∀ u, s.cap u x = 0)

/-- All feedbacks suppressed locally, uniformly over arbitrary inputs. -/
def Mist (s : Law) (x : X 4) := ∀ᶠ y in 𝓝 x, s.Still y

namespace Mist

variable {s : Law} {x : X 4} (h : s.Mist x)
include h

lemma ev : ∀ᶠ y in 𝓝 x, s.Mist y := Eventually.eventually_nhds h

lemma still : s.Still x := (show ∀ᶠ y in 𝓝 x, s.Still y from h).self_of_nhds

lemma ia (g) : s.ia g x = 0 := h.still.1 g
lemma ilog (g) : s.ilog g x = 0 := h.still.2.1 g
lemma ic (f) : s.ic f x = 0 := h.still.2.2.1 f
lemma cap (g) : s.cap g x = 0 := h.still.2.2.2 g

lemma pre_a (g) : (s.pre g).a x = s.base.a x := by simp [pre, h.ia]

lemma pre_grad (g) : grad4 (s.pre g).a x = grad4 s.base.a x :=
  funext fun i => pd_congr i (h.ev.mono fun _ v => v.pre_a g)

lemma pre_lam (g) : (s.pre g).lam x = s.base.lam x := by simp [pre, h.ilog]
lemma pre_f (g) : (s.pre g).f x = s.base.f x := by simp [pre, h.cap]

lemma a (g) : (s.freeze g).a x = s.base.a x := h.pre_a g
lemma grad (g) : grad4 (s.freeze g).a x = grad4 s.base.a x := h.pre_grad g
lemma lam (g) : (s.freeze g).lam x = s.base.lam x := h.pre_lam g
lemma f (g) : (s.freeze g).f x = s.base.f x := by simp [freeze, h.pre_f, h.ic]

lemma pre_data (g) : (s.pre g).data x = s.base.data x := by
  simp only [Frozen.data, h.pre_a, h.pre_grad, h.pre_lam, h.pre_f]

lemma data (g) : (s.freeze g).data x = s.base.data x := by
  simp only [Frozen.data, h.a, h.grad, h.lam, h.f]

lemma C (g) : s.C g x = s.base.C g x := by simp only [Law.C, Frozen.C, h.pre_a]

lemma stress (g) : s.stress g x = s.base.stress g x := by
  simp only [Law.stress, Frozen.stress, h.a, h.grad, h.lam, h.f]

lemma F (g) : s.F g x = s.base.F g x := by
  simp only [Law.F, Frozen.F, h.a, h.grad, h.lam, h.f]

lemma var_pre (g v) : (s.varPre g v).data x = (0 : Frozen).data x := by
  have hp : grad4 (s.ia v) x = grad4 (0 : Frozen).a x :=
    funext fun _ => pd_congr _ (h.ev.mono fun _ a => a.ia v)
  simp only [Frozen.data, varPre, h.ia, h.ilog, h.cap, hp, mul_zero]
  rfl

lemma var (g v) : (s.varFreeze g v).data x = (0 : Frozen).data x := by
  rw [← h.var_pre g v]
  simp only [Frozen.data, varFreeze, Pi.sub_apply, h.ic, sub_zero]
  rfl

lemma linC (g v) : s.linC g v x = s.base.linC g v x := by
  simp only [Law.linC, Frozen.linC, Frozen.varC, Frozen.input, h.pre_data, h.var_pre]

lemma linF (g v) : s.linF g v x = s.base.linF g v x := by
  simp only [Law.linF, Frozen.linF, Frozen.varF, Frozen.input, h.data, h.var]

lemma linStress (g v) : s.linStress g v x = s.base.linStress g v x := by
  simp only [Law.linStress, Frozen.linStress, Frozen.varStress, Frozen.input, h.data, h.var]

lemma cF (g v) : s.cF g v x = s.base.cF g v x := by
  have hp : grad4 (s.ic v) x = 0 := by
    funext i
    have he : s.ic v =ᶠ[𝓝 x] (fun _ => 0) := h.ev.mono fun _ z => z.ic _
    rw [grad4, pd_congr i he]
    simp [pd]
  have e : (s.freeze g).div g (s.ic v) x = 0 := by
    funext i
    simp [Frozen.div, Raw.div, h.ic, hp, unpack]
  rw [Law.cF, e, smul_zero, sub_zero, Frozen.cF, Frozen.cF]
  simp only [Frozen.input, h.data]

lemma xF (g v) : s.xF g v x = s.base.xF g v x := by
  have e : Raw.mv (invTen (g x)) (Raw.b (0 : Aux ℝ)) = 0 := by
    funext i; simp [Raw.mv, Raw.b]
  rw [Law.xF, h.ia, e, smul_zero, add_zero, Frozen.xF, Frozen.xF]
  simp only [Frozen.input, h.data]

end Mist
end Law

variable {s : Settings} {k : ℕ∞} {W : Set (X 4)} {d : ℝ} {x : X 4}

lemma Settings.Channels.mist (h : s.Channels k W d) (ns : s.scale = [])
    (hx : x ∉ W) : s.law.Mist x := /-impl-/ by
  filter_upwards [response_quiet hx (h.aux_act_supp ns),
    response_quiet hx (fun _ ha => (h.constraint _ ha).actSupp),
    response_quiet hx (fun _ ha => (h.cap _ ha).actSupp)] with y hi hc hk
  refine ⟨hi, fun u => ?_, hc, hk⟩
  simp [law, ns, response]

/-- Transfer mist to the repetition: locally only finitely many blocks matter. -/
lemma Settings.mist_repeated {t L : ℝ}
    (h : ∀ n : ℤ, s.law.Mist (x + X.cons (-(n * L)) 0)) :
    (s.repeated t L).Mist x := by
  let a (y : X 4) := (y 0 - t) / L
  let f (n : ℤ) (y : X 4) := y + X.cons (-(n * L)) 0
  have ca : Continuous a := by unfold a; fun_prop
  have hi n : ∀ᶠ y in 𝓝 x, s.law.Still (f n y) :=
    (show Continuous (f n) from continuous_id.add continuous_const).continuousAt.eventually (h n)
  obtain ⟨u, hu⟩ := exists_lt (a x)
  obtain ⟨v, hv⟩ := exists_gt (a x)
  let A := Set.Icc ⌊u⌋ ⌊v⌋
  have he : ∀ᶠ y in 𝓝 x, ∀ n ∈ A, s.law.Still (f n y) :=
    (eventually_all_finite (Set.finite_Icc ..)).mpr fun n _ => hi n
  filter_upwards [he, ca.continuousAt (Icc_mem_nhds hu hv)] with y hs hy
  have ok := hs ⌊a y⌋ ⟨Int.floor_mono hy.1, Int.floor_mono hy.2⟩
  exact ⟨fun _ => ok.1 _, fun _ => rfl, fun _ => ok.2.2.1 _, fun _ => ok.2.2.2 _⟩

lemma Settings.Channels.mist_repeated {t L : ℝ} (h : s.Channels k W d)
    (ns : s.scale = []) (hx : ∀ n : ℤ, x + X.cons (n * L) 0 ∉ W) :
    (s.repeated t L).Mist x :=
  Settings.mist_repeated (fun n => h.mist ns (by simpa using hx (-n)))

end ER
end

namespace Aug.Play

variable {c : Source.Config} {p : Play c}

/-- The repeated feedbacks turn off near the source ray. -/
theorem Settings.mist (h : p.Settings)
    (hp : Function.Periodic p.slots p.L) (t : ℝ) :
    p.law.Mist (p.ray t) := by
  obtain ⟨_, _, hc⟩ := h.channels
  apply hc.mist_repeated h.noScale
  intro n
  have e : p.pose (t + n * p.L) = p.pose t := by
    rw [pose, pose, ← zsmul_eq_mul, (hp.zsmul n) t]
  have tim (x) : p.phi x 0 = x 0 := by simp [phi, Source.chart]
  have ey : p.ray (t + n * p.L) = p.ray t + X.cons (n * p.L) 0 := by
    simp only [ray, phi, Source.chart, X.cons_zero, X.tail_cons, e]
    rw [← X.cons_add, add_zero]
  rw [← ey]
  rintro ⟨h1, h2⟩
  obtain ⟨x, hx, eq⟩ := interior_subset h1
  refine h2 ⟨_, ?_, rfl⟩
  have ht : x 0 ∈ p.block := hx.2
  rwa [← tim x, eq, ray, tim, X.cons_zero] at ht

end Aug.Play

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
