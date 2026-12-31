module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Exposure
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Negative
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma

/-!
# Full motion reading; horizontal alignment

Each spot gives a return germ at exactly the specified offset. Use
it to read a single compact element whose projections give precisely
the readings of all straight Lie motions. By the matching test for
that germ, through sufficiently short fixed apertures, high and low
match with that precise compact shift. Hence also through the varying
aperture at the spot (by monotonicity along dyadic shortening).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter ArithmeticIntersections Arith FundamentalCurve
open scoped Topology

namespace Camera.Spot

variable {B : Base} {c : Camera}

variable (T : Tower B)

def compass (q : PPoint B.P) := T.sample.h q.1 q.2

variable [BandKit] (w : c.Spot B)

def angle := (w.germ.theta T.sample).2

theorem tendsto_compass : Tendsto (fun z => compass T z.2) w.f (𝓝 (w.angle T)) :=
  ((w.germ.tendsto_theta T.sample).comp w.tendsto_germ).snd_nhds

variable [LevelSourceAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

omit [BandKit] in
theorem measurable_compass : Measurable (compass T) :=
  measurable_sigma.mpr ((Tower.Level.full (T := T)).horizon.measurable_h)

theorem tendsto_lie (q : LieQuotient T.K) :
    Tendsto (fun z => (T.motion q).h z.2.1 z.2.2) w.f (𝓝 (q.proj (w.angle T))) := by
  have t := (w.germ.tendsto_theta (Tower.Level.lie (T := T) q).sample).comp w.tendsto_germ
  rw [← Tower.Level.theta] at t
  exact t.snd_nhds


open TimeGroup

/-- The reading of any straight Lie motion. The dummy readings at
exceptional primes can be supplied arbitrarily. -/
theorem tendsto_straight
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {m : PrimeMotion B.P G} (hm : m.IsLevel) {f} (hf : T.Proj m (TimeGroup.map f))
    (a : PPoint B.P → G) (ha : ∀ p, p ∈ m.retained → ∀ e, a ⟨p, e⟩ = m.h p e) :
    Tendsto (fun z => a z.2) w.f (𝓝 (f (w.angle T))) := by
  obtain ⟨q, u, hu, he⟩ := hf
  let v := compactPart u
  have hstraight : T.Straight m := ⟨_, q, u, hu, he⟩
  have ee : u = TimeGroup.map v :=
    (T.straight_motion q).transition_eq_map hstraight (T.isLevel q) hu
  rw [ee] at hu he
  have comp : v (q.proj (w.angle T)) = f (w.angle T) :=
    congrArg (fun r : T.Z →ₜ* TimeGroup G => (r (1, w.angle T)).2) he
  rw [← comp]
  have t : Tendsto (fun z => z.2.1) w.f cosparse := by
    intro s hs
    change ∀ᶠ z : Scene B in w.f, z.index.2.1 ∈ s
    simpa using w.tendsto_germ.eventually (w.germ.avoid_sparse (mem_cosparse.mp hs))
  refine ((v.continuous.tendsto _).comp (w.tendsto_lie T q)).congr' ?_
  filter_upwards [t.eventually hu.event, t.eventually hm.retained_mem] with z hu hz
  exact (congrArg Prod.snd (hu z.2.2)).trans (ha _ hz _).symm

end Camera.Spot

namespace Exposure

variable {B : Base} [B.R.NeutralTensor] {X : B.R.N}
  [(p : Nat.Primes) → (B.prime p).canSpec.Good] [EvalRank]

private theorem scaledGap_eq (k) (q : PPoint B.P) (x y : B.R.wires.pred X) :
    q.scaledGap
      (B.P.spDepth q.1 (aperture k) (B.R.ofN X) x)
      (B.P.spDepth q.1 (aperture k) (B.R.ofN X) y) =
      (rk x - pair x y k q) * aperture k := by
  let s := shoot k q
  rw [← s.r_sp x]
  change (s.raw (s.sp x) - s.raw (s.sp x ⊓ s.sp y)) / deltaPrime q.1 =
    (s.raw (s.sp x) / (aperture k * deltaPrime q.1) -
      s.raw (s.sp x ⊓ s.sp y) / (aperture k * deltaPrime q.1)) * aperture k
  rw [← sub_div, mul_comm (aperture k), ← div_div,
    div_mul_cancel₀ _ (aperture_pos k).ne']

private theorem pair_le (x y : B.R.wires.pred X) (k q) :
    pair x y k q ≤ rk x := by
  rw [← (shoot k q).r_sp]
  exact (shoot k q).mono inf_le_left

private theorem directed (γ : ReturnGerm B.P) (x y : ℝ → B.R.wires.pred X) (k) :
    Tendsto (fun i => (rk (x i.1) - pair (x i.1) (y i.1) k i.2) * aperture k) γ.filter
      (𝓝 (γ.directed (B.R.ofN X) (aperture k) x y)) := by
  simp only [ReturnGerm.directed, scaledGap_eq]
  apply γ.tendsto_lim_of_compact (K := Set.Icc 0 (B.R.wires.mass X * aperture k)) isCompact_Icc
  refine .of_forall fun i => ⟨mul_nonneg (sub_nonneg.mpr (pair_le ..)) (aperture_pos _).le, ?_⟩
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ (pair_mem ..).1).trans
    (B.R.wires.rk_le_mass _)) (aperture_pos _).le

private theorem directed_nonneg (γ : ReturnGerm B.P) (x y : ℝ → B.R.wires.pred X) (k) :
    0 ≤ γ.directed (B.R.ofN X) (aperture k) x y :=
  ge_of_tendsto' (directed γ x y k)
    (fun _ => mul_nonneg (sub_nonneg.mpr (pair_le ..)) (aperture_pos k).le)


variable {c : Camera} [BandKit]

private theorem rank_gap (w : c.Spot B) (x : B.R.wires.pred X) (y : ℝ → B.R.wires.pred X) {r}
    (h : Tendsto (fun z : Scene B => pair x (y z.n) z.1.k z.2) w.f (𝓝 r)) (k) :
    (rk x - r) * aperture k ≤ w.germ.distance (B.R.ofN X) (aperture k) (fun _ => x) y := by
  rw [ReturnGerm.distance]
  refine le_add_of_le_of_nonneg ?_ (directed_nonneg ..)
  refine le_of_tendsto_of_tendsto ((h.const_sub _).mul_const _)
    ((directed ..).comp w.tendsto_germ) ?_
  filter_upwards [(c.frame_k.comp w.fst).eventually (eventually_ge_atTop k)] with z hz
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pair_mono x (y (Scene.n z)) z.2 hz) _) (aperture_pos k).le

end Exposure

namespace Camera.Spot

open Exposure TimeGroup

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K] {X : B.R.N} [LevelSourceAPI]

private theorem matching (x : T.D.sub.sys.pred X) :
    T.sample.Matching (B.R.ofN X) (fun g => T.D.sub.incl (T.D.action.act g x)) := by
  let L := Tower.Level.full (T := T)
  let u := T.D.sub.incl x
  have e : (fun g => T.D.sub.incl (T.D.action.act g x)) =
      (fun g => (T.sample.act (B.R.ofN X) g u : B.R.wires.pred X)) :=
    funext fun g => (T.D.eval_incl g x).symm.trans (L.eval_eq_act _ u)
  rw [e]
  exact ((L.mem_iff_core u).mp (T.D.sub.incl_mem x)).family.matching


variable [(p : Nat.Primes) → (B.prime p).canSpec.Good] [EvalRank] {c : Camera} [BandKit]

theorem alignment (w : c.Spot B) (x : T.D.sub.sys.pred X) {r}
    (h : Tendsto (fun z : Scene B =>
      pair (T.D.sub.incl (T.D.action.act (1, w.angle T) x)) (c.early T.D z.n x) z.1.k z.2)
      w.f (𝓝 r)) :
    rk x ≤ r := by
  let g : T.Z := (1, w.angle T)
  have eq : g * (w.germ.theta T.sample)⁻¹ = tauBack c.s :=
    Prod.ext (by simp [g, ReturnGerm.theta, time]) (by simp [g, angle])
  have gap (k : ℕ) := rank_gap w (T.D.sub.incl (T.D.action.act g x))
    (fun n => T.D.sub.incl (T.D.action.act (tauBack (n + c.s)) x)) h k
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a, ha, m⟩ := matching x ε hε
  obtain ⟨k, hk⟩ : ∃ k, aperture k ≤ a * scale g := by
    have hp : 0 < a * scale g := mul_pos ha (scale_pos _)
    have t : Tendsto aperture atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
    exact (t.eventually (ge_mem_nhds hp)).exists
  have t := m g w.germ ((Tower.Level.full (T := T)).selected _) (aperture_pos k) hk
  simp only [eq, ← tauBack_add, add_comm c.s] at t
  have b := (gap k).trans t
  rw [mul_comm _ ε, T.D.sub.incl.rk_app, WireSys.Emb.rk_app] at b
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_right b (aperture_pos k))

end Camera.Spot

end OAI.ArithmeticGeometry.Langlands.Viaduct
