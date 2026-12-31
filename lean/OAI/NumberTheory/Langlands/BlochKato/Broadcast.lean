module

public import OAI.NumberTheory.Langlands.BlochKato.Radar.Deposit
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Source
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Voice
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Wash
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
import OAI.NumberTheory.Langlands.BlochKato.Pickup.ReadLaw
import OAI.NumberTheory.Langlands.BlochKato.Float
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Fund

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup ArithmeticIntersections.Packet
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-!
## Hilbert rail

Ordinary spectral coordinate plus lottery-weighted sum
of phase L² spaces of curves for each prime.
-/

section

namespace Generator

open WithLp

abbrev Meter (B : Surface G) (D : Fan) (L : Lottery) :=
  WithLp 2 (B.score.Space ×
    PiLp 2 (fun _ : L => PiLp 2 (fun p : D.primes => Lp (Curve D.mesh) 2 (legMeasure G p))))

variable {D : Fan} {L : Lottery}

@[expose]
def pack (a : B.score.Space) (f : L → (p : D.primes) → Lp (Curve D.mesh) 2 (legMeasure G p)) :
    Meter B D L :=
  toLp 2 (a,toLp 2 fun i => Real.sqrt (L.w i) • toLp 2 (f i))

@[instance_reducible, expose]
def rail (B : Surface G) (D : Fan) (L : Lottery) : Engine.Rail G D L where
  H := Meter B D L
  test v := pack (B.score.vec v.f) fun i p => wrap₂ _ (v.curve i p)

lemma inner_pack (a b : B.score.Space) (f g) :
    ⟪(pack a f : Meter B D L),pack b g⟫ = ⟪a,b⟫ + L.avg fun i => ∑ p, ⟪f i p,g i p⟫ := by
  rw [prod_inner_apply]
  congr 1 -- fst defeq
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pack,ofLp_toLp]
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    Real.mul_self_sqrt (L.nonneg i),PiLp.inner_apply]

lemma norm_pack_sq (a : B.score.Space) (f) :
    ‖(pack a f : Meter B D L)‖^2 = ‖a‖^2 + L.avg fun i => ∑ p, ‖f i p‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_pack]

lemma sub_pack (a b : B.score.Space) (f g) :
    (pack a f : Meter B D L) - pack b g = pack (a-b) (fun i p => f i p - g i p) := by
  apply ofLp_injective _
  refine Prod.ext rfl (ofLp_injective _ (funext fun i => ?_))
  exact (smul_sub _ _ _).symm

variable {A : Lab finiteKit} {t : Tilts G D L A} {v : Pickup G D L}

private lemma curvature_repr {m : Mesh} (x : Curve m) :
    ∑ j, x.curv j • Curve.tent j = x := by
  apply Curve.linearEquiv.injective
  rw [map_sum]
  simp_rw [map_smul]
  funext i
  rw [Finset.sum_apply]
  change ∑ j, x.curv j • (if i = j then (1:ℝ) else 0) = x.curv i
  simp

private lemma curve_mem (hv : v.Valid B t) (i p) :
    MemLp (v.curve i p) 2 (legMeasure G p) := by
  have e : v.curve i p = fun z => ∑ j, ((v.curve i p z).curv j • Curve.tent j) :=
    funext fun _ => (curvature_repr _).symm
  rw [e]
  exact memLp_finsetSum _ fun j _ => (hv.weight i p j).smul (memLp_const (p := 2) (Curve.tent j))

lemma test_norm (hv : v.Valid B t) :
    ‖(rail B D L).test v‖ ^ 2 = v.charge B := by
  erw [norm_pack_sq]
  unfold Pickup.charge
  refine congrArg (_ + ·) (L.avg_congr fun i => Finset.sum_congr rfl fun p _ => ?_)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wrap₂_ae (curve_mem hv i p)] with z hz
  rw [hz]
  rfl

lemma inner_test (hv : v.Valid B t)
    (a : B.score.Space)
    {f : L → (p : D.primes) → PhasePair G p → Curve D.mesh}
    {d : L → (p : D.primes) → D.mesh.Index → PhasePair G p → ℝ}
    (hf : ∀ i p, MemLp (f i p) 2 (legMeasure G p))
    (hd : ∀ i p j, Integrable (d i p j) (legMeasure G p))
    (e : ∀ i p, ∀ᵐ z ∂legMeasure G p, z ∈ (t i p).active →
      ∀ j : D.mesh.Index, (f i p z).eval j = d i p j z) :
    ⟪pack a (fun i p => wrap₂ _ (f i p)),(rail B D L).test v⟫ =
      ⟪a,B.score.vec v.f⟫ + v.read d := by
  erw [inner_pack]
  unfold Pickup.read
  refine congrArg (_ + ·) (L.avg_congr fun i => Finset.sum_congr rfl fun p _ => ?_)
  rw [real_inner_comm,L2.inner_def,← integral_finsetSum _ (fun j _ =>
    int_mul_top (hd i p j) (hv.weight i p j))]
  refine integral_congr_ae ?_
  filter_upwards [wrap₂_ae (curve_mem hv i p), wrap₂_ae (hf i p),e i p] with z hz h k
  rw [hz,h,← Curve.pair_eq_inner]
  by_cases ha : z ∈ (t i p).active
  · exact Finset.sum_congr rfl fun j _ => by rw [k ha,mul_comm]
  · simp [hv.supported i p z ha, Curve.pair]

end Generator
end

/-!
## Broadcasting a slate energy

A channel is a single-prime set of ray readings in a test: as
scalar voices (unmasked), and producing a deposit once switched on
over the active set.
A spectral band and any collection of broadcasting channels together
give a slate Hilbert-rail field with readings against all pickups.
-/

section

namespace Generator

structure Channel (F : Fam B.D) (m : Mesh) (p : Nat.Primes) where
  cut : m.Index → F.Generic → PhasePair G p → ℝ
  pt : m.Index → Score2 F.Generic → PhasePair G p → ℝ
  fee : ℝ

namespace Channel

variable {m : Mesh} {p : Nat.Primes} (u : Channel F m p)

@[expose]
def curve (x : F.Generic) (z : PhasePair G p) : Curve m := Curve.valueEquiv.symm fun j => u.cut j x z

@[expose]
def live (t : Set (PhasePair G p)) (x : F.Generic) := t.indicator (u.curve x)

structure OnAir (R : Radar F) (M : F.Model) (t : Set (PhasePair G p)) : Prop where
  voice (j) : F.Voice (legMeasure G p) (u.cut j) (u.pt j)
  deposit : R.Deposit M p (u.live t) u.fee

end Channel

variable {A : Lab finiteKit} {D : Fan} {L : Lottery}

private lemma stress_pack (a : F.Generic → B.score.Space)
    (f : L → (p : D.primes) → F.Generic → Lp (Curve D.mesh) 2 (legMeasure G p))
    {n : ℕ} (C : FlagChain F.Generic n) :
    Radar.stress C (fun x => (pack (a x) (fun i p => f i p x) : Meter B D L)) =
      L.avg fun i => Radar.stress C a + ∑ p, Radar.stress C (f i p) := by
  simp only [Radar.stress,sub_pack,norm_pack_sq,add_div,Finset.sum_add_distrib,L.avg_add,
    L.avg_const,← L.avg_div,Finset.sum_div,← L.avg_sum]
  refine congrArg (_ + ·) (L.avg_congr fun i => Finset.sum_comm)

@[expose]
def fees (u : L → (p : D.primes) → Channel F D.mesh p) :=
  L.avg fun i => ∑ p, (u i p).fee

private def showAt (t : Tilts G D L A) (u : L → (p : D.primes) → Channel F D.mesh p)
    (i : L) (p : D.primes) x :=
  wrap₂ (legMeasure G p.val) ((u i p).live (t i p).active x)

variable [F.Sound] [Fam.AxisAPI] [Fam.RRAPI]

section

variable {R : Radar F} (r : R.Valid)
  (good : ∀ p ∈ D.primes, p ∈ B.good)
  {t : Tilts G D L A} {u : L → (p : D.primes) → Channel F D.mesh p}
include r good

omit [Fam.AxisAPI] in
private lemma cost_le (i : L) {M : F.Model} (hm : M.Tame)
    (h : ∀ p, (u i p).OnAir R M (t i p).active)
    {a : F.Generic → B.score.Space} (e : ∀ {x}, F.Regular x → M.spectral x = a x)
    {n} (C : FlagChain F.Generic n) (hc : ∀ j, F.Regular (C.cut j)) :
    M.chi.toReal - (∑ p, (u i p).fee) / 2 +
      (Radar.stress C a + ∑ p, Radar.stress C (showAt t u i p)) / 2 ≤
        ∑ j, M.fund (C.lo j) (C.hi j) := by
  have b : ∑ p, Radar.stress C (showAt t u i p) ≤ _ :=
    Finset.sum_le_sum fun p _ => (h p).deposit.stress_le C hc
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at b
  have c := r.defect_cost hm C hc D.primes good
  rw [← Finset.sum_attach] at c
  have sp : ∑ j, M.fund (C.lo j) (C.hi j) =
      (∑ j, (M.chiOn (C.lo j) (C.hi j)).toReal) + Radar.stress C a / 2 := by
    rw [Radar.stress,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e (show F.Regular (C.lo j) from hc _), ← e (show F.Regular (C.hi j) from hc _)]
    rfl
  rw [sp]
  rw [Finset.attach_eq_univ] at c
  linarith

end

variable [Slate.API]
  {Λ : Bool → Lottery} {t : Tilts G D (Slate.keys Λ) A}
  {u : Slate.keys Λ → (p : D.primes) → Channel F D.mesh p}
  {R : Radar F}

/-- Channels + spectral band give a slate-energy broadcast. -/
theorem broadcast (r : R.Valid) (dense : DenseRange B.score.vec)
    (good : ∀ p ∈ D.primes, p ∈ B.good)
    {S : Slate F Λ} (hs : S.Decoupled) (hm : ∀ i, (S.model i).Tame)
    (h : ∀ i p, (u i p).OnAir R (S.model i) (t i p).active)
    {a : F.Generic → B.score.Space} (e : ∀ i {x}, F.Regular x → (S.model i).spectral x = a x)
    (ha : F.Response a (F.lift a)) :
    ∃ d : F.Generic → Meter B D (Slate.keys Λ),
      S.Pullback d (S.chi - fees u / 2) ∧
      ∀ v : Pickup G D (Slate.keys Λ), v.Valid B t →
      ∀ x ∈ F.free.pair.dom,
        ⟪F.lift d x,(rail B D _).test v⟫ = ⟪F.lift a x,B.score.vec v.f⟫ +
          v.read (fun i p j => (u i p).pt j x) := by
  let d y : Meter B D (Slate.keys Λ) := pack (a y) (fun i p => showAt t u i p y)
  have recs : S.Records d (S.chi - fees u / 2) := by
    refine ⟨_,fun i => Fam.Model.reserve_fund r.affine dense (hm i).adm,
      fun _ C hc => ?_⟩
    change _ + Radar.stress C d / 2 ≤ _
    unfold d
    rw [stress_pack,Slate.chi,fees,← Lottery.avg_div,← Lottery.avg_div,
      ← Lottery.avg_sub,← Lottery.avg_add]
    exact Lottery.avg_le _ (fun i => cost_le r good i (hm i) (h i) (e i) C hc)
  refine ⟨d,recs.pull hs,fun v hv => ?_⟩
  have resp : F.Response (fun x => v.read (fun i p j => (u i p).cut j x))
      (fun x => v.read (fun i p j => (u i p).pt j x)) :=
    Fam.Response.sum fun i _ =>
      (Fam.Response.sum fun p _ => Fam.Response.sum fun j _ =>
        ((h i p).voice j).response (hv.weight i p j)).scale _
  apply Fam.Response.unique _ ((ha.inner_const _).add resp) F.trialFacts
  refine ((recs.pull hs).response.inner_const _).congr (fun hx => ?_)
  refine inner_test hv _ (fun i p => (h i p).deposit.mem hx)
    (fun i p j => ((h i p).voice j).pre hx)
    (fun i p => .of_forall fun z hz j => ?_)
  rw [Channel.live,Set.indicator_of_mem hz,Channel.curve,Curve.eval_valueEquiv_symm]

end Generator
end

/-!
## Capture task

Single-prime ray recovery hypothesis to construct stage rails.
-/

section

variable [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit
open Generator

variable {p : Nat.Primes} {m : Mesh}

structure Captures (w : Place A) (t : Bend G m p A) (s : Script B.D A)
    (M : ℕ → F.Model) (u : ℕ → Channel F m p) : Prop where
  air (n) : (u n).OnAir K.radar (M n) t.active
  fee : Tendsto (fun n => (u n).fee) atTop (𝓝 t.bill)
  recovery {x} (hx : x ∈ (K.free A).dom) (j : m.Index) :
    ∃ g, Integrable g (legMeasure G p) ∧
      ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ z ∂legMeasure G p,
        |(u n).pt j (K.draw w x) z -
          (K.dark p j x z + K.engine.leak s t x j z)| ≤ ε * g z

@[expose]
def Broadcasting (K : Kit F) : Prop :=
  ∀ {A : Lab finiteKit} {w : Place A} {J : K.Job A}, J.Valid w → J.Exact w →
    ∀ {p}, p ∈ B.good → ∀ {m} {C : Script.Chart B A}, C.Good →
      ∀ {t : Bend G m p A}, t.Valid K.X.rate C.script →
        ∀ z, ∃ u, K.Captures w t C.script (fun n => (J n).cast C z) u

end Kit
end

end OAI.NumberTheory.Langlands.BlochKato
