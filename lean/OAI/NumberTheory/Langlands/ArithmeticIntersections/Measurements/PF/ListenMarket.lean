module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Extension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Fund
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SafeListen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.AsymBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.SimpleDisk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Funding sensors from the asymptotic certificate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open Filter Wide
open scoped Topology

namespace Engine

variable {N I J W L : Type} [VerticalSystem] [Nontrivial N]
  [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W] [Fintype L]
  {B : Samples N} {R : Regulator B} [R.Law] (e : Engine R)
  (F : GField) (a : Apt N) {m : Model I J W} {y : I → L → F}

include e

omit [R.Law] in
private lemma asym
    (hy : ∀ i l, IsIntegral ℤ (y i l)) (hm : m.Valid) {t : ℝ} (ht : 0 < t) :
    ∃ c, ∀ r : Account, R.Asym r Set.univ (fun _ => listen B a (includeY F y) m t 0)
      (listen B a (includeY F y) m (r.t * t) 0) c := by
  let o : Quote I L F := {
    toDisk := Disk.simple y (fun _ => (Finset.univ : Finset J)) 0
    A := m.A
    b := 0
    d := 0 }
  have ho E γ : o.Valid m y E γ :=
    ⟨Disk.simple_valid hm (by simp [Model.Live]) _, fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  have hg : o.good = Set.univ := Set.eq_univ_iff_forall.mpr fun p =>
    (ho ∅ 0).disk.gauges.small p (.inr rfl)
  refine ⟨o.fee m, fun r => ?_⟩
  have hh := e.run F a hy hm r (ho _ (fun _ => r.t * t)) ht
    (fun _ _ => mul_nonneg r.pos.le ht.le)
    (by simp only [Account.rate,Finset.sum_const,nsmul_eq_mul]; ring)
  rw [hg] at hh
  refine hh.congr (fun δ => ?_) rfl
  have hl l : o.levy l = 0 := by simp [o,Quote.levy,Meters.favg]
  simp only [hl,show o.d = 0 from rfl,Pi.zero_apply,mul_zero]
  exact listen_mul_record hm ..

variable [TestAPI]

lemma dil
    (hy : ∀ i l, IsIntegral ℤ (y i l)) (hm : m.Valid) :
    R.Dil (fun t => listen B a (includeY F y) m t 0) where
  safe ht := listen_safe R hm a _ ht
  asym {t} ht := by
    obtain rfl | hp := ht.eq_or_lt
    · simpa only [mul_zero,zero_smul,Apt.site_zero,listen_zero,zero_mul] using!
        (R.dil_score a 0 (id : L → L) 0).asym (le_refl 0)
    exact e.asym F a hy hm hp
  blend {ι} _ w s v _ := by
    let := Fintype.ofFinite ι
    refine Samples.Blend.vert ?_ rfl
    refine B.blend_canvas w a (includeY F y) (u := fun i z => s i • m.w z)
      ?_ (fun i j => m.isDepth (s i) 0 j) (fun i => m.isDepth _ 0 i) ?_
    · intro z
      simp [Weight.bary,finsum_eq_sum_of_fintype,Finset.sum_smul,mul_smul]
    · intro i q
      simp [Weight.bary,finsum_eq_sum_of_fintype,Finset.sum_mul,mul_assoc]

lemma regular_listen
    (hy : ∀ i l, IsIntegral ℤ (y i l)) (hm : m.Valid)
    {t : ℝ} (ht : 0 < t)
    {v} (hv : ∀ i, m.h i + v i / t < 0) :
    R.Regular (listen B a (includeY F y) m t v) := by
  let z i := v i / t
  have hx : listen B a (includeY F y) (m.raise z) t 0 =
      listen B a (includeY F y) m t v := by
    funext p k
    have hz (x : ℝ) : t * (x/t) = x := by field_simp
    simp [listen,Model.raise_f,z,mul_add, hz]
    rfl
  rw [← hx]
  exact (e.dil F a hy (hm.raise hv)).regular ht.le

lemma compare
    (hy : ∀ i l, IsIntegral ℤ (y i l)) (hm : m.Valid)
    {E γ t} {o : Quote I L F} (ho : o.Valid m y E γ)
    (ht : 0 < t) (hγ : ∀ p ∈ E, 0 ≤ γ p) (hs : ∑ p ∈ E, γ p = E.card * t) :
    R.Compare E
      (fun δ => listen B a (includeY F y) m t (fun i => -δ * o.d i) *
        B.score 0 id (fun l => -δ * o.levy l))
      (B.mix fun p => listen B a (includeY F y) m (γ p) 0)
      (o.fee m) where
  regular _ := by
    have h : ∀ᶠ δ in 𝓝[≥] (0 : ℝ), ∀ i, m.h i + -δ * o.d i / t < 0 :=
      eventually_all.mpr fun i => (show Continuous (fun δ => m.h i + -δ * o.d i / t)
        by fun_prop).continuousWithinAt.eventually (gt_mem_nhds (by simpa using hm.h_neg i))
    filter_upwards [h] with δ hv
    apply (e.regular_listen F a hy hm ht hv).mul
    rw [← a.site_zero]
    exact R.regular_score a ..
  asym ha _ he :=
    (e.run F a hy hm (.standard ha) ho ht hγ (by simpa using hs) he).mono
      fun _ hδ w p hp => hδ w p (ho.disk.gauges.small p (.inl hp))

end Engine
variable {N : Type} {B : Samples N}

def Regulator.market (R : Regulator B) : Market B where
  Regular := R.Regular
  Dil := R.Dil
  Compare := R.Compare

lemma Engine.widen [VerticalSystem] [TestAPI] [Nontrivial N]
    {R : Regulator B} [R.Law] (e : Engine R) :
    R.market.Widen where
  dil {L} _ {r} hr := by
    have hs := R.dil_score r.apt 0 id r.s
    simp only [smul_zero,Apt.site_zero] at hs
    exact (((e.dil r.F r.apt hr.integral hr.model).mul hs).vert r.c).pull r.symbol
  compare {L} _ {r E t v d c} hr ht hv hd hc ε hε := by
    obtain ⟨o, ho, hc⟩ := hc.fund hr hd hε
    have h := e.compare r.F r.apt hr.integral hr.model ho ht hv.nonneg hv.scale
    have hs := R.compare_score r.apt E 0 (fun _ => 0) id (t • r.s) (fun _ => 0) v.s
      (by simp) (fun k => by simpa using hv.score k)
    simp only [Apt.site_zero,mul_zero,add_zero] at hs
    refine ⟨(-o.levy, -o.d), (((h.mul hs).vertAvg _ _ hv.center).pull r.symbol).mono
      (Eventually.of_forall fun δ => ?_) (fun _ _ => le_rfl) ?_⟩
    · simp only [Cluster.shiftAt,Cluster.readAt,mul_assoc]
      rw [← B.score_add,show (fun i => -δ * o.d i) = (δ • (-o.levy, -o.d)).2 from by
        funext; simp]
      congr 4
      funext; simp [add_comm]
    · have : r.pair d (-o.levy,-o.d) = - r.pair d (o.levy,o.d) := by
        simp [Cluster.pair,add_comm]
      rw [this]
      linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
