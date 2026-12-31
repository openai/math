module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream.Dry
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! # AX for vanishing-energy limits -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

namespace Stream

variable (S : Stream q ι) [∀ i, CutOK (L i)] [U.CI] [CutOK M]
variable {A B : Type} [Fintype A] [Fintype B]
variable (x : Probes ι A) (y : Probes ι B)

/-- Lifting an allowed-charged limit packet to pre-limit packets. -/
structure Lift (P : Packet M (A × B)) (p : ∀ i, Packet (L i) (A × B)) : Prop where
  reach : ∀ᶠ i in U.f, ((S.c i).packet S.κ (S.e i) x y).Reach
    (fun u r => (S.c i).reg u ∧ x.Allowed y r) (p i)
  e : Tendsto (fun i => s i * (p i).e) U.f (𝓝 P.e)
  m (u) : Got q S.c S.rest u →
    Tendsto (fun i => s i • (p i).m (u i)) U.f (𝓝 (P.m (q u)))
  band (t : ℝ) : 0 ≤ t →
    ∃ J : CutTilt (∀ i, L i), (J.refMap q).Uses S.rest.reg ∧
      P.a + t • P.b = S.rest.d (x.test + t • y.test) + (J.refMap q).bonus ∧
      ∀ i, (p i).a + t • (p i).b = (S.c i).d (x.test + t • y.test) + (atCharge J i).bonus

theorem lift_zero {g : Form (Test ι)} (h : Tendsto (fun i => s i * S.e i x.test y.test) U.f
    (𝓝 (g x.test y.test))) :
    S.Lift x y (S.rest.packet S.κ g x y) (fun i => (S.c i).packet S.κ (S.e i) x y) where
  reach := Eventually.of_forall (fun _ => .refl)
  e := h
  m u hu :=
    (hu.tendsto _).prodMk_nhds <| (hu.tendsto _).prodMk_nhds <|
      tendsto_pi_nhds.mpr (fun k => hu.tendsto _)
  band t _ := by
    refine ⟨[],by simp, ?_, fun i => ?_⟩ <;>
      funext z <;>
      simp [atCharge,Chart.d_add,Chart.d_smul] <;> rfl

variable {P : Packet M (A × B)} {p : ∀ i, Packet (L i) (A × B)}

open scoped NNReal

theorem lift_one (h : S.Lift x y P p)
    {a} (ha : Got q S.c S.rest a) {r} (hr : x.Allowed y r) :
    S.Lift x y (P.one (q a) r) (fun i => (p i).one (a i) r) where
  reach := h.reach.mp (ha.regular.mono (fun _ hi h => h.one ⟨hi,hr⟩))
  e := by
    have c : Continuous (Lor.pair r) := by
      unfold Lor.pair; fun_prop
    have j := (c.tendsto _).comp (h.m a ha)
    simp only [Function.comp_def,Lor.pair_smul] at j
    refine ((h.e.add j).add ((q.tendsto_rk a).mul_const (Lor.Q r))).congr ?_
    intro i
    simp [Packet.one,Packet.dot,mul_add,mul_assoc]
  m u hu := by
    have j := q.tendsto_rk (u ⊓ a)
    rw [show q (u ⊓ a) = q u ⊓ q a by simp] at j
    refine ((h.m u hu).add (j.smul (tendsto_const_nhds (x := r)))).congr ?_
    intro i
    simp [Packet.one,smul_add,smul_smul]
  band t ht := by
    let w : ℝ≥0 := ⟨r.1+t*r.2.1, add_nonneg hr.causal.1 (mul_nonneg ht hr.causal.2.1)⟩
    have ww : (w:ℝ) = r.1+t*r.2.1 := rfl
    obtain ⟨J,hj,post,pre⟩ := h.band t ht
    refine ⟨(w,a)::J, by simpa [ha.reg], ?_, fun i => ?_⟩
    · funext z
      have e := congrFun post z
      simp [Packet.a,Packet.b,Packet.one,ww] at e ⊢
      linarith only [e]
    · funext z
      have e := congrFun (pre i) z
      simp [Packet.a,Packet.b,Packet.one,ww,atCharge] at e ⊢
      linarith only [e]

variable (dry : ∀ X ∈ tests ι, S.Dry X)
include dry

theorem lift_rect (h : S.Lift x y P p) : P.Rect S.rest.reg := by
  have r (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun i => s i * billRaw (S.c i).reg ((p i).a + t • (p i).b))
        U.f (𝓝 (billRaw S.rest.reg (P.a + t • P.b))) := by
    obtain ⟨J,hj,post,pre⟩ := h.band t ht
    have c := tests_cone ι
    have hz := c.add x.mem (c.smul ht y.mem)
    simp_rw [post,pre]
    exact S.dry_convergence hz (dry _ hz) J hj
  have z := r 0 le_rfl
  simp only [zero_smul, add_zero] at z
  intro t ht
  apply le_of_tendsto_of_tendsto (z.add (h.e.const_mul (2*t))) (r t ht.le)
  filter_upwards [h.reach] with i hi
  obtain ⟨_,_,a,g,u,e⟩ := hi.exists_charge
  rw [e]
  have v := (S.ax i).rect x y a g (fun j => (u j).1) (fun j => (u j).2) t ht
  unfold billRaw
  linarith only [mul_le_mul_of_nonneg_left v (S.scale i).le]

variable {g : Form (Test ι)}
variable (converges : ∀ X Y, Tendsto (fun i => s i * S.e i X Y) U.f (𝓝 (g X Y)))
include converges

omit dry in
theorem lift_reach (h : (S.rest.packet S.κ g x y).Reach
    (fun u r => S.rest.reg u ∧ x.Allowed y r) P) : ∃ p, S.Lift x y P p := by
  induction h with
  | refl => exact ⟨_,S.lift_zero x y (converges ..)⟩
  | one _ k ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨a,rfl,ha⟩ := S.recover k.1
    exact ⟨_,S.lift_one x y h ha k.2⟩

public theorem dry_ax : AX S.rest S.κ g where
  coeff := by
    obtain ⟨i⟩ := U.f.nonempty_of_neBot
    exact (S.ax i).coeff
  sym X Y := by
    apply tendsto_nhds_unique (converges (sym X) Y)
    exact (converges X Y).congr (fun i => by rw [(S.ax i).sym])
  finite X hx := by simp [S.rest_zero hx (dry X hx)]
  rect x y := by
    intro K _ a r ha hr
    obtain ⟨p,h⟩ := S.lift_reach x y converges
      (Packet.Reach.refl.charge (u := a) (r := r) (fun i => ⟨ha i,hr i⟩))
    exact S.lift_rect x y dry h

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
