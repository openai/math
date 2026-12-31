module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Basics

/-!
# Positive weight: numerical certificate

Uses one very long prime axis. Depths are chosen to gain A on the band and on matching axis in plateau case, paying
small opposite-axis fee. Uses probe with stop y near S, or triangle transfer for deep tapers.
Transfers in both orientations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

namespace Warm

open Filter MeasureTheory
open scoped Topology

/-- Parameter choices. K for guaranteed revenue margin in Win; A is the better rate
for each relative position. B² charge per unit length. -/
structure Kit (P : Type) where
  K : ℝ
  A : ℝ
  G : ℝ
  B : ℝ
  s : Scale
  p : P

variable {P : Type} (i : Input P)

namespace Kit
variable (k : Kit P)

def D := 1 / (i.len k.p * k.s.L * k.s.t^2)

/-- Parameters: first choose K<A<G<B all close to one. Then narrow width and
taper fraction, both ε. T=32. L very long, then p huge (D tiny). -/
structure Good : Prop where
  hw : 0 < i.w
  hK : 1 < k.K
  hA : k.K < k.A
  hG : k.A < k.G
  hB : k.G < k.B
  htop : k.B < 3/2
  hs : k.s.Good i.J
  ht : k.s.T = 32
  ready : k.s.Ready i 1 (2*k.B^2) k.K
  band : k.K * ((1 + k.s.B 1) * i.stretch k.s.Δ) ≤ k.A
  axis : k.K ≤ k.A - (k.A + 4) * (88*k.s.φ) - k.s.Δ
  charge : k.G^2 ≤ k.B^2 * (1-k.s.Δ)
  gap : k.A * Real.exp k.s.Δ + k.s.Δ ≤ k.G
  w : Real.exp (-(i.w * k.s.X)) ≤ k.s.Δ / 1024
  long : 4 < i.len k.p / k.s.X
  tiny : (32 * k.s.S 2) * (k.A * (32 * k.D i)) ≤ k.s.Δ

def cap (x : ℝ) := 1 + k.A / (32*(1-k.s.Δ)*k.s.S x)

def temp : Temp := ⟨1,32*k.D i⟩

def layout : Layout i Side Side where
  s := k.s
  primes := {k.p}
  band j := ⟨j, 1, 2, 1, k.cap⟩
  axis j := ⟨j, fun _ => k.temp i⟩

def demand (b : Bool) : Demand := ⟨k.A, if b then k.A else -4, -k.s.Δ, k.B^2⟩

def region : Bool → Set ℝ
  | true => Set.Ico 1 2 ∩ k.s.core
  | false => Set.Ico 1 2 \ k.s.core

def clip (j : Side) (b : Bool) : Clip Side Side :=
  ⟨.plus j b j j j.swap, k.region b, k.demand b⟩

def run : Run P Side Side (Side × Bool) :=
  ⟨fun _ => 1, fun _ x => k.clip x.1 x.2⟩

end Kit

theorem exists_kit (hi : i.Good) (hw : 0 < i.w) : ∃ k : Kit P, k.Good i := by
  have e : Tendsto (fun x : ℝ => 2*x^2) (𝓝[>] 1) (𝓝 2) := by
    have hc : Continuous (fun x : ℝ => 2*x^2) := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨B,hcost,hB,htop⟩ := ((e.eventually (gt_mem_nhds hi.two_lt)).and
    (Ioo_mem_nhdsGT (show (1:ℝ) < 3/2 by norm_num))).exists
  obtain ⟨G,hG0,hG⟩ := exists_between hB
  obtain ⟨A,hA0,hA⟩ := exists_between hG0
  obtain ⟨K,hK0,hK⟩ := exists_between hA0
  let l := 𝓝[>] (0 : ℝ)
  have h : Tendsto (fun x=>x) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have e₁ : Tendsto (fun x => K * ((1:ℝ)*i.stretch x)) l (𝓝 K) := by
    simpa using (hi.stretch_lim.const_mul K)
  have e₂ : Tendsto (fun x => A - (A+4)*(88*x)-x) l (𝓝 A) := by
    simpa using (((h.const_mul 88).const_mul (A+4)).const_sub A).sub h
  have e₃ : Tendsto (fun x => B^2*(1-x)) l (𝓝 (B^2)) := by
    simpa using (h.const_sub 1).const_mul (B^2)
  have e₄ : Tendsto (fun x => A * Real.exp x + x) l (𝓝 A) := by
    simpa using (h.rexp.const_mul A).add h
  obtain ⟨d,stretch,axis,charge,gap,width⟩ := ((e₁.eventually (gt_mem_nhds hK)).and
    ((e₂.eventually (lt_mem_nhds hK)).and
    ((e₃.eventually (lt_mem_nhds (show G^2 < B^2 by gcongr))).and
    ((e₄.eventually (gt_mem_nhds hA)).and
      (Ioo_mem_nhdsGT (show (0:ℝ)<1/10 by norm_num)))))).exists
  let s := Scale.seq i.J 32 d d
  have ready : ∀ᶠ n : ℕ in atTop, (s n).Ready i 1 (2*B^2) K :=
    Scale.ready_eventually hi (by norm_num) width.1 hK0 <|
      hcost.trans_le (le_mul_of_one_le_left hi.rank_pos.le hK0.le)
  have hx : Tendsto (fun n => (s n).X) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop width.1
  have hbt : Tendsto (fun n => 1+(s n).B 1) atTop (𝓝 1) := by
    simpa [Scale.B, Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hx).const_add 1
  have e₅ := (hbt.mul_const (i.stretch d) |>.const_mul K).eventually (gt_mem_nhds stretch)
  have e₆ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop hw)).eventually
    (gt_mem_nhds (div_pos width.1 (by norm_num : (0:ℝ) < 1024)))
  obtain ⟨n,ready,band,ex,hn⟩ := (ready.and (e₅.and (e₆.and (eventually_gt_atTop 0)))).exists
  have hs : (s n).Good i.J :=
    Scale.good_seq hi.J_pos (by norm_num) width ⟨width.1,width.2.trans (by norm_num)⟩ hn
  have dlim : Tendsto (fun u : ℝ => 1/(u*(s n).L*(s n).t^2)) atTop (𝓝 0) :=
    (((tendsto_id.atTop_mul_const hs.L_pos).atTop_mul_const (pow_pos hs.t_pos 2)).const_div_atTop 1)
  have e₇ := ((dlim.const_mul 32).const_mul A).const_mul (32*(s n).S 2)
  simp only [mul_zero] at e₇
  have e₈ := (tendsto_id.atTop_div_const hs.X_pos).eventually (eventually_gt_atTop 4)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (e₈.and (e₇.eventually (gt_mem_nhds width.1)))
  obtain ⟨p,hp⟩ := hi.unbounded u
  obtain ⟨long,tiny⟩ := hu _ hp
  exact ⟨⟨K,A,G,B,s n,p⟩,hw,hK0,hK,hA,hG,htop,hs,rfl,ready,band.le,axis.le,charge.le,
    gap.le,ex.le,long,tiny.le⟩

namespace Kit.Good
variable {i} {k : Kit P} (h : k.Good i)
include h

lemma D_pos (hi : i.Good) : 0 < k.D i :=
  div_pos one_pos (mul_pos (mul_pos (hi.len_pos _) h.hs.L_pos) (pow_pos h.hs.t_pos _))

lemma A_bounds : k.A ∈ Set.Ioo 1 (3/2) :=
  ⟨h.hK.trans h.hA,h.hG.trans (h.hB.trans h.htop)⟩

lemma half : 1/2 < 1-k.s.Δ := by linarith only [h.hs.width.2]

lemma cap_bounds {x} (hx : 1 ≤ x) : k.cap x ∈ Set.Icc 1 2 := by
  have hs := h.hs.one_le_S (by linarith only [hx] : 0 ≤ x)
  have hg : k.A < 32*(1-k.s.Δ)*k.s.S x :=
    lt_of_lt_of_le (by linarith only [h.A_bounds.2, h.half])
      (le_mul_of_one_le_right (by linarith only [h.half]) hs)
  have hp := lt_trans (by linarith only [h.A_bounds.1] : 0 < k.A) hg
  simp only [cap, Set.mem_Icc]
  constructor
  · linarith [div_pos (one_pos.trans h.A_bounds.1) hp]
  · linarith [(div_lt_one hp).mpr hg]

lemma layout_good (hi : i.Good) : (k.layout i).Good := by
  refine ⟨h.hs, ?_, ?_, ?_, h.ready.small, ?_⟩
  · intro _
    refine ⟨le_refl 1, by change (1:ℝ)<2; norm_num, k.s.align_one, ?_, one_pos, ?_⟩
    · change k.s.align 2
      exact_mod_cast k.s.align_nat 2
    · intro x hx
      exact ⟨one_pos.trans_le (h.cap_bounds hx.1).1,(h.cap_bounds hx.1).2⟩
  · exact fun _ _ _ => ⟨(show (1:ℝ) ∈ Set.Ioc 0 2 by constructor <;> norm_num),
      mul_pos (by norm_num) (h.D_pos hi)⟩
  · exact fun hz => False.elim (h.hw.ne' hz)
  · refine ⟨.low, rfl, h.ready.seed.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right h.hs.t_pos.le (h.cap_bounds le_rfl).1) (k.s.S_pos 1).le)
      (half_pos h.hs.width.1).le

lemma axisCap (hi : i.Good) (j : Side) : (k.layout i).axisCap j k.p = 1 := by
  change i.len k.p * k.s.t * (32*k.D i) = 1
  have ht := h.hs.t_pos
  have hl := h.hs.L_pos
  have hp := hi.len_pos k.p
  rw [D]
  field_simp
  rw [Scale.t,h.ht]
  field_simp

end Kit.Good
end Warm
namespace Warm

private theorem stop (S τ a d : ℝ) (b : Bool)
    (hd : d ∈ Set.Ioo 0 (1/10)) (hS : 1 ≤ S) (ht : 0 ≤ τ) (ha : 0 ≤ a)
    (hi : 32*((1-d)*S)*(τ-1) ≤ a * Real.exp d)
    (lo : b → a ≤ 32*((1-d)*S)*(τ-1)) :
    ∃ y ∈ Set.Ico (1/8) S,
      (if b then a else -4) ≤ 32*y*(τ-1) ∧
      32*y*(τ-1) ≤ a*Real.exp d ∧
      (y=(1-d)*S ∨ 32*y*(τ-1) = -4) := by
  have hy : (1-d)*S ∈ Set.Ico (1/8) S := by
    constructor <;> nlinarith [hd.1,hd.2]
  by_cases hb : (if b then a else -4) ≤ 32*((1-d)*S)*(τ-1)
  · exact ⟨_, hy, hb, hi, Or.inl rfl⟩
  by_cases hc : b
  · exact False.elim (hb <| by simpa [hc] using lo hc)
  rw [ite_eq_right hc] at hb ⊢
  have ht' : 0 < 1 - τ := by
    by_contra! h
    apply hb
    exact le_trans (by norm_num)
      (mul_nonneg (by linarith only [hy.1]) (by linarith only [h]))
  let y := (1/8)/(1-τ)
  have e : 32*y*(τ-1) = -4 := by unfold y; field_simp; ring
  have eh : -4 ≤ a*Real.exp d := le_trans (by norm_num) (mul_nonneg ha (Real.exp_pos _).le)
  refine ⟨y, ⟨?_, lt_trans ?_ hy.2⟩, e.ge, e.le.trans eh, Or.inr e⟩
  · exact (le_div_iff₀ ht').mpr <| by linarith only [ht]
  · exact (div_lt_iff₀ ht').mpr <| by linarith only [hb]

private theorem slope (D d A : ℝ) (t : Temp) (y : ℝ)
    (dd : 0 < D) (hA : 1 < A) (hd : d ∈ Set.Ioo 0 (1/10)) (hy : 1/8 ≤ y)
    (ht : t.τ ∈ Set.Icc 0 2)
    (hw : A * (32*D) ≤ d*t.W) :
    ∃ N ∈ Set.Ioc 0 3, y * t.W * (N - t.τ) = D * A ∧
      y * (32*D) * (N - 1) ∈
        Set.Icc (D * (32*y*(t.τ-1))) (D * (32*y*(t.τ-1)+d)) := by
  have a := one_pos.trans hA
  have w : 0 < t.W :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hw) hd.1.le
  have yp : 0 < y := by linarith only [hy]
  let N := t.τ + (D*A)/(y*t.W)
  have nt : 0 < N-t.τ := by unfold N; rw [add_sub_cancel_left]; positivity
  have e : y*t.W*(N-t.τ)=D*A := by unfold N; field_simp; ring
  have g : 32*y*(N-t.τ) ≤ d := by
    apply le_of_mul_le_mul_right _ w
    linarith only [hw,e]
  refine ⟨N, ⟨by linarith only [ht.1, nt], ?_⟩, e, ?_, ?_⟩
  · nlinarith only [ht.2, nt, hd.2, g,
      mul_le_mul_of_nonneg_right hy nt.le]
  · have h : 0 ≤ D*(32*y*(N-t.τ)) := by positivity
    linarith only [h]
  · linarith only [mul_le_mul_of_nonneg_left g dd.le]

private theorem relay_bounds (a : Temp) (D d y N : ℝ)
    (dd : 0 < D) (hd : d ∈ Set.Ioo 0 (1/10)) (hy : 1/8 ≤ y) (hn : N ∈ Set.Ioc 0 3)
    (hw : 32*D ≤ a.W) :
    (1/16 * relay a ⟨1,32*D⟩ * ((16-d/32)-N)) / (1-(1/16)/y) ∈
      Set.Icc (4*D) (64*D) := by
  have g : 0 < 32*D := by positivity
  have r := le_relay a ⟨1,32*D⟩ g hw le_rfl
  have r' : relay a ⟨1,32*D⟩ ≤ 32*D := relay_le a ⟨1,32*D⟩ (g.trans_le hw) g
  have yp : 0 < y := by linarith only [hy]
  have d₁ : 0 < (1/16)/y := by positivity
  have d₂ : (1/16)/y ≤ 1/2 := (div_le_iff₀ yp).mpr (by linarith only [hy])
  generalize (1/16)/y = v at *
  have z : 0 < 1-v := by linarith only [d₂]
  constructor
  · rw [le_div_iff₀ z]
    calc
      _ ≤ 4*D := mul_le_of_le_one_right (by positivity) (by linarith only [d₁])
      _ = (1/16)*(32*D/2)*4 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left r (by norm_num))
        (by linarith only [hn.2, hd.2]) (by norm_num) (by linarith only [r,g])
  · rw [div_le_iff₀ z]
    calc
      _ ≤ (1/16)*(32*D)*16 := mul_le_mul (mul_le_mul_of_nonneg_left r' (by norm_num))
        (by linarith only [hd.1, hn.1]) (by linarith only [hn.2, hd.2]) (by positivity)
      _ = (64*D)*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [d₂]) (by positivity)

private theorem pay (D S W d B G : ℝ)
    (hd : d < 1) (charge : G^2 ≤ B^2*(1-d))
    (h : 1 ≤ 32*S*W) :
    (D*G)^2 ≤ D * B^2 * ((1-d)*S) * W * (32*D) := by
  calc
    _ = D^2 * G^2 := mul_pow ..
    _ ≤ D^2 * (B^2*(1-d)) := by gcongr
    _ ≤ D^2 * (B^2*(1-d)) * (32*S*W) := le_mul_of_one_le_right
      (by have := sub_pos.mpr hd; positivity) h
    _ = _ := by ring

private theorem tune (D d S A G B e : ℝ) (t : Temp) (b : Bool)
    (dd : 0 < D) (hd : d ∈ Set.Ioo 0 (1/10)) (ha : 1 < A) (hag : A < G) (hg : G < 3/2)
    (gap : A*Real.exp d + d ≤ G) (charge : G^2 ≤ B^2*(1-d))
    (hS : 1 ≤ S) (ht : t.τ ∈ Set.Icc 0 2) (hw : A * (32*D) ≤ d*t.W)
    (target : 1 ≤ 32*S*t.W) (he : e ≤ d/1024)
    (hi : 32*((1-d)*S)*(t.τ-1) ≤ A * Real.exp d)
    (lo : b → A ≤ 32*((1-d)*S)*(t.τ-1)) :
    ∃ s y M N g,
      PlusAt ⟨A, if b then A else -4, -d, B^2⟩ D e S t ⟨1,32*D⟩ ⟨1,32*D⟩ s y M N g := by
  obtain ⟨y,hy,yes,yhi,either⟩ := stop S t.τ A d b hd hS ht.1 (one_pos.trans ha).le hi lo
  obtain ⟨N,hn,pa,pc₁,pc₂⟩ := slope D d A t y dd ha hd hy.1 ht hw
  have w : 32*D ≤ t.W :=
    le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right (by linarith only [ha,hd.2]) (by positivity)).trans hw) hd.1
  let r := (1/16 * relay t ⟨1,32*D⟩ * ((16-d/32)-N)) / (1-(1/16)/y)
  have hr : r ∈ Set.Icc (4*D) (64*D) := relay_bounds t D d y N dd hd hy.1 hn w
  refine ⟨1/16,y,16-d/32,N,D*G, by norm_num, by linarith only [hy.1], hy.2,
    hn.1, by linarith only [hd.2], pa.ge, (mul_le_mul_of_nonneg_left yes dd.le).trans pc₁,
    ?_, mul_nonneg dd.le (one_pos.trans (ha.trans hag)).le,
    pa.le.trans (mul_le_mul_of_nonneg_left hag.le dd.le), ?_, ?_, ?_⟩
  · dsimp; exact (by ring : D * -d = _).le
  · exact le_trans (by nlinarith only [dd,hg]) hr.1
  · dsimp
    change e*r ≤ _
    calc
      _ ≤ (d/1024)*(64*D) := mul_le_mul he hr.2
        (by linarith only [hr.1,dd]) (by linarith only [hd.1])
      _ = _ := by ring
  · rcases either with rfl | h
    · exact Or.inl ⟨pc₂.trans (mul_le_mul_of_nonneg_left
        ((add_le_add_left yhi _).trans gap) dd.le),
        pay D S _ d B G (by linarith only [hd.2]) charge target⟩
    · rw [h] at pc₂
      exact Or.inr ⟨pc₂.trans (by nlinarith only [hd.2,hg,dd]), sq_nonneg _⟩

namespace Kit.Good
variable {P : Type} {i : Input P} {k : Kit P} (h : k.Good i)
include h

private theorem cap_range {x x₀ : ℝ} (gap : (x-x₀)*k.s.X ∈ Set.Icc 0 k.s.Δ) :
    32*((1-k.s.Δ)*k.s.S x) * (k.cap x₀ - 1) ∈ Set.Icc k.A (k.A*Real.exp k.s.Δ) := by
  have e : k.s.S x = Real.exp ((x-x₀)*k.s.X) * k.s.S x₀ := by
    unfold Scale.S
    rw [← Real.exp_add]
    ring_nf
  have g : 32*((1-k.s.Δ)*k.s.S x) * (k.cap x₀ - 1) =
      k.A * Real.exp ((x-x₀)*k.s.X) := by
    rw [e,Kit.cap,add_sub_cancel_left]
    have w := k.s.S_pos x₀
    have nd : 0 < 1-k.s.Δ := by linarith only [h.half]
    field_simp
  rw [g]
  have a0 := (one_pos.trans h.A_bounds.1).le
  exact ⟨le_mul_of_one_le_right a0 (Real.one_le_exp_iff.mpr gap.1),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr gap.2) a0⟩

theorem funded (hi : i.Good) (j : Side) (b : Bool) :
    (k.clip j b).move.Funded (k.layout i) k.p (k.demand b) (k.D i) := by
  refine ⟨h.hw,rfl,rfl,rfl,?_⟩
  intro x t vt
  have hx : x ∈ Set.Icc 1 2 := vt.span
  obtain ⟨x₀,hx₀,gap,τ,bτ⟩ := vt.thermal
  have ca := h.cap_range gap
  have target : 1 ≤ 32*k.s.S x*t.W := by rw [← h.ht]; exact vt.weights.1
  have sx := k.s.S_pos x
  refine tune (k.D i) k.s.Δ (k.s.S x) k.A k.G k.B (Real.exp (-(i.w * (x*k.s.X)))) t b
    (h.D_pos hi) h.hs.width h.A_bounds.1 h.hG (h.hB.trans h.htop)
    h.gap h.charge (h.hs.one_le_S (zero_le_one.trans hx.1))
    ⟨τ.1, τ.2.trans (h.cap_bounds hx₀.1).2⟩ ?_ target ?_ ?_ ?_
  · apply le_of_mul_le_mul_left _ (show 0 < 32*k.s.S x by positivity)
    calc
      _ ≤ k.s.Δ := by
        apply le_trans _ h.tiny
        gcongr
        · have := h.D_pos hi; have := one_pos.trans h.A_bounds.1
          positivity
        · exact h.hs.S_mono.monotone hx.2
      _ ≤ k.s.Δ*(32*k.s.S x*t.W) := le_mul_of_one_le_right h.hs.width.1.le target
      _ = _ := by ring
  · exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left h.hs.X_pos.le hx.1) h.hw.le))).trans h.w
  · have nd : 0 < 1-k.s.Δ := by linarith only [h.half]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right τ.2 _) (show 0 ≤ 32*((1-k.s.Δ)*k.s.S x)
      by positivity)).trans ca.2
  · intro hb
    rw [bτ hb]
    exact ca.1

end Kit.Good
open MeasureTheory
variable {P : Type} {i : Input P}

namespace Kit

variable (k : Kit P)

lemma region_measurable (b : Bool) : MeasurableSet (k.region b) := by
  cases b
  · exact measurableSet_Ico.diff k.s.measurableSet_core
  · exact measurableSet_Ico.inter k.s.measurableSet_core

lemma region_sub (b : Bool) : k.region b ⊆ Set.Ico 1 2 := by
  cases b <;> exact fun _ hx => hx.1

lemma region_unique {b c : Bool} {x} (hx : x ∈ k.region b) (hx' : x ∈ k.region c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact False.elim (hx.2 hx'.2)
  · exact False.elim (hx'.2 hx.2)
  · rfl

lemma region_add : volume.real (k.region true) + volume.real (k.region false) = 1 := by
  rw [region,region,measureReal_inter_add_sdiff k.s.measurableSet_core
    (show volume (Set.Ico (1:ℝ) 2) ≠ ⊤ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
  rw [Real.volume_real_Ico]
  norm_num

lemma run_charge (i : Input P) : k.run.charge (k.layout i) = 2*k.B^2 := by
  simp only [Run.charge, run, layout, Finset.sum_singleton, one_mul,
    Fintype.sum_prod_type, Clip.charge, Clip.length, clip, demand,
    Fintype.sum_bool, Side.sum]
  rw [← mul_add,k.region_add]
  ring

lemma run_band (i : Input P) (j : Side) {x : ℝ} (hx : x ∈ Set.Ico 1 2) :
    k.run.band (k.layout i) j x = k.A := by
  classical
  simp only [Run.band, run, layout, Finset.sum_singleton, one_mul, Fintype.sum_prod_type,
    Clip.band, Clip.part, clip, demand, Fintype.sum_bool, Side.sum, region, Clip.same]
  cases j <;> by_cases h : x ∈ k.s.core <;> simp [hx,h]

lemma run_axis (j : Side) (p : P) :
    k.run.axis j p = k.A - (k.A+4)*volume.real (k.region false) - k.s.Δ := by
  have e : volume.real (k.region true) = 1-volume.real (k.region false) := by
    linarith only [k.region_add]
  cases j <;> simp [Run.axis, run, Fintype.sum_prod_type, Clip.axis, Clip.length, clip,
    demand, Side.sum, Side.swap, e] <;> ring

namespace Good
variable {k} (h : k.Good i)
include h

lemma run (hi : i.Good) : k.run.Good (k.layout i) 1 := by
  refine ⟨one_pos, fun _ _ => one_pos, ?_, ?_⟩
  · rintro p hp ⟨j,b⟩
    have ep : p = k.p := Finset.mem_singleton.mp hp
    subst p
    refine ⟨k.region_measurable b, fun x hx => ?_, fun _ => ?_⟩
    · exact ⟨k.region_sub _ hx, by rintro rfl; exact hx.2⟩
    · rw [Layout.D,one_mul]; exact h.funded hi j b
  · rintro p hp ⟨j,b⟩ x hx ⟨l,c⟩ y hy
    have ep : p = k.p := Finset.mem_singleton.mp hp
    subst p
    have xx := k.region_sub b hx
    have yy := k.region_sub c hy
    constructor
    · refine lt_of_le_of_lt ?_ h.long
      change |j.pitch x - l.pitch y| ≤ 4
      cases j <;> cases l <;> simp only [Side.pitch, id_eq, abs_le] <;>
        constructor <;> linarith only [xx.1, xx.2, yy.1, yy.2]
    · intro eq
      change j.pitch x = l.pitch y at eq
      have jl : j = l := by
        cases j <;> cases l
        · rfl
        · change -x = y at eq; linarith only [eq,xx.1,yy.1]
        · change x = -y at eq; linarith only [eq,xx.1,yy.1]
        · rfl
      subst l
      have : x = y := by cases j <;> simpa only [Side.pitch,id_eq,neg_inj] using eq
      subst y
      rw [k.region_unique (b:=b) (c:=c) hx hy]

theorem win (hi : i.Good) : Win (k.layout i) := by
  refine ⟨h.layout_good hi, 1, 2*k.B^2, k.K, one_pos, h.ready.margin,
    h.ready.charge, (Earn.run (h.run hi)).relax (k.run_charge i).le ?_ ?_⟩
  · intro j x hx
    rw [k.run_band i j hx]
    rw [Layout.bandCap]
    simpa only [layout,mul_one] using h.band
  · intro j p hp
    have ep : p = k.p := Finset.mem_singleton.mp hp
    subst p
    rw [k.run_axis,h.axisCap hi, mul_one]
    refine h.axis.trans ?_
    gcongr
    · linarith only [h.A_bounds.1]
    · refine Scale.volume_le h.hs (f:=id) (fun _ _ => le_rfl) ?_
      exact fun x hx => ⟨⟨hx.1.1,hx.1.2.le.trans (by norm_num)⟩,hx.2⟩

end Good
end Kit

theorem certificate (hi : i.Good) (hw : 0 < i.w) :
    ∃ g : Layout i Side Side, Win g := by
  obtain ⟨k,h⟩ := exists_kit i hi hw
  exact ⟨_,h.win hi⟩

end Warm

end OAI.NumberTheory.Langlands.BlochKato.Test
