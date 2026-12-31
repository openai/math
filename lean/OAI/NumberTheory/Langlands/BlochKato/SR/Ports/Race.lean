module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Champ
public import OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Pressure.Steep
import OAI.Optimization.Langlands.Ekeland
import OAI.NumberTheory.Langlands.Concave.MoreauTime
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Choosing near-optimal surveys: Ekeland step

We use near-optimization over all of
* x (ground state)
* L ≥ 0 (translation)
* u ≥ 0 (negative log of proximal time).

A Lipschitz ramp preserving the sharp bound will force L > 0.
The witness with cost O(n) allows depth u of order kn as long
as k was chosen sufficiently large.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Ports

open Optimization.Langlands

open Set Filter

variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
variable {G : Ground} {p : Ports ι G} {K π : ℝ}
variable (P : p.Pressure K π)

abbrev Half := Ici (0:ℝ)
abbrev Trip (G : Ground) := (G.X × Half × Half)

def objective (B : ℝ) (z : Trip G) : ℝ :=
  P.total B z.2.2 z.2.1 z.1

lemma tripY (z w : Trip G) : dist z.1 w.1 ≤ dist z w := le_max_left _ _

lemma tripL (z w : Trip G) : |(z.2.1:ℝ) - w.2.1| ≤ dist z w :=
  (le_max_left (dist z.2.1 w.2.1) _).trans (le_max_right _ (dist z.2 w.2))

lemma tripU (z w : Trip G) : |(z.2.2:ℝ) - w.2.2| ≤ dist z w :=
  (le_max_right _ (dist z.2.2 w.2.2)).trans (le_max_right _ (dist z.2 w.2))

lemma trip_dist (x y : G.X) (L M u v : Half) :
    dist (x,L,u) (y,M,v) ≤ dist y x + |(M:ℝ)-L| + |(v:ℝ)-u| := by
  rw [dist_comm]
  change max (dist y x) (max |(M:ℝ)-L| |(v:ℝ)-u|) ≤ _
  have hx : 0 ≤ dist y x := dist_nonneg
  have hL := abs_nonneg ((M:ℝ)-L)
  have hv := abs_nonneg ((v:ℝ)-u)
  apply max_le (by linarith)
  apply max_le <;> linarith

lemma continuous_objective (hK : 0 ≤ K) (B : ℝ) :
    Continuous (objective P B) := by
  unfold objective Pressure.total
  refine Continuous.add ?_ ?_
  · unfold mean
    apply continuous_avg
    let a (i : Trip G × ℝ) := i.2 + 2 * (i.1.2.1:ℝ)
    have ha : Continuous a := by unfold a; fun_prop
    have hx : Continuous (fun i : Trip G × ℝ => i.1.1) := by fun_prop
    have ht : Continuous (fun i : Trip G × ℝ => Real.exp (-i.1.2.2)) := by fun_prop
    exact continuous_iff_continuousAt.mpr fun i =>
      (p.D.d.h.tendsto_M (Real.exp_pos _) (ht.tendsto i)
        (p.tendsto_ax (hx.tendsto i) (ha.tendsto i) tendsto_const_nhds)).add
      (p.D.d.v.tendsto_M (Real.exp_pos _) (ht.tendsto i)
        (p.tendsto_ax (hx.tendsto i) tendsto_const_nhds (ha.tendsto i)))
  · apply LipschitzWith.continuous (K := ⟨2*K, by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have h := P.lip w.1 z.1 (L := w.2.1) (M := z.2.1) w.2.1.property z.2.1.property
    rw [Real.dist_eq]
    change _ ≤ 2*K * dist z w
    linear_combination h + K * (tripY z w + tripL z w)

variable {B C D k ε : ℝ}

/-- Height of ramp large enough to deter the boundary. -/
def ramp (K C : ℝ) : ℝ := 16 * (C + K * (C+1) + 4)

/-- Seeds climb to nearly optimal points addressed well away from
the boundary. `G.o` for movement, cost measured in Dn. -/
lemma climb (f : Trip G → ℝ) (cont : Continuous f)
    (he : 0 < ε) (he' : ε ≤ 1)
    (n : ℝ) (hn : 0 < n) (hd : 1 ≤ D)
    (kbig : 20*D ≤ ε^2 * k)
    (z : Trip G)
    (hz : (z.2.2:ℝ) = k*n/2)
    (seed : D*n*3/4 + dist z.1 G.o + z.2.1 ≤ f z)
    (roof : ∀ (w : Trip G) (a : ℝ), n ≤ a ∨ (w.2.1:ℝ) ≤ a →
      f w ≤ D*n/4 + D*a + ε/4 * (dist w.1 G.o + w.2.1)) :
    ∃ w : Trip G,
      n/2 ≤ (w.2.1:ℝ) ∧ n ≤ (w.2.2:ℝ) ∧
      |f w| + w.2.1 + dist w.1 G.o ≤ ε * w.2.2 ∧
      ∀ y, f y ≤ f w + ε * dist w y := by
  have dpos : 0 < D := zero_lt_one.trans_le hd
  let s (w : Trip G) := dist w.1 G.o + w.2.1
  have s0 (w) : 0 ≤ s w := add_nonneg dist_nonneg w.2.1.property
  have lower (w) (hw : f z + ε * dist z w ≤ f w) :
      D*n*3/4 + ε/2 * s w ≤ f w := by
    have h : s w ≤ s z + 2*dist z w := by
      have a := dist_triangle w.1 z.1 G.o
      rw [dist_comm w.1 z.1] at a
      unfold s
      linear_combination a + tripY z w + (abs_le.mp (tripL z w)).1
    have h' : ε/2 * s z ≤ s z :=
      mul_le_of_le_one_left (s0 _) (by linarith only [he'])
    unfold s at *
    linear_combination seed + hw + ε/2 * h + h'
  have hb (w) (hw : f z + ε * dist z w ≤ f w) :
      f w ≤ D*n*7/4 := by
    have h := lower w hw
    unfold s at h
    linear_combination h + 2 * roof w n (.inl le_rfl)
  let : CompleteSpace Half := isClosed_Ici.completeSpace_coe
  obtain ⟨w, hw, opt⟩ := ekeland cont.upperSemicontinuous he z ⟨_, hb⟩
  have h := lower w hw
  have b := hb w hw
  have sw := s0 w
  have fw : 0 ≤ f w := (by positivity : 0 ≤ D*n*3/4+ε/2*s w).trans h
  have dz : ε * dist z w ≤ D*n := by
    have sz := s0 z
    unfold s at sz
    linear_combination sz + seed + hw + b
  have dn := mul_pos dpos hn
  have hu : 9*(D*n) ≤ ε^2 * w.2.2 := by
    have a := (abs_le.mp (tripU z w)).2
    rw [hz] at a
    have ed := mul_le_of_le_one_left dn.le he'
    linear_combination ε^2*a + ε*dz + n/2*kbig + ed
  refine ⟨w, ?_, ?_, ?_, opt⟩
  · apply le_of_mul_le_mul_left _ dpos
    unfold s at h sw
    linear_combination roof w _ (.inr le_rfl) + h + ε/4*sw
  · have a : n ≤ 9*(D*n) := by linear_combination n*hd + 8*dn.le
    exact (a.trans hu).trans (mul_le_of_le_one_left w.2.2.property
      (by simpa only [one_pow] using pow_le_pow_left₀ he.le he' 2))
  · rw [abs_of_nonneg fw]
    apply le_of_mul_le_mul_left _ he
    have e := mul_le_of_le_one_left fw he'
    unfold s at h
    linear_combination hu + e + 3*b + 2*h + (21/4)*dn.le

omit [Nonempty ι] in
lemma change_est (hK : 0 ≤ K) (hd : 0 ≤ D) (n : ℝ) (hn : 0 ≤ n)
    (x : G.X) (L : ℝ) (hL : 0 ≤ L) :
    |(P.steep hK hd n).corr x L - (P.raw D n x L + D*n)| ≤ 2*(K+D) := by
  have a := P.close (n:=n) hK hd x hL
  have b := P.close (n:=n) hK hd G.o le_rfl
  rw [Pressure.raw, P.init, sub_zero, max_eq_left hn] at b
  simp only [Pressure.steep]
  rw [abs_le] at *
  constructor <;> linarith only [a,b]

lemma fits (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (rate : ramp K C = D)
    (he : 0 < ε) (he' : ε ≤ 1) (hB : 1 ≤ B)
    (hk : 20*D ≤ ε^2*k)
    (h : p.Witness k C) :
    ∃ᶠ n : ℝ in atTop,
      let Q := P.steep hK hD n
      ∃ u L x, n/2 ≤ L ∧ n ≤ u ∧
        |Q.total B u L x| + L + dist x G.o ≤ ε * u ∧
        Q.Maxes ε B u L x := by
  have r : 2 + C + (C+K*(C+1)) ≤ D/4 := by
    rw [← rate,ramp]
    linarith [mul_nonneg hK (add_nonneg hC zero_le_one)]
  have d : 2 ≤ D/4 := by
    apply le_trans _ r
    linarith [mul_nonneg hK (add_nonneg hC zero_le_one)]
  have k0 : 0 ≤ k := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 20*D).trans hk)
    (by positivity)
  obtain ⟨M,up⟩ := P.upper (B := B) (by linarith) (ε := ε/4) (by positivity)
  apply (h.and_eventually
    ((eventually_ge_atTop M).and ((eventually_ge_atTop (2*(K+D))).and
      (eventually_gt_atTop 0)))).mono
  rintro n ⟨⟨x,hx,good⟩,hnM,hnK,hn⟩
  let Q := P.steep hK hD n
  let z : Trip G := (x, ⟨n,hn.le⟩, ⟨k*n/2,by show 0 ≤ k*n/2; positivity⟩)
  have seed : D*n*3/4 + dist z.1 G.o + z.2.1 ≤ objective Q B z := by
    have g := good.trans (p.le_mean hB (Real.exp_pos _) n x)
    have c := (abs_le.mp (P.lip G.o x le_rfl hn.le)).1
    have q := (abs_le.mp (change_est P hK hD n hn.le x n hn.le)).1
    rw [Pressure.raw, sub_self,max_self,mul_zero,sub_zero] at q
    rw [P.init, sub_zero, sub_zero, abs_of_pos hn] at c
    simp only [z,objective,Pressure.total,Q]
    linear_combination n*r + hx + g + q + c + K*hx + hnK
  refine Exists.elim (climb (objective Q B) (continuous_objective Q (by positivity) B)
    he he' n hn (by linarith only [d]) hk z rfl seed ?_) ?_
  swap
  rintro w ⟨hL,hu,hr,opt⟩
  · exact ⟨_,_,_,hL,hu,hr, fun v L hv hL y =>
      (opt (y,⟨L,hL⟩,⟨v,hv⟩)).trans <| add_le_add le_rfl <|
        mul_le_mul_of_nonneg_left (trip_dist ..) he.le⟩
  intro w a ha
  have v : Real.exp (-w.2.2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr w.2.2.property)
  have h := up w.1 w.2.1.property (Real.exp_pos _) v
  have q := (abs_le.mp (change_est P hK hD n hn.le w.1 w.2.1 w.2.1.property)).2
  rw [Pressure.raw] at q
  have m : n-a ≤ max (n-w.2.1) 0 := by
    rcases ha with h|h
    · exact le_max_of_le_right (sub_nonpos.mpr h)
    · exact le_max_of_le_left (sub_le_sub_left h n)
  simp only [objective,Pressure.total,Q]
  linear_combination p.mean_le hB (Real.exp_pos (-w.2.2)) w.2.1 w.1 +
    h + q + D*m + hnM + hnK + n*d

/-- Uniform slope choice and existence for every pressure,
given witness. -/
public theorem race (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ (D : ℝ) (hD : 0 ≤ D),
    ∀ ε, 0 < ε → ε ≤ 1 →
    ∀ᶠ k : ℕ in atTop,
      ∀ {G : Ground} (p : Ports ι G) (π) (P : p.Pressure K π), p.Witness k C →
      ∀ B : ℝ, 1 ≤ B →
      ∃ᶠ n : ℝ in atTop,
        let Q := P.steep hK hD n
        ∃ u L x, n/2 ≤ L ∧ n ≤ u ∧
          |Q.total B u L x| + L + dist x G.o ≤ ε * u ∧
          Q.Maxes ε B u L x := by
  let D := ramp K C
  have d : 0 ≤ D := by unfold D ramp; positivity
  refine ⟨D, d, ?_⟩
  intro ε he he'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (20*D/ε^2))] with k hk
  intro G p π P h B hB
  exact fits P hK hC d rfl he he' hB ((div_le_iff₀' (by positivity)).mp hk) h

end OAI.NumberTheory.Langlands.BlochKato.SR.Ports
