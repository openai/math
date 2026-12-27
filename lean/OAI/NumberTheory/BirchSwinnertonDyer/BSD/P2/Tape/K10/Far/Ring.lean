module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.RestAPI

/-!
# Germ interval interpolation

Packaging; then stripes by replacement.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
open scoped Profile.MassTopology
open Real

variable {A : Arith} [Shifts A] [H.Good A]
variable (G : Germ) (T : Tape A) [T.Good] (w : ℝ)
variable {p q r : Profile} {b d : ℝ}


inductive Side | high | low

/-- Specialization of the kernel, matched according to side. -/
def ringAt (b : ℝ) (s : Side) (p : Profile) : G.Stage b (T.obj w) :=
  match s with
  | .high => G.bar b (fun _ => T.kernel w p)
  | .low => G.bar b (fun n => T.kernel w (after p G.θ n))

lemma ringAt_zero (b s) : ringAt G T w b s 0 = ⊤ := by
  cases s <;> simp [ringAt, after, Germ.bar_top]

lemma ringAt_anti (b s) (hp : 0 ≤ p) (h : p ≤ q) :
    ringAt G T w b s q ≤ ringAt G T w b s p := by
  cases s <;> simp only [ringAt]
  · exact G.bar_mono b (fun _ => T.visible_kernel _ (hp.trans h))
      (fun _ => T.visible_kernel _ hp) (fun _ => T.kernel_antitone w hp h)
  · exact G.bar_mono b (fun _ => T.visible_kernel _ (after_nonneg (hp.trans h) _ _))
      (fun _ => T.visible_kernel _ (after_nonneg hp _ _))
      (fun _ => T.kernel_antitone w (after_nonneg hp _ _) (fun _ => h _))

lemma ringAt_sup (hb : 0 ≤ b) (s) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ringAt G T w b s (p ⊔ q) = ringAt G T w b s p ⊓ ringAt G T w b s q := by
  cases s with
  | high =>
    simp only [ringAt, T.kernel_sup w hp hq]
    exact G.bar_const_inf hb (T.visible_kernel _ hp) (T.visible_kernel _ hq)
  | low =>
    simp only [ringAt, show ∀ n, after (p ⊔ q) G.θ n = after p G.θ n ⊔ after q G.θ n from
      fun _ => Profile.ext (fun _ => rfl),
      T.kernel_sup w (after_nonneg hp _ _) (after_nonneg hq _ _)]
    exact G.bar_cheap_inf hb (T.cheap_kernel _ (by simpa using hp))
      (T.cheap_kernel _ (by simpa using hq))

lemma ringAt_tendsto (hb : 0 ≤ b) (s) (hp : 0 ≤ p) {ι : Type*} {l : Filter ι} {f : ι → Profile}
    (hf : ∀ i, 0 ≤ f i) (h : Tendsto f l (𝓝 p)) :
    Tendsto (fun i => ringAt G T w b s (f i)) l (𝓝 (ringAt G T w b s p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have t := (tendsto_iff_dist_tendsto_zero.mp h).const_mul b
  rw [mul_zero] at t
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) t
  cases s <;> simp only [ringAt]
  · exact G.dist_bar_le hb (fun _ => T.visible_kernel _ (hf i))
      (fun _ => T.visible_kernel _ hp) (fun _ => T.dist_kernel_le w (hf i) hp)
  · refine G.dist_bar_le hb (fun _ => T.visible_kernel _ (after_nonneg (hf i) _ _))
      (fun _ => T.visible_kernel _ (after_nonneg hp _ _)) (fun n => ?_)
    refine (T.dist_kernel_le _ (after_nonneg (hf i) _ _) (after_nonneg hp _ _)).trans ?_
    rw [← Profile.dist_mass, after, after, Profile.dist_right, Profile.dist_right]

def Rings (h : d ≤ b) (p q r : Profile) :=
  ∀ s, G.π h (ringAt G T w b .high p ⊓ ringAt G T w b .low q) ≤ ringAt G T w d s r

lemma rings_zero (h : d ≤ b) (p q) : Rings G T w h p q 0 := fun s => by
  rw [ringAt_zero]
  exact le_top

omit [H.Good A] in
lemma Germ.continuous_π (h : d ≤ b) {X : A.C} [Bundle X] :
    Continuous (G.π h (X := X)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_dirDist_add, dist_eq_dirDist_add]
  exact add_le_add (G.dir_π ..) (G.dir_π ..)

namespace Rings

variable {G T w} {h : d ≤ b}

lemma widen (R : Rings G T w h p q r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {p' q'} (pp : p ≤ p') (qq : q ≤ q') :
    Rings G T w h p' q' r :=
  fun _ => (G.π_mono h (inf_le_inf (ringAt_anti _ _ _ _ _ hp pp)
    (ringAt_anti _ _ _ _ _ hq qq))).trans (R _)

lemma sup (hd : 0 ≤ d) (hr : 0 ≤ r) {r'} (hr' : 0 ≤ r')
    (R : Rings G T w h p q r) (S : Rings G T w h p q r') :
    Rings G T w h p q (r ⊔ r') := by
  intro s
  rw [ringAt_sup _ _ _ hd s hr hr']
  exact le_inf (R s) (S s)

lemma close (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    {ι : Type*} {l : Filter ι} [l.NeBot] {P Q R : ι → Profile}
    (nnP : ∀ i, 0 ≤ P i) (nnQ : ∀ i, 0 ≤ Q i) (nnR : ∀ i, 0 ≤ R i)
    (tp : Tendsto P l (𝓝 p)) (tq : Tendsto Q l (𝓝 q)) (tr : Tendsto R l (𝓝 r))
    (event : ∀ᶠ i in l, Rings G T w h (P i) (Q i) (R i)) :
    Rings G T w h p q r := by
  intro s
  have hb := hd.trans h
  exact le_of_tendsto_of_tendsto ((G.continuous_π h).continuousAt.tendsto.comp
    ((ringAt_tendsto _ _ _ hb _ hp nnP tp).inf_nhds
      (ringAt_tendsto _ _ _ hb _ hq nnQ tq)))
    (ringAt_tendsto _ _ _ hd s hr nnR tr) (event.mono fun _ hi => hi s)

end Rings

variable {F : Level} (I : Stripe F) {u v c : ℝ}

/-- At a triple: interpolation for *actual* reduction kernels with
exact low match. A change of scale in the local interpolation theorem. -/
private lemma actual (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (hc' : c ≤ u+v)
    (long : exp I.y * (u+v) ≤ b)
    (short : d ≤ exp I.x * (u+v-c))
    (h : d ≤ b) :
    ∀ᶠ s : Chair in cofinite, ∀ n r,
      r = I.packet c ∨ r = after (I.packet c) (s.θ n) n →
      (T.muted (s.slice A b) w (I.packet u) ⊓
        T.muted (s.slice A b) w (after (I.packet v) (s.θ n) n)).push
        (Depth.proj (s.slice_mono A h) _) ≤ T.muted (s.slice A d) w r := by
  filter_upwards [Chair.eventually_lower F A] with s hs n r hr
  obtain ⟨V,hp,hun,theta,m⟩ := hs
  let J := I.shift (F.jump V 1)⁻¹
  have hi : J.shift (F.jump V 1) = I := by simp [J]
  have eq (a) : after (I.packet a) (s.θ n) n = J.packet a := by
    rw [after,I.right_packet,Stripe.right_packet,Stripe.shift_shift,map_inv,theta,Level.θ,
      mul_inv_rev,inv_mul_cancel_right]
  rw [eq] at hr
  obtain ⟨L,hl,rfl⟩ : ∃ L, (L = J ∨ L = I) ∧ r = L.packet c := by
    rcases hr with hr | hr
    · exact ⟨I,.inr rfl,hr⟩
    · exact ⟨J,.inl rfl,hr⟩
  have hpe : s.v.p = V.p := s.over.trans hp.symm
  have mm a : A.shiftAt _ (.finite s.v) a ≤ A.shiftAt _ (.finite V) a := by
    have k := m (a / tick V.p)
    unfold Chair.slice Level.slice at k
    rwa [hpe,mul_div_cancel₀ _ (tick_pos _).ne'] at k
  have scale z a : exp (z + ((F.jump V 1)⁻¹).t) * logPeriod V.p * a =
      tick s.v.p * (exp z * a) := by
    have pos : (0 : ℝ) < V.p := by exact_mod_cast V.p.prop.pos
    simp [tick,hpe,exp_add,exp_neg,logPeriod,exp_log pos]
    ring
  rw [eq, inf_comm]
  rw [add_comm u v] at hc' long short
  refine T.interpolate_muted (D := tick s.v.p * b) (d := tick s.v.p * d)
    s.v hpe mm hun zero_lt_one hi hl hv hu hc hc' ?_ ?_ (s.slice_mono A h) w
  · exact (scale _ _).trans_le (mul_le_mul_of_nonneg_left long (tick_pos _).le)
  · exact (mul_le_mul_of_nonneg_left short (tick_pos _).le).trans_eq (scale _ _).symm

lemma rings_packet_small (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (long : exp I.y * (u+v) ≤ b)
    (short : d ≤ exp I.x * (u+v-c))
    (hd : 0 ≤ d) (h : d ≤ b) (hw : (u+v) * I.κ ≤ w) :
    Rings G T w h (I.packet u) (I.packet v) (I.packet c) := by
  have hc' : c ≤ u + v :=
    sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (exp_pos _)).mp (hd.trans short))
  have small a (ha : a ≤ u+v) : (I.packet a).mu ≤ w := by
    rw [I.mu_packet]
    exact (mul_le_mul_of_nonneg_right ha I.κ_pos.le).trans hw
  have event := G.tendsto_cofinite.eventually (actual T w I hu hv hc hc' long short h)
  intro s
  cases s <;>
    simp only [ringAt, replacement_high T G b (T.spoken_packet I hu).toEcho
      (small _ (le_add_of_nonneg_right hv)),
      replacement_low T G I hv (small _ (le_add_of_nonneg_left hu)) (hd.trans h),
      ← Germ.lift_inf, Germ.π_lift]
  · rw [replacement_high T G d (T.spoken_packet I hc).toEcho (small _ hc')]
    exact G.lift_le (event.mono fun _ hi => hi _ _ (.inl rfl))
  · rw [replacement_low T G I hc (small _ hc') hd]
    exact G.lift_le (event.mono fun _ hi => hi _ _ (.inr rfl))

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
