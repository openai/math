module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Tuning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Concert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Flux

/-!
# Freezing costs at a positive collar depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS CAT Note Set
open scoped Real

variable {e : Env} {A : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}
variable {x y : ι → Cloud e A}

/-- Frozen slot cost. -/
def socket (H : Config X ι) (t : ℝ) (x y : ι → Cloud e A) (i : ι) :=
  hum t (dub (x i)) (dub (y i)) (belt H (perform H x) t i)

def cap (H : Config X ι) [Fintype ι] (t : ℝ) (x y : ι → Cloud e A) :=
  ∑ i, socket H t x y i

lemma cap_self [Fintype ι] (t : ℝ) : cap H t x x = 0 := by
  simp [cap,socket,hum,mean]

variable {s t d r D : ℝ}


/-- Quadratic increment comparison. -/
lemma freeze_quad {Y : Type*} [MetricSpace Y] [CAT0 Y] {p q a b : Y} {c : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hp : dist p q ≤ d)
    (ha : dist a (mix (s/t) p b) ≤ c * s) :
    (dist q a ^ 2 - dist p a ^ 2) / (2*s) ≤
      (dist q b ^ 2 - dist p b ^ 2) / (2*t) + (d*c + d^2/(2*s)) := by
  have tp := hs.trans_le hst
  have dp := dist_nonneg.trans hp
  have hr : s/t ∈ Icc 0 1 := ⟨by positivity,(div_le_one tp).mpr hst⟩
  have hd : dist q p ^ 2 ≤ d^2 :=
    pow_le_pow_left₀ dist_nonneg ((dist_comm q p).trans_le hp) _
  have hq := quad q p a (mix (s/t) p b)
  rw [dist_mix_left hr] at hq
  have he := mul_le_mul ((dist_comm q p).trans_le hp) ha dist_nonneg dp
  rw [div_le_iff₀ (by positivity), add_mul, add_mul,
    div_mul_cancel₀ _ (by positivity : 2*s ≠ 0)]
  linear_combination hq + dist_mix_sq_le hr q p b + hd + 2*he + (s/t)*(sq_nonneg (dist q p))

variable [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
variable [Fintype ι] [Nonempty ι]

lemma sings_socket (score : Score) (ht : Depth H t) (x y : ι → Cloud e A) (i : ι) :
    Sings (fun θ =>
      (dist (dub (y i)) (belt H (perform H x) t i θ)^2 -
        dist (dub (x i)) (belt H (perform H x) t i θ)^2)/(2*t)) (socket H t x y i) :=
  sings_hum (belt_cont ht (track score H x).cont i) ..

lemma continuous_cap (score : Score) (ht : Depth H t) :
    Continuous (fun p : (ι → Cloud e A) × (ι → Cloud e A) => cap H t p.1 p.2) := by
  unfold cap socket hum
  refine continuous_finsetSum _ (fun i _ => continuous_mean ?_)
  let S := (ι → Cloud e A) × (ι → Cloud e A)
  have c : Continuous (fun p : S × ℝ => belt H (perform H p.1.1) t i p.2) :=
    SeqContinuous.continuous (@fun _ _ h => tendsto_perform score H h.fst_nhds.fst_nhds
      (((ht.room.continuous_ring le_rfl i).tendsto _).comp h.snd_nhds))
  apply Continuous.div_const
  exact (((dub_continuous.comp (by fun_prop)).dist c).pow 2).sub
    (((dub_continuous.comp (by fun_prop)).dist c).pow 2)


lemma Track.frozen_eq {u : X → Cloud e A} (hu : Track H x u)
    (score : Score) (t : ℝ) :
    (∑ᶠ i, W.frozen H x y u t i) = 2*π * cap H t x y := by
  rw [finsum_eq_sum_of_fintype, cap, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [W.frozen, socket, hu.perform_eq score, hum, mean, Real.circleAverage]
  simp only [belt,Hole.ring, Function.comp_apply,dub_dist,smul_eq_mul]
  rw [intervalIntegral.integral_div]
  ring


lemma cap_bound (score : Score) (ht : Depth H t)
    (hx : ∀ i j, dist (x i) (x j) ≤ D) (h : ∀ i, dist (x i) (y i) ≤ d) :
    cap H t x y ≤ Fintype.card ι * ((d^2 + 2*D*d)/(2*t)) := by
  rw [cap, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
    (sings_socket score ht x y i).le (.const _) (fun θ => ?_))
  let a := belt H (perform H x) t i θ
  have da : dist (dub (x i)) a ≤ D := by
    rw [dist_comm]
    exact (track score H x).center_bound
      (fun j => (dub_dist _ _).trans_le (hx j i)) _
  have dp := dist_nonneg.trans (h i)
  have db : dist (dub (y i)) a ≤ d + dist (dub (x i)) a :=
    (dist_triangle ..).trans (add_le_add
      (by rw [dub_dist, dist_comm]; exact h i) le_rfl)
  change (dist (dub (y i)) a ^ 2 - dist (dub (x i)) a ^ 2) / _ ≤ _
  gcongr
  · have := ht.pos; positivity
  · linear_combination (pow_le_pow_left₀ dist_nonneg db 2) + 2*d*da


variable {C δ d' : ℝ} {p q : ι → Cloud e A}

lemma Vertical.freeze_cap (hv : Vertical H δ C) (score : Score)
    (hp : ∀ i j, dist (p i) (p j) ≤ D)
    (hd : ∀ i, dist (p i) (x i) ≤ d)
    (hd' : ∀ i, dist (p i) (q i) ≤ d')
    (hs : 0 < s) (hst : s ≤ t) (htδ : t ≤ δ) :
    cap H s p q ≤ cap H t x q - cap H t x p +
      Fintype.card ι * (d' * (C*D*t + d/t) + d'^2/(2*s)) := by
  have tp := hs.trans_le hst
  have ht := hv.depth.mono tp htδ
  have hr : s/t ∈ Icc 0 1 := ⟨by positivity,(div_le_one tp).mpr hst⟩
  unfold cap
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ =>
    (sings_socket score (ht.mono hs hst) p q i).le
      (((sings_socket score ht x q i).sub (sings_socket score ht x p i)).add (.const _))
        (fun θ => ?_))
  rw [← sub_div,sub_sub_sub_cancel_right]
  refine freeze_quad hs hst ((dub_dist _ _).trans_le (hd' i)) ?_
  let u := belt H (perform H p) t i θ
  let v := belt H (perform H x) t i θ
  have h1 := hv.bend (track score H p)
    (fun j k => (dub_dist _ _).trans_le (hp j k)) i hs.le hst tp htδ θ

  have h2 : dist (mix (s/t) (dub (p i)) u) (mix (s/t) (dub (p i)) v) ≤ (s/t) * d := by
    refine (dist_mix_mix_le hr ..).trans ?_
    rw [dist_self,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (perform_bound score H p x hd _) hr.1
  exact (dist_triangle ..).trans ((add_le_add h1 h2).trans_eq (by ring))


lemma sings_vol (score : Score) (ht : Depth H t) (x : ι → Cloud e A) (i : ι) :
    Sings (fun θ => vol (belt H (perform H x) t i θ))
      (vol (x i) + t * H.slope (vol ∘ x) i) := by
  refine ⟨continuous_vol.comp (belt_cont ht (track score H x).cont i), ?_⟩
  have h := (track score H x).vol_eq (tint_glint H x)
    (fun i z hz => (H.paint_disk _ i hz).trans (dub_vol (x i)).symm)
  simp only [belt, h]
  exact H.average_paint (vol ∘ x) ht.pos.le ht.room i

lemma socket_shift (score : Score) (ht : Depth H t)
    (x y : ι → Cloud e A) (i : ι) (h : ℝ) :
    socket H t x (shift (-h) ∘ y) i =
      socket H t x y i +
      (2*h*(vol (x i) - vol (y i)) + h^2)/(2*t) +
      h * H.slope (vol ∘ x) i := by
  calc
    _ = socket H t x y i +
        (2*h*(vol (x i) + t * H.slope (vol ∘ x) i - vol (y i)) + h^2)/(2*t) := by
      refine (sings_socket score ht ..).unique ((sings_socket score ht x y i).add
        (((((sings_vol score ht x i).sub (.const _)).scale _).add (.const _)).div _))
          (fun θ => ?_)
      rw [Function.comp_apply,dub_shift,dist_comm (shift ..), dist_sq_shift_right,
        dub_vol,mass_eq, dist_comm _ (dub (y i))]
      ring
    _ = _ := by have := ht.pos; field_simp; ring


variable {L M : Run e}

lemma Mild.spend_dub (hg : Mild g) (x : ι → Cloud e A) :
    spend g L M (dub ∘ x) = spend g L M x :=
  audit_ten hg.ok _

lemma vol_diff_bound (x y : Cloud e A) : vol x - vol y ≤ dist x y := by
  refine (le_abs_self _).trans ?_
  simpa [Real.dist_eq] using lipschitz_vol.dist_le_mul x y

lemma Tuning.cap_le {β h : ℝ} (hβ : 0 ≤ β)
    (hT : Tuning H g L M r β s) (hg : Mild g) (score : Score)
    (hs : Depth H s) (hx : ∀ i, Box r (x i))
    (hd : ∀ i, dist (x i) (y i) ≤ d)
    (hh : 0 ≤ h) (hle : ∀ i, y i ≤ shift h (x i)) :
    spend g L M y - spend g L M x ≤
      cap H s x y + Fintype.card ι * ((2*h*d+h^2)/(2*s) + β*(d+h)) := by
  let z := shift (-h) ∘ y
  have a := hT (x:=dub ∘ x) (y:=dub ∘ z) (fun i => dub_box (hx i)) (track score H x)
    (fun i => dub_mono (shift_le_iff.mpr (by rw [neg_neg]; exact hle i)))
  rw [hg.spend_dub,hg.spend_dub,show spend g L M z = _ from hg.spend_shift (-h)] at a
  refine a.trans ?_
  have h0 : ∑ i, h * H.slope (vol ∘ x) i = 0 := by
    rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, H.sum_slope, mul_zero]
  conv_rhs => rw [← add_zero (cap .. + _), ← h0]

  rw [cap, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  change socket H s x z i + β * (vol (dub (x i)) - vol (dub (z i))) ≤ _
  unfold z
  rw [socket_shift score hs, dub_vol, dub_vol, Function.comp_apply, vol_shift, mass_eq]
  have sp := hs.pos
  linear_combination ((2*h)/(2*s) + β) * ((vol_diff_bound _ _).trans (hd i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
