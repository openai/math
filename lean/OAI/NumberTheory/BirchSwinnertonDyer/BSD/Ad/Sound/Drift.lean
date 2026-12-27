module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Cap

/-!
# Boundary cost along arcs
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

variable {d h r D : ℝ}

/-- Bisection device: absorb quadratic errors, for increments with two scales. -/
lemma absorbing {S : Type*} (f : S → ℝ) {k A B C : ℝ}
    (P : S → S → ℝ → ℝ → Prop)
    (half : ∀ x y d h, P x y d h → ∃ z, P x z (d/2) (h/2) ∧ P z y (d/2) (h/2))
    (step : ∀ x y d h, P x y d h →
      f y - f x ≤ k * (d*A + B*(d+h) + (d+h)^2/C)) :
    ∀ x y d h, P x y d h → f y - f x ≤ k * (d*A + B*(d+h)) := by
  have it (n : ℕ) : ∀ x y d h, P x y d h →
      f y - f x ≤ k * (d*A + B*(d+h) + ((d+h)^2/C)/2^n) := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      intro x y d h hp
      obtain ⟨z,hx,hy⟩ := half x y d h hp
      rw [pow_succ]
      linear_combination (ih _ _ _ _ hx) + (ih _ _ _ _ hy)
  intro x y d h hp
  have ht := (tendsto_const_nhds (x:=((d+h)^2/C))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  simpa using ge_of_tendsto' ((ht.const_add _).const_mul k) (fun n => it n x y d h hp)


structure Pool (r D d : ℝ) (x p : ι → Cloud e A) : Prop where
  box (i) : Box r (p i)
  diam (i j) : dist (p i) (p j) ≤ D
  near (i) : dist (p i) (x i) ≤ d

structure Step (r D d : ℝ) (x p q : ι → Cloud e A) (d' h : ℝ) : Prop where
  hp : Pool r D d x p
  hq : Pool r D d x q
  bound (i) : dist (p i) (q i) ≤ d'
  nonneg : 0 ≤ h
  le (i) : q i ≤ shift h (p i)

variable {p q : ι → Cloud e A}

lemma Pool.mid (hp : Pool r D d x p) (hq : Pool r D d x q) :
    Pool r D d x (fun i => mix (1/2) (p i) (q i)) where
  box i := by
    constructor
    · simpa using mix_mono (1/2) (hp.box i).1 (hq.box i).1
    · simpa using mix_mono (1/2) (hp.box i).2 (hq.box i).2
  diam i j := (dist_mix_mix_le in_half ..).trans (by linarith [hp.diam i j,hq.diam i j])
  near i := by
    have h := dist_mix_mix_le in_half (p i) (q i) (x i) (x i)
    rw [mix_self] at h
    exact h.trans (by linarith [hp.near i,hq.near i])


lemma Step.half {d'} (hs : Step r D d x p q d' h) :
    ∃ z, Step r D d x p z (d'/2) (h/2) ∧ Step r D d x z q (d'/2) (h/2) := by
  have hh := div_nonneg hs.nonneg (by norm_num : (0:ℝ) ≤ 2)
  have hm := hs.hp.mid hs.hq
  refine ⟨_, ⟨hs.hp,hm,fun i => ?_,hh,fun i => ?_⟩,
    hm,hs.hq,fun i => ?_,hh,fun i => ?_⟩
  · rw [dist_mix_left in_half]
    linarith [hs.bound i]
  · have k := mix_mono (1/2) (le_refl (p i)) (hs.le i)
    rw [mix_shift_right in_half, mix_self, show 1/2*h = h/2 by ring] at k
    exact k
  · rw [dist_mix_right in_half]
    linarith [hs.bound i]
  · have k := mix_mono (1/2) (hs.le i) (le_refl (q i))
    rw [mix_self, mix_shift_left in_half, show (1-1/2)*h = h/2 by ring] at k
    exact k

variable [CompactSpace X] [ConnectedSpace X] [GoodMetric X]
variable [Fintype ι] [Nonempty ι]

variable {L M : Run e} {δ C t : ℝ}

/-- Bound on expenditure change for wide sections. -/
lemma Wide.bound (hw : Wide H g L M r) (score : Score) (hv : Vertical H δ C)
    (hr : 0 ≤ r) (bx : ∀ i, Box r (x i)) (by' : ∀ i, Box r (y i))
    (dx : ∀ i j, dist (x i) (x j) ≤ D)
    (dy : ∀ i j, dist (y i) (y j) ≤ D)
    (dxy : ∀ i, dist (x i) (y i) ≤ d)
    (ht : 0 < t) (htδ : t ≤ δ) :
    spend g L M y - spend g L M x ≤ cap H t x y +
      Fintype.card ι * (d * (C*D*t + d/t)) := by
  have step : Step r D d x x y d (2*r) :=
    ⟨⟨bx,dx, fun i => by rw [dist_self]; exact dist_nonneg.trans (dxy i)⟩,
      ⟨by',dy,fun i => (dist_comm ..).trans_le (dxy i)⟩, dxy, by positivity,
      fun i => (by' i).le_shift (bx i)⟩
  let f p := spend g L M p - cap H t x p
  let c := C*D*t + d/t
  let k : ℝ := Fintype.card ι
  have upper (β) (hβ : 0 < β) : f y - f x ≤ k * (d*c + β*(d+2*r)) := by
    obtain ⟨s,hT,hs,hst⟩ := ((hw.fine β hβ).and (Ioc_mem_nhdsGT ht)).exists

    refine absorbing (C:=2*s) f (Step r D d x) (fun _ _ _ _ => Step.half) ?_ _ _ _ _ step
    intro p q d' h hj
    have a := hT.cap_le hβ.le hw.mild score (hv.depth.mono hs (hst.trans htδ))
      hj.hp.box hj.bound hj.nonneg hj.le
    have b := hv.freeze_cap score hj.hp.diam hj.hp.near hj.bound hs hst htδ
    unfold f k c
    linear_combination a + b
  have hlim : Tendsto (fun β => k * (d*c + β*(d+2*r))) (𝓝[>] (0:ℝ)) (𝓝 (k * (d*c))) := by
    have h0 : Tendsto (fun β => β) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.mul_const
      (d+2*r)).const_add (d*c)).const_mul k
  have q := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono upper)
  unfold f k c at q
  rw [cap_self] at q
  linarith


omit [CompactSpace X] [ConnectedSpace X] [GoodMetric X] in
lemma mild_portable (hp : Portable H g) : Mild g := by
  obtain ⟨p⟩ := hp.pane; exact mild p

def Upper (H : Config X ι) (x : ι → Cloud e A) (a : ℝ) : Prop :=
  ∀ (g : Note.Graph ι), Portable H g → ∀ (L M : Run e), spend g L M x ≤ a

omit [CompactSpace X] [ConnectedSpace X] [GoodMetric X] in
lemma upper_const (H : Config X ι) (o : Cloud e A) :
    Upper H (fun _ => o) 0 :=
  fun _ hp _ _ => ((mild_portable hp).spend_const _).le

lemma Mild.spend_crop (hg : Mild g) (o : Cloud e A) (r : ℝ) :
    spend g L M (crop o r ∘ x) ≤ spend g L M x :=
  (audit_inf hg.cheap _).trans (audit_sup hg.cheap _)

variable {a : ℝ}

lemma Upper.move (hu : Upper H x a) (score : Score) (hv : Vertical H δ C)
    (dx : ∀ i j, dist (x i) (x j) ≤ D)
    (dy : ∀ i j, dist (y i) (y j) ≤ D)
    (dxy : ∀ i, dist (x i) (y i) ≤ d)
    (ht : 0 < t) (htδ : t ≤ δ) :
    Upper H y (a + (cap H t x y +
      Fintype.card ι * (d * (C*D*t + d/t)))) := by
  intro g hp L M
  have hg := mild_portable hp
  have tends (z : ι → Cloud e A) : Tendsto (fun r => crop 0 r ∘ z) atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr (fun i => (near _ _).tendsto_crop)

  have tc := ((continuous_cap score (hv.depth.mono ht htδ)).tendsto (x,y)).comp
    ((tends x).prodMk_nhds (tends y))
  refine le_of_tendsto_of_tendsto ((hg.spend_continuous.tendsto _).comp (tends y))
    ((tc.add_const _).const_add _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have co (z w : Cloud e A) : dist (crop 0 r z) (crop 0 r w) ≤ dist z w := by
    simpa using dist_crop_le 0 z 0 w r
  obtain ⟨N,l,m,hw⟩ := wider score hp L M r
  have b := hw.bound score hv hr (x:=crop 0 r ∘ x) (y:=crop 0 r ∘ y)
    (fun i => crop_bounds _ _ hr) (fun i => crop_bounds _ _ hr)
    (fun i j => (co ..).trans (dx i j))
    (fun i j => (co ..).trans (dy i j))
    (fun i => (co ..).trans (dxy i)) ht htδ
  exact (hg.spend_wider l m).trans ((sub_le_iff_le_add'.mp b).trans
    (add_le_add ((hg.spend_crop ..).trans (hu g hp _ _)) le_rfl))


lemma exists_upper (score : Score) (H : Config X ι) (x : ι → Cloud e A) :
    ∃ a, Upper H x a := by
  obtain ⟨δ,hδ⟩ := exists_depth H
  obtain ⟨C,hv⟩ := vertical (score.slides H) hδ
  let d := dist (fun _ => (0 : Cloud e A)) x
  have h (i) : dist 0 (x i) ≤ d := dist_le_pi_dist (fun _ => 0) x i
  have dy (i j) : dist (x i) (x j) ≤ d + d :=
    (dist_triangle _ 0 _).trans (add_le_add ((dist_comm ..).trans_le (h i)) (h j))
  exact ⟨_,(upper_const H 0).move score hv
    (fun _ _ => by simp only [dist_self]; unfold d; positivity) dy h hδ.pos le_rfl⟩

lemma Upper.nonneg (hu : Upper H x a) (score : Score) : 0 ≤ a := by
  obtain ⟨g,hp,-⟩ := score.plays H
  let L := atWidth e one_pos
  exact (mild_portable hp).spend_nonneg.trans (hu g hp L L)


/-- Normalized multigraph energy. (Outside the intended configurations no
assertions are made.) -/
def energy {ι : Type} (H : Config X ι) (x : ι → Cloud e A) : ℝ :=
  sInf {a | ∀ [Fintype ι] [Nonempty ι], Upper H x a}

omit [CompactSpace X] [ConnectedSpace X] [GoodMetric X] in
lemma energy_inf : energy H x = sInf {a | Upper H x a} := by
  unfold energy
  congr 1
  ext a
  constructor
  · intro h
    exact h
  let g := ‹Fintype ι›
  intro h f n
  have e : f = g := Subsingleton.elim _ _
  subst f
  exact h

lemma energy_upper (score : Score) (H : Config X ι) (x : ι → Cloud e A) :
    Upper H x (energy H x) := by
  rw [energy_inf]
  intro g hp L M
  exact le_csInf (exists_upper score H x) (fun _ h => h g hp L M)

lemma energy_le (score : Score) (hu : Upper H x a) : energy H x ≤ a := by
  rw [energy_inf]
  exact csInf_le ⟨0, fun _ h => Upper.nonneg h score⟩ hu

lemma energy_nonneg (score : Score) (H : Config X ι) (x : ι → Cloud e A) :
    0 ≤ energy H x :=
  (energy_upper score H x).nonneg score

lemma energy_const (score : Score) (H : Config X ι) (o : Cloud e A) :
    energy H (fun _ => o) = 0 :=
  le_antisymm (energy_le score (upper_const H o)) (energy_nonneg score ..)


lemma energy_diff (score : Score) (hv : Vertical H δ C)
    (dx : ∀ i j, dist (x i) (x j) ≤ D)
    (dy : ∀ i j, dist (y i) (y j) ≤ D)
    (dxy : ∀ i, dist (x i) (y i) ≤ d)
    (ht : 0 < t) (htδ : t ≤ δ) :
    energy H y - energy H x ≤ cap H t x y +
      Fintype.card ι * (d * (C*D*t + d/t)) :=
  sub_le_iff_le_add'.mpr
    (energy_le score ((energy_upper score H x).move score hv dx dy dxy ht htδ))

omit [Fintype ι] [Nonempty ι] in
lemma diameter {o : Cloud e A} (hx : ∀ i, dist (x i) o ≤ D) (i j) :
    dist (x i) (x j) ≤ 2*D := by
  rw [two_mul]
  exact (dist_triangle _ o _).trans (add_le_add (hx i) ((dist_comm ..).trans_le (hx j)))

def rate (ι : Type) [Fintype ι] (δ C : ℝ) : ℝ :=
  Fintype.card ι * (5/δ + 2*C*δ)

omit [CompactSpace X] [ConnectedSpace X] [GoodMetric X] [Nonempty ι] in
lemma rate_nonneg (hv : Vertical H δ C) : 0 ≤ rate ι δ C := by
  have := hv.depth.pos; have := hv.pos
  unfold rate
  positivity


lemma energy_one (score : Score) (hv : Vertical H δ C) {o : Cloud e A}
    (hx : ∀ i, dist (x i) o ≤ D) (hy : ∀ i, dist (y i) o ≤ D)
    (h : ∀ i, dist (x i) (y i) ≤ d) :
    energy H y - energy H x ≤ rate ι δ C * D * d := by
  let b := min d (2*D)
  have hb (i) : dist (x i) (y i) ≤ b :=
    le_min (h i) (by
      rw [two_mul]
      exact (dist_triangle _ o _).trans (add_le_add (hx i) ((dist_comm ..).trans_le (hy i))))
  have hp := hv.depth.pos
  have dp := dist_nonneg.trans (hx (Classical.arbitrary _))
  have bp := dist_nonneg.trans (hb (Classical.arbitrary _))
  refine (energy_diff score hv (diameter hx) (diameter hy) hb hp le_rfl).trans
    (le_trans (b:=rate ι δ C * D * b) ?_
      (mul_le_mul_of_nonneg_left (min_le_left ..) (mul_nonneg (rate_nonneg hv) dp)))
  have u := cap_bound score hv.depth (diameter hx) hb
  have k : b ≤ 2*D := min_le_right ..
  unfold rate
  linear_combination u + ((Fintype.card ι : ℝ) * (3 * b / (2*δ))) * k

lemma energy_lip (score : Score) (hv : Vertical H δ C) {o : Cloud e A}
    (hx : ∀ i, dist (x i) o ≤ D) (hy : ∀ i, dist (y i) o ≤ D)
    (h : ∀ i, dist (x i) (y i) ≤ d) :
    |energy H y - energy H x| ≤ rate ι δ C * D * d :=
  abs_sub_le_iff.mpr ⟨energy_one score hv hx hy h,
    energy_one score hv hy hx (fun i => (dist_comm ..).trans_le (h i))⟩


lemma continuous_energy (score : Score) (H : Config X ι) :
    Continuous (energy H : (ι → Cloud e A) → ℝ) := by
  obtain ⟨δ,hδ⟩ := exists_depth H
  obtain ⟨C,hv⟩ := vertical (score.slides H) hδ
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  let o : ι → Cloud e A := fun _ => 0
  have h (y : ι → Cloud e A) : dist (energy H y) (energy H x) ≤
      rate ι δ C * max (dist x o) (dist y o) * dist x y :=
    energy_lip score hv
      (fun i => (dist_le_pi_dist x o i).trans (le_max_left ..))
      (fun i => (dist_le_pi_dist y o i).trans (le_max_right ..))
      (dist_le_pi_dist x y)
  refine squeeze_zero (fun _ => dist_nonneg) h ?_
  have c : Continuous fun y => rate ι δ C * max (dist x o) (dist y o) * dist x y := by fun_prop
  simpa using c.tendsto x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
