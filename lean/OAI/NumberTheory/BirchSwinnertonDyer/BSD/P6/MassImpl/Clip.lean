module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.MassImpl.Wall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Det BSD.P3.Jensen BSD.P3.Potential
open BSD.Bound Set Filter Metric MeasureTheory
open scoped ENNReal Topology

namespace BSD.P6.MassImpl

universe u₀

variable {P : Probe.{u₀}} [P.Saturated] {X Y : RList} {I : Type*}

private def low (X : RList) (h : ℝ) : Finset X :=
  (X.count.fin ⌊h⌋₊).toFinset

private def Count (X : RList) (s : ℕ) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ((low X h).card : ℝ) ≤ C * (1+h)^s

private lemma count_grid (G : Grid X) : Count X 2 := by
  obtain ⟨C,hC⟩ := G.card
  refine ⟨C,by positivity,fun h hh => ?_⟩
  have hb : (low X h).card ≤ C * ((Finset.range (⌊h⌋₊+1)) ×ˢ
      (Finset.range (⌊h⌋₊+1))).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun i => (G.a i, G.b i)) ?_ _ ?_
    · intro i hi
      have hi' : X.d i ≤ ⌊h⌋₊ := by simpa [low] using hi
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le ((G.a_le i).trans hi'),
        Nat.lt_succ_of_le ((G.b_le i).trans hi')⟩
    · rintro ⟨m,n⟩ _
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard ?_ (G.fin m n)).trans (hC m n)
      exact fun i hi => Prod.mk.inj (Finset.mem_filter.mp hi).2
  refine le_trans (Nat.cast_le.mpr hb) ?_
  rw [Finset.card_product, Finset.card_range, sq]
  push_cast
  rw [add_comm 1 h]
  gcongr <;> exact Nat.floor_le hh

private lemma count_thin (ht : X.Thin) : Count X 1 := by
  obtain ⟨C,hC⟩ := ht
  refine ⟨C,by positivity,fun h hh => ?_⟩
  have hb : (low X h).card ≤ C * (Finset.range (⌊h⌋₊+1)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := X.d) ?_ _ ?_
    · simp [low]
    · intro n _
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard ?_ ((X.count.fin n).subset ?_)).trans (hC n)
      · exact fun i hi => (Finset.mem_filter.mp hi).2
      · exact fun i hi => (show X.d i = n from hi).le
  rw [Finset.card_range] at hb
  refine le_trans (Nat.cast_le.mpr hb) ?_
  rw [pow_one,add_comm 1 h]
  push_cast
  gcongr
  exact Nat.floor_le hh

-- One axis, favorable when the coordinate doubles (y ≥ 2x).
private lemma axis {x y : ℕ} {M π : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ π)
    (hb : y < 2*x → (x:ℝ) ≤ π) :
    let D := min (y:ℝ) M - min (x:ℝ) M + 2*π
    0 ≤ D ∧ ((x:ℝ) + y ≤ M → (x:ℝ) + y ≤ 3*D) := by
  have hx : (0:ℝ) ≤ x := by positivity
  have hy : (0:ℝ) ≤ y := by positivity
  dsimp only
  constructor
  · rcases lt_or_ge y (2*x) with h|h
    · linarith [hb h, min_le_left (x:ℝ) M, le_min hy hM]
    · have hxy : (x:ℝ) ≤ y := by exact_mod_cast (show x ≤ y by omega)
      linarith [min_le_min hxy (le_refl M)]
  · intro he
    rw [min_eq_left (show (y:ℝ) ≤ M by linarith), min_eq_left (show (x:ℝ) ≤ M by linarith)]
    rcases lt_or_ge y (2*x) with h|h
    · linarith [hb h]
    · have hxy : 2*(x:ℝ) ≤ y := by exact_mod_cast h
      linarith

private def clip (G : Grid X) (M : ℝ) (x : X) :=
  min (G.a x : ℝ) M - min (G.b x : ℝ) M

-- Gain from clipping the signed level
private lemma clip_gain (G : Grid X) {M : ℝ} (hM : 0 ≤ M) (y x : X) :
    let D := clip G M y - clip G M x + 4 * G.penalty y x
    0 ≤ D ∧ ((X.d x : ℝ) + X.d y ≤ M → (X.d x : ℝ) + X.d y ≤ 3*D) := by
  unfold clip
  have hp : 0 ≤ (G.penalty y x : ℝ) := by positivity
  obtain ⟨ha,ha'⟩ := axis (x := G.a x) (y := G.a y) hM hp (fun h => by
    rw [Grid.penalty, _root_.ite_eq_left h, Nat.cast_le]; exact le_max_left ..)
  obtain ⟨hb,hb'⟩ := axis (x := G.b y) (y := G.b x) hM hp (fun h => by
    rw [Grid.penalty, _root_.ite_eq_left h, Nat.cast_le]; exact le_max_right ..)
  refine ⟨by linarith only [ha,hb], ?_⟩
  intro h
  specialize ha' ((add_le_add (Nat.cast_le.mpr (G.a_le _)) (Nat.cast_le.mpr (G.a_le _))).trans h)
  rw [add_comm] at h
  specialize hb' ((add_le_add (Nat.cast_le.mpr (G.b_le _)) (Nat.cast_le.mpr (G.b_le _))).trans h)
  have hk (i) : (X.d i:ℝ) ≤ (G.a i:ℝ) + G.b i := by
    rw [← G.max_eq i]
    exact_mod_cast (show max (G.a i) (G.b i) ≤ G.a i + G.b i by omega)
  linarith only [hk x,hk y,ha',hb']

private lemma clip_step (G : Grid X) {c S : ℝ} (hc : 0 < c)
    {h : ℝ} (hh : 12*S ≤ c*h) (y x : X) :
    let M := (h+2)^2
    let p i := c/4 * clip G M i
    let q i := p i + if (X.d i : ℝ) ≤ h then S else 0;
    -c * G.stepGain y x + S ≤ -(c/2) * RMat.gain X X y x - p x + q y := by
  let M := (h+2)^2
  dsimp only
  have hc' := hc.le
  have hg : 0 ≤ RMat.gain X X y x := by unfold RMat.gain; positivity
  obtain ⟨ha,hb⟩ := clip_gain G (show 0 ≤ M by unfold M; positivity) y x
  unfold Grid.stepGain
  split
  · linarith only [mul_nonneg hc' ha,mul_nonneg hc' hg]
  · rename_i hy
    rcases le_total ((X.d x : ℝ) + X.d y) M with hdy|hdy
    · linarith only [hh, mul_nonneg hc' hg, mul_le_mul_of_nonneg_left (hb hdy) hc',
        mul_le_mul_of_nonneg_left ((not_le.mp hy).le.trans
          (le_add_of_nonneg_left (Nat.cast_nonneg (X.d x)))) hc']
    have hi : h+2 ≤ RMat.gain X X y x + 2 := by
      refine le_of_sq_le_sq (hdy.trans ?_) (by positivity)
      unfold RMat.gain
      have hj (i) : (X.d i : ℝ) < ((X.r i:ℝ)+1)^2 := by exact_mod_cast X.lt_sq_r i
      nlinarith only [hj x,hj y,show (0:ℝ) ≤ ((X.r x:ℝ)+1)*((X.r y:ℝ)+1) by positivity]
    have hhg := le_of_add_le_add_right hi
    linarith only [mul_nonneg hc' ha,mul_nonneg hc' hg,hh,
      mul_le_mul_of_nonneg_left hhg hc']

private lemma cost_low (W : Ban ℂ P) {h : ℝ} (hh : 0 ≤ h) (S : ℝ) :
    (∑' i, ocost (𝟙 W) (-(if (X.d i : ℝ) ≤ h then S else 0))) ≤
      (low X h).card * (W.rank * ENNReal.ofReal (1+S)) := by
  have hm (i) : i ∈ low X h ↔ (X.d i : ℝ) ≤ h := by
    simp [low, Nat.le_floor_iff hh]
  rw [tsum_eq_sum (s := low X h)]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [_root_.ite_eq_left ((hm i).mp hi)]
    exact W.ocost_id_shrink S
  · intro i hi
    rw [_root_.ite_eq_right (fun h => hi ((hm i).mpr h)), neg_zero, ocost_id _ le_rfl]

private lemma grid_clip (W : Ban ℂ P) (hr : W.rank ≠ ⊤) (G : Grid X)
    {s : ℕ} (ht : Count X s)
    {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 1 ≤ R → ∃ p q : X → ℝ,
      (∀ y x, -c * G.stepGain y x + b * R ≤
        -R - c/2 * RMat.gain X X y x - p x + q y) ∧
      (∃ B, ∀ i, |p i| ≤ B) ∧ (∀ i, q i - p i ≤ (1+b)*R) ∧
      (∑' i, ocost (𝟙 W) (-(q i - p i))) ≤ ENNReal.ofReal (L * R^(s+1)) := by
  obtain ⟨C,hC,hcard⟩ := ht
  let K := (12 * (1+b)) / c
  have hK : 0 ≤ K := by unfold K; positivity
  let r := W.rank.toReal
  have hr' : W.rank = ENNReal.ofReal r := (ENNReal.ofReal_toReal hr).symm
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  refine ⟨C * (1+K)^s * (r * (2+b)), by positivity, fun R hR => ?_⟩
  let S := (1+b)*R
  have hR0 : 0 ≤ R := by linarith
  have hS : 0 ≤ S := by unfold S; positivity
  let h := K*R
  have hh : 0 ≤ h := mul_nonneg hK hR0
  let T := (h+2)^2
  have hT : 0 ≤ T := by unfold T; positivity
  let p i := c/4 * clip G T i
  let q i := p i + if (X.d i : ℝ) ≤ h then S else 0
  refine ⟨p,q,fun y x => ?_,?_⟩
  · have : 12*S ≤ c*h := by unfold S h K; apply le_of_eq; field_simp
    have hg : -c * G.stepGain y x + S ≤
        -(c/2) * RMat.gain X X y x - p x + q y :=
      clip_step G hc this y x
    rw [show S = R + b*R by unfold S; ring] at hg
    linarith only [hg]
  · have hp (i) : |p i| ≤ c/4 * T := by
      unfold p clip
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c/4)]
      refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨?_,?_⟩) (by positivity)
      all_goals
        exact (sub_le_self _ (by positivity)).trans (min_le_right ..)
    have hq (i) : q i - p i ≤ S := by
      unfold q
      split <;> linarith only [hS]
    refine ⟨⟨_,hp⟩,hq,?_⟩
    simp_rw [q, add_sub_cancel_left]
    refine (cost_low (X := X) W hh S).trans ?_
    rw [hr', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr0,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1+S ≤ (2+b)*R := by unfold S; linarith
    have h2 : ((low X h).card:ℝ) ≤ C * ((1+K)*R)^s :=
      (hcard h hh).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by unfold h; linarith) _) hC)
    exact le_trans (mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hr0)
      (by positivity) (by positivity)) (le_of_eq (by rw [pow_succ, mul_pow]; ring))

variable {W : Ban ℂ P} {f : RM W X X} {G : Grid X}

private lemma blue {s : ℕ} (hf : G.Step f) (hr : W.rank ≠ ⊤) (ht : Count X s) :
    Blue (riesz (ld (𝟙 _ - f.operator))) (s+1) := by
  refine ⟨flat_wall hf.flat hr, ?_⟩
  have hrap := hf.flat.rapid
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨b,c,hab,hc,hpm⟩ := Decays.pm h
  have hb : 0 ≤ b := ha.le.trans hab
  obtain ⟨L,hL,hclip⟩ := grid_clip W hr G ht hc (show 0 ≤ 10*b by positivity)
  let α := min (min (a/8) (c/2)) 1
  have hα : 0 < α := by unfold α; positivity
  let B := (1+10*b)/α
  have hB : 0 ≤ B := by unfold B; positivity

  let J := ℝ × Ici (1:ℝ)
  let H (j : J) := j.2.val
  have hh (j) : 0 ≤ H j := zero_le_one.trans j.2.2
  let x (j : J) : ℂ := ⟨-10*H j, j.1⟩
  suffices tk : Nonempty (Ticket (fun _ : J => f) x (fun j => ell j.1) H
      (fun j => B*H j) (fun j => L * H j ^ (s+1))) by
    obtain ⟨tk⟩ := tk
    obtain ⟨Q,C,hC,hQ⟩ := tk.disk (R := 1) (by simp) hB
    refine ⟨2 + Growth.const B + Q, 1 + C*L, by positivity, fun Y R hr hR => ?_⟩
    simp only [Growth.add_apply, Growth.two_apply, Growth.const_apply, abs_of_nonneg hB] at hR
    have hq := Q.nonneg (ell Y)
    let j : J := (Y,⟨R,hr⟩)
    have he : (Y : ℂ) * Complex.I = x j + ↑(10*R) := by
      apply Complex.ext <;> simp [x,H,j]
    rw [he]
    refine (hQ j (by linarith) (by linarith) le_rfl (by exact le_refl _) ?_).2.trans ?_
    · rw [Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
      nlinarith only [hr]
    · refine ENNReal.ofReal_le_ofReal ?_
      change Q |ell Y| / _ + C * (L * R ^ _) ≤ _
      rw [abs_of_nonneg (ell_nonneg _), Growth.one_apply, div_one]
      linarith only [hR,hB,show R ≤ R^(s+1) from le_self_pow₀ hr (by simp)]

  choose p q hp hbdd hrest hfee using fun j : J => hclip (H j) j.2.2
  refine ⟨{
    d_nonneg := hh
    x_mod := ?_
    rank := ⟨_,fun _ => (ENNReal.ofReal_toReal hr).ge⟩
    rapid := fun _ => hrap
    a := a
    b := b
    w := fun e => -c * G.stepGain e.y e.x
    pm := ?_
    α := α
    pos := hα
    small := by
      have : α ≤ a/8 := (min_le_left ..).trans (min_le_left ..)
      linarith
    p := p
    q := q
    L := 0
    shift := ?_
    bounded := hbdd
    restore := fun j i => by
      rw [← mul_assoc,mul_div_cancel₀ _ hα.ne']
      exact hrest j i
    nonneg := fun j => mul_nonneg hL (pow_nonneg (hh j) _)
    fee := hfee
  }⟩
  · have hm : Moderate (fun j : J => |ell j.1| + ell (H j)) (fun j => |-10*H j| + |j.1|) := by
      growth_bound
    exact hm.of_le' (fun j => by rw [abs_norm]; exact Complex.norm_le_abs_re_add_abs_im _)
  · refine (hpm.reindex (fun e : RList.Pack X X J => (e.y,e.x))).mono
      ((Poly.refl _).of_le' fun e => ?_)
    rw [RList.param_eq, abs_of_nonneg (RMat.size_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · intro e t ht
    rw [Growth.zero_apply,add_zero, show (x e.i).re = -10*H e.i from rfl]
    linarith only [hp e.i e.y e.x, mul_le_mul_of_nonneg_right ht.2 (hh e.i),
      mul_le_mul_of_nonneg_right (show α ≤ 1 from min_le_right ..) (hh e.i),
      mul_le_mul_of_nonneg_right (show α ≤ c/2 from (min_le_left ..).trans (min_le_right ..))
        (RMat.gain_nonneg e.y e.x)]

lemma cubic (hf : G.Step f) (hr : W.rank ≠ ⊤) :
    Blue (riesz (ld (𝟙 _ - f.operator))) 3 :=
  blue hf hr (count_grid G)

lemma quadratic (hf : G.Step f) (hr : W.rank ≠ ⊤) (ht : X.Thin) :
    Blue (riesz (ld (𝟙 _ - f.operator))) 2 :=
  blue hf hr (count_thin ht)

end BSD.P6.MassImpl

end OAI.NumberTheory.BirchSwinnertonDyer
