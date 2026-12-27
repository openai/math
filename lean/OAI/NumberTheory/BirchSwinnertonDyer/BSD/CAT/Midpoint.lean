module

public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.Filter Filter Topology Set

variable {X : Type*} [MetricSpace X]

def HasMid (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m, IsMix (1/2) x y m

def HasMix (X : Type*) [MetricSpace X] : Prop :=
  ∀ {t : ℝ}, t ∈ Icc 0 1 → ∀ x y : X, ∃ m, IsMix t x y m

theorem HasMix.hasMid (h : HasMix X) : HasMid X := h in_half

theorem hasMix (X : Type*) [MetricSpace X] [Busemann X] : HasMix X :=
  fun ht => Busemann.exists_mix ht

private structure Lens (X : Type*) [MetricSpace X] where
  x : X
  y : X
  r : ℝ
  s : ℝ
  hr : 0 ≤ r
  hs : 0 ≤ s
  bound : dist x y ≤ r+s

private theorem lens_step (h : HasMid X) (p : Lens X) :
    ∃ q : Lens X, dist p.x q.x + q.r ≤ p.r ∧ dist p.y q.y + q.s ≤ p.s ∧
      q.r + q.s = (p.r + p.s)/2 := by
  obtain ⟨z,hz⟩ := h p.x p.y
  rcases le_total p.r p.s with hr|hs
  · refine ⟨⟨p.x,z,p.r,(p.s-p.r)/2,p.hr,by linarith,?_⟩, ?_, ?_, ?_⟩
    · linarith only [hz.left,p.bound]
    · simp
    · rw [dist_comm]; dsimp; linarith only [hz.right,p.bound]
    · dsimp; ring
  refine ⟨⟨z,p.y,(p.r-p.s)/2,p.s,by linarith,p.hs,?_⟩, ?_, ?_, ?_⟩
  · linarith only [hz.right,p.bound]
  · dsimp; linarith only [hz.left,p.bound]
  · simp
  · dsimp; ring

private theorem radius_step {f : ℕ → X} {r : ℕ → ℝ}
    (h : ∀ n, dist (f n) (f (n+1)) + r (n+1) ≤ r n)
    {n m : ℕ} (hnm : n ≤ m) : dist (f n) (f m) + r m ≤ r n := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    linarith only [ih, h m, dist_triangle (f n) (f m) (f (m+1))]

private theorem lens_point [CompleteSpace X] (h : HasMid X) (p : Lens X) :
    ∃ x, dist p.x x ≤ p.r ∧ dist p.y x ≤ p.s := by
  choose step hx hy hsum using lens_step h
  let L (n : ℕ) : Lens X := Nat.rec p (fun _ q => step q) n
  have hsize (n : ℕ) : (L n).r + (L n).s = (p.r+p.s)*(1/2)^n := by
    induction n with
    | zero => rw [pow_zero,mul_one]; rfl
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← ih]
      exact (hsum (L n)).trans (by ring)
  have hl : Tendsto (fun n => (L n).r + (L n).s) atTop (𝓝 0) := by
    simpa only [hsize,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (p.r+p.s)
  have hxp {n m : ℕ} (hnm : n ≤ m) : dist (L n).x (L m).x ≤ (L n).r :=
    (le_add_of_nonneg_right (L m).hr).trans
      (radius_step (f:=fun n => (L n).x) (r:=fun n => (L n).r) (fun n => hx (L n)) hnm)
  have hc : CauchySeq (fun n => (L n).x) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
    exact ⟨n,fun m hm => (dist_comm ..).trans_lt ((hxp hm).trans_lt
      ((le_add_of_nonneg_right (L n).hs).trans_lt hn))⟩
  obtain ⟨x,hlim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, le_of_tendsto' (tendsto_const_nhds.dist hlim) (fun n => hxp (Nat.zero_le n)), ?_⟩
  rw [← add_zero p.s]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hlim)
    (tendsto_const_nhds.add hl) fun n => ?_
  have g := radius_step (f:=fun n => (L n).y) (r:=fun n => (L n).s)
      (fun n => hy (L n)) (Nat.zero_le n)
  exact (dist_triangle p.y (L n).y _).trans
    (add_le_add ((le_add_of_nonneg_right (L n).hs).trans g)
      ((dist_comm ..).trans_le (L n).bound))

theorem HasMid.hasMix [CompleteSpace X] (h : HasMid X) : HasMix X := by
  intro t ht x y
  obtain ⟨z,hx,hy⟩ := lens_point h ⟨x,y,t*dist x y,(1-t)*dist x y,
    mul_nonneg ht.1 dist_nonneg,mul_nonneg (in_flip ht).1 dist_nonneg,
      le_of_eq (by ring)⟩
  exact ⟨z,hx,(dist_comm ..).trans_le hy⟩

theorem IsMix.extend_two (hm : HasMix X) {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ 1/2)
    {x y z : X} (h : IsMix t x y z) :
    ∃ w, IsMix (2*t) x y w ∧ IsMix (1/2) x w z := by
  have hp : 0 < 1-t := by linarith
  obtain ⟨w,g⟩ := hm (show t/(1-t) ∈ Icc 0 1 from
    ⟨div_nonneg ht hp.le, (div_le_one hp).mpr (by linarith)⟩) z y
  have h0 : (1-t/(1-t))*(1-t) = 1-2*t := by
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    ring
  have gw := h.symm.comp g.symm
  rw [h0] at gw
  have gw' : IsMix (2*t) x y w := by simpa using gw.symm
  refine ⟨w,gw',?_⟩
  unfold IsMix
  rw [h.left, gw'.left, g.left, h.right, ← mul_assoc (t/(1-t)), div_mul_cancel₀ _ hp.ne']
  constructor <;> exact le_of_eq (by ring)

/-- Doubling argument: no positive element in an upper-bounded set closed under doubling
(up to moving up). -/
theorem no_double {s : Set ℝ} (hb : BddAbove s)
    (hd : ∀ a ∈ s, ∃ b ∈ s, 2*a ≤ b)
    {a : ℝ} (ha : a ∈ s) : a ≤ 0 := by
  have h : sSup s ≤ sSup s / 2 := by
    refine csSup_le ⟨a,ha⟩ fun x hx => ?_
    obtain ⟨y,hy,hxy⟩ := hd x hx
    linarith [le_csSup hb hy]
  linarith [le_csSup hb ha]

theorem Busemann.of_mid' (hm : HasMix X)
    (hmid : ∀ {x y z x' y' z' : X}, IsMix (1/2) x y z → IsMix (1/2) x' y' z' →
        dist z z' ≤ (dist x x' + dist y y') / 2) :
    Busemann X where
  exists_mix := hm
  dist_mix_mix_le {t} ht x y z x' y' z' h h' := by
    let s : Set ℝ := {d | ∃ t ∈ Icc (0:ℝ) 1, ∃ w w', IsMix t x y w ∧ IsMix t x' y' w' ∧
      d = dist w w' - ((1-t)*dist x x' + t*dist y y')}
    refine sub_nonpos.mp (no_double (s:=s) ?_ ?_ ⟨t,ht,z,z',h,h',rfl⟩)
    · refine ⟨dist x y + dist x x' + dist x' y', ?_⟩
      rintro _ ⟨t,ht,w,w',hw,hw',rfl⟩
      refine (sub_le_self _ (add_nonneg (mul_nonneg (in_flip ht).1 dist_nonneg)
        (mul_nonneg ht.1 dist_nonneg))).trans ?_
      refine (dist_triangle4 w x x' w').trans ?_
      rw [dist_comm w, hw.left, hw'.left]
      exact add_le_add (add_le_add_left (mul_le_of_le_one_left dist_nonneg ht.2) _)
        (mul_le_of_le_one_left dist_nonneg ht.2)
    rintro _ ⟨t,ht,w,w',hw,hw',rfl⟩
    rcases le_total t (1/2) with ht'|ht'
    · obtain ⟨u,hu,gu⟩ := hw.extend_two hm ht.1 ht'
      obtain ⟨u',hu',gu'⟩ := hw'.extend_two hm ht.1 ht'
      refine ⟨_, ⟨2*t, ⟨by linarith [ht.1],by linarith⟩, u,u',hu,hu',rfl⟩, ?_⟩
      linarith only [hmid gu gu']
    · obtain ⟨u,hu,gu⟩ := hw.symm.extend_two hm (in_flip ht).1 (by linarith)
      obtain ⟨u',hu',gu'⟩ := hw'.symm.extend_two hm (in_flip ht).1 (by linarith)
      refine ⟨_, ⟨_, ?_, u,u',hu.symm,hu'.symm,rfl⟩, ?_⟩
      · exact ⟨by linarith, by linarith [ht.2]⟩
      · linarith only [hmid gu gu']

theorem Busemann.of_mid [CompleteSpace X] (h : HasMid X)
    (hmid : ∀ {x y z x' y' z' : X}, IsMix (1/2) x y z → IsMix (1/2) x' y' z' →
        dist z z' ≤ (dist x x' + dist y y') / 2) :
    Busemann X := Busemann.of_mid' h.hasMix hmid

theorem strong_mix_le_of_mid (hm : HasMix X) (f : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hmid : ∀ {x y z : X}, IsMix (1/2) x y z →
      f z ≤ (f x + f y)/2 - k * dist x y ^ 2 / 4)
    {x y z : X} (hb : ∃ B : ℝ, ∀ {s : ℝ}, s ∈ Icc 0 1 →
      ∀ {w}, IsMix s x y w → f w ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hz : IsMix t x y z) :
    f z ≤ (1-t)*f x + t*f y - k*(t*(1-t))*dist x y ^ 2 := by
  let s : Set ℝ := {d | ∃ t ∈ Icc (0:ℝ) 1, ∃ w, IsMix t x y w ∧
    d = f w - ((1-t)*f x + t*f y - k*(t*(1-t))*dist x y ^ 2)}
  refine sub_nonpos.mp (no_double (s:=s) ?_ ?_ ⟨t,ht,z,hz,rfl⟩)
  · obtain ⟨B,hB⟩ := hb
    refine ⟨B - (min (f x) (f y) - k*dist x y ^ 2), ?_⟩
    rintro _ ⟨t,ht,w,hw,rfl⟩
    refine sub_le_sub (hB ht hw) (sub_le_sub ?_
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk (in_mul ht (in_flip ht)).2)
        (sq_nonneg _)))
    generalize f x = a; generalize f y = b
    linarith only [mul_le_mul_of_nonneg_left (min_le_left a b) (in_flip ht).1,
      mul_le_mul_of_nonneg_left (min_le_right a b) ht.1]
  rintro _ ⟨t,ht,w,hw,rfl⟩
  rcases le_total t (1/2) with ht'|ht'
  · obtain ⟨u,hu,gu⟩ := hw.extend_two hm ht.1 ht'
    refine ⟨_, ⟨2*t, ⟨by linarith [ht.1],by linarith⟩, u,hu,rfl⟩, ?_⟩
    have h := hmid gu
    rw [hu.left] at h
    linarith only [h]
  · obtain ⟨u,hu,gu⟩ := hw.symm.extend_two hm (in_flip ht).1 (by linarith)
    refine ⟨_, ⟨_, ?_, u,hu.symm,rfl⟩, ?_⟩
    · exact ⟨by linarith, by linarith [ht.2]⟩
    · have h := hmid gu
      rw [hu.left, dist_comm y] at h
      linarith only [h]

theorem CAT0.of_mid' (hm : HasMix X)
    (hmid : ∀ {x y z : X}, IsMix (1/2) x y z → ∀ a,
      dist a z ^ 2 ≤ (dist a x ^ 2 + dist a y ^ 2) / 2 - dist x y ^ 2 / 4) :
    CAT0 X where
  exists_strong {t} ht x y := by
    obtain ⟨z,hz⟩ := hm ht x y
    refine ⟨z,fun a => ?_⟩
    rw [← one_mul (t * (1-t))]
    refine strong_mix_le_of_mid hm (fun u => dist a u ^ 2) 1 zero_le_one ?_ ?_ ht hz
    · intro x y w h
      simpa using hmid h a
    refine ⟨(dist a x + dist x y)^2, fun {_} hs {w} hw => ?_⟩

    apply pow_le_pow_left₀ dist_nonneg
    refine (dist_triangle a x w).trans ?_
    rw [hw.left]
    exact add_le_add_right (mul_le_of_le_one_left dist_nonneg hs.2) _

theorem CAT0.of_mid [CompleteSpace X] (hm : HasMid X)
    (hmid : ∀ {x y z : X}, IsMix (1/2) x y z → ∀ a,
      dist a z ^ 2 ≤ (dist a x ^ 2 + dist a y ^ 2) / 2 - dist x y ^ 2 / 4) :
    CAT0 X := CAT0.of_mid' hm.hasMix hmid

theorem CAT0.of_exists_mid [CompleteSpace X] (h : ∀ x y : X, ∃ z, ∀ a,
      dist a z ^ 2 ≤ (dist a x ^ 2 + dist a y ^ 2) / 2 - dist x y ^ 2 / 4) :
    CAT0 X := by
  refine CAT0.of_mid ?_ ?_
  · intro x y
    obtain ⟨z,hz⟩ := h x y
    refine ⟨z,(sq_le_sq₀ dist_nonneg (mul_nonneg in_half.1 dist_nonneg)).mp ?_,
      (sq_le_sq₀ dist_nonneg (mul_nonneg (in_flip in_half).1 dist_nonneg)).mp ?_⟩
    · refine (hz x).trans ?_
      rw [dist_self]
      exact le_of_eq (by ring)
    · rw [dist_comm z]
      refine (hz y).trans ?_
      rw [dist_self,dist_comm y]
      exact le_of_eq (by ring)
  · intro x y z hz
    obtain ⟨w,hw⟩ := h x y
    have hzw : dist z w ^ 2 ≤ 0 := by
      refine (hw z).trans ?_
      rw [dist_comm z x,hz.left,hz.right]
      exact le_of_eq (by ring)
    have he : z = w := by simpa using hzw.antisymm (sq_nonneg _)
    subst z; exact hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
