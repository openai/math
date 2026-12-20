module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Seed
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Average
import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Steps, rate identities. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

lemma quad_scale (c : ℝ) (t : Mat) (x : Vec) :
    (c • t).quad x = c * t.quad x := map_smul (quad x) c t

lemma bill_scale (β : ℝ) (x y : Vec) (c : ℝ) (t : Mat) :
    bill β x y (c • t) = c^2 * bill β x y t := by
  rw [bill, bill, quad_scale, quad_scale, Herm.mat_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

lemma det_scale (c : ℝ) (t : Mat) : (c • t).det = c^2 * t.det := by
  simp [Herm.det_eq]

lemma det_outer (x : Vec) : (Herm.outer x).det = 0 := by
  simp only [Herm.det_eq, Matrix.det_fin_two, Herm.outer_apply, star_trivial]
  ring

lemma turnMat_zero (r : Dir) : turnMat r 0 = 0 := by
  cases r <;> simp [turnMat]

def turnMatL (r : Dir) : Mat →ₗ[ℝ] Mat where
  toFun := turnMat r
  map_add' t u := by cases r <;> simp [turnMat, add_smul]
  map_smul' c t := by cases r <;> simp [turnMat, mul_smul]

def scaledL (δ c : ℝ) (r : Dir) : Mark →ₗ[ℝ] Mark :=
  (c^2 • LinearMap.fst ..).prod (δ^2 • (turnMatL r).comp (LinearMap.snd ..))

namespace Pack

variable (P : Pack) (δ c k β : ℝ) (r : Dir)

lemma step_av (f : Mark → ℝ) :
    (P.step δ c r).av f = P.av (fun z => f (scaled δ c r z)) := rfl

lemma step_ae (f : Mark → Prop) (h : P.ae (fun z => f (scaled δ c r z))) :
    (P.step δ c r).ae f := by
  rintro _ ⟨i,hp,rfl⟩
  exact h _ ⟨i,hp,rfl⟩

lemma step_centered (h : P.Centered) : (P.step δ c r).Centered := by
  have a := congrArg (scaledL δ c r) h
  simp only [map_sum, map_smul, map_zero] at a
  exact a

/-- Rates for a main step. -/
def mainRate : Test → ℝ
  | .h i => k^4 * P.h i
  | .d w => P.d w
  | .fee x y => k^4 * P.test β (.fee x y)
  | .mix x w => k^2 * P.av (fun z => z.1.quad x * z.2.quad w)
  | .det => P.av (fun z => z.2.det)

/-- Rates for a correction step. -/
def correctRate (i : Fin 3) : Test → ℝ
  | .d w => P.d (turn (some i) *ᵥ w)
  | _ => 0

lemma step_fee (x y : Vec) :
    (P.step δ c r).test β (.fee x y) = c^4 * P.test β (.fee x y) := by
  rw [test, step_av, test]
  simp only [scaled, bill_scale]
  rw [P.av_mul]
  dsimp [step]
  ring

lemma step_main (hδ : δ ≠ 0) (t : Test) :
    (P.step δ (δ*k) none).test β t / δ^4 = P.mainRate k β t := by
  rw [div_eq_iff (pow_ne_zero 4 hδ)]
  cases t with
  | h => dsimp [test, step, mainRate]; ring
  | d => simp [test, step, mainRate, turn, mul_comm]
  | fee => rw [step_fee, mainRate]; ring
  | det =>
    simp only [test, step_av, scaled, turnMat, mainRate, det_scale]
    rw [P.av_mul]
    ring
  | mix =>
    simp only [test, step_av, scaled, turnMat, mainRate, quad_scale]
    rw [mul_comm (_ * P.av _), ← P.av_mul, ← P.av_mul]
    exact P.congr (by intros; ring)

lemma step_correct (hδ : δ ≠ 0) (i : Fin 3) (t : Test) :
    (P.step δ 0 (some i)).test β t / δ^4 = P.correctRate i t := by
  rw [div_eq_iff (pow_ne_zero 4 hδ)]
  cases t with
  | h => simp [test, step, correctRate]
  | d => simp [test, step, correctRate, mul_comm]
  | fee => simp [step_fee, correctRate]
  | det =>
    simp [test, step_av, scaled, turnMat, correctRate, det_scale, det_outer, av_const]
  | mix =>
    simp only [test, step_av, scaled, quad_scale, correctRate]
    simp [av_const]

lemma pot_main :
    (P.step δ c none).pot = δ^4 * P.pot := by
  rw [pot, step_av, pot, ← P.av_mul]
  refine P.congr fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaled]
  simp only [turnMat, coef_smul]
  ring

lemma pot_correct (i : Fin 3) :
    (P.step δ c (some i)).pot = δ^4 * P.av (fun z => z.2 0 0 ^ 2) := by
  rw [pot, step_av, ← P.av_mul]
  refine P.congr fun z _ => ?_
  simp only [scaled, turnMat, coef_smul, coef_axis]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left rfl]; ring
  · intro j _ hj; simp [hj]

structure Tiny (η : ℝ) : Prop where
  bound : (P.step δ (δ*k) none).ae (fun z => ∀ i j, |z.1 i j| ≤ 1)
  cube : (P.step δ (δ*k) none).ae (Cube η)
  correct (i : Fin 3) : (P.step δ 0 (some i)).ae (Cube η)

private lemma ae_eventually {f : ℝ → Mark → Prop}
    (h : ∀ z, ∀ᶠ δ in 𝓝 0, f δ z) :
    ∀ᶠ δ in 𝓝 0, P.ae (f δ) := by
  filter_upwards [eventually_all.mpr (fun i => h (P.z i))] with _ ha
  rintro _ ⟨i,_,rfl⟩
  exact ha i

lemma tiny_eventually {η : ℝ} (hη : 0 < η) : ∀ᶠ δ in 𝓝 0, P.Tiny δ k η := by
  have b : ∀ᶠ δ in 𝓝 (0 : ℝ), P.ae (fun z => ∀ i j, |(δ*k)^2 * z.1 i j| ≤ 1) := by
    refine P.ae_eventually fun z => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact ((((tendsto_id.mul_const k).pow 2).mul_const (z.1 i j)).abs).eventually
      (ge_mem_nhds (by simp))
  have q : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ r : Dir,
      P.ae (fun z => ∀ j, |coef (δ^2 • turnMat r z.2) j| ≤ η) := by
    refine eventually_all.mpr fun r => P.ae_eventually fun z => eventually_all.mpr fun j => ?_
    simp only [coef_smul]
    exact (((tendsto_id.pow 2).mul_const (coef (turnMat r z.2) j)).abs).eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [b,q] with δ hb hq
  exact ⟨P.step_ae _ _ _ _ hb, P.step_ae _ _ _ _ (hq none),
    fun i => P.step_ae _ _ _ _ (hq (some i))⟩

lemma step_blank (ha : P.ae (fun z => z.2 = 0)) (hd : ∀ w, P.d w = 0) :
    (P.step δ 0 r).Blank where
  ae := P.step_ae _ _ _ _ (by intro z hz; simp [scaled, ha z hz, turnMat_zero])
  h _ := by simp [step]
  d _ := by simp [step, hd]
  e _ _ := by simp [step]

lemma step_sweet {η b : ℝ}
    (ha : P.Centered)
    (hb : ∀ i j, P.av (fun z => z.1 i j ^ 2) ≤ b)
    (ht : P.Tiny δ k η) :
    (P.step δ (δ*k) none).Sweet ((k^4 * b) * δ^4) where
  center := P.step_centered _ _ _ ha
  bound := ht.bound
  sq i j := by
    rw [step_av]
    calc
      _ = (δ*k)^4 * P.av (fun z => z.1 i j ^ 2) := by
        rw [← P.av_mul]
        refine P.congr fun z _ => ?_
        simp only [scaled, Herm.smul_apply, smul_eq_mul]
        ring
      _ ≤ _ := by cash [hb i j]

end Pack

namespace Seed

def kit (s : Seed) (k η : ℝ) (N : ℕ) : Kit :=
  let δ := (N : ℝ)⁻¹
  { Reach := s.reach N
    q := δ^4
    η := η
    A := s.day.step δ (δ*k) none
    B := s.night.step δ (δ*k) none
    C := fun i => s.day.step δ 0 (some i)
    D := fun i => s.night.step δ 0 (some i) }

variable {s : Seed} {k η r b c : ℝ} {N : ℕ}

lemma Valid.works (hs : s.Valid) (hN : 0 < N) : (s.kit k η N).Works where
  seed := ⟨_, hs.init hN 0 none, s.night.step_blank _ _ hs.night_zero hs.night_free⟩
  main P ok hp := hs.app hN _ _ P hp ok
  correct _ P ok hp := hs.app hN _ _ P hp ok

lemma Valid.speed (hs : s.Valid) (hN : 0 < N) (hη : 0 < η) (hu : η ≤ 1/2)
    (hd : s.day.Centered)
    (hn : s.night.Centered)
    (hdb : ∀ i j, s.day.av (fun z => z.1 i j ^ 2) ≤ b)
    (hnb : ∀ i j, s.night.av (fun z => z.1 i j ^ 2) ≤ b)
    (hl : r * s.day.pot ≤ 1/8)
    (hg : c ≤ s.day.av (fun z => z.2 0 0 ^ 2))
    (ht : s.day.Tiny (N:ℝ)⁻¹ k η)
    (ht' : s.night.Tiny (N:ℝ)⁻¹ k η) :
    (s.kit k η N).Speed r (k^4 * b) c where
  q_pos := by dsimp [kit]; positivity
  η_pos := hη
  η_le := hu
  a_sweet := s.day.step_sweet _ _ hd hdb ht
  a_cube := ht.cube
  a_low := by dsimp [kit]; rw [Pack.pot_main]; cash
  b_sweet := s.night.step_sweet _ _ hn hnb ht'
  b_zero := s.night.step_ae _ _ _ _ (by intro z hz; simp [scaled, hs.night_zero z hz, turnMat])
  c_center _ := s.day.step_centered _ _ _ hd
  c_ae i z hz := by
    refine ⟨?_, ht.correct i z hz, ?_⟩
    · obtain ⟨_,_,rfl⟩ := hz; simp [kit, Pack.step, scaled]
    · obtain ⟨_,_,rfl⟩ := hz; intro j hj; simp [kit, Pack.step, scaled, turnMat, coef_smul, coef_axis, hj]
  c_gain _ := by dsimp [kit]; rw [Pack.pot_correct]; cash
  d_blank _ := s.night.step_blank _ _ hs.night_zero hs.night_free

end Seed

private def lo : Vec := ![1,0]
private def hi : Vec := ![0,1]
private def up : Vec := ![1,1]

private lemma lo_quad (t : Mat) : t.quad lo = t 0 0 := by
  simp [lo, Herm.quad_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma hi_quad (t : Mat) : t.quad hi = t 1 1 := by
  simp [hi, Herm.quad_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

private lemma up_quad (t : Mat) : t.quad up = t 0 0 + t 1 1 + 2 * t 0 1 := by
  simp [up, Herm.quad_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two, t.symm 1 0]
  ring

private lemma eq_det (t : Mat) :
    t.det = (2 * (t.quad lo * t.quad hi) - t.quad up * t.quad up -
      t.quad lo * t.quad lo - t.quad hi * t.quad hi + 2 * (t.quad lo * t.quad up) +
      2 * (t.quad hi * t.quad up))/4 := by
  rw [Herm.det_eq, Matrix.det_fin_two, t.symm 1 0, lo_quad, hi_quad, up_quad]
  ring

private lemma entry_sq (t : Mat) (i j : Fin 2) :
    t i j ^ 2 ≤ t.quad lo ^ 2 + t.quad hi ^ 2 + t.quad up ^ 2 := by
  rw [lo_quad, hi_quad]
  have aux {a b c z : ℝ} (hz : z = a+b+2*c) : c^2 ≤ a^2+b^2+z^2 := by
    cash [sq_nonneg (a+c), sq_nonneg (b+c), sq_nonneg (z-c)]
  fin_cases i <;> fin_cases j
  · change (t 0 0)^2 ≤ _; cash
  · exact aux (up_quad t)
  · change (t 1 0)^2 ≤ _; rw [t.symm 1 0]; exact aux (up_quad t)
  · change (t 1 1)^2 ≤ _; cash

private lemma pot_sq (t : Mat) :
    ∑ i, coef t i ^ 2 ≤ 16 * (t.quad lo ^ 2 + t.quad hi ^ 2 + t.quad up ^ 2) := by
  have h := entry_sq t 0 1
  rw [lo_quad, hi_quad] at *
  simp [coef, Fin.sum_univ_three]
  cash [sq_nonneg (t 0 0 + t 0 1), sq_nonneg (t 1 1 + t 0 1)]

variable {β α a : ℝ}

theorem Clean.bound {P : ℕ → Pack} (h : Clean β P) :
    ∃ b, ∀ᶠ n in atTop, ∀ i j, (P n).av (fun z => z.1 i j ^ 2) ≤ b := by
  obtain ⟨x,hx⟩ := h.tight lo
  obtain ⟨y,hy⟩ := h.tight hi
  obtain ⟨z,hz⟩ := h.tight up
  refine ⟨x+y+z,?_⟩
  filter_upwards [hx,hy,hz] with n hx hy hz i j
  refine le_trans ?_ (add_le_add (add_le_add hx hy) hz)
  rw [← Pack.av_add, ← Pack.av_add]
  exact (P n).mono fun _ _ => entry_sq _ _ _

namespace Spark

variable {s : ℕ → Seed} (h : Spark β α s)
include h

lemma pot_bound : ∃ b, ∀ᶠ n in atTop, (s n).day.pot ≤ b := by
  have H := (((h.gram lo lo).add (h.gram hi hi)).add (h.gram up up)).const_mul 16
  simp only [← pow_two] at H
  refine ⟨_, (H.eventually (ge_mem_nhds (lt_add_one _))).mono (fun n hn => le_trans ?_ hn)⟩
  rw [← Pack.av_add, ← Pack.av_add, ← Pack.av_mul]
  exact (s n).day.mono fun _ _ => pot_sq _

lemma gain : ∀ᶠ n in atTop, α ≤ (s n).day.av (fun z => z.2 0 0 ^ 2) := by
  have H := h.gram lo lo
  simp only [lo_quad, ← pow_two] at H
  apply H.eventually
  apply le_mem_nhds
  simp [lo, dotProduct, Fin.sum_univ_two]
  cash [h.alpha_pos]

lemma det : Tendsto (fun n => (s n).day.av (fun z => z.2.det)) atTop (𝓝 0) := by
  have H := (((((((h.gram lo hi).const_mul 2).sub (h.gram up up)).sub (h.gram lo lo)).sub
    (h.gram hi hi)).add ((h.gram lo up).const_mul 2)).add
    ((h.gram hi up).const_mul 2)).mul_const (4:ℝ)⁻¹
  simp only [eq_det, div_eq_mul_inv, Pack.av_add, Pack.av_sub, Pack.av_mul, Pack.av_mul']
  convert H using 2
  simp [lo, hi, up, dotProduct, Fin.sum_univ_two]
  ring

lemma day_rate {k r : ℝ} (hk : k^2 * α = a / r) (t : Test) :
    Tendsto (fun n => (s n).day.mainRate k β t) atTop (𝓝 (target a t / r)) := by
  cases t with
  | h i => simpa [Pack.mainRate, target] using (h.day.small_h i).const_mul (k^4)
  | d w => simpa [Pack.mainRate, target] using h.day.small_d w
  | fee x y => simpa [Pack.mainRate, target] using (h.day.calib x y).const_mul (k^4)
  | det => simpa [Pack.mainRate, target] using h.det
  | mix x w =>
    rw [target, mul_div_right_comm, ← hk, mul_assoc]
    exact (h.mix x w).const_mul (k^2)

lemma night_rate (k : ℝ) (t : Test) :
    Tendsto (fun n => (s n).night.mainRate k β t) atTop (𝓝 0) := by
  cases t with
  | h i => simpa [Pack.mainRate] using (h.night.small_h i).const_mul (k^4)
  | d w => exact h.night.small_d w
  | fee x y => simpa [Pack.mainRate] using (h.night.calib x y).const_mul (k^4)
  | det =>
    simp only [Pack.mainRate]
    refine tendsto_const_nhds.congr' (.of_forall fun n => Eq.symm ?_)
    exact (s n).night.ident (fun z hz => by simp [(h.valid n).night_zero z hz, Herm.det_eq])
  | mix x w =>
    simp only [Pack.mainRate]
    refine tendsto_const_nhds.congr' (.of_forall fun n => Eq.symm (mul_eq_zero_of_right _ ?_))
    exact (s n).night.ident (fun z hz => by simp [(h.valid n).night_zero z hz, Herm.quad_eq])

lemma correct_rate (i : Fin 3) (t : Test) :
    Tendsto (fun n => (s n).day.correctRate i t) atTop (𝓝 0) := by
  cases t <;> simp only [Pack.correctRate]
  case d => exact h.day.small_d _
  all_goals exact tendsto_const_nhds

lemma runs (ha : 0 < a) :
    ∃ (N : ℕ → ℕ) (η : ℕ → ℝ) (k r H : ℝ), (∀ n, 0 < N n) ∧
      Runs β a r H α (fun n => (s n).kit k (η n) (N n)) := by
  have hα := h.alpha_pos
  obtain ⟨u,hu⟩ := h.day.bound
  obtain ⟨v,hv⟩ := h.night.bound
  let b := max (max u v) 1
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨x,hx⟩ := h.pot_bound
  obtain ⟨r,hr,hrx⟩ : ∃ r : ℝ, 0 < r ∧ r * x ≤ 1/8 := by
    refine ⟨1 / (8 * max x 1), ?_, ?_⟩ <;> cash
  obtain ⟨k,hk,hka⟩ : ∃ k : ℝ, 0 < k ∧ k^2 * α = a / r := by
    refine ⟨Real.sqrt (a / r / α), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hα.ne']
  let η := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hη : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hηp (n) : 0 < η n := by dsimp [η]; positivity
  have hd : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hs (n : ℕ) : ∃ N : ℕ, n < N ∧
      (s n).day.Tiny (N:ℝ)⁻¹ k (η n) ∧ (s n).night.Tiny (N:ℝ)⁻¹ k (η n) :=
    ((eventually_gt_atTop n).and (hd.eventually
      (((s n).day.tiny_eventually k (hηp n)).and
        ((s n).night.tiny_eventually k (hηp n))))).exists
  choose N hN ht ht' using hs
  have hp (n) : 0 < N n := (Nat.zero_le n).trans_lt (hN n)
  have hd' (n) : (N n:ℝ)⁻¹ ≠ 0 := by have := hp n; positivity
  refine ⟨N,η,k,r,k^4*b,hp,hr,by positivity,hα,fun n => (h.valid n).works (hp n),
    ?_,?_,hη,?_,?_,?_⟩
  · filter_upwards [hu,hv,hx,h.gain,hη.eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hu hv hx hg he
    apply (h.valid n).speed (hp n) (hηp n) he (h.day.center n) (h.night.center n)
      ?_ ?_ ((mul_le_mul_of_nonneg_left hx hr.le).trans hrx) hg (ht n) (ht' n)
    · exact fun i j => (hu i j).trans ((le_max_left ..).trans (le_max_left ..))
    · exact fun i j => (hv i j).trans ((le_max_right ..).trans (le_max_left ..))
  · have hN' := tendsto_atTop_mono (fun n => (hN n).le) tendsto_id
    simpa [Seed.kit, Function.comp_def] using (hd.comp hN').pow 4
  · intro t
    exact (h.day_rate hka t).congr fun n => (Pack.step_main _ _ _ _ (hd' n) _).symm
  · intro t
    exact (h.night_rate k t).congr fun n => (Pack.step_main _ _ _ _ (hd' n) _).symm
  · intro i t
    exact (h.correct_rate i t).congr fun n => (Pack.step_correct _ _ _ (hd' n) _ _).symm

end Spark

theorem germination [Stopping] : Germination where
  grow ha _ h := by
    obtain ⟨_,_,_,_,_,hp,hr⟩ := h.runs ha
    obtain ⟨P,hP⟩ := Stopping.run hr
    exact ⟨_,P,hp,hP⟩

end OAI.NumberTheory.BSD.C11.E.Walk
