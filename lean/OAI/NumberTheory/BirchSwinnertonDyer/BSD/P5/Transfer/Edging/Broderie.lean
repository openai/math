module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Edging.Edging
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Edging

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 P4 P3.Stars Long Real Horizon

public structure Lace where
  loop : Horizon → Window
  support (h) (t) : loop h t ≠ 0 → t ∈ Set.Icc (10*h.T) (19*h.T)
  rapid : RateAt (-3) (fun h => (loop h).mass)
  control : Window.Control T loop
  loss : Horizon → ℝ
  allowance (h) : ∃ a b, Allowance (-stripe (endpoint h + loop h)) a b ∧ a ≤ loss h ∧ b ≤ loss h
  flat : Flat T loss

public lemma Lace.bound (e : Lace) : ∃ c, ∀ h, (e.loop h).mass ≤ c :=
  (e.rapid.mono (by norm_num)).bounded

variable (k : ℕ) (h : Horizon)

def b : ℝ := k + 3

open P1.Room

lemma high : 1 ≤ b k := by unfold b; linarith [(Nat.cast_nonneg (α:=ℝ) k)]

def make : Padder 0.1 (b k) (bankConst 3) :=
  (nonempty_padder (by norm_num) (by norm_num) (by linarith [high k]) (bankConst_ge 3)).some

abbrev st := 10*h.T

def scroll : Seam :=
  (make k).run (debt h) (st h) _ (room_bank (st h) (0 : Fin 3) false)


def scrap : Seam := (scroll k h).cut (18*h.T)

lemma debt_level (F : Level) : (debt h).AtLevel F := (stripe_level _ F).neg

lemma scroll_level (F : Level) : (scroll k h).AtLevel F :=
  (make k).atLevel (debt_level h F) _ _ _

lemma scrap_level (F : Level) : (scrap k h).AtLevel F :=
  Seam.cut_atLevel (scroll_level k h F) _

lemma scroll_nonneg : 0 ≤ scroll k h := (make k).nonneg _ _ _ _

lemma scrap_nonneg : 0 ≤ scrap k h := Seam.cut_nonneg (scroll_nonneg k h) _

lemma scrap_le : scrap k h ≤ scroll k h := Seam.cut_le (scroll_nonneg k h) _

lemma packet : scroll k h - debt h ∈ nulls Seam := (make k).packet ..

lemma support {z} (ne : scrap k h z ≠ 0) :
    z.t ∈ Set.Icc (st h) (19*h.T) := by
  constructor
  · have g := bank_near ((make k).support (debt h) _ _
      (room_bank (st h) (0 : Fin 3) false) z (right_ne_zero_of_mul ne))
    exact le_trans (le_add_of_nonneg_right zero_le_one) g.1
  · have := (le_abs_self z.t).trans (Seam.cut_support ne).le
    linarith [h.one_le]

def loop : Window where
  toFun t := scrap k h ⟨t,1⟩
  smooth' := (scrap k h).smooth.contDiff 1
  compact' := HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ => support k h)
  nonneg' _ := scrap_nonneg k h _

lemma solid : stripe (loop k h) = scrap k h := by
  ext ⟨t,g⟩
  rw [stripe_apply]
  have x : (scroll k h).signal 1 = (scroll k h).signal g :=
    (make k).fiber (debt h) _ _ _ (by
      ext s
      change _ * debt h ⟨s,1⟩ = _ * debt h ⟨s,g⟩
      simp only [debt_apply])
  exact congrArg (fun y => P1.cutoff (18*h.T) t * y)
    (mul_left_cancel₀ (exp_pos (t/2)).ne' (congrFun x t))

lemma mass : (loop k h).mass ≤ (scroll k h).mu :=
  calc
    _ = (stripe (loop k h)).mu := (Spoke.mass_const _).symm
    _ ≤ _ := by rw [solid]; exact Profile.mu_mono (scrap_le k h)


lemma abs_st : |st h| = st h := abs_of_pos (mul_pos (by norm_num) h.pos)

lemma mass_rate : RateAt (-3.2) (fun h => (loop k h).mass) := by
  obtain ⟨j,M,hM,v⟩ := (make k).mass_bound (by linarith [high k]) Classical.ofNonempty
  refine ((((debt_rate j).offset (-4)).scale hM.le).mono (by norm_num)).le (fun h => ?_)
  refine (mass k h).trans ((v _ (debt_level h _) _ _
    (room_bank (st h) (0 : Fin 3) false)).1.trans ?_)
  rw [abs_st,mul_assoc]
  unfold st
  exact le_of_eq (by ring_nf)


def here : TimeAxis := ⟨-st h,1⟩

lemma decay : (scroll k h).HasDecay (b k) := (make k).decay ..

lemma centered (n : ℕ) :
    RateAt 2 (fun h => ((scroll k h).U (here h)).decayNorm (b k) n) := by
  obtain ⟨j,w⟩ := (make k).bound Classical.ofNonempty
  obtain ⟨M,hM,v⟩ := w n
  refine ((((debt_rate (n+j)).offset 1).scale hM.le).mono (by norm_num)).le (fun h => ?_)
  refine (v _ (debt_level h _) _ _ (room_bank (st h) (0 : Fin 3) false)).trans ?_
  rw [abs_st,mul_assoc]
  unfold st
  exact le_of_eq (by ring_nf)

lemma uncenter (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (xb : x ≤ b k) :
    RateAt (x*10+2) (fun h => (scroll k h).decayNorm x n) := by
  refine ((centered k n).offset (x*10)).le (fun h => ?_)
  have d := (decay k h).U (here h)
  have v := (d.mono xb).norm_U (here h)⁻¹ n
  have e : |((here h)⁻¹).t| = st h := by
    rw [TimeType.inv_t]; change |- -_| = _; rw [neg_neg,abs_st]
  rw [Profile.U_U,mul_inv_cancel,Profile.U_one,e,abs_of_nonneg hx] at v
  rw [mul_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left (d.norm_mono xb n) (exp_pos _).le)


lemma cutCost_nn (n) : 0 ≤ P1.cutCost n :=
  add_nonneg zero_le_one (mul_nonneg (by positivity) (P1.plateauCost_nonneg ..))

lemma norm_rate (n : ℕ) :
    RateAt (1*10+2) (fun h => (scrap k h).decayNorm 1 n) :=
  ((uncenter k n zero_le_one (high k)).scale (cutCost_nn n)).le
    (fun h => Seam.cut_norm ((decay k h).mono (high k)) _ n)

def rest : Seam := scroll k h - scrap k h

lemma rest_rate (n : ℕ) :
    RateAt (-1-↑k) (fun h => (rest k h).decayNorm (1/4) n) := by
  refine ((((uncenter k n (by linarith [high k]) le_rfl).scale (cutCost_nn n)).offset
    ((1/4-b k)*18)).mono (by unfold b; linarith [(Nat.cast_nonneg (α:=ℝ) k)])).le (fun h => ?_)
  rw [mul_assoc]
  exact Seam.cut_tail_norm (decay k h) (by linarith [high k]) _ _


lemma null : -stripe (endpoint h + loop k h) - rest k h ∈ nulls Seam := by
  have plus (x y : Window) : stripe (x+y) = stripe x + stripe y := by
    ext z
    change stripe _ z = stripe x z + stripe y z
    rw [stripe_apply,stripe_apply,stripe_apply]
    rfl
  rw [plus,solid]
  convert (nulls Seam).neg_mem (packet k h) using 1
  unfold rest debt
  abel

lemma ctrl {e : Horizon → ℕ}
    (h : ∀ n, ExpLin T (fun i => (scrap (e i) i).decayNorm 1 n)) :
    Window.Control T (fun i => loop (e i) i) := by
  have ctl : Controlled T (fun i => scrap (e i) i) :=
    ⟨⟨Classical.ofNonempty,fun i => scrap_level ..⟩,
      1,by norm_num,fun _ => Seam.cut_decay .., h⟩
  have sh : Seam.Short T (fun i => scrap (e i) i) :=
    Seam.Short.cut _ ((Lin.refl T).const_mul 18)
  simp only [← solid] at ctl sh
  exact (Spoke.Ctrl.of_seam (fun i => Spoke.Valid.const (loop (e i) i)) ctl sh).window_at (fun _ => 1)

public theorem lace : Nonempty Lace := by
  let F : Level := Classical.ofNonempty
  obtain ⟨j,M,hM,g⟩ := Seam.exists_allowance_le F
  obtain ⟨e,u,v,w⟩ := slow
    (fun k h => M * (rest k h).decayNorm (1/4) j)
    (fun k h => (loop k h).mass)
    (fun k n h => (scrap k h).decayNorm 1 n)
    _ (fun k => ((rest_rate k j).scale hM.le).le (fun _ =>
      (abs_of_nonneg (mul_nonneg hM.le (Profile.decayNorm_nonneg ..))).le))
    mass_rate norm_rate
  exact ⟨{
    loop := fun h => loop (e h) h
    support := fun _ _ => support _ _
    rapid := v
    control := ctrl (fun n => (w n).expLin (fun _ => Profile.decayNorm_nonneg ..))
    loss := _
    allowance := fun h =>
      let ⟨_,_,t,a⟩ := g (rest (e h) h) ((scroll_level _ _ F).sub (scrap_level ..))
      ⟨_,_,t.congr (null ..),a⟩
    flat := u
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Edging
