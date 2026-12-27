module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Diagonal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Radial bills

Meter the bill for a diagonal of exponentially-decaying weights between
two constant batches. We use binary sandwiching.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2
open scoped Classical

variable {e : Env} {A P Q R S : Slot} [Live A]

@[simp] theorem play_diag (f : ∀ n, P n → ℂ) {n} (v : Vec P n) (i) :
    play (diagOp f) n v i = f n i * v i := by
  simp [play_sum_entries,Matrix.diagonal_apply]

variable [Live P] [Span e P] [Live Q] [Span e Q] [Live R] [Span e R] [Live S] [Span e S]

theorem cost_graph (f : ∀ n, P n → Q n) :
    e.Cost (graph ℂ f) 0 := by
  apply cost_entries (.const 1)
  exact Eventually.of_forall fun n i j => by simp [graph]; split <;> simp


variable (x y : Cloud e A)

/-- Coordinate submatrix test. -/
theorem bill_submatrix {f : Op Q P} {g : Op S R} (hg : e.Tame g)
    (h : ∀ᶠ n in e.u, ∃ (i : Q n → S n) (j : P n → R n),
      ∀ u v, f n u v = g n (i u) (j v)) :
    bill (batch P x) (air f) (batch Q y) ≤ bill (batch R x) (air g) (batch S y) := by
  have : ∀ n, Nonempty (S n) := Live.nonempty
  have : ∀ n, Nonempty (R n) := Live.nonempty
  obtain ⟨i,hi⟩ := eventually_select h
  obtain ⟨j,hj⟩ := eventually_select hi
  rw [bill_alike ((cost_graph i).tr.tame.mm (hg.mm (cost_graph j).tame)) (by
    filter_upwards [hj] with n hn
    ext u v : 2
    simp only [mm_apply,tr_graph_mm_apply,mm_graph_apply,hn])]
  exact (bill_after (hg.mm (cost_graph j).tame) (.batchFree (cost_graph i).tr y)).trans
    (bill_before hg (.batchFree (cost_graph j) x))

def radial (L : Run e) (z : ℕ → ℝ) (d : ℝ) : Op L.slot L.slot :=
  diagOp fun n j => Real.exp (-(z n + d * (j.1 : ℝ)))

variable (L : Run e) {z : ℕ → ℝ} {a d : ℝ}

theorem limit_next (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (d : ℝ) :
    Tendsto (fun n => e.lam n * (z n + d * L n)) e.u (𝓝 (a+d*L.w)) :=
  (hz.add (L.limit.const_mul d)).congr (fun n => by ring)


theorem radial_inv_mm :
    radial L (-z) (-d) ◆ radial L z d = 1 := by
  apply play_ext'; intro n v; funext i
  simp only [play_mm, radial, play_diag, play_one, ← mul_assoc, Pi.neg_apply,
    ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf; simp

theorem cost_radial (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d) :
    e.Cost (radial L z d) (-a) := by
  apply Place.Cost.diag
  intro t ht
  filter_upwards [pays_exp (f:=fun n => -z n) (by simpa using hz.neg) t ht] with n hn j
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
  exact (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (by positivity)))).trans hn

theorem cost_radial_inv (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d) :
    e.Cost (radial L (-z) (-d)) (a+d*L.w) := by
  apply Place.Cost.diag
  intro t ht
  filter_upwards [pays_exp (limit_next L hz d) t ht] with n hn j
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
  refine (Real.exp_le_exp.mpr ?_).trans hn
  rw [Pi.neg_apply, neg_mul,neg_add,neg_neg,neg_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast j.2.le) hd)


namespace Meter

def charge (z : ℕ → ℝ) (d : ℝ) :=
  bill (batch L.slot x) (air (radial L z d)) (batch L.slot y)

theorem mono (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d)
    (M : Run e) (hle : ∀ᶠ n in e.u, L n ≤ M n) :
    charge x y L z d ≤ charge x y M z d := by
  apply bill_submatrix x y (cost_radial M hz hd).tame
  filter_upwards [hle] with n hn
  refine ⟨Fin.castLE hn, Fin.castLE hn, fun i j => ?_⟩
  simp [radial,Matrix.diagonal_apply]


theorem double (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d) :
    charge x y L.double z d = charge x y L z d +
      charge x y L (fun n => z n + d * L n) d := by
  let z' (i : Fin 2) (n) := z n + i.val * (d * L n)
  let f i := radial L (z' i) d
  have z0 : z' 0 = z := by funext; simp [z']
  have z1 : z' 1 = fun n => z n + d * L n := by funext; simp [z']
  have hf (i) : e.Tame (f i) := by
    fin_cases i
    · exact (cost_radial L (by change Tendsto (fun n => _ * z' 0 n) _ (𝓝 a); rw [z0]; exact hz) hd).tame
    · change e.Tame (radial L (z' 1) d); rw [z1]
      exact (cost_radial L (limit_next L hz d) hd).tame
  let g := radial L.double z d
  let p (n) : (tag (Fin 2) * L.slot).atIdx n ≃ L.double.slot.atIdx n := finProdFinEquiv
  have ent (n) (i j : (tag (Fin 2) * L.slot).atIdx n) :
      blocks f n i j = g n (p n i) (p n j) := by
    have k := play_key (f:=blocks f) j i
    rw [play_blocks] at k
    rw [← k]
    simp only [f,g,radial,play_diag,play_take,diagOp_apply,Matrix.diagonal_apply,
      Equiv.apply_eq_iff_eq]

    change _ * key j i = _
    have v : (p n i).val = i.2.val + L n * i.1.val := rfl
    rw [v]
    simp [key,Pi.single_apply,z']
    split; · ring_nf
    simp
  calc
    _ = bill (batch _ x) (air (blocks f)) (batch _ y) := by
      apply le_antisymm
      · apply bill_submatrix x y (tame_blocks hf)
        exact Eventually.of_forall (fun n =>
          ⟨(p n).symm,(p n).symm, fun i j => by rw [ent,Equiv.apply_symm_apply,Equiv.apply_symm_apply]⟩)
      · exact bill_submatrix x y (cost_radial _ hz hd).tame
          (Eventually.of_forall fun n => ⟨p n,p n, ent n⟩)
    _ = _ := by
      rw [← pack_const, ← pack_const y,bill_blocks hf, Fin.sum_univ_two]
      simp only [f,z0,z1]; rfl


theorem halves :
    ∃ M N : Run e, M.w = L.w/2 ∧ N.w = L.w/2 ∧
      (∀ᶠ n in e.u, M.double n ≤ L n) ∧ (∀ᶠ n in e.u, L n ≤ N.double n) := by
  let f (n) := max (L n / 2) 1
  have h := L.limit.div_const 2
  have h' := h.sub e.tendsto
  rw [sub_zero] at h'
  have et := L.tendsto.eventually (eventually_ge_atTop 2)
  have hf : Tendsto (fun n => e.lam n * f n) e.u (𝓝 (L.w/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      rw [mul_div_assoc, show e.lam n * ((L n : ℝ)/2) - e.lam n =
        e.lam n * (L n/2 - 1) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (e.pos n).le
      rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
      exact_mod_cast (show L n ≤ (f n + 1)*2 by dsimp [f]; omega)
    · filter_upwards [et] with n hn
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (e.pos n).le
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show f n * 2 ≤ L n by dsimp [f]; omega)

  have plus : Tendsto (fun n => e.lam n * ((f n + 1 : ℕ) : ℝ)) e.u (𝓝 (L.w/2)) := by
    simpa [mul_add] using hf.add e.tendsto
  have wp := half_pos L.wp
  refine ⟨.bySize f (fun _ => by unfold f; omega) wp hf,
    .bySize (fun n => f n + 1) (fun _ => Nat.succ_pos _) wp plus, Run.bySize_w ..,
    Run.bySize_w ..,et.mono (fun n hn => ?_),Eventually.of_forall fun n => ?_⟩
  · change 2 * f n ≤ L n; unfold f; omega
  · change L n ≤ 2 * (f n + 1); unfold f; omega


open MeasureTheory intervalIntegral

theorem error (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d) (n : ℕ) :
    |d * charge x y L z d - ∫ t in a..a+d*L.w, gap x (shift t y)| ≤
      d*L.w / 2^n * (gap x (shift a y) - gap x (shift (a+d*L.w) y)) := by
  let G t := gap x (shift t y)
  have hm : Antitone G := fun _ _ h => gap_mono le_rfl (shift_mono h le_rfl)
  have hi (a b) : IntervalIntegrable G volume a b := hm.intervalIntegrable
  change |d * charge x y L z d - ∫ t in a..a+d*L.w, G t| ≤
    d*L.w / 2^n * (G a - G (a+d*L.w))
  induction n generalizing L z a with
  | zero =>
    rw [pow_zero,div_one]
    have ab := le_add_of_nonneg_right (a:=a) (mul_nonneg hd L.wp.le)
    have lo := integral_mono_on ab intervalIntegrable_const (hi _ _) (fun _ h => hm h.2)
    have up := integral_mono_on ab (hi _ _) intervalIntegrable_const (fun _ h => hm h.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at lo up
    have pu : charge x y L z d ≤ L.w * G a := bill_batch_upper (cost_radial L hz hd)

    have pl : L.w * G (a+d*L.w) ≤ charge x y L z d :=
      bill_batch_lower (cost_radial L hz hd).tame (cost_radial_inv L hz hd)
        (Eventually.of_forall fun _ => by rw [radial_inv_mm])
    rw [abs_le]
    constructor
    · linear_combination up + d * pl
    · linear_combination lo + d * pu
  | succ n ih =>
    have half (P : Run e) (h : P.w = L.w/2) :
        |d * charge x y P.double z d - ∫ t in a..a+d*L.w, G t| ≤
          d * L.w / 2^(n+1) * (G a - G (a+d*L.w)) := by
      have i := ih P hz
      have j := ih P (limit_next P hz d)
      rw [show a+d*P.w+d*P.w=a+d*L.w by rw [h]; ring] at j
      rw [double x y P hz hd, mul_add,
        ← integral_add_adjacent_intervals (hi a (a+d*P.w)) (hi _ _),add_sub_add_comm]
      refine (abs_add_le ..).trans ((add_le_add i j).trans ?_)
      rw [← mul_add,sub_add_sub_cancel,h]
      exact le_of_eq (by ring)
    obtain ⟨M,N,m,n',lo,up⟩ := halves L
    exact abs_le.mpr
      ⟨(abs_le.mp (half M m)).1.trans
        (sub_le_sub (mul_le_mul_of_nonneg_left (mono x y _ hz hd L lo) hd) le_rfl),
       (sub_le_sub (mul_le_mul_of_nonneg_left (mono x y _ hz hd _ up) hd) le_rfl).trans
        (abs_le.mp (half N n')).2⟩

end Meter


theorem bill_radial (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d) :
    d * bill (batch L.slot x) (air (radial L z d)) (batch L.slot y) =
      ∫ t in a..a+d*L.w, gap x (shift t y) := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine ge_of_tendsto' (x:=atTop) ?_ (Meter.error x y L hz hd)
  simpa using ((tendsto_const_nhds (x:=d*L.w)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const
      (gap x (shift a y) - gap x (shift (a+d*L.w) y))


open Set MeasureTheory intervalIntegral


private theorem tail_gap (a b : ℝ) (hb : 0 ≤ b) :
    (∫ t in a..a+b, gap x (shift t y)) +
      (∫ t in Ioi b, gap x (shift t (shift a y))) = area x (shift a y) / 2 := by
  have e := integral_comp_add_left (a:=0) (b:=b) (fun t => gap x (shift t y)) a
  rw [add_zero] at e
  simp only [add_comm a, ← shift_shift] at e
  rw [add_comm a b, ← e, integral_interval_add_Ioi (integrableOn_gap ..)
    ((integrableOn_gap ..).mono_set (Ioi_subset_Ioi hb))]
  unfold area; ring

theorem bill_radial_delta (hz : Tendsto (fun n => e.lam n * z n) e.u (𝓝 a)) (hd : 0 ≤ d)
    {y'} (h : y' ≤ y) (ha : shift a y ≤ x) :
    d * (bill (batch L.slot x) (air (radial L z d)) (batch L.slot y') -
      bill (batch L.slot x) (air (radial L z d)) (batch L.slot y)) ≤
      (dist x y' ^ 2 - dist x y ^ 2) / 2 + a * (vol y' - vol y) := by
  rw [mul_sub,bill_radial x y' L hz hd,bill_radial x y L hz hd]
  have hp := mul_nonneg hd L.wp.le
  have k := shift_mono (le_refl a) h
  have tail := MeasureTheory.integral_mono
    ((integrableOn_gap ..).mono_set (Ioi_subset_Ioi hp))
    ((integrableOn_gap ..).mono_set (Ioi_subset_Ioi hp))
    (fun _ => gap_mono (le_refl x) (shift_mono le_rfl k))

  have v {u : Cloud e A} (hu : shift a u ≤ x) := (near x (shift a u)).area_sum
  have v1 := v ha
  have v2 := v (k.trans ha)
  rw [dist_sq_shift_right, area_of_le ha] at v1
  rw [dist_sq_shift_right, area_of_le (k.trans ha)] at v2
  linear_combination tail + tail_gap x y' a _ hp - tail_gap x y a _ hp + v2 / 2 - v1 / 2

theorem bill_radial_area (hd : 0 ≤ d) (h : x ≤ shift (d * L.w) y) :
    d * bill (batch L.slot x) (air (radial L 0 d)) (batch L.slot y) = area x y / 2 := by
  rw [bill_radial x y L (a:=0) (by simp) hd]
  have k := tail_gap x y 0 _ (mul_nonneg hd L.wp.le)
  rw [shift_zero, show (∫ t in Ioi (d * L.w), gap x (shift t y)) = 0 from ?_, add_zero] at k
  · exact k
  · apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun t ht => gap_of_le (h.trans (shift_mono (le_of_lt ht) le_rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
