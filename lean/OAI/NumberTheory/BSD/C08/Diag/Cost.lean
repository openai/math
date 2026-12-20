module

public import OAI.NumberTheory.BSD.C09.Wave.Profile
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open Filter Topology Set Profile

/-- Pairwise loss data on profiles, parametrized by **actual** widths. -/
@[ext]
structure Cost (G : PhaseGroup) where
  loss : Profile G → ℝ → ℝ → ℝ

namespace Cost

variable {G : PhaseGroup} (C : Cost G)

/-- Finite-price profiles. -/
structure Regular (P : Profile G) : Prop where
  lsc : P.Lsc
  bdd : ∃ c, ∀ w v, C.loss P w v ≤ c

/-- The kernel cost at actual width `w`. Use for `C.Regular P`. -/
def h (P : Profile G) (w : ℝ) : ℝ :=
  (⨆ v, C.loss P w v) + max (w - P.mass) 0 * P.comass

/-- The energy at effective width `t`. Use for `C.Regular P`. -/
def energy (P : Profile G) (t : ℝ) : ℝ :=
  C.h P (t + P.mass) - max t 0 * P.comass

/-- Discounted loss, tending to the price at infinity. -/
def disc (P : Profile G) (w v : ℝ) : ℝ :=
  C.loss P w v - P.mass * P.comass

/-- The price. Use for `C.Regular P`. -/
def price (P : Profile G) : ℝ := ⨆ w, C.disc P w w

/-- Numerical laws of the two-tape loss. -/
structure Good : Prop where
  loss_zero (w v : ℝ) : C.loss 0 w v = 0
  loss_mono_right {P : Profile G} (hl : P.Lsc) (w : ℝ) : Monotone (C.loss P w)
  loss_eq_zero_right {P : Profile G} (hl : P.Lsc) (w : ℝ) {v : ℝ} (hv : v ≤ P.comass) :
    C.loss P w v = 0
  loss_star {P : Profile G} (hl : P.Lsc) (w v : ℝ) : C.loss (star P) w v = C.loss P v w
  loss_tr {P : Profile G} (hl : P.Lsc) (z : Z G) (w v : ℝ) :
    C.loss (P.tr z) w (z.freq * v) = z.freq * C.loss P w v
  disc_submod {P Q : Profile G} (hl : P.Lsc) (hl' : Q.Lsc) :
    ∀ᶠ w in atTop, C.disc (P ⊔ Q) w w + C.disc (P ⊓ Q) w w ≤ C.disc P w w + C.disc Q w w
  disc_lsc {P : Profile G} {A : ℕ → Profile G} (hl : P.Lsc) (ha : ∀ i, (A i).Lsc)
    (ht : Tendsto A atTop (𝓝 P))
    (hc : Tendsto (fun i => (A i).comass) atTop (𝓝 P.comass))
    {w v : ℝ} {b : ℕ → ℝ} {r : ℝ} (hb : Tendsto b atTop (𝓝 r))
    (hle : ∀ i, C.disc (A i) w v ≤ b i) :
    C.disc P w v ≤ r
  thin_bdd (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Profile G, P.Lsc ∧ P.Thin 1 ε ∧ 0 < P.mass ∧
      ∃ c, ∀ᶠ w in atTop, C.disc P w w ≤ c

variable {C} {P Q : Profile G} {a b c r t w v : ℝ}

theorem Regular.bdd_loss (p : C.Regular P) (w : ℝ) :
    BddAbove (range (C.loss P w)) :=
  let ⟨c,h⟩ := p.bdd
  ⟨c, forall_mem_range.mpr (h w)⟩

private theorem Regular.bdd_disc (p : C.Regular P) :
    BddAbove (range fun w => C.disc P w w) := by
  obtain ⟨c,h⟩ := p.bdd
  exact ⟨c - P.mass * P.comass, forall_mem_range.mpr fun w =>
    sub_le_sub_right (h w w) _⟩

namespace Good
variable (g : C.Good)
include g

/-! ## Taking suprema -/

theorem loss_mono (hl : P.Lsc) {w' v' : ℝ} (hw : w ≤ w') (hv : v ≤ v') :
    C.loss P w v ≤ C.loss P w' v' := by
  apply le_trans (g.loss_mono_right hl w hv)
  rw [← g.loss_star hl, ← g.loss_star hl v' w']
  exact g.loss_mono_right hl.star _ hw

theorem disc_mono (hl : P.Lsc) {w' v' : ℝ} (hw : w ≤ w') (hv : v ≤ v') :
    C.disc P w v ≤ C.disc P w' v' :=
  sub_le_sub (g.loss_mono hl hw hv) le_rfl

theorem loss_eq_zero_left (hl : P.Lsc) (hw : w ≤ P.mass) (v : ℝ) : C.loss P w v = 0 := by
  rw [← g.loss_star hl]
  exact g.loss_eq_zero_right hl.star _ (by simpa)

theorem loss_nonneg (hl : P.Lsc) (w v : ℝ) : 0 ≤ C.loss P w v := by
  rcases le_total v P.comass with h|h
  · exact (g.loss_eq_zero_right hl _ h).ge
  · exact (g.loss_eq_zero_right hl w le_rfl).ge.trans (g.loss_mono_right hl w h)

theorem disc_lower (hl : P.Lsc) (w v : ℝ) :
    -(P.mass * P.comass) ≤ C.disc P w v := by
  unfold disc
  cash only [g.loss_nonneg hl w v]

theorem disc_le_price (p : C.Regular P) (w v : ℝ) : C.disc P w v ≤ C.price P :=
  (g.disc_mono p.lsc (le_max_left ..) (le_max_right ..)).trans (le_ciSup p.bdd_disc _)

theorem regular_price_le (hl : P.Lsc) (h : ∀ᶠ w in atTop, C.disc P w w ≤ c) :
    C.Regular P ∧ C.price P ≤ c := by
  have allW (w v) : C.disc P w v ≤ c :=
    let ⟨_,hx,e,f⟩ := (h.and ((eventually_ge_atTop w).and (eventually_ge_atTop v))).exists
    (g.disc_mono hl e f).trans hx
  exact ⟨⟨hl, _, fun w v => sub_le_iff_le_add.mp (allW w v)⟩,
    ciSup_le fun w => allW w w⟩

theorem price_lower (p : C.Regular P) :
    -(P.mass * P.comass) ≤ C.price P :=
  (g.disc_lower p.lsc 0 0).trans (g.disc_le_price p 0 0)

theorem tendsto_disc (p : C.Regular P) :
    Tendsto (fun w => C.disc P w w) atTop (𝓝 (C.price P)) :=
  tendsto_atTop_ciSup (fun _ _ h => g.disc_mono p.lsc h h) p.bdd_disc

theorem tendsto_loss (p : C.Regular P) (w : ℝ) :
    Tendsto (C.loss P w) atTop
      (𝓝 (C.h P w - max (w - P.mass) 0 * P.comass)) := by
  rw [h, add_sub_cancel_right]
  exact tendsto_atTop_ciSup (g.loss_mono_right p.lsc w) (p.bdd_loss w)

theorem tendsto_loss_energy (p : C.Regular P) (t : ℝ) :
    Tendsto (C.loss P (t + P.mass)) atTop (𝓝 (C.energy P t)) := by
  simpa only [add_sub_cancel_right, energy] using g.tendsto_loss p (t + P.mass)

theorem energy_nonneg (p : C.Regular P) (t : ℝ) : 0 ≤ C.energy P t :=
  ge_of_tendsto' (g.tendsto_loss_energy p t) (g.loss_nonneg p.lsc _)

theorem energy_upper (p : C.Regular P) (t : ℝ) :
    C.energy P t ≤ C.price P + P.mass * P.comass :=
  le_of_tendsto' (g.tendsto_loss_energy p t)
    (fun v => sub_le_iff_le_add.mp (g.disc_le_price p _ v))

theorem energy_mono (p : C.Regular P) : Monotone (C.energy P) :=
  fun _ _ hab => le_of_tendsto_of_tendsto' (g.tendsto_loss_energy p _) (g.tendsto_loss_energy p _)
    (fun _ => g.loss_mono p.lsc (by simpa) le_rfl)

theorem h_nonneg (p : C.Regular P) (w : ℝ) : 0 ≤ C.h P w := by
  have h := ge_of_tendsto' (g.tendsto_loss p w) (g.loss_nonneg p.lsc w)
  cash only [h,P.comass_nonneg]

theorem h_sub_le_price (p : C.Regular P) (hw : P.mass ≤ w) :
    C.h P w - w * P.comass ≤ C.price P := by
  have h := g.energy_upper p (w - P.mass)
  rw [energy, sub_add_cancel] at h
  cash only [h,hw]

theorem h_eq_zero (hl : P.Lsc) (hw : w ≤ P.mass) : C.h P w = 0 := by
  simp [h, g.loss_eq_zero_left hl hw, hw]

theorem energy_eq_zero (hl : P.Lsc) (ht : t ≤ 0) : C.energy P t = 0 := by
  rw [energy, g.h_eq_zero hl (by simpa), max_eq_right ht, zero_mul, sub_zero]

theorem tendsto_h_sub (p : C.Regular P) :
    Tendsto (fun w => C.h P w - w * P.comass) atTop (𝓝 (C.price P)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g.tendsto_disc p) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop P.mass] with w hw
    unfold disc h
    cash only [hw, le_ciSup (p.bdd_loss w) w]
  · filter_upwards [eventually_ge_atTop P.mass] with w hw using g.h_sub_le_price p hw

theorem thin (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Profile G, C.Regular P ∧ P.Thin 1 ε ∧ 0 < P.mass := by
  obtain ⟨P,hl,t,p,c,b⟩ := g.thin_bdd ε hε
  exact ⟨P, (g.regular_price_le hl b).1, t, p⟩

/-! ## Submodularity, lower semicontinuity -/

theorem regular_sup (p : C.Regular P) (q : C.Regular Q) : C.Regular (P ⊔ Q) := by
  apply (g.regular_price_le (c := C.price P + C.price Q + (P ⊓ Q).mass * (P ⊓ Q).comass)
    (p.lsc.sup q.lsc) ?_).1
  filter_upwards [g.disc_submod p.lsc q.lsc] with w hw
  cash only [hw,g.disc_le_price p w w,g.disc_le_price q w w,g.disc_lower (p.lsc.inf q.lsc) w w]

theorem regular_inf (p : C.Regular P) (q : C.Regular Q) : C.Regular (P ⊓ Q) := by
  apply (g.regular_price_le (c := C.price P + C.price Q + (P ⊔ Q).mass * (P ⊔ Q).comass)
    (p.lsc.inf q.lsc) ?_).1
  filter_upwards [g.disc_submod p.lsc q.lsc] with w hw
  cash only [hw,g.disc_le_price p w w,g.disc_le_price q w w,g.disc_lower (p.lsc.sup q.lsc) w w]

theorem price_submod (p : C.Regular P) (q : C.Regular Q) :
    C.price (P ⊔ Q) + C.price (P ⊓ Q) ≤ C.price P + C.price Q :=
  le_of_tendsto_of_tendsto
    ((g.tendsto_disc (g.regular_sup p q)).add (g.tendsto_disc (g.regular_inf p q)))
    ((g.tendsto_disc p).add (g.tendsto_disc q)) (g.disc_submod p.lsc q.lsc)

/-- Lower semicontinuity form useful for proving regularity. -/
theorem price_lsc {A : ℕ → Profile G} {b : ℕ → ℝ}
    (hl : P.Lsc) (ha : ∀ n, C.Regular (A n))
    (ht : Tendsto A atTop (𝓝 P)) (hc : Tendsto (fun n => (A n).comass) atTop (𝓝 P.comass))
    (hb : Tendsto b atTop (𝓝 r)) (h : ∀ n, C.price (A n) ≤ b n) :
    C.Regular P ∧ C.price P ≤ r :=
  g.regular_price_le hl (.of_forall fun w =>
    g.disc_lsc hl (fun n => (ha n).lsc) ht hc hb fun n =>
      (g.disc_le_price (ha n) w w).trans (h n))

theorem regular_zero : C.Regular 0 :=
  ⟨lsc_zero, 0, fun w v => (g.loss_zero w v).le⟩

theorem price_zero : C.price 0 = 0 := by simp [price, disc, g.loss_zero]

theorem h_zero (w : ℝ) : C.h 0 w = 0 := by simp [h, g.loss_zero]

theorem energy_zero (t : ℝ) : C.energy 0 t = 0 := by simp [energy, g.h_zero]

/-! ## Symmetries -/

theorem regular_star (p : C.Regular P) : C.Regular (star P) := by
  obtain ⟨c,h⟩ := p.bdd
  exact ⟨p.lsc.star,c, fun w v => (g.loss_star p.lsc w v).trans_le (h _ _)⟩

theorem price_star (hl : P.Lsc) : C.price (star P) = C.price P := by
  simp [price, disc, g.loss_star hl, mul_comm]

private theorem loss_op (hl : P.Lsc) (z : Z G) (w v : ℝ) :
    C.loss (z.freq • (P.tl z⁻¹)) (z.freq * w) v = z.freq * C.loss P w v := by
  have e : z.freq • (P.tl z⁻¹) = star ((star P).tr z) := by
    rw [star_tr, star_star]
  rw [e, g.loss_star (hl.star.tr z), g.loss_tr hl.star, g.loss_star hl]

theorem loss_smul (hl : P.Lsc) (hr : 0 ≤ r) (w v : ℝ) :
    C.loss (r • P) (r*w) (r*v) = r^2 * C.loss P w v := by
  rcases hr.eq_or_lt with e|hr
  · simp [← e, g.loss_zero]
  obtain ⟨z,hz,hc⟩ : ∃ z : Z G, z.freq = r ∧ ∀ x, z * x = x * z :=
    ⟨Z.e (Real.log r), by simp [Real.exp_log hr], fun _ => Z.e_comm ..⟩
  have e : (z.freq • (P.tl z⁻¹)).tr z = z.freq • P := by
    ext x
    simp [← mul_assoc, hc x]
  rw [← hz, ← e, g.loss_tr ((hl.tl _).smul _), g.loss_op hl]
  ring

theorem loss_tl (hl : P.Lsc) (z : Z G) (w v : ℝ) :
    C.loss (P.tl z) w (z.freq * v) = z.freq * C.loss P w v := by
  have e := g.loss_op hl z⁻¹ w v
  rw [inv_inv,Z.freq_inv] at e
  have f := g.loss_smul (hl.tl z) (inv_nonneg.mpr z.freq_nonneg) w (z.freq*v)
  rw [inv_mul_cancel_left₀ z.freq_ne] at f
  cash only [e,f,z.freq_pos]

open MeasureTheory

omit g in
private theorem mass_congr (e : ⇑P =ᵐ[κ G] Q) : P.mass = Q.mass := integral_congr_ae e

omit g in
private theorem comass_congr (e : ⇑P =ᵐ[κ G] Q) : P.comass = Q.comass := by
  apply integral_congr_ae
  filter_upwards [e] with z eq using congrArg (z.freq * ·) eq

theorem loss_congr_ae (hl : P.Lsc) (hq : Q.Lsc) (he : ⇑P =ᵐ[κ G] Q) (w v : ℝ) :
    C.loss P w v = C.loss Q w v := by
  have aux : ∀ {P Q : Profile G}, P.Lsc → Q.Lsc → ⇑P =ᵐ[κ G] Q → C.loss P w v ≤ C.loss Q w v := by
    intro P Q p q e
    have ht : Tendsto (fun _ : ℕ => Q) atTop (𝓝 P) :=
      tendsto_iff_dist_tendsto_zero.mpr (by
        simp [((dist_eq_zero_iff_ae Q P).mpr e.symm)])
    have d : C.disc P w v ≤ C.disc Q w v :=
      g.disc_lsc p (fun _ => q) ht (by rw [comass_congr e]; exact tendsto_const_nhds)
        tendsto_const_nhds (fun _ => le_rfl)
    simpa [disc, mass_congr e, comass_congr e] using d
  exact (aux hl hq he).antisymm (aux hq hl he.symm)

private theorem scale_aux (p : C.Regular P) (hl : Q.Lsc)
    (ha : 0 < a) (hb : 0 < b)
    (hm : Q.mass = a * P.mass) (hc : Q.comass = b * P.comass)
    (law : ∀ w v, C.loss Q (a*w) (b*v) = a*b * C.loss P w v) :
    C.Regular Q ∧ C.price Q = a*b * C.price P ∧
      (∀ w, C.h Q (a*w) = a*b * C.h P w) ∧
      (∀ t, C.energy Q (a*t) = a*b * C.energy P t) := by
  have q : C.Regular Q := by
    obtain ⟨r,h⟩ := p.bdd
    refine ⟨hl, a*b*r, fun w v => ?_⟩
    have e := law (w/a) (v/b)
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)
  have k (w) : C.h Q (a*w) = a*b * C.h P w := by
    have e := tendsto_nhds_unique
      ((g.tendsto_loss q (a*w)).comp (tendsto_id.const_mul_atTop hb))
      (((g.tendsto_loss p w).const_mul (a*b)).congr'
        (.of_forall fun v => (law w v).symm))
    rw [hm,hc] at e
    rw [← mul_sub, ← mul_zero a, ← mul_max_of_nonneg _ _ ha.le, mul_zero] at e
    cash only [e]
  refine ⟨q, ?_, k, ?_⟩
  · exact tendsto_nhds_unique
      ((g.tendsto_h_sub q).comp (tendsto_id.const_mul_atTop ha))
      (((g.tendsto_h_sub p).const_mul (a*b)).congr' (.of_forall fun w => by
        dsimp only [Function.comp_apply, id_eq]
        rw [k,hc]; ring))
  · intro t
    unfold energy
    rw [hm,hc, ← mul_add, k]
    rw [← mul_zero a, ← mul_max_of_nonneg _ _ ha.le, mul_zero]
    ring

private theorem tr_aux (p : C.Regular P) (z : Z G) :
    C.Regular (P.tr z) ∧ C.price (P.tr z) = z.freq * C.price P ∧
      (∀ w, C.h (P.tr z) w = z.freq * C.h P w) ∧
      (∀ t, C.energy (P.tr z) t = z.freq * C.energy P t) := by
  simpa only [one_mul] using g.scale_aux p (p.lsc.tr z) one_pos z.freq_pos
    (by simp) (by simp) (by simpa only [one_mul] using g.loss_tr p.lsc z)

theorem regular_tr (p : C.Regular P) (z : Z G) : C.Regular (P.tr z) :=
  (g.tr_aux p z).1

theorem price_tr (p : C.Regular P) (z : Z G) :
    C.price (P.tr z) = z.freq * C.price P :=
  (g.tr_aux p z).2.1

theorem h_tr (p : C.Regular P) (z : Z G) (w : ℝ) :
    C.h (P.tr z) w = z.freq * C.h P w :=
  (g.tr_aux p z).2.2.1 w

theorem energy_tr (p : C.Regular P) (z : Z G) (t : ℝ) :
    C.energy (P.tr z) t = z.freq * C.energy P t :=
  (g.tr_aux p z).2.2.2 t

private theorem tl_aux (p : C.Regular P) (z : Z G) :
    C.Regular (P.tl z) ∧ C.price (P.tl z) = z.freq * C.price P ∧
      (∀ w, C.h (P.tl z) w = z.freq * C.h P w) ∧
      (∀ t, C.energy (P.tl z) t = z.freq * C.energy P t) := by
  simpa only [one_mul] using g.scale_aux p (p.lsc.tl z) one_pos z.freq_pos
    (by simp) (by simp) (by simpa only [one_mul] using g.loss_tl p.lsc z)

theorem regular_tl (p : C.Regular P) (z : Z G) : C.Regular (P.tl z) :=
  (g.tl_aux p z).1

theorem price_tl (p : C.Regular P) (z : Z G) :
    C.price (P.tl z) = z.freq * C.price P :=
  (g.tl_aux p z).2.1

theorem h_tl (p : C.Regular P) (z : Z G) (w : ℝ) :
    C.h (P.tl z) w = z.freq * C.h P w :=
  (g.tl_aux p z).2.2.1 w

theorem energy_tl (p : C.Regular P) (z : Z G) (t : ℝ) :
    C.energy (P.tl z) t = z.freq * C.energy P t :=
  (g.tl_aux p z).2.2.2 t

private theorem smul_aux (p : C.Regular P) (hr : 0 ≤ r) :
    C.Regular (r • P) ∧ C.price (r • P) = r^2 * C.price P ∧
      (∀ w, C.h (r • P) (r*w) = r^2 * C.h P w) ∧
      (∀ t, C.energy (r • P) (r*t) = r^2 * C.energy P t) := by
  rcases hr.eq_or_lt with e|h
  · simp [← e, g.regular_zero, g.price_zero, g.h_zero, g.energy_zero]
  simpa only [sq] using g.scale_aux p (p.lsc.smul r) h h
    (by simp [hr]) (by simp [hr]) (by simpa only [sq] using g.loss_smul p.lsc hr)

theorem regular_smul (p : C.Regular P) (r : ℝ) : C.Regular (r • P) := by
  rcases le_total r 0 with hr|hr
  · have e : r • P = 0 := by ext x; simp [hr]
    exact e.symm ▸ g.regular_zero
  exact (g.smul_aux p hr).1

theorem price_smul (p : C.Regular P) (hr : 0 ≤ r) :
    C.price (r • P) = r^2 * C.price P :=
  (g.smul_aux p hr).2.1

theorem h_smul (p : C.Regular P) (hr : 0 ≤ r) (w : ℝ) :
    C.h (r • P) (r*w) = r^2 * C.h P w :=
  (g.smul_aux p hr).2.2.1 w

theorem energy_smul (p : C.Regular P) (hr : 0 ≤ r) (t : ℝ) :
    C.energy (r • P) (r*t) = r^2 * C.energy P t :=
  (g.smul_aux p hr).2.2.2 t

theorem regular_congr_ae (p : C.Regular P) (hq : Q.Lsc) (he : ⇑P =ᵐ[κ G] Q) :
    C.Regular Q := by
  obtain ⟨c,h⟩ := p.bdd
  exact ⟨hq,c,fun w v => (g.loss_congr_ae p.lsc hq he w v).symm.trans_le (h w v)⟩

theorem price_congr_ae (hl : P.Lsc) (hq : Q.Lsc) (he : ⇑P =ᵐ[κ G] Q) :
    C.price P = C.price Q := by
  simp only [price, disc, g.loss_congr_ae hl hq he, mass_congr he, comass_congr he]

theorem h_congr_ae (hl : P.Lsc) (hq : Q.Lsc) (he : ⇑P =ᵐ[κ G] Q) (w : ℝ) :
    C.h P w = C.h Q w := by
  simp only [h, g.loss_congr_ae hl hq he, mass_congr he, comass_congr he]

theorem energy_congr_ae (hl : P.Lsc) (hq : Q.Lsc) (he : ⇑P =ᵐ[κ G] Q) (t : ℝ) :
    C.energy P t = C.energy Q t := by
  simp only [energy, g.h_congr_ae hl hq he, mass_congr he, comass_congr he]

end Good
end Cost
end OAI.NumberTheory.BSD
