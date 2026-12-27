module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Guard control proofs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCtrlImpl

open Guard Rx Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Filter

variable {F : Level} {p q : Profile} {C L s : ℝ}
variable {I : Type} {u : I → ℝ}

structure Good (p : Profile) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound (x) : p x ≤ C
  lip (g t u) : |p ⟨t,g⟩ - p ⟨u,g⟩| ≤ C * |t-u|

def K (p : Profile) : ℝ := 3 * p.decayNorm (1/2) 1

lemma K_nonneg (p : Profile) : 0 ≤ K p :=
  mul_nonneg (by norm_num) (p.decayNorm_nonneg ..)

private lemma deriv_bound (h : p.Smooth) {n : ℕ} (hn : n ≤ 1) (g t) :
    |iteratedDeriv n (p.rawFibers g) t| ≤ K p := by
  have hd := h.hasDecay le_rfl
  simpa [K] using (hd.rawFibers.le_norm hn g t).trans (hd.norm_rawFibers 1)

lemma Profile.Smooth.guard_sup :
    p.Smooth → ∀ x, |p x| ≤ 3 * p.decayNorm (1/2) 1 := by
  intro h x
  simpa [K, Profile.rawFibers] using deriv_bound h (Nat.zero_le _) x.g x.t

lemma Profile.Smooth.guard_lip :
    p.Smooth → ∀ g t u,
      |p ⟨t,g⟩ - p ⟨u,g⟩| ≤ 3 * p.decayNorm (1/2) 1 * |t-u| := by
  intro h g t v
  have hd (x) : ‖deriv (p.rawFibers g) x‖ ≤ K p := by
    simpa using deriv_bound h le_rfl g x
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (h.contDiff g).differentiable (by simp) x)
    (fun x _ => hd x) (Set.mem_univ v) (Set.mem_univ t)

lemma good (h : p.Smooth) (le : K p ≤ C) : Good p C where
  nonneg := (K_nonneg p).trans le
  bound x := (le_abs_self _).trans ((Profile.Smooth.guard_sup h x).trans le)
  lip g t v := (Profile.Smooth.guard_lip h g t v).trans
    (mul_le_mul_of_nonneg_right le (abs_nonneg _))

lemma finiteCosts_smooth : ∀ {P Q : Rx},
    P ⊓ Q = 0 → P.seam.Smooth → Q.seam.Smooth → P.seam.Compact → Q.seam.Compact →
    FiniteCosts F P Q := by
  intro P Q h hp hq hcp hcq
  have gp := good hp (le_max_left _ (K Q.seam))
  exact finiteCosts_lip h hcp hcq gp.nonneg gp.lip (good hq (le_max_right ..)).lip

lemma exists_guards : ∀ {P Q : Rx},
    P ⊓ Q = 0 → P.seam.Smooth → Q.seam.Smooth → P.seam.Compact → Q.seam.Compact →
    ∃ G, Guards P Q G := by
  intro P Q h hp hq hcp hcq
  obtain ⟨F,hp',hq'⟩ := (P.eventually_atLevel.and Q.eventually_atLevel).exists
  exact ⟨_, (finiteCosts_smooth h hp hq hcp hcq).guards hp' hq'⟩

lemma finiteCosts_seam :
    p ⊓ q = 0 → p.Smooth → q.Smooth → p.Compact → q.Compact →
    FiniteCosts F (ofSeam p) (ofSeam q) := by
  intro h hp hq hcp hcq
  exact finiteCosts_smooth (by rw [← ofSeam_inf, h]; rfl) hp hq hcp hcq

lemma inf_zero {p q : Seam} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : apart p q) :
    p.toProfile ⊓ q.toProfile = 0 := by
  apply Profile.ext
  intro x
  rw [Profile.inf_apply, Profile.zero_apply]
  rcases h x with h|h
  · rw [h]; exact min_eq_left (hq x)
  · rw [h]; exact min_eq_right (hp x)

lemma finiteCosts_apart : ∀ {p q : Seam},
    0 ≤ p → 0 ≤ q → apart p q → p.Compact → q.Compact →
    FiniteCosts F (ofSeam p) (ofSeam q) := by
  intro p q hp hq h
  exact finiteCosts_seam (inf_zero hp hq h) p.smooth q.smooth

/-! ### One-sided guard -/

def size (w : Place F) : ℝ := (w.below ℚ).size

lemma size_one (w : Place F) : 1 ≤ size w := by
  unfold size
  exact_mod_cast (w.below ℚ).size_pos

lemma log_size_finite (w : FPlace F) : log (size (.finite w)) = period w := by
  rw [size, Place.below_finite, Place.size_finite, period, ← FPlace.p_below ℚ w]
  rfl

lemma cost_pin (hp : 0 ≤ p) (hc : Good p C)
    (hL : 0 ≤ L) (hl : ∀ x, 0 < p x → x.R ≤ L)
    {A : Pole} {w : Place F} (hs : 0 ≤ s)
    (ha : ∀ g : F.G, A.down F (g • w) ≤ s) :
    cost F w (ofSeam p) (ofX A) ≤
      ENNReal.ofReal (L * (s + 2*C*(1 + log (size w)))) := by
  have := hc.nonneg
  cases w with
  | finite w =>
    apply (cost_fin_pin hL hs hc.nonneg ha hl hc.bound).trans
    rw [log_size_finite]
    gcongr
    linarith
  | infinite w =>
    rw [show size (.infinite w) = 1 by simp [size, Place.below_infinite],
      log_one, add_zero, mul_one]
    exact cost_arch_pin hp hL hs hc.nonneg ha hl hc.lip

lemma guard_pin :
    0 ≤ p → p.AtLevel F → 0 ≤ L → (∀ x, 0 < p x → x.R ≤ L) →
    0 ≤ C → (∀ x, p x ≤ C) → (∀ g t u, |p ⟨t,g⟩ - p ⟨u,g⟩| ≤ C * |t-u|) →
    0 ≤ s → ∀ v : Place ℚ,
    GuardsAt F (ofSeam p) (ofX (s • Pole.atBase v))
      ((L * (s + 2*C*(1 + log v.size))) • Pole.atBase v) := by
  intro hp hf hL hl hC hc hk hs v
  have hlog : 0 ≤ log v.size := log_nonneg (by exact_mod_cast v.size_pos)
  have hv := Pole.atLevel_atBase v F
  refine {
    nonneg := smul_nonneg (by positivity) (Pole.atBase_nonneg _)
    pin := (Pole.isPin_atBase _).smul _
    left := (atLevel_ofSeam ..).mpr hf
    right := (atLevel_ofX ..).mpr (hv.smul _)
    level := hv.smul _
    bound := fun w => ?_
  }
  by_cases e : w.below ℚ = v
  · subst v
    rw [Pole.down_smul, Pole.down_atBase, _root_.ite_eq_left rfl, mul_one]
    exact cost_pin hp ⟨hC,hc,hk⟩ hL hl hs (fun g => by
      rw [Pole.down_smul, Pole.down_atBase, Place.below_smul, _root_.ite_eq_left rfl, mul_one])
  · rw [cost_zero_pin]
    · exact bot_le
    · intro x _
      rw [Pole.down_smul, Pole.down_atBase, Place.below_smul, _root_.ite_eq_right e, mul_zero]
      exact lt_irrefl _

lemma guard_pin_decay :
    0 ≤ p → p.AtLevel F → p.Smooth →
    0 ≤ L → (∀ x, 0 < p x → x.R ≤ L) →
    0 ≤ s → ∀ v : Place ℚ,
    GuardsAt F (ofSeam p) (ofX (s • Pole.atBase v))
      ((L * (s + 2 * (3 * p.decayNorm (1/2) 1) * (1 + log v.size))) • Pole.atBase v) := by
  intro hp hf h hL hl
  have hg := good h le_rfl
  exact guard_pin hp hf hL hl hg.nonneg hg.bound hg.lip

/-! ### Explicit bounds on least guards -/

lemma boundedBy {P Q : Rx} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w, cost F w P Q ≠ 0 →
      size w ≤ B ∧ cost F w P Q ≤ ENNReal.ofReal B) :
    (leastGuard F P Q).BoundedBy B where
  depth
    | .inr z => by rw [leastGuard_pin, abs_zero]; exact hB
    | .inl x => by
      rw [abs_of_nonneg (leastGuard_nonneg F P Q _),
        ← (leastGuard_level F P Q).down_res x]
      apply leastGuard_le hB
      by_cases hz : cost F (x.res F) P Q = 0
      · rw [hz]; exact bot_le
      exact (h _ hz).2
  size := by
    rintro (x|z) hx
    · rw [← (leastGuard_level F P Q).down_res x] at hx
      rw [Label.size_inl, ← x.below F]
      exact (h (x.res F) (fun e => hx (leastGuard_zero e))).1
    · exact (hx (leastGuard_pin F P Q z)).elim

def pinBound (C L s : ℝ) := max s (|L| * (s + 2*C*(1+s)))

lemma pin_boundedBy (hp : 0 ≤ p) (hc : Good p C)
    (hl : ∀ x, 0 < p x → x.R ≤ L)
    {A : Pole} (ha : A.BoundedBy s) :
    (leastGuard F (ofSeam p) (ofX A)).BoundedBy (pinBound C L s) := by
  unfold pinBound
  apply boundedBy (ha.nonneg.trans (le_max_left ..))
  intro w hw
  have hs : size w ≤ s := by
    by_contra h
    apply hw
    apply cost_zero_pin
    intro x _ hx
    rw [Pole.down_eq] at hx
    have := ha.size hx.ne'
    rw [Label.size_inl, Level.base_above, Place.below_smul] at this
    exact h this
  refine ⟨hs.trans (le_max_left ..), (cost_pin hp hc (abs_nonneg L)
    (fun x h => (hl x h).trans (le_abs_self _)) ha.nonneg (fun g => by
      rw [Pole.down_eq]; exact (le_abs_self _).trans (ha.depth _))).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  apply le_trans _ (le_max_right ..)
  have := hc.nonneg
  gcongr
  exact (log_le_self (zero_le_one.trans (size_one w))).trans hs

lemma expLin_K {p : I → Seam} (hp : Controlled u p) : ExpLin u (fun i => K (p i)) :=
  (ExpLin.const _ 3).mul ((hp.seam_decay_of_le le_rfl).norm 1)

lemma controlled_leastGuard_pin : ∀ {p : I → Seam} {A : I → Pole} {L : I → ℝ},
    Controlled u p → Controlled u A → ExpLin u L →
    (∀ i, 0 ≤ p i) →
    (∀ i x, 0 < p i x → x.R ≤ L i) →
    Controlled u (fun i => leastGuard F (ofSeam (p i)) (ofX (A i))) := by
  intro p A L hp ha hL hn hl
  obtain ⟨s,hs,h⟩ := ha.pole_bound
  exact Pole.controlled_iff.mpr
    ⟨⟨F, fun _ => leastGuard_level ..⟩,
     fun i => pinBound (K (p i)) (L i) (s i),
     hs.max (hL.abs.mul (hs.add
       (((ExpLin.const _ 2).mul (expLin_K hp)).mul ((ExpLin.const _ 1).add hs)))),
     fun i => pin_boundedBy (hn i) (good (p i).smooth le_rfl) (hl i) (h i)⟩

def seamBound (D C s : ℝ) :=
  let Y := exp |s| * (2*C)
  let S := 2*|s|
  max (exp (max S D)) (max Y (Y * (2*S+D)))

lemma seam_boundedBy (F : Level) :
    ∃ D, ∀ (p q : Profile) (C s : ℝ), p ⊓ q = 0 → Good p C → Good q C →
      (∀ x, (p+q) x ≠ 0 → |x.t| ≤ s) →
      (leastGuard F (ofSeam p) (ofSeam q)).BoundedBy (seamBound D C s) := by
  obtain ⟨D,hD,hd⟩ := cost_fin_uniform F
  refine ⟨D, fun p q C s h hp hq hs => ?_⟩
  have hC := hp.nonneg
  have hl (x) (hx : 0 < (p+q) x) : x.R ≤ exp |s| :=
    exp_le_exp.mpr (((le_abs_self _).trans (hs x hx.ne')).trans (le_abs_self _))
  have hy (x : TimeAxis) : x.R * (p+q) x ≤ exp |s| * (2*C) := by
    rcases le_or_gt ((p+q) x) 0 with hx|hx
    · exact (mul_nonpos_of_nonneg_of_nonpos x.R_pos.le hx).trans (by positivity)
    exact mul_le_mul (hl x hx)
      ((add_le_add (hp.bound x) (hq.bound x)).trans_eq (two_mul _).symm)
      hx.le (exp_pos _).le
  have ht (x y) (hx : 0 < (p+q) x) (hy : 0 < (p+q) y) : y.t - x.t ≤ 2 * |s| := by
    linarith [(abs_le.mp (hs x hx.ne')).1,(hs y hy.ne'),le_abs_self y.t,le_abs_self s]
  dsimp [seamBound]
  apply boundedBy ((exp_pos _).le.trans (le_max_left ..))
  rintro (w|w) hw
  · obtain ⟨hb,hz⟩ := hd w p q (2*|s|) (exp |s| * (2*C)) h
      (by positivity) (by positivity) hy ht
    refine ⟨le_max_of_le_left ?_, hb.trans (ENNReal.ofReal_le_ofReal
      (le_max_of_le_right (le_max_right ..)))⟩
    rw [← log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (size_one _)), log_size_finite]
    exact le_of_not_gt fun h => hw (hz h)
  · refine ⟨le_max_of_le_left ?_,
      (cost_arch_lip h (exp_pos _).le hC hl hp.lip hq.lip).trans (ENNReal.ofReal_le_ofReal
        (le_max_of_le_right (le_max_left ..)))⟩
    rw [size, Place.below_infinite, Place.size_infinite, Nat.cast_one]
    exact one_le_exp (hD.trans (le_max_right ..))

lemma expLin_seamBound (D : ℝ) {C s : I → ℝ} (hc : ExpLin u C) (hs : Lin u s) :
    ExpLin u (fun i => seamBound D (C i) (s i)) := by
  have hY := hs.abs.exp.mul ((ExpLin.const _ 2).mul hc)
  have hS := hs.abs.const_mul 2
  have hD := Lin.const u D
  exact (hS.max hD).exp.max (hY.max (hY.mul ((hS.const_mul 2).add hD).expLin))

lemma controlled_leastGuard : ∀ {p q : I → Seam},
    Controlled u p → Controlled u q →
    Seam.Short u p → Seam.Short u q →
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, apart (p i) (q i)) →
    Controlled u (fun i => leastGuard F (ofSeam (p i)) (ofSeam (q i))) := by
  intro p q hp hq sp sq np nq h
  obtain ⟨s,hs,ht⟩ := sp.add sq
  obtain ⟨D,hd⟩ := seam_boundedBy F
  exact Pole.controlled_iff.mpr
    ⟨⟨F, fun _ => leastGuard_level ..⟩,
     _, expLin_seamBound D ((expLin_K hp).max (expLin_K hq)) hs,
     fun i => hd _ _ _ _ (inf_zero (np i) (nq i) (h i))
       (good (p i).smooth (le_max_left ..))
       (good (q i).smooth (le_max_right ..)) (ht i)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCtrlImpl
