module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Counter

/-! # Counters for cold, finite and archimedean markets. Inner estimate. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits Bose Aero
open Real Matrix


variable {S K α : Type} [Field K]

section
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

abbrev cellar : Counter (sectorMarket p) where
  pad := 0
  read := mint _
  prod := mint_prod _
  post _ _ := rfl
  iso e hl hw hv := mint_eq e hl hv hw
  wire {α I} _ _ r s a := by
    classical
    let D := (scoredWire (α := Unit) (K := K) r s a).map (· ())
    refine scalar_eq (α → K) (D := D) ?_
    change p.sector _ _ (wire I K) = _
    rw [p.sector_wire, QPrice.dist_eq, sector_width _ (by simp), ← coe_lick,
      ScoreSector.embedBot_coe]
  kernel {α D E} _ _ _ {c} _ _ G hp hb hv := by
    rw [Inc, zero_mul, add_zero, ← mint_bonus]
    refine via (Device.le_sum D.loc.finite_supp Prod.snd (fun x => G (x.2,x.1))
      (fun _ _ _ h => h.2) (hp.pull fun _ _ _ h => ⟨h.2,h.1⟩)
      (fun _ => Finset.univ) (by simp) hv ?_)
    rintro ⟨y,x⟩ hn _
    specialize hb x y hn
    rwa [show (sectorMarket p).k = 1 from rfl, one_mul] at hb

end

namespace Card

variable {C : Card K} [NumberField K]

lemma Cert.inner (c : C.Cert) {L : Type} [Field L] (d : Aero.Inner K L) : ∃ M : ℝ,
    ∀ {S : Scene} (i : d.State S) {α : Type} (x : α → C.X) (t : ℕ+)
      (p q : S.Site) (s r δ : ℝ) (_ : 0 ≤ s) (_ : 0 ≤ r)
      (_ : |i.price.dist p q - s * C.H| ≤ δ),
      let hit := C.ledger d.σ (d.market i) t x p q s r
      let ctrl := stamp (d.market i) q x
      let drift := δ * log (Fintype.card (C.col t))
      ctrl ≤ hit + coin (drift + d.k * M / i.t) ∧ hit ≤ ctrl + coin (drift + r * C.Δ) := by
  classical
  obtain ⟨u, hu⟩ := c.clears
  let w := d.σ (u.val : K)
  have wp : w ≠ 0 := ((map_ne_zero d.σ).mpr (by exact_mod_cast u.pos.ne'))
  use -log (d.v w)
  intro S i α x t p q s r δ hs hr hd
  obtain ⟨V, hv, int⟩ := hu t
  let a j := s * C.a t j
  let b j := r * C.m t j
  have hb (j) : b j ∈ Set.Icc 0 (r * C.Δ) :=
    ⟨mul_nonneg hr (c.range t j).1, mul_le_mul_of_nonneg_left (c.range t j).2 hr⟩
  have hy : V.map d.σ * (C.Y t).map d.σ = 1 := by
    rw [← Matrix.map_mul, hv]; simp
  have nn (z : K) (hz : IsIntegral ℤ z) : log (d.w i (d.σ z)) ≤ 0 :=
    Real.log_nonpos ((d.w i).nonneg _) (d.integral i ⟨z,hz⟩)
  obtain ⟨lo, hi⟩ := (cellar (d.price i)).corridor p q x a (z := 0)
    (v := d.k * -log (d.v w) / i.t) hb hy
    (fun j k _ => by
      rw [show (sectorMarket (d.price i)).k = 1 from rfl, one_mul]
      exact nn _ (c.integral t j k))
    (fun k j h => by
      rw [show (sectorMarket (d.price i)).k = 1 from rfl, one_mul,
        mul_neg, neg_div, ← d.log_w, le_neg_iff_add_nonpos_left]
      change log (d.w i w) + log (d.w i (d.σ (V k j))) ≤ _
      rw [← log_mul (by simpa) (by simpa using h), ← map_mul]
      unfold w; rw [← map_mul]
      exact nn _ (int k j))
  have he := lick_diff (i.price.dist_nonneg p q) (mul_nonneg hs c.pos.le) hd a
  rw [lick_scale hs c.pos] at he
  constructor
  · refine (lo.of_right.add_left _).mono ?_
    rw [d.dist_market i p q]
    simp [Counter.fee, meter]
    linarith [(abs_le.mp he).1]
  · refine (hi.of_left.add_right _).mono ?_
    rw [d.dist_market i p q]
    simp [Counter.fee, meter]
    linarith [(abs_le.mp he).2]

end Card

abbrev Arch (S : Type) (t : ℝ) := QPrice S (NormedField.toAbsoluteValue ℂ) false (1/t)

variable {t : ℝ} (u : Arch S t)

lemma glow_norm (t x : ℝ) : ‖glow t x‖ = exp (t * x) := by
  rw [glow, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]

lemma glow_ne (t x : ℝ) : glow t x ≠ 0 := by
  rw [← norm_pos_iff, glow_norm]; positivity

lemma glow_zero (t : ℝ) : glow t 0 = 1 := by simp [glow]

lemma glow_rate (ht : 0 < t) (x : ℝ) :
    scaleBot (1/t) (logBot ‖glow t x‖) = (x : WithBot ℝ) := by
  rw [glow_norm, logBot_of_ne_zero (by positivity), log_exp, scaleBot_coe]
  congr 1
  field_simp

lemma post_coin (ht : 0 < t) {X : Type} (L : Layout S X) (f : X → α → ℂ) (c : ℝ) :
    post (plain u) L f + coin c =
      post (plain u) L (fun x a => glow t c * f x a) := by
  have h : u.val (Layout.subsingle S Unit) (fun _ => glow t c) = (c : WithBot ℝ) := by
    simpa using (u.val_delta_mul (Layout.subsingle S Unit) () (glow t c)).trans (glow_rate ht c)
  rw [← post_eq_coin _ h, post_add]
  refine post_eq (.prodPUnit _) (fun _ _ _ h => h.1) ?_
  intro x; ext; exact mul_comm ..

lemma post_glow (D : Device S (α → ℂ)) :
    warm t (plain u) D = post (plain u) D.loc (fun x a => glow t (D.w x) * D.val x a) := rfl

lemma warm_kernel (ht : 0 < t) {D E : Device S (α → ℂ)}
    [Fintype D.X] [Fintype E.X] [Nonempty E.X]
    {c : ℝ} (hd : Glows D) (he : Glows E)
    (G : D.X × E.X → ℂ) (hp : (D.loc.prod E.loc).Pure G)
    (hb : ∀ x y, G (x,y) ≠ 0 → E.w y + 1/t * log ‖G (x,y)‖ ≤ D.w x + c)
    (hv : ∀ y, E.val y = ∑ x, G (x,y) • D.val x) :
    Inc (warm t (plain u) D) (warm t (plain u) E)
      (c + 1/t * log (Fintype.card E.X)) := by
  let n : ℝ := Fintype.card E.X
  have hn : 0 < n := by unfold n; positivity
  set d := c + 1/t * log (Fintype.card E.X)
  rw [Inc, post_glow, post_glow, post_coin u ht]
  refine post_kernel
    (fun p => G p * glow t (E.w p.2 - D.w p.1 - d)) (hp.mul ?_) ?_ ?_
  · have neg y : glow (-t) y = glow t (-y) := by rw [glow, glow, neg_mul, mul_neg]
    simp_rw [sub_eq_add_neg, glow_add, ← neg]
    exact (((he t).pull (Layout.local_snd _ _)).mul
      ((hd (-t)).pull (Layout.local_fst _ _))).mul (Layout.pure_const _ _)
  · intro x
    change (∑ y, ‖G (x,y) * glow t (E.w y - D.w x - d)‖) ≤ 1
    have : 1 = ∑ _ : E.X, n⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
    rw [this]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_mul, glow_norm]
    by_cases h : G (x,y) = 0
    · rw [h, norm_zero, zero_mul]; positivity
    specialize hb x y h
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), log_exp, Real.log_inv]
    change _ + t * (_ - (c + 1/t * log n)) ≤ _
    field_simp at hb ⊢
    linarith
  · intro y; ext a
    rw [hv, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← mul_assoc (glow t d), ← mul_assoc (glow t (_ - d)),
      ← glow_add, ← glow_add]
    ring_nf

lemma warm_wire (ht : 0 < t) {I : Type} [Fintype I] [Nonempty I]
    (p q : S) (a : I → ℝ) :
    warm t (plain u) (scoredWire (α := α) p q a) = coin (lick (u.dist p q) a) := by
  classical
  refine post_eq_coin (fun x => glow t (a x.1) * wire I ℂ x) ?_
  have diag : (fun x : I × I => glow t (a x.1) * wire I ℂ x) =
      View.push (fun i => (i,i)) (fun i => glow t (a i)) := by
    ext ⟨i,j⟩
    simp [wire, View.push_apply, ite_and]
  change u.val (Layout.wire p q _) _ = _
  rw [diag, u.val_label (s := {p,q}) (by simp), coe_lick, u.dist_eq]
  · exact congrArg (soft _) (funext fun i => glow_rate ht _)
  · simp [Layout.wire, or_imp]

abbrev window (ht : 0 < t) : Counter (plain u) where
  pad := 1/t
  read := warm t _
  prod D E := by
    rw [post_glow, post_glow, post_glow, post_add]
    refine post_eq (.refl _) (fun _ _ _ h => h) (fun ⟨x,y⟩ => ?_)
    ext
    simp only [Device.prod, glow_add, Pi.mul_apply, Equiv.refl_apply]
    ring
  post L f := by rw [post_glow]; simp [glow_zero]
  iso e hl hw hv := by
    rw [post_glow, post_glow]
    apply post_eq e hl
    intro x; rw [hw, hv]
  wire := warm_wire u ht
  kernel := warm_kernel u ht

end OAI.NumberTheory.BSD.RADCOM.Charge
