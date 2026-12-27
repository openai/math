module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Seed

/-!
# Wire templates (AR), generalized to a menu

Pass from torus approximation to the high-low expansions by
coefficient reduction and digit decomposition. Rounding after
scaling up by the desired common denominator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open Filter

variable {P I J K : Type}

/-! ### Digit expansion lists -/

lemma Raw.digit [Field K] {x : Ten P K} {B : Box P} {u : B.I → K}
    (h : Raw x (B.tensor u)) {r : K} (hr : r ∈ Gate.digital K) :
    Raw x (B.tensor (r • u)) := by
  obtain ⟨k,hk,ek⟩ := h
  exact ⟨r • k, fun _ _ ↦ Gate.mul _ hr (hk ..), (k.smul_act ..).trans (congrArg _ ek)⟩

variable {B : Box P} {x : J → Ten P ℚ}

lemma list_sum [Fintype I] (c : I → ℤ) (u : I → B.I → ℚ) {S : Set ℤ} (hc : ∀ i, c i ∈ S)
    (h : ∀ i, ∃ j, Raw (x j) (B.tensor (u i))) :
    ∃ l : ListSum B x, l.n = Nat.card I ∧ (∀ i, l.cost i ∈ S) ∧
      l.val = ∑ i, (2:ℚ) ^ c i • u i := by
  choose j k hk ek using h
  let e := (Fintype.equivFin I).symm
  let l : ListSum B x := ⟨_, c ∘ e, j ∘ e, fun i ↦ k (e i), fun _ ↦ hk _⟩
  refine ⟨l, (Nat.card_eq_fintype_card ..).symm, fun _ ↦ hc _, ?_⟩
  exact Fintype.sum_equiv e _ _ fun i ↦ congrArg ((2:ℚ) ^ c (e i) • ·) (ek _)

def SignedBdd (n : ℕ) (v : I → ℚ) : Prop :=
  Whole v ∧ ∀ i, |(v i : ℝ)| < 2^n

lemma SignedBdd.written {n : ℕ} {v : I → ℚ} (h : SignedBdd n v) (i : I) :
    Written (fun j : Fin n ↦ (2:ℚ)^j.val) (v i) := by
  obtain ⟨z,hz⟩ := (whole_rat ..).mp h.1 i
  rw [← hz]
  have := h.2 i
  rw [← hz] at this
  exact written_binary _ (by exact_mod_cast this)

lemma list_digits [Fintype I] (c : ℤ) (u : I → B.I → ℚ) {n : ℕ} {z : I → ℚ}
    (hz : SignedBdd n z) (h : ∀ i, ∃ j, Raw (x j) (B.tensor (u i))) :
    ∃ l : ListSum B x, l.n = Nat.card I * n ∧ (∀ i, l.cost i ∈ Set.Ico c (c+n)) ∧
      l.val = (2:ℚ) ^ c • (∑ i, z i • u i) := by
  choose d hd ed using hz.written
  obtain ⟨l,ln,lc,lv⟩ := list_sum (fun p : I × Fin n ↦ c + p.2.val)
    (fun p ↦ d p.1 p.2 • u p.1) (x := x) (S := Set.Ico c (c+n))
    (fun _ ↦ ⟨by omega, by omega⟩) (fun p ↦ let ⟨_,h⟩ := h p.1; ⟨_, h.digit (hd ..)⟩)
  · refine ⟨l, by rw [ln,Nat.card_prod,Nat.card_fin], lc, ?_⟩
    rw [lv, Fintype.sum_prod_type]
    simp only [ed, Finset.sum_smul, Finset.smul_sum, zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),
      zpow_natCast, mul_smul]

lemma list_array (c : ℤ) {n : ℕ} {v : B.I → ℚ} (h : SignedBdd n v) :
    ∃ l : ListSum B (fun _ : Unit ↦ 1), l.n = Nat.card B.I * n ∧
      (∀ i, l.cost i ∈ Set.Icc c (c+n)) ∧ l.val = (2:ℚ)^c • v := by
  let := Fintype.ofFinite B.I
  obtain ⟨l,ln,lc,lv⟩ := list_digits c (basis ℚ) (x := fun _ : Unit ↦ 1) h fun i ↦ ⟨(), by
    have g := raw_basis (1 : Ten P ℚ) () i
    change Raw 1 (B.tensor ((1:ℚ) • basis ℚ i)) at g
    rwa [one_smul] at g⟩
  exact ⟨l, ln, fun i ↦ Set.Ico_subset_Icc_self (lc i), lv.trans (by rw [sum_basis])⟩

/-! ### Rounding -/

lemma rat_small {x : ℚ} {a : ℝ} (h : |(x:ℝ)| ≤ a) (σ : ℚ →+* ℂ) : ‖σ x‖ ≤ a := by
  simpa only [map_ratCast, show σ x = (x:ℂ) by simp,
    ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

lemma reduce_coeff (c : J → ℚ) :
    ∃ r, Whole (c-r) ∧ ∀ j, r j ∈ Set.Ico 0 1 := by
  refine ⟨fun j ↦ Int.fract (c j), fun j ↦ ?_,
    fun j ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
  change IsIntegral ℤ (c j - (c j - _))
  rw [sub_sub_cancel]
  exact isIntegral_intCast (R := ℤ) _

lemma round_coeff (b : ℕ) {r : J → ℚ} (hr : ∀ j, r j ∈ Set.Ico 0 1) :
    ∃ z, SignedBdd b z ∧ Small 1 ((2:ℚ)^b • r - z) := by
  have hp : (0:ℚ) < 2^b := by positivity
  refine ⟨(fun j ↦ ⌊2^b * r j⌋), ⟨fun _ ↦ isIntegral_intCast (R := ℤ) _, fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · have h : |(⌊2^b * r j⌋ : ℚ)| < 2^b := by
      rw [abs_of_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg hp.le (hr j).1)))]
      exact (Int.floor_le _).trans_lt (mul_lt_of_lt_one_right hp (hr j).2)
    dsimp only
    exact_mod_cast h
  · apply rat_small
    change |(↑(Int.fract (2^b * r j)):ℝ)| ≤ _
    exact_mod_cast (show |Int.fract (2^b * r j)| ≤ 1 by
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le)

lemma Small.sub [Field K] {a b : ℝ} {u v : I → K} (h : Small a u) (g : Small b v) :
    Small (a+b) (u-v) := by rw [sub_eq_add_neg]; exact h.add g.neg

lemma sum_small [Fintype J] {r : J → ℚ} (hr : Small 1 r) {u : J → I → ℚ} {C : ℝ}
    (hu : ∀ j, Small C (u j)) : Small (Fintype.card J * C) (∑ j, r j • u j) := by
  simpa using Small.sum fun j ↦ (hu j).smul (hr j)

/-- Low and high parts are both bounded after scaling down by
their respective divisibility units. -/
lemma round_split [Fintype J] {v : I → ℚ} {a h M : ℕ} {u : J → I → ℚ} {C : ℝ} {c : J → ℚ}
    (tor : Torus ((2^(a+h))⁻¹) ((2^h:ℚ)⁻¹ • v - ∑ j, c j • u j))
    (wv : Whole v) (wu : ∀ j, Whole (u j))
    (C0 : 0 ≤ C) (sv : Small C v) (su : ∀ j, Small C (u j))
    (margin : C + Fintype.card J * C + 1 < 2^M) :
    ∃ z l p, SignedBdd (a+h) z ∧ SignedBdd M l ∧ SignedBdd M p ∧
      v = (2^a:ℚ)⁻¹ • ((∑ j, z j • u j) + l) + (2:ℚ)^h • p := by
  obtain ⟨r,wr,hr⟩ := reduce_coeff c
  have sr : Small 1 r := by
    intro j
    apply rat_small
    exact_mod_cast (show |r j| ≤ 1 by rw [abs_of_nonneg (hr j).1]; exact (hr j).2.le)
  obtain ⟨e,we,se⟩ := tor
  let p := (2^h:ℚ)⁻¹ • v - (∑ j, r j • u j) - e
  have wp : Whole p := by
    have H := we.add (Whole.sum fun j ↦ (wu j).smul (wr j))
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] at H
    convert H using 1
    unfold p; abel
  have sp : Small (C + Fintype.card J*C + 1) p := by
    have vs := sv.smul (rat_small (x := (2^h)⁻¹) (a := 1) (by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
    rw [one_mul] at vs
    exact (vs.sub (sum_small sr su)).sub (se.mono
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))
  obtain ⟨z,hz,sz⟩ := round_coeff (a+h) hr
  let l := (2:ℚ)^a • (v - (2:ℚ)^h • p) - ∑ j, z j • u j
  have int : IsIntegral ℤ (2:ℚ) := by rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one
  have wl : Whole l := ((wv.sub (wp.smul (int.pow _))).smul (int.pow _)).sub
    (Whole.sum fun j ↦ (wu j).smul (hz.1 j))
  have sl : Small (Fintype.card J*C + 1) l := by
    have es := se.smul (rat_small (x := 2^(a+h)) (a := 2^(a+h)) (by
      push_cast
      rw [abs_of_nonneg (by positivity)]))
    rw [mul_inv_cancel₀ (by positivity)] at es
    convert (sum_small sz su).add es using 1
    unfold l p
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, smul_sub,
      pow_add, mul_smul, Finset.sum_sub_distrib, smul_inv_smul₀ (by positivity : (2:ℚ)^h ≠ 0),
      Finset.smul_sum]
    abel
  exact ⟨z,l,p,hz,⟨wl,fun i ↦ (small_rat sl i).trans_lt (by linarith)⟩,
    ⟨wp,fun i ↦ (small_rat sp i).trans_lt margin⟩,
    by rw [show l = _ from rfl, add_sub_cancel, inv_smul_smul₀ (by positivity), sub_add_cancel]⟩

lemma SignedBdd.low {l : I → ℚ} {n : ℕ} (h : SignedBdd n l) (a : ℕ) (i : I) :
    |((2^(a+n):ℚ)⁻¹ • l) i| ≤ (2^a)⁻¹ := by
  change |(2^(a+n))⁻¹ * l i| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ (2^(a+n))⁻¹)]
  have : |l i| ≤ 2^n := by exact_mod_cast (h.2 i).le
  grw [this]
  rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-! ### Template at one block -/

variable {t : Ten P ℚ}

lemma template [Fintype I] {M lo hi m : ℕ} {C r : ℝ}
    {g : I → (t^m).I → ℚ} (hg : ∀ i, WordTerm x m (t^m).toBox (g i))
    (tor : Torus ((2^((lo+M)*m+hi*m))⁻¹)
      ((2^(hi*m):ℚ)⁻¹ • (t^m).val - ∑ i, g i))
    (ct : (Nat.card I : ℝ)*↑((lo+M)*m+hi*m) ≤ r^m)
    (margin : C + Nat.card I * C + 1 < 2^(M*m)) (C0 : 0 ≤ C)
    (err : Nat.card (t^m).I * (M*m) ≤ 2^(M*m))
    (wt : Whole (t^m).val) (st : Small C (t^m).val)
    (hu : ∀ w : Fin m → J, ∀ y, Raw (wordProduct x w) y → Whole y.val ∧ Small C y.val) :
    Nonempty (Template t x M lo hi m r) := by
  choose w h using hg
  choose u c raw e using fun i ↦ (h i).raw
  rw [funext e] at tor
  rw [Nat.card_eq_fintype_card] at margin
  obtain ⟨z,l,p,hz,hl,hp,E⟩ := round_split tor wt (fun i ↦ (hu _ _ (raw i)).1)
    C0 st (fun i ↦ (hu _ _ (raw i)).2) margin
  obtain ⟨cheap, cn, cc, cv⟩ := list_digits (-↑((lo+M)*m)) u hz
    (x := wordProduct x) (fun i ↦ ⟨_,raw i⟩)
  obtain ⟨low, ln, lc, lv⟩ := list_array (-↑((lo+M)*m)) hl
  obtain ⟨high, hn, hc, hv⟩ := list_array (↑(hi*m)) hp
  rw [zpow_neg,zpow_natCast] at cv lv
  rw [zpow_natCast] at hv
  refine ⟨⟨cheap, low, high, ?_, ?_, ln.trans_le err, hn.trans_le err, ?_, ?_, ?_, ?_⟩⟩
  · rw [cv, lv, hv, ← smul_add]; exact E
  · rw [cn, Nat.cast_mul]; exact ct
  · push_cast at cc; ring_nf at cc ⊢; exact cc
  · push_cast at lc; ring_nf at lc ⊢; exact lc
  · push_cast at hc; ring_nf at hc ⊢; exact hc
  · rw [lv, add_mul]
    exact hl.low _

lemma tensor_bound [Field K] [NumberField K] (t : Ten P K) :
    ∃ b, 1 ≤ b ∧ (Nat.card t.I : ℝ) ≤ b ∧ Small b t.val := by
  obtain ⟨b,hb,h⟩ := small_some t.val
  exact ⟨_,hb.trans (le_max_left ..),le_max_right ..,h.mono (le_max_left ..)⟩

lemma word_bound [Finite J] [Field K] [NumberField K] (x : J → Ten P K) :
    ∃ b, 1 ≤ b ∧ ∀ m, ∀ w : Fin m → J, ∀ y, Raw (wordProduct x w) y → Small (b^m) y.val := by
  choose c _ cd cs using fun j ↦ tensor_bound (x j)
  obtain ⟨b',hb'⟩ := (Set.finite_range c).bddAbove
  let b := max 1 b'
  have hb : 1 ≤ b := le_max_left ..
  have b0 : 0 ≤ b := by linarith
  have cb j : c j ≤ b := (hb' ⟨j,rfl⟩).trans (le_max_right ..)
  refine ⟨b*b, one_le_mul_of_one_le_of_one_le hb hb, fun m w y h ↦ ?_⟩
  rw [mul_pow]
  have s : Small (b^m) (wordProduct x w).val := by
    intro i σ
    unfold wordProduct; rw [Ten.pi_val, finprod_eq_prod_of_fintype, map_prod, norm_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun _ _ ↦ (cs _ _ σ).trans (cb _))).trans
    simp
  refine (h.small s).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  change (Nat.card (∀ i, (x (w i)).I) : ℝ) ≤ _
  rw [Nat.card_pi, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    (fun _ _ ↦ (cd _).trans (cb _))).trans ?_
  simp

theorem templatesCore [Finite P] [Nonempty P] [Finite J] [Nonempty J]
    (ht : t.Integral) (hx : ∀ j, (x j).Integral) (hn : ∀ j, (x j).NZ)
    (h : ∀ F : TF P ℚ, F.Modular → F.Normalized → ∃ j, F t ≤ F (x j)) :
    ∀ᶠ M : ℕ in atTop, ∀ r : ℝ, 1 < r → ∀ lo hi : ℕ,
      ∀ᶠ m in atTop, Nonempty (Template t x M lo hi m r) := by
  have sup := menu_complete (hn Classical.ofNonempty) h
  obtain ⟨b,hb,bd,bs⟩ := tensor_bound t
  obtain ⟨d,hd,ds⟩ := word_bound x
  let C := max b d
  have bc : b ≤ C := le_max_left ..
  have dc : d ≤ C := le_max_right ..
  have c1 : 1 ≤ C := hb.trans bc
  have c0 : 0 < C := by linarith
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_gt_atTop (2*C))] with M gap r hr lo hi
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr (by norm_num : (1:ℝ)<2))
  obtain ⟨ar,a2⟩ := lt_min_iff.mp ha'
  have a0 : 0 < a := by linarith
  let r₀ := ((2:ℝ)^(lo+M+hi))⁻¹
  have r₀' : 0 < r₀ := by unfold r₀; positivity
  filter_upwards [sup _ ha _ r₀',
    ((cheap_const ((lo:ℝ)+M+hi)).mul cheap_id).absorb a0 ar,
    rate_gap 4 (by positivity) gap,
    ((cheap_const M).mul cheap_id).absorb c0 (by linarith : C < 2^M)]
    with m approx cnt marg err
  obtain ⟨I, _, g, cg, hg, tor⟩ := approx m le_rfl ((2^(hi*m))⁻¹)
  rw [← Nat.card_eq_fintype_card] at cg
  unfold r₀ at tor; rw [inv_pow, ← pow_mul, add_mul] at tor
  refine template (C := C^m) hg tor ?_ ?_ (by positivity) ?_ (ht.pow _)
    ((bs.mono bc).pow _) fun w y hw ↦ ⟨hw.whole ?_, (ds _ _ _ hw).mono ?_⟩
  · rw [← add_mul, mul_comm]
    push_cast
    exact le_trans (by gcongr) cnt
  · rw [pow_mul]
    refine lt_of_lt_of_le ?_ marg
    have t := one_le_pow₀ (by linarith : 1 ≤ 2*C) (n := m)
    have v : C^m ≤ (2*C)^m := pow_le_pow_left₀ c0.le (by linarith) _
    have u : Nat.card I * C^m ≤ (2*C)^m := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (cg.trans (pow_le_pow_left₀ a0.le a2.le _))
        (by positivity)
    linarith
  · rw [mul_comm, pow_mul]
    exact_mod_cast ((mul_le_mul_of_nonneg_left (card_pow_le (bd.trans bc) c1 (le_refl m))
      (by positivity)).trans err)
  · exact Ten.Integral.pi (fun i ↦ hx (w i))
  · exact pow_le_pow_left₀ (by linarith) dc _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
