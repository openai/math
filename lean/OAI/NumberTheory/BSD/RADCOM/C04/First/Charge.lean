module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Seed

/-!
# Budgeting packet charges

`Charge` budgets not only for generic cost but also for deficits in the
realizations on a finite set of places. It behaves well under joins, even
though realization need only weakly preserve joins. In particular we can
charge for crossings of a packet with any fixed family of old packets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Tape

variable [AngleAPI.{1,0}]

section

variable {F : NF} (A : Arith.{1} (tapeWeight F))
variable (s : Finset (FinPlace F)) (t : FinPlace F → ℝ)

def losses (x : A.L) (X : (v : FinPlace F) → Win (A.Y v) (t v)) : ℝ :=
  ∑ v ∈ s, tapeWeight F v * (t v * len x - len (X v))

structure Charge (x : A.L) (X : (v : FinPlace F) → Win (A.Y v) (t v)) (a : ℝ) : Prop where
  le_red : ∀ v ∈ s, X v ≤ A.red v (t v) x
  cost : A.ht x + (↑(losses A s t x X) : WithTop ℝ) ≤ ↑a

variable {A s t} (ht : ∀ v ∈ s, 0 ≤ t v)
variable {x y : A.L} {X Y : (v : FinPlace F) → Win (A.Y v) (t v)} {a b : ℝ}

lemma Charge.bot : Charge A s t ⊥ ⊥ 0 :=
  ⟨fun _ _ => bot_le, by simp [losses, A.ht_bot]⟩

include ht

lemma Charge.red (hx : A.ht x ≤ ↑a) :
    Charge A s t x (fun v => A.red v (t v) x) a := by
  refine ⟨fun _ _ => le_rfl, ?_⟩
  rw [losses, Finset.sum_eq_zero, WithTop.coe_zero, add_zero]
  · exact hx
  intro v hv
  rw [A.len_red v _ (ht v hv), sub_self, mul_zero]

omit ht in
lemma Charge.losses_le (hx : Charge A s t x X a) : losses A s t x X ≤ a :=
  WithTop.coe_le_coe.mp ((le_add_of_nonneg_left (A.ht_nonneg x)).trans hx.cost)

lemma Charge.pay (hx : Charge A s t x X a) (hy : Charge A s t y Y b) :
    A.ht (x ⊓ y) + A.ht (x ⊔ y) + (↑(losses A s t (x ⊔ y) (X ⊔ Y)) : WithTop ℝ) ≤
      ↑(a + b) := by
  have h : losses A s t (x ⊔ y) (X ⊔ Y) ≤
      (∑ v ∈ s, tapeWeight F v * defect (A.spec v) x y (t v)) +
        (losses A s t x X + losses A s t y Y) := by
    unfold losses
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (tapeWeight_pos v).le
    change _ - len (X v ⊔ Y v) ≤
      len (A.red v (t v) x ⊓ A.red v (t v) y) - t v * len (x ⊓ y) + _
    have h := len_mono (inf_le_inf (hx.le_red v hv) (hy.le_red v hv))
    linear_combination h + t v * len_val x y - len_val (X v) (Y v)
  apply (add_le_add le_rfl (WithTop.coe_le_coe.mpr h)).trans
  rw [WithTop.coe_add, ← add_assoc]
  apply (add_le_add (A.angle x y s t ht) le_rfl).trans
  rw [WithTop.coe_add, add_add_add_comm, WithTop.coe_add]
  exact add_le_add hx.cost hy.cost

lemma Charge.sup (hx : Charge A s t x X a) (hy : Charge A s t y Y b) :
    Charge A s t (x ⊔ y) (X ⊔ Y) (a + b) :=
  ⟨fun v hv => sup_le ((hx.le_red v hv).trans (A.red_mono v (t v) le_sup_left))
    ((hy.le_red v hv).trans (A.red_mono v (t v) le_sup_right)),
    le_trans (add_le_add (le_add_of_nonneg_left (A.ht_nonneg _)) le_rfl) (Charge.pay ht hx hy)⟩

lemma Charge.iSup {ι : Type*} [Fintype ι] {x : ι → A.L}
    {X : (i : ι) → (v : FinPlace F) → Win (A.Y v) (t v)} {a : ι → ℝ}
    (h : ∀ i, Charge A s t (x i) (X i) (a i)) :
    Charge A s t (⨆ i, x i) (fun v => ⨆ i, X i v) (∑ i, a i) := by
  classical
  rw [show (fun v => ⨆ i, X i v) = ⨆ i, X i from funext fun v => (iSup_apply ..).symm]
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty, Finset.sum_empty]
    exact Charge.bot
  | insert _ _ hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact Charge.sup ht (h _) ih

lemma Charge.cross (hx : Charge A s t x X a) (hy : A.ht y ≤ ↑b)
    (hc : ∀ v ∈ s, X v ≤ A.red v (t v) y)
    {c : ℝ} (hl : ↑c ≤ A.ht (x ⊓ y)) :
    c + gap x y * ∑ v ∈ s, t v * tapeWeight F v ≤ a + b := by
  have h := Charge.pay ht hx (Charge.red ht hy)
  have he : losses A s t (x ⊔ y) (X ⊔ fun v => A.red v (t v) y) =
      gap x y * ∑ v ∈ s, t v * tapeWeight F v := by
    rw [losses, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    change _ * (_ - len (X v ⊔ A.red v (t v) y)) = _
    rw [sup_eq_right.mpr (hc v hv), A.len_red v _ (ht v hv), gap_eq_sup]
    ring
  rw [he] at h
  apply WithTop.coe_le_coe.mp
  rw [WithTop.coe_add]
  exact le_trans (add_le_add (hl.trans (le_add_of_nonneg_right (A.ht_nonneg _))) le_rfl) h

end

variable {F : NF} (A : Arith.{1} (tapeWeight F))

/-- Lower bound from a local overlap at all places over p with a free cut k;
robust to perturbing x to y. -/
lemma lower_bound (p : Nat.Primes) {x k : A.L} (hdis : Disjoint x k) (hk : A.ht k = 0)
    {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ v : FinEmb F p, C ≤ len (A.red ⟨p,v⟩ t x ⊓ A.red ⟨p,v⟩ t k))
    (y : A.L) : ↑(C - t * dist x y) ≤ A.ht y := by
  let s : Finset (FinPlace F) := ({p} : Finset _).sigma fun _ => Finset.univ
  have hw : ∑ v ∈ s, tapeWeight F v = 1 := by
    unfold s tapeWeight
    rw [Finset.sum_sigma, Finset.sum_singleton, Finset.sum_const, Finset.card_univ,
      NumberField.Embeddings.card, nsmul_eq_mul]
    exact mul_inv_cancel₀ (OAI.NumberTheory.HeckeWeil.absDeg_pos F).ne'
  have h := A.defect_le y k s (fun _ => t) (fun _ _ => ht)
  rw [hk, add_zero] at h
  refine le_trans (WithTop.coe_le_coe.mpr ?_) h
  rw [← one_mul (C - _), ← hw, Finset.sum_mul]
  apply Finset.sum_le_sum
  rintro ⟨q,v⟩ hv
  have hqp : q = p := Finset.mem_singleton.mp (Finset.mem_sigma.mp hv).1
  subst q
  apply mul_le_mul_of_nonneg_left _ (tapeWeight_pos _).le
  change _ ≤ len (A.red ⟨p,v⟩ t y ⊓ A.red ⟨p,v⟩ t k) - t * len (y ⊓ k)
  have h₁ := (sub_le_gap _ _).trans ((gap_inf_right_le _ _ (A.red ⟨p,v⟩ t k)).trans
    (A.gap_red_le ⟨p,v⟩ x y ht))
  have h₂ := (sub_le_gap _ _).trans (gap_inf_right_le y x k)
  rw [hdis.eq_bot, len_bot, sub_zero] at h₂
  rw [dist_eq_d1, d1]
  linear_combination h₁ + t * h₂ + hC v

variable (T : First) [T.Seed] (d : Tape.Dim T.M) {w : ℝ}

lemma charged_charge {C : ℝ} (hc : T.Charged C)
    (hw : 0 ≤ w) (B : Box) (g : T.Color)
    (hl : len (T.slot d w B g) = d.ratio * B.mass)
    {s : Finset T.Place} (hs : ∀ v ∈ s, Unram T.K v.1)
    {t : T.Place → ℝ} (ht : ∀ v ∈ s, 0 ≤ t v) :
    Charge (T.arith d w) s t (T.slot d w B g) (fun v => T.beta d w B g v (t v))
      (d.ratio * B.vol * (w + C * B.h * (rdLog T.K + Real.log (2 / B.ell)))) := by
  refine ⟨fun v hv => T.beta_le d hw B g v (hs v hv) (t v), ?_⟩
  rw [losses, hl]
  exact hc d hw B g hl s t ht

omit [T.Seed] in
private lemma deficit (x : T.L d w)
    (X : (v : T.Place) → (t : ℝ) → Win ((T.arith d w).Y v) t)
    (a : ℝ)
    (h : ∀ (s : Finset T.Place), (∀ v ∈ s, Unram T.K v.1) →
      ∀ t, (∀ v ∈ s, 0 ≤ t v) → Charge (T.arith d w) s t x (fun v => X v (t v)) a) :
    ∃ C : ℝ, ∀ v : T.Place, Unram T.K v.1 → ∀ t,
      t * len x - len (X v t) ≤ C := by
  refine ⟨max 0 (a / (OAI.NumberTheory.HeckeWeil.absDeg T.big)⁻¹), fun v hv t => ?_⟩
  rcases le_total t 0 with ht | ht
  · exact le_max_of_le_left (sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg ht (len_nonneg _)).trans (len_nonneg _)))
  have h' := (h {v} (by simpa) (fun _ => t) fun _ _ => ht).losses_le
  rw [losses, Finset.sum_singleton] at h'
  exact le_max_of_le_right ((le_div_iff₀' (tapeWeight_pos v)).mpr h')

lemma local_of_seed [T.Slots] : T.Local := by
  obtain ⟨C, -, hc⟩ := Seed.charged (T := T)
  refine ⟨?_, ?_⟩
  · intro d w B hw g
    rw [← T.len_slot d hw g]
    exact deficit T d _ _ _ fun s hs t ht => T.charged_charge d hc
      (B.mass_nonneg.trans hw) _ _ (T.len_slot d hw g) hs ht
  · intro d w B hw
    rw [← T.len_iSup_slot d hw]
    exact deficit T d _ _ _ fun s hs t ht => Charge.iSup ht fun g =>
      T.charged_charge d hc (B.mass_nonneg.trans hw) _ _ (T.len_slot d hw g) hs ht

lemma ht_sup_slot_ne_top (hw : 0 ≤ w) {ι : Type*} (s : Finset ι) (B : ι → Box)
    (b : ι → T.Color) :
    (T.arith d w).ht (s.sup fun i => T.slot d w (B i) (b i)) ≠ ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp [(T.arith d w).ht_bot]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact ne_top_of_le_ne_top
      (WithTop.add_ne_top.mpr ⟨Seed.ht_slot_ne_top d hw _ _, ih⟩) ((T.arith d w).ht_sup_le ..)

omit [AngleAPI.{1,0}] in
lemma eht_slot_ne_top (hw : 0 ≤ w) (B g) : (T.arith d w).eht (T.slot d w B g) ≠ ⊤ :=
  (Arith.eht_ne_top ..).mpr (Seed.ht_slot_ne_top d hw B g)

lemma eht_pcut (p : Nat.Primes) (s w : ℝ) : (T.arith d w).eht (T.pcut d p s w) = 0 := by
  rcases le_total w s with h | h
  · rw [T.pcut_top d p h, Arith.eht_top]
  rw [T.pcut_kernel d p (sub_nonneg.mpr h) (sub_add_cancel ..)]
  exact Paid.cost_ker _ (Arith.eht_top _) (Arith.eht_bot _)

lemma ht_pcut (p : Nat.Primes) (s w : ℝ) : (T.arith d w).ht (T.pcut d p s w) = 0 := by
  refine le_antisymm ?_ (Arith.ht_nonneg ..)
  rw [← WithTop.coe_zero, ← Arith.eht_le_ofReal _ _ le_rfl, T.eht_pcut]
  exact bot_le

variable (p : Nat.Primes) (hp : Unram T.K p) {B : Box}
include hp

lemma slot_mono_seed (hw : 0 ≤ w) {B' : Box} (h : B ≤ B') (g) :
    T.slot d w B g ≤ T.slot d w B' g := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (FinEmb T.big p))
  let v : T.Place := ⟨p,e⟩
  let W := max w (B.h * lg p)
  have he : w ≤ W := le_max_left ..
  have hW := hw.trans he
  rw [← Seed.drop_slot d hw he B, ← Seed.drop_slot d hw he B']
  refine Pull.map_mono _ ((T.arith d W).le_of_red_le v (tapeWeight_pos v)
    (Seed.ht_slot_ne_top d hW B g) (Seed.ht_slot_ne_top d hW B' g) ?_)
  intro t _
  rw [T.red_slot d v hp (show B.h * lg p ≤ W from le_max_right ..)]
  exact (Seed.beta_mono d v hp hW h g t).trans (T.beta_le d hW B' g v hp t)

lemma len_slot_active (hw : B.h * lg p ≤ w) (g) :
    len (T.slot d w B g) = d.ratio * B.mass := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (FinEmb T.big p))
  let v : T.Place := ⟨p,e⟩
  rw [← one_mul (len _), ← Arith.len_red _ v _ zero_le_one, T.red_slot d v hp hw,
    Seed.len_beta d v hp hw _ zero_le_one, one_mul]

lemma ht_lower_active (hw : 2 * B.h * lg p ≤ w) (g)
    {x : T.L d w} (hx : x ≤ T.slot d w B g) :
    ↑((w - 2 * B.h * lg p) * B.nuLo * len x) ≤ (T.arith d w).ht x := by
  let t := (w - 2 * B.h * lg p) * B.nuLo
  let u := B.h * lg p
  have hu : 0 ≤ B.h * lg p := mul_nonneg B.h_nonneg (lg_pos _).le
  have huw : B.h * lg p ≤ w := by linarith
  have hs := sub_nonneg.mpr huw
  have he : u + (w-u) = w := by ring
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hw) B.nuLo_pos.le
  have hd : Disjoint x (T.pcut d p (w-u) w) := by
    apply Disjoint.mono_left hx
    rw [T.pcut_kernel d p hu he, ← Pull.len_map_eq, Seed.rad_slot d p hu hs he.le,
      T.len_slot_active d p hp huw, T.len_slot_active d p hp le_rfl]
  suffices ↑(t * len x - t * dist x x) ≤ (T.arith d w).ht x by simpa [t] using this
  apply lower_bound _ p hd (T.ht_pcut ..) ht _ x
  intro e
  let v : T.Place := ⟨p,e⟩
  have hb := T.red_slot_le_pcut d v hp huw hs
    (show t ≤ (w-u - B.h * lg p) * B.nuLo from (by unfold u t; ring_nf; exact le_rfl)) g
  rw [inf_eq_left.mpr (((T.arith d w).red_mono v t hx).trans hb), Arith.len_red _ _ _ ht]

end OAI.NumberTheory.BSD.RADCOM.First
