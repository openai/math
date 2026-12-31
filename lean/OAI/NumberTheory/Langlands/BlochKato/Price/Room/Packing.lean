module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile
import OAI.NumberTheory.Langlands.BlochKato.Price.Meet
import OAI.NumberTheory.Langlands.BlochKato.Price.Bounds

/-!
# A binary packing lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Room
variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} (C : Room k s) {p : Finset I} {t u : Test k I}

omit [IsUltrametricDist k] in
private lemma up {r : Set I} (h : t.On r) (le : r ⊆ s) : t.On s :=
  ⟨fun _ i => Set.Subset.trans (h.1 _ i) le, fun _ i => Set.Subset.trans (h.2 _ i) le⟩

private lemma witness (hp : Active s p) (ht : t.On s) (h : 1 < C.profile t) :
    ∃ q, Active s q ∧ p ⊆ q ∧ ∃ z, (∀ i, C.Lives q (z i)) ∧ 1 < C.ratio t z := by
  obtain ⟨z,hz⟩ : ∃ z, 1 < C.ratio t z := by
    by_contra! g
    exact h.not_ge (C.profile_le ht g)
  let v := t.P.vars ∪ t.Q.vars
  let w i := if i ∈ v then z i else 0
  obtain ⟨r,hr,live⟩ := C.lives_all (fun i : v => z i)
  refine ⟨p ∪ r,⟨hp.1.mono Finset.subset_union_left,by simpa using Set.union_subset hp.2 hr⟩,
    Finset.subset_union_left,w, fun i => ?_, ?_⟩
  · unfold w
    split
    next hi => exact (live ⟨i,hi⟩).mono (Finset.coe_subset.mpr Finset.subset_union_right)
    · exact C.lives_zero _
  have eq (P : Pencil k I) (le : P.vars ⊆ v) : C.eval P w = C.eval P z :=
    C.eval_congr _ (fun i hi => ite_eq_left (le hi))
  rw [ratio,eq _ Finset.subset_union_left,eq _ Finset.subset_union_right]
  exact hz

private lemma boost {z} (live : ∀ i, C.Lives p (z i)) (h : 1 < C.ratio t z) (B : ℝ) :
    ∃ n w, (∀ i, C.Lives p (w i)) ∧ B < C.ratio (t.power n) w := by
  suffices e : ∀ n, ∃ w, (∀ i, C.Lives p (w i)) ∧ C.ratio (t.power n) w = C.ratio t z ^ n by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B h
    obtain ⟨w,l,r⟩ := e n
    exact ⟨n,w,l,r.symm ▸ hn⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => C.u, fun _ => C.lives_u _,?_⟩
    simp [ratio,Test.power,Pencil.power,Pencil.one,Pre.eval_plain]
  | succ n ih =>
    obtain ⟨w,l,r⟩ := ih
    refine ⟨fun i => C.t (w i.unpair.1) (z i.unpair.2), fun _ => (l _).t (live _), ?_⟩
    rw [pow_succ,← r]
    exact C.ratio_mul (t.power n) t w z

private lemma wins {q : Finset I} (hp : Active s p) (hq : Active s q)
    (sub : (↑p : Set I) ⊆ q) (ht : t.On q) (hu : u.On q)
    {z w} (lz : ∀ i, C.Lives q (z i)) (lw : ∀ i, C.Lives q (w i))
    (hz : (2:ℝ)^C.width q < C.ratio t z)
    (hw : (2:ℝ)^C.width q < C.ratio u w) :
    1 < C.profile (t.both u hp.1) := by
  let v (i : ℕ) := C.t (z i.unpair.1) (w i.unpair.2)
  have lv (i) : C.Lives q (v i) := (lz _).t (lw _)
  let B := (2:ℝ)^C.width q
  have hb : 0 ≤ B := by unfold B; positivity
  have price (P Q : Pencil k I) : C.h (C.eval (P.mul Q) v) =
      C.h (C.eval P z) * C.h (C.eval Q w) := by
    rw [← C.h_t]
    exact C.h_bill_eq (by unfold v; rw [Pre.bill_t,Pre.bill_eval_mul_factor])
  suffices lt : C.h (C.eval (t.both u hp.1).Q v) < C.h (C.eval (t.both u hp.1).P v) by
    have le := C.eval_le_profile ((up ht hq.2).both (up hu hq.2) hp) v
    exact lt_of_mul_lt_mul_right (by simpa using lt.trans_le le) (C.nn _)
  have cost {x y} (hx : C.Lives q x) (hy : C.Lives q y) :
      C.h (C.pair p x y) ≤ B * max (C.h x) (C.h y) := by
    refine (C.add_le_max hq (hx.label (Mark.on_tag_of_subset sub _))
      (hy.label (Mark.on_tag_of_subset sub _))).trans ?_
    rw [C.h_bill_eq (C.bill_label ..),C.h_bill_eq (C.bill_label ..)]
  simp only [Test.both]
  rw [C.h_bill_eq (C.bill_eval_duo ..)]
  refine (cost (C.lives_eval _ (ht.2.mul hu.1) (fun i _ => lv i))
    (C.lives_eval _ (ht.1.mul hu.2) (fun i _ => lv i))).trans_lt ?_
  rw [price,price,price]
  have high {x y} (h : B < C.h x / C.h y) : B * C.h y < C.h x ∧ 0 < C.h x := by
    rcases (C.nn y).eq_or_lt with e|e
    · simp only [← e,div_zero] at h; exact False.elim (h.not_ge hb)
    have h' := (lt_div_iff₀ e).mp h
    exact ⟨h',(mul_nonneg hb e.le).trans_lt h'⟩
  unfold ratio at hz hw
  rw [mul_max_of_nonneg _ _ hb, max_lt_iff,← mul_assoc,mul_left_comm B]
  exact ⟨mul_lt_mul_of_pos_right (high hz).1 (high hw).2,
    mul_lt_mul_of_pos_left (high hw).1 (high hz).2⟩

lemma packing_one (hp : Active s p)
    (ht : t.On p) (hu : u.On p)
    (a : 1 < C.profile t) (b : 1 < C.profile u) :
    ∃ v : Test k I, v.On p ∧ 1 < C.profile v ∧
      ∀ {r : Set I} (D : Room k r), Active r p → 1 < D.profile v →
        1 < D.profile t ∧ 1 < D.profile u := by
  obtain ⟨r,hr,pr,z,lz,hz⟩ := C.witness hp (up ht hp.2) a
  obtain ⟨q,hq,rq,w,lw,hw⟩ := C.witness hr (up hu hp.2) b
  have sub : (↑p : Set I) ⊆ q := Finset.coe_subset.mpr (pr.trans rq)
  obtain ⟨m,z,lz,hz⟩ := C.boost (fun i => (lz i).mono (Finset.coe_subset.mpr rq))
    hz ((2:ℝ)^C.width q)
  obtain ⟨n,w,lw,hw⟩ := C.boost lw hw ((2:ℝ)^C.width q)
  refine ⟨(t.power m).both (u.power n) hp.1,
    (ht.power m).both (hu.power n) ⟨hp.1,Set.Subset.refl _⟩,
    C.wins hp hq sub ((up ht sub).power m) ((up hu sub).power n) lz lw hz hw,
    fun D hD high => ?_⟩
  have le := high.trans_le (D.profile_both ((up ht hD.2).power m) ((up hu hD.2).power n) hD)
  rw [D.profile_power (up ht hD.2),D.profile_power (up hu hD.2),lt_min_iff] at le
  constructor
  · by_contra! e; exact le.1.not_ge (pow_le_one₀ (D.profile_nn _) e)
  · by_contra! e; exact le.2.not_ge (pow_le_one₀ (D.profile_nn _) e)

private lemma price_two_exp (hp : Active s p) :
    C.h (C.draw (Plain.two p)) = (2:ℝ) ^ C.width p := by
  rw [C.price_two,← C.h_bill_eq (C.bill_wire_two p)]
  exact C.charge.wire_two hp

private lemma dyadic (C : Room k s) (hp : Active s p) (m : ℤ) :
    ∃ v : Test k I, v.On p ∧ ∀ {r : Set I} (D : Room k r), Active r p →
      D.profile v = ((2:ℝ) ^ D.width p) ^ m := by
  have ne : (Plain.two p : Plain k I) ≠ 0 := by
    intro e
    have h := C.price_two_exp hp
    rw [e,map_zero,h_zero] at h
    exact (ne_of_gt (by positivity)) h.symm
  have ht : (Plain.two p : Plain k I).On p := Plain.on_two (Set.Subset.refl _)
  cases m with
  | ofNat n =>
    refine ⟨_, ht.test.power n, fun D hd => ?_⟩
    rw [D.profile_power (up ht.test hd.2),D.profile_plain (Plain.on_two hd.2),
      D.price_two_exp hd]
    rfl
  | negSucc n =>
    have g := Plain.on_spot.versus ht ne
    refine ⟨_, g.power (n+1), fun D hd => ?_⟩
    rw [D.profile_power (up g hd.2),D.profile_inverse (Plain.on_two hd.2),
      D.price_two_exp hd,zpow_negSucc,inv_pow]

lemma packing_threshold (hp : Active s p) (pos : 0 < C.width p)
    (ht : t.On p) {a : ℝ} (ha : 0 < a) (high : a < C.profile t) :
    ∃ v : Test k I, v.On p ∧ 1 < C.profile v ∧
      ∀ {r : Set I} (D : Room k r), Active r p → D.width p = C.width p →
        1 < D.profile v → a < D.profile t := by
  let B := (2 : ℝ) ^ C.width p
  have hb : 1 < B := Real.one_lt_rpow (by norm_num) pos
  have hb' := zero_lt_one.trans hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B ((one_lt_div ha).mpr high)
  rw [div_pow,lt_div_iff₀ (pow_pos ha n),mul_comm] at hn
  obtain ⟨m,l,g⟩ := exists_mem_Ico_zpow (pow_pos ha n) hb
  have h : B^(m+1) < C.profile t ^ n := by
    rw [zpow_add_one₀ hb'.ne']
    exact (mul_le_mul_of_nonneg_right l hb'.le).trans_lt hn
  obtain ⟨u,hu,eu⟩ := C.dyadic hp (-(m+1))
  refine ⟨_,(ht.power n).mul hu,?_, fun D hd e he => ?_⟩
  · rw [C.profile_mul (up (ht.power n) hp.2) (up hu hp.2),
      C.profile_power (up ht hp.2),eu C hp,zpow_neg,← div_eq_mul_inv,
      one_lt_div (zpow_pos hb' _)]
    exact h
  · rw [D.profile_mul (up (ht.power n) hd.2) (up hu hd.2),
      D.profile_power (up ht hd.2),eu D hd,e,zpow_neg,← div_eq_mul_inv,
      one_lt_div (zpow_pos hb' _)] at he
    by_contra! le
    exact (g.trans he).not_ge (pow_le_pow_left₀ (D.profile_nn _) le _)

/-- Binary step of the simultaneous lower bounds lemma. A finite list
of strict thresholds can thus be packed into a single test and threshold. -/
lemma packing (hp : Active s p) (pos : 0 < C.width p)
    (ht : t.On p) (hu : u.On p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a < C.profile t) (g : b < C.profile u) :
    ∃ v : Test k I, v.On p ∧ 1 < C.profile v ∧
      ∀ {r : Set I} (D : Room k r), Active r p → D.width p = C.width p →
        1 < D.profile v → a < D.profile t ∧ b < D.profile u := by
  obtain ⟨t',ht',x,f⟩ := C.packing_threshold hp pos ht ha h
  obtain ⟨u',hu',y,g⟩ := C.packing_threshold hp pos hu hb g
  obtain ⟨v,hv,z,e⟩ := C.packing_one hp ht' hu' x y
  refine ⟨v,hv,z, fun D hd w high => ?_⟩
  obtain ⟨h1,h2⟩ := e D hd high
  exact ⟨f D hd w h1,g D hd w h2⟩

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
