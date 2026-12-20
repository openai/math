module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Shrink

/-!
# Zero center via uniform star peeling
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

variable {ι : Type} {G : QGroup} {a : ℕ}

namespace Edges

section
variable {M : Type} [AddCommMonoid M] [StarAddMonoid M]
variable (B : Edges ι M) (x : ι)

/-- Edges not incident to x. -/
def away : Edges ι M where
  toFun i j := if i = x ∨ j = x then 0 else B i j
  diag _ := by simp
  flip i j := by simp only [or_comm]; split <;> simp [flip]

/-- Edges incident to x. -/
def incident : Edges ι M where
  toFun i j := if i = x ∨ j = x then B i j else 0
  diag _ := by simp
  flip i j := by simp only [or_comm]; split <;> simp [flip]

lemma away_apply (i j : ι) :
    B.away x i j = if i = x ∨ j = x then 0 else B i j := rfl

lemma incident_apply (i j : ι) :
    B.incident x i j = if i = x ∨ j = x then B i j else 0 := rfl

@[simp] lemma away_left (j : ι) : B.away x x j = 0 := by simp [away_apply]

@[simp] lemma away_right (i : ι) : B.away x i x = 0 := by simp [away_apply]

@[simp] lemma away_add_incident : B.away x + B.incident x = B := by
  ext
  simp only [add_apply, away_apply, incident_apply]
  split <;> simp

@[simp] lemma erase_away : (B.away x).erase x = B.erase x := by
  ext i j
  simp [away_apply, i.2, j.2]

end

variable (B : Edges ι Packet) (x : ι)

@[simp] lemma fee_away_self : (B.away x).fee x = 0 := by simp [fee]

lemma verase_fee_away [Finite ι] :
    verase (B.away x).fee x = (B.erase x).fee := by
  funext i
  have h := fee_erase (B.away x) x i
  simpa using h.symm

lemma fee_away [Finite ι] :
    B.fee - atOne x (B.fee x) - (fun j => (B x j).mass) = (B.away x).fee := by
  funext j
  by_cases h : j = x
  · simp [h]
  have t := congrFun (B.verase_fee_away x) ⟨j,h⟩
  rw [fee_erase] at t
  simp [h]
  exact t.symm

end Edges

namespace Sky

/-- Numerical estimate by uniform star comparison at a single vertex.
Actual width there fixed, shifting additions into kernel slots. -/
class Zip (S : Sky G a) : Prop where
  step {ι : Type} [Finite ι] (B : Edges ι Packet) (x : ι) (n : ℕ)
      {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Edges ι Packet) (w : ι → ℝ), w x = u →
      let w' := w - (fun j => (A x j).mass)
      let m := S.raw (((B+A).erase x).profile G) (verase w' x)
      S.raw ((B+A).profile G) w ≤
        S.raw ((B.shrink n + A.away x).profile G) w' +
        ε * m + C * (u*m - S.raw ((B.away x + A).profile G) w)

variable (S : Sky G a) [S.Basic]

lemma v_isolated [Finite ι] (A : Edges ι Packet) (k : ι → ℝ) (x : ι)
    (h : ∀ j, A j x = 0) :
    S.v A k = S.v (A.erase x) (verase k x) * max (k x) 0 := by
  rw [S.v_as_aug A k x, ← S.v_aug_zero]
  rw [show (fun j : {j // j ≠ x} => A j x) = 0 from funext fun j => h j]

variable [Fintype ι] [S.Layered]

private lemma deficit (B A : Edges ι Packet) (x : ι) (k : ι → ℝ) (hk : 0 ≤ k x) :
    k x * S.v ((B+A).erase x) (verase k x) -
      S.v (B.away x + A) (k - atOne x (A.fee x)) ≤
    (∑ i, ∑ j, S.p (A.incident x i j)) * budget k * Real.exp 1 +
      A.fee x * budget (verase k x) := by
  rw [← sub_add_sub_cancel _ (S.v (B.away x + A) k)]
  apply add_le_add
  · have h := S.add_bound (B.away x + A.away x) (A.incident x) k
    rw [add_assoc, Edges.away_add_incident, S.v_isolated _ _ x (by simp),
      max_eq_left hk, mul_comm _ (k x), Edges.erase_add, Edges.erase_away,
      Edges.erase_away, ← Edges.erase_add] at h
    exact h
  · exact (S.v_secant_sub _ k x (A.fee_nonneg x)).2.trans
      (mul_le_mul_of_nonneg_left (S.v_budget _ _) (A.fee_nonneg x))

variable [S.Zip]

private lemma step_bound (B : Edges ι Packet) (x : ι) (n : ℕ)
    (k : ι → ℝ) (hk : 0 < k x) {ε : ℝ} (hε : 0 < ε) :
    let l := k + B.fee - (B.away x).fee
    ∃ C : ℝ, ∀ A : Edges ι Packet,
      S.v (B + A) k ≤
        S.v (B.shrink n + A.away x) (k + B.fee - (B.shrink n).fee) +
        ε * budget (verase l x) +
        C * ((∑ i, ∑ j, S.p (A.incident x i j)) * budget l * Real.exp 1 +
          A.fee x * budget (verase l x)) +
        A.fee x * budget (verase k x) := by
  intro l
  have hl : 0 < l x := by
    simp only [l, Pi.sub_apply, Pi.add_apply, Edges.fee_away_self, sub_zero]
    exact add_pos_of_pos_of_nonneg hk (B.fee_nonneg x)
  obtain ⟨C,hC,h⟩ := Zip.step (S := S) B x n hl hε
  refine ⟨C, fun A => ?_⟩
  have sec := (S.v_secant_sub (B+A) k x (A.fee_nonneg x)).2.trans
    (mul_le_mul_of_nonneg_left (S.v_budget _ _) (A.fee_nonneg x))
  apply (sub_le_iff_le_add'.mp sec).trans
  apply add_le_add_left
  rw [S.v_eq_raw]
  let w := k - atOne x (A.fee x) + (B+A).fee
  have hw : w x = l x := by
    simp only [w, l, Edges.fee_add, Pi.add_apply, Pi.sub_apply, atOne_self,
      Edges.fee_away_self]
    abel
  have hw' : w - (fun j => (A x j).mass) = k + B.fee + (A.away x).fee := by
    rw [← A.fee_away x]
    unfold w
    rw [Edges.fee_add]
    abel
  apply (h A w hw).trans
  simp only [hw', raw_profile]
  rw [show verase (k + B.fee + (A.away x).fee) x - ((B+A).erase x).fee =
      verase l x by
    unfold l
    rw [verase_add, A.verase_fee_away, Edges.erase_add, Edges.fee_add, add_sub_add_right_eq_sub,
      ← B.verase_fee_away]
    rfl]
  apply add_le_add
  · apply add_le_add
    · rw [Edges.fee_add, add_sub_add_right_eq_sub]
    · exact mul_le_mul_of_nonneg_left (S.v_budget _ _) hε.le
  · apply mul_le_mul_of_nonneg_left _ hC
    rw [show w - (B.away x + A).fee = l - atOne x (A.fee x) by
      unfold w l
      rw [Edges.fee_add, Edges.fee_add]
      abel]
    exact S.deficit B A x l hl.le

variable [S.ShrinkLaw]

private lemma zero_aux (r : ι → ℕ) (s : Finset ι)
    (B : Edges ι Packet) (k : ι → ℝ) (A : ℕ → Edges ι Packet)
    (hp : ∀ i j, Tendsto (fun e => S.p (A e i j)) atTop (𝓝 0))
    (hc : ∀ i j, r i ≤ r j → Tendsto (fun e => (A e i j).comass) atTop (𝓝 0))
    (hs : ∀ i ∉ s, ∀ j e, A e i j = 0) :
    Tendsto (fun e => S.v (B + A e) k) atTop (𝓝 (S.v B k)) := by
  induction s using Finset.strongInductionOn generalizing B k A with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with h|h
  · have eA (e) : A e = 0 := by
      ext i j
      exact hs i (by simp [h]) j e
    simp [eA]
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image s r h
  rcases le_or_gt (k x) 0 with hk|hk
  · simp [S.v_vanish _ hk]
  apply tendsto_order.2
  constructor
  · intro a ha
    have hp' : Tendsto (fun e => ∑ i, ∑ j, S.p (A e i j)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hp i j
    have z := (hp'.mul_const (budget k)).mul_const (Real.exp 1)
    rw [zero_mul, zero_mul] at z
    filter_upwards [z.eventually (gt_mem_nhds (sub_pos.mpr ha))] with e he
    exact sub_lt_sub_iff_left _ |>.mp ((S.add_bound B (A e) k).trans_lt he)
  intro a ha
  have hk' := tendsto_const_nhds (x := k+B.fee) |>.sub B.tendsto_fee_shrink
  rw [add_sub_cancel_right] at hk'
  obtain ⟨n,hn⟩ := ((S.v_shrink B hk').eventually (gt_mem_nhds ha)).exists
  let k' := k + B.fee - (B.shrink n).fee
  change S.v (B.shrink n) k' < a at hn
  have tv : Tendsto (fun e => S.v (B.shrink n + (A e).away x) k')
      atTop (𝓝 (S.v (B.shrink n) k')) := by
    apply ih _ (Finset.erase_ssubset hx)
    · intro i j
      by_cases g : i = x ∨ j = x
      · simp [Edges.away_apply, g]
      · simpa only [Edges.away_apply, ite_eq_right g] using hp i j
    · intro i j hij
      by_cases g : i = x ∨ j = x
      · simp [Edges.away_apply, g]
      · simpa only [Edges.away_apply, ite_eq_right g] using hc i j hij
    · intro i hi j e
      by_cases g : i = x
      · simp [g]
      simp [Finset.mem_erase, g] at hi
      simp [Edges.away_apply, hs i hi]
  have tf : Tendsto (fun e => (A e).fee x) atTop (𝓝 0) := by
    simp_rw [Edges.fee_eq]
    have tj (j) : Tendsto (fun e => (A e j x).mass) atTop (𝓝 0) := by
      by_cases hj : j ∈ s
      · simpa only [← Packet.mass_star, Edges.flip] using hc x j (hmin j hj)
      · simp [hs j hj]
    simpa using tendsto_finsetSum Finset.univ fun j _ => tj j
  have tp : Tendsto (fun e => ∑ i, ∑ j, S.p ((A e).incident x i j))
      atTop (𝓝 0) := by
    have tij (i j) : Tendsto (fun e => S.p ((A e).incident x i j)) atTop (𝓝 0) := by
      by_cases g : i = x ∨ j = x
      · simpa only [Edges.incident_apply, ite_eq_left g] using hp i j
      · simp only [Edges.incident_apply, ite_eq_right g, p_zero]; exact tendsto_const_nhds
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => tij i j
  let l := k + B.fee - (B.away x).fee
  let d := budget (verase l x)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (sub_pos.mpr hn) (show 0 < d from budget_pos _))
  have hgap : S.v (B.shrink n) k' + ε * d < a :=
    lt_sub_iff_add_lt'.mp ((lt_div_iff₀ (budget_pos _)).mp hε')
  obtain ⟨C,hC⟩ := S.step_bound B x n k hk hε
  have t1 := ((tp.mul_const (budget l)).mul_const (Real.exp 1)).add (tf.mul_const d)
  have t2 := ((tv.add_const (ε*d)).add (t1.const_mul C)).add
    (tf.mul_const (budget (verase k x)))
  simp only [zero_mul, add_zero, mul_zero] at t2
  filter_upwards [t2.eventually (gt_mem_nhds hgap)] with e he
  exact (hC (A e)).trans_lt he

theorem zip_zeroCenter {κ : Type} [Finite κ]
    (B : Edges κ Packet) (k : κ → ℝ) (r : κ → ℕ)
    (A : ℕ → Edges κ Packet) (he : Tendsto (fun n => (A n).err r) atTop (𝓝 0))
    (hzero : ∀ n i j, (A n i j).q = 0) :
    Tendsto (fun n => S.v (B + A n) k) atTop (𝓝 (S.v B k)) := by
  let := Fintype.ofFinite κ
  obtain ⟨hd,hc⟩ := (Edges.tendsto_err_iff ..).mp he
  apply S.zero_aux r Finset.univ B k A _ hc (by simp)
  intro i j
  simpa [p, hzero] using (hd i j).const_mul (Real.sqrt S.C)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
