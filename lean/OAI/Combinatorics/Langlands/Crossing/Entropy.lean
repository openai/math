module

public import OAI.Combinatorics.Langlands.Crossing.Junction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
# Entropy and labels
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing

open Finset Filter Real Topology

public theorem bath_pos (H : ℕ) : 0 < #(bath H) :=
  card_pos.mpr ⟨∅, by simp⟩

public theorem crude (H : ℕ) {t : ℝ} (ht : 0 < t) :
    #(bath H) ≤ exp (t * H + 1 / t) := by
  let q (i : ℕ) := exp (-t * (2*i + 1))
  have step (i : ℕ) : q i * t ≤ exp (-t * i) - exp (-t * (i+1)) := by
    rw [le_sub_iff_add_le]
    calc
      _ ≤ exp (-t * (i+1)) * (t+1) := by
        rw [mul_add _ t,mul_one]
        gcongr
        apply exp_le_exp.mpr
        nlinarith [show 0 ≤ (i:ℝ) by simp]
      _ ≤ exp (-t * (i+1)) * exp t := by gcongr; exact add_one_le_exp _
      _ = _ := by rw [← exp_add]; congr 1; ring
  have sum : ∑ i ∈ range H, q i ≤ 1 / t := by
    rw [le_div_iff₀ ht,sum_mul]
    let f (i : ℕ) := exp (-t * i)
    calc
      _ ≤ ∑ i ∈ range H, (f i - f (i+1)) := sum_le_sum (by intro i _; simpa [f] using step i)
      _ ≤ 1 := by rw [sum_range_sub' f]; simp [f, (exp_pos _).le]
  apply le_of_mul_le_mul_right _ (exp_pos (-t * H))
  rw [← exp_add, show t * H + 1 / t + -t * H = 1 / t by ring]
  calc
    _ ≤ ∑ a ∈ bath H, ∏ i ∈ a, q i := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum (fun a ha => ?_)
      have h : (wt a : ℝ) ≤ H := by exact_mod_cast mem_bath.mp ha
      unfold wt at h; push_cast at h
      simp only [q,← exp_sum,← mul_sum]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    _ ≤ ∏ i ∈ range H, (1 + q i) := by
      rw [prod_one_add]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (by intros; exact prod_nonneg (by intros; exact (exp_pos _).le))
    _ ≤ exp (∑ i ∈ range H, q i) := by
      rw [exp_sum]
      apply Finset.prod_le_prod₀
      · intros; unfold q; positivity
      · intros; rw [add_comm]; exact add_one_le_exp _
    _ ≤ _ := exp_le_exp.mpr sum

variable {N : ℕ}

theorem wt_ge (a : State) : #a ≤ wt a := by rw [wt_eq]; omega

theorem Packet.subset (p : Packet N) : p.labels ⊆ bath N :=
  fun {a} ha => mem_bath.mpr (p.ok a ha).2.le

def rates : Set ℝ := {q | ∃ (N : ℕ) (p : Packet N), 0 < N ∧ 0 < #p.labels ∧
  log #p.labels / √N = q}

public def entropy := sSup rates

theorem rates_bdd : BddAbove rates := by
  refine ⟨2, ?_⟩
  rintro q ⟨N,p,hN,hp,rfl⟩
  have h : 0 < √N := by positivity
  rw [div_le_iff₀ h, log_le_iff_le_exp (by positivity)]
  have sub : (#p.labels : ℝ) ≤ #(bath N) := by exact_mod_cast card_le_card p.subset
  have e : (1 / √N) * N + 1 / (1 / √N) = 2 * √N := by
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ) by simp)]
  rw [← e]
  exact sub.trans (crude N (by positivity))

theorem positive_rate : ∃ q ∈ rates, 0 < q := by
  let a : State := {0,3}
  let b : State := {1,2}
  let p : Packet 8 :=
    { m := 2
      pos := by decide
      labels := {a,b}
      ok := by
        simp [a,b,wt] }
  have hp : #p.labels = 2 := by
    have ne : a ≠ b := by decide +revert
    simp [p, ne]
  refine ⟨_,⟨8,p,by decide,by omega,rfl⟩,?_⟩
  rw [hp]
  exact div_pos (log_pos (by norm_num)) (by positivity)

public theorem entropy_pos : 0 < entropy := by
  obtain ⟨q,h,h'⟩ := positive_rate
  exact h'.trans_le (le_csSup rates_bdd h)

theorem Packet.bound (p : Packet N) : #p.labels ≤ exp (entropy * √N) := by
  rcases (#p.labels).eq_zero_or_pos with h|h
  · simp [h, (exp_pos _).le]
  have hn : 0 < N := by
    obtain ⟨a,ha⟩ := card_pos.mp h
    obtain ⟨hc,hw⟩ := p.ok a ha
    rw [← hw]
    exact (hc.symm ▸ p.pos).trans_le (wt_ge a)
  rw [← log_le_iff_le_exp (by positivity), ← div_le_iff₀ (by positivity)]
  exact le_csSup rates_bdd ⟨N,p,hn,h,rfl⟩

/-- Weight cap for radius x. -/
@[expose] public def cap (x : ℝ) := ⌊(x/entropy)^2⌋₊

public theorem le_cap (x : ℝ) : N ≤ cap x ↔ N * entropy^2 ≤ x^2 := by
  rw [cap, Nat.le_floor_iff (by positivity), div_pow,
    le_div_iff₀ (pow_pos entropy_pos _)]

@[expose] public def volume (x : ℝ) := #(bath (cap x))

theorem volume_bound (x : ℝ) (hx : 0 ≤ x) :
    volume x ≤ (cap x + 1 : ℝ)^2 * exp x := by
  let s := range (cap x + 1)
  let f (a : State) := (#a,wt a)
  have range : Set.MapsTo f (bath (cap x)) (s ×ˢ s : Finset (ℕ × ℕ)) := by
    intro a ha
    have hw := mem_bath.mp ha
    simpa [f,s,Nat.lt_succ_iff] using And.intro ((wt_ge a).trans hw) hw
  rw [volume, card_eq_sum_card_fiberwise range, Nat.cast_sum]
  have c : ((s ×ˢ s).card : ℝ) = (cap x + 1 : ℝ)^2 := by simp [s,pow_two]
  rw [← c, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  rintro ⟨m,n⟩ mn
  let t := {a ∈ bath (cap x) | f a = (m,n)}
  have ok (a) (ha : a ∈ t) : #a = m ∧ wt a = n := Prod.mk.inj (mem_filter.mp ha).2
  rcases m.eq_zero_or_pos with hm|hm
  · have h : t ⊆ {∅} := fun a ha =>
      mem_singleton.mpr (card_eq_zero.mp ((ok _ ha).1.trans hm))
    have : (#t : ℝ) ≤ 1 := by exact_mod_cast (card_le_card h).trans (card_singleton _).le
    exact this.trans (one_le_exp hx)
  · have hn := (le_cap x).mp (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp mn).2))
    let p : Packet n := ⟨m,hm,t,ok⟩
    refine p.bound.trans (exp_le_exp.mpr ?_)
    apply le_of_sq_le_sq _ hx
    rw [mul_pow, sq_sqrt (by positivity), mul_comm]
    exact hn

section Dilation

variable {d : ℕ}

def interleave (i : Fin d) : ℕ ↪ ℕ where
  toFun k := d*k+i
  inj' k l h := Nat.eq_of_mul_eq_mul_left (by have := i.isLt; omega)
    (Nat.add_right_cancel h)

set_option backward.isDefEq.respectTransparency.types false in
theorem index {i j : Fin d} {k l : ℕ} (h : interleave i k = interleave j l) : i = j := by
  apply Fin.ext
  simpa [interleave,Nat.mul_add_mod,Nat.mod_eq_of_lt] using congrArg (· % d) h

def weave (a : Fin d → State) : State :=
  univ.biUnion (fun i => (a i).map (interleave i))

theorem mem_weave (a : Fin d → State) (i : Fin d) (k : ℕ) :
    interleave i k ∈ weave a ↔ k ∈ a i := by
  simp only [weave, mem_biUnion, Finset.mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨j,l,hl,h⟩
    obtain rfl := index h
    exact ((interleave j).injective h) ▸ hl
  · exact fun h => ⟨i,k,h,rfl⟩

theorem odd_sum (d : ℕ) : ∑ i : Fin d, (2*i.val+1) = d^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*i+1)]
  induction d with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

set_option backward.isDefEq.respectTransparency.types false in
theorem weave_stats (a : Fin d → State) {m : ℕ} (hm : ∀ i, #(a i) = m)
    (hw : ∀ i, wt (a i) = N) :
    #(weave a) = d*m ∧ wt (weave a) = d^2*N := by
  have hd : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (fun i => (a i).map (interleave i)) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro x hi hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨l,_,h⟩ := Finset.mem_map.mp hj
    exact ne (index h).symm
  rw [weave,card_biUnion hd]
  constructor
  · simp [hm]
  rw [wt, sum_biUnion hd]
  have step (i : Fin d) :
      (∑ k ∈ (a i).map (interleave i), (2*k+1)) + d*m = d*N + (2*i.val+1)*m := by
    have aux (q : ℕ) : q*m = ∑ _ ∈ a i, q := by simp [hm,mul_comm]
    rw [sum_map,aux d,aux (2*i.val+1),← hw i,wt,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (by intros; simp [interleave]; ring)
  apply add_right_cancel (b := ∑ _ : Fin d, d*m)
  rw [← sum_add_distrib]
  simp_rw [step]
  rw [sum_add_distrib,←sum_mul, ← sum_mul, odd_sum]
  simp [pow_two,mul_assoc]

theorem Packet.dilate (p : Packet N) (hd : 0 < d) :
    ∃ p' : Packet (d^2*N), #p'.labels = #p.labels ^ d := by
  let e : (Fin d → p.labels) ↪ State :=
    { toFun := fun a => weave (fun i => (a i).val)
      inj' := by
        intro a b h; dsimp only at h
        funext i
        ext k
        rw [← mem_weave (fun i => (a i).val), h, mem_weave] }
  refine ⟨⟨d*p.m,Nat.mul_pos hd p.pos,univ.map e,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    have h (i) := p.ok _ (a i).property
    exact weave_stats _ (fun i => (h i).1) (fun i => (h i).2)
  · simp

end Dilation

public theorem labels_eventually {b : ℝ} (hb : b < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ (N : ℕ) (p : Packet N),
      N ≤ cap x ∧ exp (b*x) ≤ #p.labels := by
  have nonempty : rates.Nonempty := positive_rate.imp (fun _ => And.left)
  have h : b * entropy < entropy := by nlinarith [entropy_pos]
  obtain ⟨q,⟨n,p,hn,hp,he⟩,hq⟩ := exists_lt_of_lt_csSup nonempty h
  let r := √n * entropy
  have hr : 0 < r := mul_pos (by positivity) entropy_pos
  have lt : b < log #p.labels / r := by
    dsimp only [r]; rwa [← div_div,he,lt_div_iff₀ entropy_pos]
  have hlim := (tendsto_nat_floor_div_atTop.comp
    (tendsto_id.atTop_div_const hr)).mul_const (log #p.labels / r)
  rw [one_mul] at hlim
  filter_upwards [hlim.eventually (Ici_mem_nhds lt), eventually_ge_atTop r] with x hx hx'
  let d := ⌊x/r⌋₊
  have xp := hr.trans_le hx'
  have hd : 0 < d := Nat.floor_pos.mpr ((le_div_iff₀ hr).mpr (by simpa))
  obtain ⟨p',he'⟩ := p.dilate hd
  refine ⟨_,p',?_,?_⟩
  · have hle : d*r ≤ x := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
    have hh := pow_le_pow_left₀ (by positivity) hle 2
    unfold r at hh
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← mul_assoc] at hh
    rw [le_cap]
    push_cast; exact hh
  · change b ≤ d/(x/r)*(log #p.labels/r) at hx
    rw [he', Nat.cast_pow, ← le_log_iff_exp_le (by positivity), log_pow]
    exact (mul_le_mul_of_nonneg_right hx xp.le).trans_eq (by field_simp)

public theorem volume_pos (x : ℝ) : 0 < volume x := bath_pos _

public theorem volume_asymptotic :
    Tendsto (fun x => log (volume x) / x) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨b',h',h''⟩ := exists_between hb
    filter_upwards [labels_eventually h'', eventually_gt_atTop 0] with x hx xp
    obtain ⟨n,p,hn,hp⟩ := hx
    have hsub : p.labels ⊆ bath (cap x) :=
      fun a ha => mem_bath.mpr ((mem_bath.mp (p.subset ha)).trans hn)
    rw [lt_div_iff₀ xp, lt_log_iff_exp_lt (by exact_mod_cast volume_pos x)]
    exact (exp_lt_exp.mpr ((mul_lt_mul_of_pos_right h' xp))).trans_le
      (hp.trans (by exact_mod_cast card_le_card hsub))
  intro b hb
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  let C := 1 / entropy^2 + 1
  have hC : 0 < C := by unfold C; positivity
  have hlim := (((tendsto_const_nhds (x := log C)).div_atTop tendsto_id).add
    (hlog.const_mul 2)).const_mul 2
  simp only [mul_zero,add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hb)),
    eventually_ge_atTop 1] with x hx hx'
  change 2 * (log C / x + 2 * (log x / x)) < b - 1 at hx
  have xp : 0 < x := by linarith
  have hc : (cap x:ℝ) + 1 ≤ C * x^2 := by
    unfold C
    rw [add_mul,one_mul,one_div,mul_comm (_⁻¹),←div_eq_mul_inv,←div_pow]
    exact add_le_add (Nat.floor_le (by positivity)) (one_le_pow₀ hx')
  have h : log (volume x) ≤ log ((C * x^2)^2 * exp x) := by
    apply log_le_log (by exact_mod_cast volume_pos x)
    apply (volume_bound x xp.le).trans
    gcongr
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_pow, log_exp] at h
  push_cast at h
  field_simp at hx
  rw [div_lt_iff₀ xp]
  linarith

end OAI.Combinatorics.Langlands.Crossing
