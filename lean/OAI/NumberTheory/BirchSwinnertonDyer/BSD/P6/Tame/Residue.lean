module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Purl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay.Hail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Twist

/-!
# The tame residue around a disk and its vertical valuation

On split factors. Horizontal / vertical compatibility.
Recovery from point samples (`residue`), up to a uniform multiplier.
Write `u(f)` for the Gauss valuation and `v(f)` for the outgoing
slope. By `ν_disk`, the valuation of the disk residue of `f,g` is
twice the determinant `u(f)v(g) - v(f)u(g)`.
-/
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P6.Tame.Bud

open Common
open scoped Bay LocalNorm

variable {q : Nat.Primes}

open Classical in
def ord : Bud q → Ω q → ℤ
| .const .., _ => 0
| .lin a, x => if x = a then 1 else 0
| .ratio f g, x => f.ord x - g.ord x

open Classical in
def lead : Bud q → Ω q → Ω q
| .const a _, _ => a
| .lin a, x => if x = a then 1 else x - a
| .ratio f g, x => f.lead x / g.lead x

/-- Square of product of horizontal tame symbols over points reducing to the origin. -/
def disk (f g : Bud q) : Ω q :=
  ∏ᶠ x, if ‖x‖ < 1 then ((f.lead x) ^ (g.ord x) / (g.lead x) ^ (f.ord x)) ^ 2 else 1

lemma pair_induction {P : Bud q → Bud q → Prop}
    (swap : ∀ f g, P g f → P f g)
    (ratio : ∀ f g h, P f h → P g h → P (.ratio f g) h)
    (cc : ∀ a b x y, P (.const a x) (.const b y))
    (cl : ∀ a b x, P (.const a x) (.lin b))
    (ll : ∀ a b, P (.lin a) (.lin b)) (f g : Bud q) :
    P f g := by
  have r f g h (u : P h f) (v : P h g) : P h (.ratio f g) :=
    swap _ _ (ratio _ _ _ (swap _ _ u) (swap _ _ v))
  induction f with
  | ratio _ _ i j => exact ratio _ _ _ i j
  | const =>
    induction g with
    | ratio _ _ i j => exact r _ _ _ i j
    | lin => apply cl
    | const => apply cc
  | lin =>
    induction g with
    | ratio _ _ i j => exact r _ _ _ i j
    | lin => apply ll
    | const => apply swap; apply cl

lemma lead_nz (f : Bud q) (x) : f.lead x ≠ 0 := by
  induction f with
  | const _ h => exact h
  | lin a =>
    rw [lead]; split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr ‹_›
  | ratio f g i j => exact div_ne_zero i j

def share (f g : Bud q) (x : Ω q) : Ω q :=
  if ‖x‖ < 1 then (f.lead x ^ g.ord x)^2 else 1

def fee (f g : Bud q) := ∏ᶠ x, share f g x

lemma ord_finite (g : Bud q) : Function.HasFiniteSupport g.ord := by
  induction g with
  | const => simp [Function.HasFiniteSupport,Function.support, ord]
  | lin a =>
    refine (Set.finite_singleton a).subset (fun b h => ?_)
    change b = a
    by_contra hb
    exact h (by simp [ord,hb])
  | ratio f g i j => exact (i.union j).subset (Function.support_sub _ _)

lemma share_finite (f g : Bud q) : Function.HasFiniteMulSupport (share f g) :=
  (ord_finite g).subset (fun x h e => h (by simp [share,e]))

lemma through (f g : Bud q) : disk f g = fee f g / fee g f := by
  rw [fee,fee, ← finprod_div_distrib (share_finite ..) (share_finite ..),disk]
  refine finprod_congr (fun x => ?_)
  rw [share,share]
  split <;> simp [div_pow]

lemma fee_nz (f g : Bud q) : fee f g ≠ 0 := by
  refine finprod_ne_zero (fun x => ?_)
  rw [share]
  split
  · exact pow_ne_zero _ (zpow_ne_zero _ (lead_nz _ _))
  · exact one_ne_zero

lemma fee_const (f : Bud q) (a) (ha) : fee f (.const a ha) = 1 := by
  simp [fee,share,ord]

lemma fee_lin (f : Bud q) (a) :
    fee f (.lin a) = if ‖a‖ < 1 then f.lead a ^ 2 else 1 := by
  rw [fee,finprod_eq_single _ a]
  · simp [share,ord]
  · intro b h; simp [share,ord,h]

lemma ratio_fee (f g h : Bud q) : fee (.ratio f g) h = fee f h / fee g h := by
  simp only [fee]
  rw [← finprod_div_distrib (share_finite ..) (share_finite ..)]
  refine finprod_congr (fun x => ?_)
  rw [share,share,share]
  split <;> simp [lead,div_zpow,div_pow]

lemma fee_ratio (f g h : Bud q) : fee h (.ratio f g) = fee h f / fee h g := by
  simp only [fee]
  rw [← finprod_div_distrib (share_finite ..) (share_finite ..)]
  refine finprod_congr (fun x => ?_)
  rw [share,share,share]
  split <;> simp [ord,zpow_sub₀ (lead_nz h x),div_pow]

lemma disk_ne_zero (f g : Bud q) : disk f g ≠ 0 := by
  rw [through]
  exact div_ne_zero (fee_nz _ _) (fee_nz _ _)

lemma disk_swap (f g : Bud q) : disk f g = (disk g f)⁻¹ := by rw [through,through,inv_div]

lemma disk_ratio (f g h : Bud q) : disk (.ratio f g) h = disk f h / disk g h := by
  rw [through,through,through,ratio_fee,fee_ratio,div_div_div_comm]

lemma disk_cc (a b : Ω q) (ha hb) : disk (.const a ha) (.const b hb) = 1 := by
  rw [through,fee_const,fee_const,div_one]

lemma disk_cl (a b : Ω q) (ha) :
    disk (.const a ha) (.lin b) = if ‖b‖ < 1 then a ^ 2 else 1 := by
  rw [through,fee_const,div_one,fee_lin,lead]

lemma disk_self (f : Bud q) : disk f f = 1 := by rw [through,div_self (fee_nz _ _)]

lemma disk_ll (a b : Ω q) (h : a ≠ b) :
    disk (.lin a) (.lin b) =
      disk (.const (a-b) (sub_ne_zero.mpr h)) (.lin b) /
      disk (.const (a-b) (sub_ne_zero.mpr h)) (.lin a) := by
  rw [disk_cl,disk_cl,through,fee_lin,fee_lin,lead,lead,
    _root_.ite_eq_right h.symm,_root_.ite_eq_right h,(show (b-a)^2=(a-b)^2 by ring)]

lemma Over.lead_mem {f : Bud q} {K : Bay q} (hf : f.Over K) {x} (hx : x ∈ K) :
    f.lead x ∈ K := by
  induction f with
  | const => exact hf
  | lin =>
    rw [lead]; split
    · exact K.one_mem
    · exact K.sub_mem hx hf
  | ratio _ _ i j => exact K.div_mem (i hf.1) (j hf.2)

lemma Over.fee_mem {f g : Bud q} {K : Bay q} (hf : f.Over K) (hg : g.Over K) :
    fee f g ∈ K := by
  induction g with
  | const => rw [fee_const]; exact K.one_mem
  | lin =>
    rw [fee_lin]; split
    · exact pow_mem (hf.lead_mem hg) _
    · exact K.one_mem
  | ratio _ _ i j => rw [fee_ratio]; exact K.div_mem (i hg.1) (j hg.2)

lemma Over.disk_has {f g : Bud q} {K : Bay q} (hf : f.Over K) (hg : g.Over K) :
    K.Has (disk f g) :=
  ⟨by rw [through]; exact K.div_mem (hf.fee_mem hg) (hg.fee_mem hf),disk_ne_zero _ _⟩

lemma ν_disk (f g : Bud q) :
    ν (disk f g) = 2 * (f.u * g.v - f.v * g.u) := by
  induction f,g using pair_induction with
  | swap f g ih => rw [disk_swap,ν_inv,ih]; ring
  | ratio f g h i j =>
    rw [disk_ratio,div_eq_mul_inv,
      ν_mul (disk_ne_zero _ _) (inv_ne_zero (disk_ne_zero _ _)),ν_inv,i,j,u,v]
    ring
  | cc => simp [disk_cc,ν_one,v]
  | cl a b x =>
    rw [disk_cl,u,v,u,v]
    split <;> simp [ν_pow,ν_one]
  | ll a b =>
    rcases eq_or_ne a b with rfl | h
    · rw [disk_self,ν_one]; ring
    rw [disk_ll a b h,div_eq_mul_inv, ν_mul (disk_ne_zero _ _)
      (inv_ne_zero (disk_ne_zero _ _)),ν_inv,disk_cl,disk_cl,u,u,v,v]
    by_cases i : ‖a‖ < 1
    · by_cases j : ‖b‖ < 1
      · simp [i,j]
      have : ν (a-b) = ν b := ν_eq (norm_sub_of_lt (i.trans_le (not_lt.mp j)))
      simp [i,j,ν_one,ν_pow,this]
    by_cases j : ‖b‖ < 1
    · have : ν (a-b) = ν a :=
        ν_eq ((norm_sub_rev ..).trans (norm_sub_of_lt (j.trans_le (not_lt.mp i))))
      simp [i,j,ν_one,ν_pow,this]
    simp [i,j]

abbrev Samples (q : Nat.Primes) := List (Bud q × Bud q)

def stamp (s : Samples q) := (s.map fun z => disk z.1 z.2).prod

def blip (s : Samples q) (M : Bay q) (N : ℕ) [NeZero N] (x : Ω q) :=
  (s.map fun z => M.hail N (z.1.run x) (z.2.run x)).sum

end BSD.P6.Tame.Bud
end

noncomputable section
namespace BSD.P6.Tame
open Common
open scoped Bay LocalNorm
variable {q : Nat.Primes}
variable {N : ℕ} [NeZero N] {M : Bay q}

namespace Bay.μ
variable (w : M.μ N) {a b c : Ω q}
include w

lemma oneL (ha : M.Has a) : M.hail N 1 a = 0 := by
  simpa using w.zpow (Has.one _) ha 0

lemma inverseL (ha : M.Has a) (hb : M.Has b) :
    M.hail N a⁻¹ b = -M.hail N a b := by
  simpa using w.zpow ha hb (-1)

lemma powerL (ha : M.Has a) (hb : M.Has b) (n : ℕ) :
    M.hail N (a ^ n) b = n • M.hail N a b := by
  simpa using w.zpow ha hb (n : ℤ)

lemma divR (ha : M.Has a) (hb : M.Has b) (hc : M.Has c) :
    M.hail N a (b / c) = M.hail N a b - M.hail N a c := by
  rw [w.skew ha (hb.div hc),w.div hb hc ha,w.skew ha hb,w.skew ha hc]; abel

lemma diagonal (ha : M.Has a) : 2 • M.hail N a a = 0 := by
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  exact w.skew ha ha

lemma fracture (ha : M.Has a) (hb : M.Has b) (hc : M.Has (b-a)) :
    2 • M.hail N a b = 2 • M.hail N (b-a) b - 2 • M.hail N (b-a) a := by
  have id : M.hail N (a/b) ((b-a)/b) = 0 := by
    rw [sub_div,div_self hb.nz]
    apply w.stein (ha.div hb)
    rw [one_sub_div hb.nz]
    exact hc.div hb
  rw [w.div ha hb (hc.div hb),w.divR ha hc hb,w.divR hb hc hb,w.skew ha hc,w.skew hb hc] at id
  replace id := congrArg (fun z : QModZ => 2 • z) id
  simp only [smul_zero,smul_sub,smul_neg,w.diagonal hb,sub_zero,sub_neg_eq_add] at id
  rw [eq_sub_iff_add_eq]
  rw [← sub_eq_zero]
  rw [← neg_eq_zero]
  convert id using 1; abel

lemma aggregate {I : Type} (r : I → Ω q) (hr : ∀ i, M.Has (r i))
    (ha : M.Has a) (s : Finset I) :
    M.Has (∏ i ∈ s, r i) ∧
    (∑ i ∈ s, M.hail N a (r i)) = M.hail N a (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.prod_empty,w.skew ha (Has.one _),w.oneL ha,neg_zero]
    exact ⟨.one _,rfl⟩
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne,Finset.prod_insert ne,ih.2,w.skew ha ((hr i).mul ih.1),
      w.mul (hr i) ih.1 ha,w.skew ha (hr i),w.skew ha ih.1,neg_add]
    exact ⟨(hr i).mul ih.1,rfl⟩

end Bay.μ
namespace Bud

def dots : Bud q → List (Ω q)
| .const .. => []
| .lin a => [a]
| .ratio f g => dots f ++ dots g

variable {I : Type} [Fintype I]
variable (w : M.μ N) {c : Ω q} (hc : M.Has c)
    {x y : I → Ω q} (hx : ∀ i, x i ∈ M) (hy : ∀ i, y i ∈ M)

def bill (M : Bay q) (N : ℕ) [NeZero N] (x y : I → Ω q) (f g : Bud q) :=
  ∑ i, (2 • M.hail N (f.run (x i)) (g.run (x i)) -
    2 • M.hail N (f.run (y i)) (g.run (y i)))

include hx hy

omit [NeZero N] in
lemma both {f : Bud q} (hf : f.Over M)
    (tf : ∀ a ∈ f.dots, Touches N x y c a) (i : I) :
    M.Has (f.run (x i)) ∧ M.Has (f.run (y i)) := by
  induction f with
  | const a h => exact ⟨⟨hf,h⟩,⟨hf,h⟩⟩
  | lin a =>
    obtain ⟨p,q⟩ := (tf a (by simp [dots])).not_there i
    exact ⟨⟨M.sub_mem (hx i) hf,p⟩,⟨M.sub_mem (hy i) hf,q⟩⟩
  | ratio f g p q =>
    rw [dots,List.forall_mem_append] at tf
    obtain ⟨a,b⟩ := p hf.1 tf.1
    obtain ⟨u,v⟩ := q hf.2 tf.2
    exact ⟨a.div u,b.div v⟩

include w hc

lemma const_lin {a b : Ω q} (ha : M.Has a) (hb : b ∈ M) (tb : Touches N x y c b) :
    bill M N x y (.const a ha.nz) (.lin b) =
      M.hail N (disk (.const a ha.nz) (.lin b)) c := by
  simp only [bill,run]
  let t := if ‖b‖ < 1 then c else 1
  have ht : M.Has t := by unfold t; split; exact hc; exact .one _
  have X i : M.Has (x i-b) := ⟨M.sub_mem (hx i) hb,(tb.not_there i).1⟩
  have Y i : M.Has (y i-b) := ⟨M.sub_mem (hy i) hb,(tb.not_there i).2⟩
  simp_rw [← smul_sub, ← w.divR ha (X _) (Y _)]
  obtain ⟨p,eq⟩ := w.aggregate _ (fun i => (X i).div (Y i)) ha Finset.univ
  rw [← Finset.smul_sum,eq,w.skew ha p,w.close_left p ht ha tb.2, ← w.skew ha ht,disk_cl]
  unfold t
  split
  · rw [w.powerL ha hc]
  · rw [w.skew ha (.one _),w.oneL ha,w.oneL hc,neg_zero,smul_zero]

lemma lin_lin {a b : Ω q} (ha : a ∈ M) (hb : b ∈ M)
    (ta : Touches N x y c a) (tb : Touches N x y c b) :
    bill M N x y (.lin a) (.lin b) = M.hail N (disk (.lin a) (.lin b)) c := by
  have ax i : M.Has (x i-a) := ⟨M.sub_mem (hx i) ha,(ta.not_there i).1⟩
  have ay i : M.Has (y i-a) := ⟨M.sub_mem (hy i) ha,(ta.not_there i).2⟩
  have bx i : M.Has (x i-b) := ⟨M.sub_mem (hx i) hb,(tb.not_there i).1⟩
  have by' i : M.Has (y i-b) := ⟨M.sub_mem (hy i) hb,(tb.not_there i).2⟩
  rcases eq_or_ne a b with rfl | h
  · rw [disk_self,w.oneL hc]
    simp only [bill,run,w.diagonal (ax _),w.diagonal (ay _),sub_self,Finset.sum_const_zero]
  have k : M.Has (a-b) := ⟨M.sub_mem ha hb,sub_ne_zero.mpr h⟩
  have ok : (const _ k.nz).Over M := k.mem
  rw [disk_ll _ _ h,
    w.div (ok.disk_has (g := .lin b) hb) (ok.disk_has (g := .lin a) ha) hc,
    ← const_lin w hc hx hy k hb tb, ← const_lin w hc hx hy k ha ta]
  simp only [bill,run]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have dif u : u-b-(u-a) = a-b := by ring
  rw [w.fracture (ax i) (bx i) (by rw [dif];exact k),
    w.fracture (ay i) (by' i) (by rw [dif];exact k),dif,dif]
  abel

lemma receipt (f g : Bud q) (hf : f.Over M) (hg : g.Over M)
    (tf : ∀ a ∈ f.dots, Touches N x y c a) (tg : ∀ a ∈ g.dots, Touches N x y c a) :
    bill M N x y f g = M.hail N (disk f g) c := by
  induction f,g using pair_induction with
  | swap f g ih =>
    rw [disk_swap,w.inverseL (hg.disk_has hf) hc, ← ih hg hf tg tf]
    rw [bill,bill, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    obtain ⟨a,b⟩ := both hx hy hf tf i
    obtain ⟨u,v⟩ := both hx hy hg tg i
    rw [w.skew a u,w.skew b v]
    abel
  | cc => rw [disk_cc,w.oneL hc]; simp [bill,run]
  | cl => exact const_lin w hc hx hy ⟨hf,‹_›⟩ hg (tg _ (by simp [dots]))
  | ll => exact lin_lin w hc hx hy hf hg (tf _ (by simp [dots])) (tg _ (by simp [dots]))
  | ratio f g h i j =>
    obtain ⟨hf,hf'⟩ := hf
    rw [dots,List.forall_mem_append] at tf
    rw [disk_ratio,w.div (hf.disk_has hg) (hf'.disk_has hg) hc, ← i hf hg tf.1 tg, ← j hf' hg tf.2 tg]
    simp only [bill,run]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    obtain ⟨a,b⟩ := both hx hy hf tf.1 l
    obtain ⟨u,v⟩ := both hx hy hf' tf.2 l
    obtain ⟨s,t⟩ := both hx hy hg tg l
    rw [w.div a u s,w.div b v t];abel

def seeds : Samples q → List (Ω q)
| [] => []
| z :: s => z.1.dots ++ z.2.dots ++ seeds s

omit hx hy w hc in
lemma stamp_has (s : Samples q) (hs : ∀ z ∈ s, z.1.Over M ∧ z.2.Over M) :
    M.Has (stamp s) := by
  induction s with
  | nil => exact .one _
  | cons z s ih =>
    rw [List.forall_mem_cons] at hs
    exact (hs.1.1.disk_has hs.1.2).mul (ih hs.2)

lemma receipts (s : Samples q) (hs : ∀ z ∈ s, z.1.Over M ∧ z.2.Over M)
    (ts : ∀ a ∈ seeds s, Touches N x y c a) :
    (∑ i, 2 • (blip s M N (x i) - blip s M N (y i))) = M.hail N (stamp s) c := by
  induction s with
  | nil => simp [blip,stamp,w.oneL hc]
  | cons z s ih =>
    rw [List.forall_mem_cons] at hs
    rw [seeds,List.forall_mem_append,List.forall_mem_append] at ts
    change _ = M.hail N (disk _ _ * stamp s) c
    rw [w.mul (hs.1.1.disk_has hs.1.2) (stamp_has s hs.2) hc,
      ← receipt w hc hx hy _ _ hs.1.1 hs.1.2 ts.1.1 ts.1.2, ← ih hs.2 ts.2,bill, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [blip,List.map_cons,List.sum_cons]
    abel

lemma due (s : Samples q) (hs : ∀ z ∈ s, z.1.Over M ∧ z.2.Over M)
    (ts : ∀ a ∈ 0 :: seeds s, Touches N x y c a)
    (d : ℕ) {a} (ha : M.Has a)
    (h : ∀ i, d • (blip s M N (x i) - blip s M N (y i)) =
      d • M.hail N a (x i / y i)) :
    M.hail N ((stamp s / a^2)^d) c = 0 := by
  rw [List.forall_mem_cons] at ts
  have t := const_lin w hc hx hy ha (M.zero_mem) ts.1
  rw [disk_cl, _root_.ite_eq_left (by simp)] at t
  rw [w.powerL ((stamp_has s hs).div (ha.pow _)) hc, w.div (stamp_has s hs) (ha.pow _) hc,
    ← receipts w hc hx hy s hs ts.2, ← t, smul_sub,sub_eq_zero,bill,
    Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [run,sub_zero]
  obtain ⟨p,q⟩ := ts.1.not_there i
  rw [sub_zero] at p q
  rw [smul_comm, h, w.divR ha ⟨hx i,p⟩ ⟨hy i,q⟩,smul_comm,smul_sub 2]

end Bud
end BSD.P6.Tame
end

public noncomputable section
namespace BSD.P6.Tame.Bud

open Common
open scoped Bay LocalNorm
variable {q : Nat.Primes}

theorem residue (K : Bay q) [K.Small] (p l : Nat.Primes) (hl : l ≠ p) (w : K.μ l.val) :
    ∃ b : ℕ, 0 < b ∧ ∀ (d n : ℕ) (a : Ω q), K.Has a →
      ∀ s : Samples q, (∀ z ∈ s, z.1.Over K ∧ z.2.Over K) →
      (∃ S ∈ Ev q, ∀ (M : Bay q) [M.Small], K ≤ M → M.μ (p.val^n) →
        ∀ x ∈ S, x ∈ M → ∀ y ∈ S, y ∈ M →
          d • (blip s M (p.val^n) x - blip s M (p.val^n) y) =
            d • M.hail (p.val^n) a (x/y)) →
      ∃ z ∈ K, z^(p.val^n) = (stamp s / a^2) ^ (b*d) := by
  obtain ⟨b,pb,desc⟩ := K.descends
  refine ⟨b,pb,?_⟩
  rintro d n a ha s hs ⟨S,hS,H⟩
  let N := p.val^n
  have cop : N.Coprime l.val :=
    ((Nat.coprime_primes p.prop l.prop).mpr (fun e => hl (Subtype.ext e.symm))).pow_left _
  let L := K.stage N
  have le : K ≤ L := le_sup_left
  have root : L.μ N := Bay.stage_μ
  have z := ((stamp_has s hs).div (ha.pow 2)).pow d
  rw [Nat.mul_comm,pow_mul]
  apply desc _ _ z
  apply root.detect (z.mono le)
  intro c hc

  obtain ⟨M,g,sm,deg,I,_,x,y,xy,t⟩ :=
    wash L l (w.mono le) N cop c hc S hS (0 :: seeds s)
  have h := le.trans g
  have f := due (root.mono g) (hc.mono g) (fun i => (xy i).2.2.1) (fun i => (xy i).2.2.2)
    s (fun u hu => ⟨(hs u hu).1.mono h,(hs u hu).2.mono h⟩) t d (ha.mono h)
    (fun i => H M h (root.mono g) (x i) (xy i).1 (xy i).2.2.1 (y i) (xy i).2.1 (xy i).2.2.2)
  rw [root.res g (z.mono le) hc] at f
  have both := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero Bay.μ.kills)
    (addOrderOf_dvd_of_nsmul_eq_zero f)
  rw [deg.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at both
  rw [root.skew hc (z.mono le),both,neg_zero]

end BSD.P6.Tame.Bud

end
end OAI.NumberTheory.BirchSwinnertonDyer
