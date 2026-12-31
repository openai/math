module

public import OAI.ArithmeticGeometry.Langlands.Pack.Locale

/-!
# A batch of spill stations and how to select one

Combinatorial engine for the paper 7 spill route. If the denominator
LCM cost of a short interval is large, assign each of its letters
to a station prime where this letter realizes full multiplicity.
Ignoring letters too common or too short, retain stations with
comparable total charges by dyadic pigeonholing.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Finset Real

variable {Λ : Type}

/-- A batch proposal. -/
structure Batch (Λ : Type) where
  n : ℕ
  prime : Fin n → Nat.Primes
  bill : Fin n → Tokens Λ

namespace Batch

/-- Total charges. -/
def amount (b : Batch Λ) (r : Tariff Λ) : ℝ := ∑ i, r.cost (b.bill i)

/-- Batch validity. A is the minimum charge; A≥1 here. y records
the finite denominators at a single coordinate. -/
structure Valid (b : Batch Λ) (r : Tariff Λ) (y : Nat.Primes → Tokens Λ)
    (T ε A : ℝ) : Prop where
  many : exp (ε*T) ≤ b.n
  not_many : (b.n : ℝ) ≤ exp (2*T)
  distinct : Function.Injective b.prime
  station : ∀ i, b.prime i ∈ band T (T+1/100)
  packet : ∀ i, Packet (b.bill i) (y (b.prime i))
  apart : ∀ i j, i ≠ j → Disjoint (b.bill i).support (b.bill j).support
  base : 1 ≤ A
  floor : ∀ i, A ≤ r.cost (b.bill i)
  pair : ∀ i j, r.cost (b.bill i) ≤ 2 * r.cost (b.bill j)

  light : ∀ i, ∃ bad, mass bad ≤ (b.n : ℝ)^(-0.9:ℝ) ∧
    ∀ p ∈ band (T-1) (T+1), p ∉ bad → Disjoint (b.bill i).support (y p).support

variable {b : Batch Λ} {r : Tariff Λ} {y : Nat.Primes → Tokens Λ}
  {T ε A : ℝ}

theorem cost_le (b : Batch Λ) (r : Tariff Λ) (i) : r.cost (b.bill i) ≤ b.amount r :=
  single_le_sum (f := fun j ↦ r.cost (b.bill j)) (fun _ _ ↦ r.nonneg _) (mem_univ i)

theorem Valid.wide (h : b.Valid r y T ε A) (i) :
    b.prime i ∈ band (T-1) (T+1) :=
  band_mono (by linarith) (by linarith) (h.station i)

theorem Valid.le_amount (h : b.Valid r y T ε A) : (b.n : ℝ) ≤ b.amount r := by
  calc
    _ = ∑ _ : Fin b.n, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i _ ↦ h.base.trans (h.floor i)

theorem Valid.positive (h : b.Valid r y T ε A) : 0 < b.amount r :=
  (exp_pos _).trans_le (h.many.trans h.le_amount)


end Batch

namespace Tokens

variable {y : Nat.Primes → Tokens Λ} {r : Tariff Λ}
  {B : Finset Nat.Primes} {H : ℝ}

/-- Cost bound for a list dominated by the LCM if each letter
either occurs on a short roster or is frequently hit. -/
theorem cheap (hh : 0 ≤ H) (hy : ∀ p ∈ B, r.cost (y p) ≤ H)
    {d : Tokens Λ} (hd : d ≤ B.sup y) {z : ℝ} (hz : 0 < z)
    (R : Finset Λ)
    (h : ∀ x ∈ d.support, x ∉ R → z ≤ mass (hits B y x)) :
    r.cost d ≤ (R.card + 2*H*mass B/z)*H := by
  classical
  have many : ∑ _ ∈ d.support \ R, z ≤ 2*H*mass B := by
    apply le_trans _ (hit_sum B y (2*H) (fun p hp ↦ by
      apply (r.count (y p)).trans
      gcongr; exact hy p hp) (d.support \ R))
    exact sum_le_sum fun x hx ↦ h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  rw [sum_const, nsmul_eq_mul] at many
  have card : d.support.card ≤ R.card + (d.support \ R).card :=
    le_trans (card_le_card (show d.support ⊆ R ∪ (d.support \ R) from
      fun x hx ↦ by simp [hx])) (card_union_le ..)
  apply (portion hy hd).trans
  apply mul_le_mul_of_nonneg_right _ hh
  exact le_trans (by exact_mod_cast card) (add_le_add le_rfl ((le_div_iff₀ hz).mpr many))

/-- Assign primary parts of a packet of the LCM. -/
theorem assign {s : Finset Nat.Primes} {e : Tokens Λ} (h : Packet e (s.sup y)) :
    ∃ w : Nat.Primes → Tokens Λ,
      (∀ p, Packet (w p) e) ∧ (∀ p, Packet (w p) (y p)) ∧
      (∀ p q, p ≠ q → Disjoint (w p).support (w q).support) ∧
      ∑ p ∈ s, w p = e := by
  classical
  have a (x) (hx : x ∈ e.support) : ∃ p ∈ s, e x = y p x := by
    obtain ⟨p,hp,eq⟩ := realized (Finsupp.support_mono h.le hx)
    exact ⟨p,hp,(h x hx).trans eq⟩
  choose! owner mem rate using a
  let w p := Finsupp.filter (fun x ↦ owner x = p) e
  have pkt (p) : Packet (w p) e := Packet.filter _ _
  have own {p x} (hx : x ∈ (w p).support) : owner x = p := by
    rw [Finsupp.mem_support_iff] at hx
    by_contra ne
    exact hx (by simp [w,ne])
  refine ⟨w,pkt,?_,?_,?_⟩
  · intro p x hx
    have g := rate x (Finsupp.support_mono (pkt p).le hx)
    rw [own hx] at g
    exact (pkt p x hx).trans g
  · intro p q ne
    exact disjoint_left.mpr fun _ a b ↦ ne ((own a).symm.trans (own b))
  · ext x
    rw [Finsupp.finsetSum_apply]
    simp only [w,Finsupp.filter_apply]
    rw [sum_ite_eq]
    split
    · rfl
    · exact Eq.symm (by_contra fun ne ↦ ‹owner x ∉ s› (mem x (Finsupp.mem_support_iff.mpr ne)))

end Tokens

namespace Batch

theorem dyadic {ι : Type} (s : Finset ι) (f : ι → ℝ) {H : ℝ} (hH : 1 ≤ H)
    (lo : ∀ i ∈ s, 1 ≤ f i) (hi : ∀ i ∈ s, f i ≤ H) :
    ∃ u ⊆ s, (∀ i ∈ u, ∀ j ∈ u, f i ≤ 2 * f j) ∧
      ∑ i ∈ s, f i ≤ (1 + 2*log H) * ∑ i ∈ u, f i := by
  classical
  let bin (x) := ⌊2 * log x⌋₊
  let g i := bin (f i)
  let r := range (bin H + 1)
  have ne : r.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have pos i h := lt_of_lt_of_le zero_lt_one (lo i h)
  have mem (i) (h : i ∈ s) : g i ∈ r := by
    refine mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono ?_))
    exact mul_le_mul_of_nonneg_left (log_le_log (pos i h) (hi i h)) (by norm_num)
  let part j := s.filter (fun i ↦ g i = j)
  obtain ⟨j,_,hj⟩ := exists_max_image r (fun j ↦ ∑ i ∈ part j, f i) ne
  refine ⟨part j,filter_subset ..,?_,?_⟩
  · intro i hi k hk
    obtain ⟨is,ie⟩ := mem_filter.mp hi
    obtain ⟨ks,ke⟩ := mem_filter.mp hk
    have a : 2 * log (f i) < (g i : ℝ)+1 := Nat.lt_floor_add_one _
    have b : (g k : ℝ) ≤ 2 * log (f k) :=

      Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg (lo k ks)))
    rw [ie] at a
    rw [ke] at b
    rw [← log_le_log_iff (pos i is) (mul_pos (by norm_num) (pos k ks)),
      log_mul (by norm_num) (pos k ks).ne']
    have logtwo := stamp_half ⟨2,Nat.prime_two⟩
    change 1/2 ≤ log ((2:ℕ) : ℝ) at logtwo
    push_cast at logtwo
    linarith
  · rw [← sum_fiberwise_of_maps_to mem]
    apply (sum_le_sum (g := fun _ ↦ ∑ i ∈ part j, f i) hj).trans
    rw [sum_const,nsmul_eq_mul]
    have vol : (r.card : ℝ) ≤ 1 + 2*log H := by
      rw [show r.card = bin H + 1 from card_range _, Nat.cast_add,Nat.cast_one,add_comm]
      exact add_le_add le_rfl (Nat.floor_le (mul_nonneg (by norm_num) (log_nonneg hH)))
    exact mul_le_mul_of_nonneg_right vol (sum_nonneg fun i hi ↦ (pos i (mem_filter.mp hi).1).le)

section

open Tokens

/-- Batch selection. K here is the narrow LCM cost itself.
z is a small rarity target per letter. -/
theorem find (r : Tariff Λ) (y : Nat.Primes → Tokens Λ)
    (T K H ε A z : ℝ) (hT : 1 ≤ T) (hK : K = r.cost ((band T (T+1/100)).sup y))
    (hh : 1 ≤ H) (hy : ∀ p ∈ band (T-1) (T+1), r.cost (y p) ≤ H)
    (ha : 1 ≤ A) (R : Finset Λ) (roster : ∀ x, x ∉ R → A ≤ r.rate x)
    (hz : 0 < z) (discard : (R.card + 2*H*mass (band (T-1) (T+1))/z)*H ≤ K/2)
    (low : 2*H*z ≤ K^(-0.9:ℝ))
    (big : (1+2*log H)*(exp (ε*T)*H) ≤ K/2) :
    ∃ b : Batch Λ, b.Valid r y T ε A ∧ b.amount r ≤ K ∧
      K/2 ≤ (1+2*log H)*b.amount r := by
  classical
  let s := band T (T+1/100)
  let B := band (T-1) (T+1)
  have sub : s ⊆ B := band_mono (by linarith) (by linarith)
  let d := s.sup y
  let good x := x ∉ R ∧ mass (hits B y x) ≤ z
  let e := Finsupp.filter good d
  have pk : Packet e d := Packet.filter _ _
  have gd (x) (hx : x ∈ e.support) : good x := by
    rw [Finsupp.mem_support_iff] at hx
    by_contra ne
    exact hx (by simp [e,ne])

  have lo : K/2 ≤ r.cost e := by
    let bad := Finsupp.filter (fun x ↦ ¬ good x) d
    have bp : Packet bad d := Packet.filter _ _
    have cheap' : r.cost bad ≤ K/2 := by
      refine (cheap (by linarith) hy (bp.le.trans (sup_mono sub)) hz R ?_).trans discard
      intro x hx xr
      by_contra! ne
      have g : good x := ⟨xr,ne.le⟩
      exact Finsupp.mem_support_iff.mp hx (by simp [bad,g])
    have hi : r.cost d ≤ r.cost e + r.cost bad := by
      rw [← map_add]
      apply r.mono
      intro x
      simp [e,bad]
    change K = r.cost d at hK
    linarith
  obtain ⟨w,we,wy,apart,total⟩ := assign pk
  let f p := r.cost (w p)
  let keep := s.filter (fun p ↦ w p ≠ 0)
  have tot : ∑ p ∈ keep, f p = r.cost e := by
    rw [← total,map_sum]
    apply sum_subset (filter_subset _ _)
    intro p ps pk'
    have z' : w p = 0 := by_contra fun g ↦ pk' (mem_filter.mpr ⟨ps,g⟩)
    simp [f,z']
  have fp (p) (hp : p ∈ keep) : A ≤ f p := by
    have nz := (mem_filter.mp hp).2
    obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr nz
    exact (roster x (gd x (Finsupp.support_mono (we p).le hx)).1).trans (r.rate_le hx)
  have up (p) (hp : p ∈ keep) : f p ≤ H :=
    (r.mono (wy p).le).trans (hy p (sub (mem_filter.mp hp).1))
  obtain ⟨u,us,pair,many⟩ := dyadic keep f hh (fun p hp ↦ ha.trans (fp p hp)) up
  rw [tot] at many
  have sumup : ∑ p ∈ u, f p ≤ K :=
    calc
      _ ≤ ∑ p ∈ keep, f p := sum_le_sum_of_subset_of_nonneg us (fun _ _ _ ↦ r.nonneg _)
      _ ≤ _ := by rw [tot,hK]; exact r.mono pk.le
  have count : exp (ε*T) ≤ u.card := by
    have ratio : 0 < 1+2*log H := by linarith [log_nonneg hh]
    have bnd := le_of_mul_le_mul_left (big.trans (lo.trans many)) ratio
    apply le_of_mul_le_mul_right _ (show 0 < H by linarith)
    apply bnd.trans
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp ↦ up p (us hp)
  have countK : (u.card : ℝ) ≤ K := by
    apply le_trans _ sumup
    simpa using (sum_le_sum (f := fun _ ↦ (1:ℝ)) (s := u)
      (fun p hp ↦ ha.trans (fp p (us hp))))
  let row := u.equivFin.symm
  let q (i) := (row i).val
  let b : Batch Λ := ⟨u.card,q,fun i ↦ w (q i)⟩
  have inj : Function.Injective q := Subtype.val_injective.comp row.injective
  have qu (i) : q i ∈ u := (row i).property
  have qk (i) := us (qu i)
  have qb : u ⊆ s := us.trans (filter_subset _ _)
  have amount : b.amount r = ∑ p ∈ u, f p := by
    have g := Equiv.sum_comp row (fun p ↦ f p)
    exact g.trans (sum_attach _ _)

  refine ⟨b,?_,by rw [amount]; exact sumup,by rw [amount]; exact lo.trans many⟩
  refine ⟨count,?_,inj,fun i ↦ qb (qu i),fun i ↦ wy (q i),
    fun i j ne ↦ apart _ _ (fun e ↦ ne (inj e)),
    ha, fun i ↦ fp _ (qk i), fun i j ↦ pair _ (qu i) _ (qu j), ?_⟩
  · exact (Nat.cast_le.mpr (card_le_card qb)).trans ((band_card ..).trans
      (exp_le_exp.mpr (by linarith)))
  intro i
  let t := (w (q i)).support
  refine ⟨t.biUnion (hits B y),?_,?_⟩
  · have size : (t.card : ℝ) ≤ 2*H := by
      apply (r.count _).trans
      exact mul_le_mul_of_nonneg_left (up _ (qk i)) (by norm_num)
    have small : mass (t.biUnion (hits B y)) ≤ t.card * z := by
      apply (mass_biUnion ..).trans
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx ↦
        (gd x (Finsupp.support_mono (we (q i)).le hx)).2
    exact small.trans ((mul_le_mul_of_nonneg_right size hz.le).trans (low.trans
      (rpow_le_rpow_of_nonpos ((exp_pos _).trans_le count) countK (by norm_num))))
  · intro p hp avoid
    exact disjoint_left.mpr fun x hx xp ↦
      avoid (mem_biUnion.mpr ⟨x,hx,mem_hits.mpr ⟨hp,xp⟩⟩)

end
end Batch
end OAI.ArithmeticGeometry.Langlands.Pack
