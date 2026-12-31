module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Spoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Factor
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps

/-!
# The squared-error estimate

In `Plateau` there are n+1 free leaves, all widths close to zero from
below. Root width -a. `pair` ensures that if we lower one of these to
-a we meet the cold test on it together with the root.

For single free leaf, this kills H¹ at cost a² times the incoming
budget: tag mass ≤a times remaining absolute root width. For more
leaves, increase a width to zero, costing by induction. Do it again
to get two zeros and thus vanishing. `factorByZero` handles this
recurrence. `Plateau.budget` tracks scale and cut mass factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

open scoped ENNReal

/-- Pair cold threshold. Invariant under unary shifts. -/
def PairCold (P : Packets K) (b : ℕ → ℝ) (i : ℕ) (L : Finset ℕ) (a : ℝ)
    (g : Pair →₀ Seam K) :=
  ∀ d : Paint K, d.2 = g → (P.bed b).w d i ≤ -a →
    ∀ j ∈ L, (P.bed b).w d j ≤ -a → (P.bed b).Cold {i,j} d

structure Plateau (P : Packets K) (b : ℕ → ℝ) (ν : ℝ) (i : ℕ) (L : Finset ℕ)
    (a γ : ℝ) (n : ℕ) (u : ℝ≥0∞) (x : Axle K) : Prop extends Spoke P b i L x where
  full : x.pay = x.used
  pair : PairCold P b i L a x.d.2
  peak : (P.bed b).w x.d i = -a
  close : ∀ j ∈ L \ x.pay, -γ ≤ (P.bed b).w x.d j
  count : (L \ x.pay).card = n+1
  budget : ENNReal.ofReal (x.rate P b ν (insert i L)) ≤ u

def Frost (P : Packets K) (b : ℕ → ℝ) (L : Finset ℕ) (x : Axle K) :=
  ∃ j ∈ L \ x.pay, (P.bed b).w x.d j = 0

namespace Plateau

variable {i : ℕ} {L : Finset ℕ} {a γ : ℝ} {n : ℕ} {u : ℝ≥0∞} {x : Axle K}
  (g : Wheel F P b ν)

lemma tag_cost (s : Plateau P b ν i L a γ n u x) (j)
    {p} (hp : 0 ≤ Pin.width p) {c} (hc : Pin.width p ≤ c) :
    ENNReal.ofReal ((x.tag j p).rate P b ν (insert i L)) ≤ u * ENNReal.ofReal c := by
  rw [Axle.rate_tag, ENNReal.ofReal_mul' hp]
  exact mul_le_mul' s.budget (ENNReal.ofReal_le_ofReal hc)

lemma tag (s : Plateau P b ν i L a γ (n+1) u x)
    {j} (hj : j ∈ L \ x.pay) {p} (hp : 0 ≤ p)
    (pw : 0 ≤ Pin.width p) (pc : Pin.width p ≤ γ) :
    Plateau P b ν i L a γ n (u * ENNReal.ofReal γ) (x.tag j p) where
  toSpoke := s.tag_leaf hj hp
  full := by rw [Axle.pay_tag, Axle.used_tag, s.full]
  pair := s.pair
  peak := s.peak
  close k hk := s.close k (by rw [Axle.pay_tag] at hk; grind)
  count := by rw [Axle.pay_tag, Finset.sdiff_insert, Finset.card_erase_of_mem hj, s.count]; rfl
  budget := s.tag_cost j pw pc

lemma zero (s : Plateau P b ν i L a γ n u x) (g0 : 0 ≤ γ)
    {j} (hj : j ∈ L \ x.pay) {p}
    (e : (P.bed b).w x.d j + Pin.width p = 0) :
    Plateau P b ν i L a γ n u (x.shift j p) where
  toSpoke := s.shift_leaf hj e.le
  full := s.full
  pair := by rw [Axle.snd_shift]; exact s.pair
  peak := by simpa [(s.root_ne hj).symm] using s.peak
  close k hk := by
    rw [Axle.w_shift]; split
    · subst k; rw [e]; exact neg_nonpos.mpr g0
    · rw [add_zero]; exact s.close k hk
  count := s.count
  budget := s.budget

include g

/-- One free leaf: mark it, and read the remaining length from the root. -/
lemma last_price (s : Plateau P b ν i L a γ 0 u x) (ha : 0 ≤ a)
    {j} (hj : j ∈ L \ x.pay) {p} (hp : 0 ≤ p)
    (pw : 0 ≤ Pin.width p) (pc : Pin.width p ≤ a) :
    ((x.tag j p).slot F).betti 1 ≤ u * ENNReal.ofReal (a^2) := by
  let y := x.tag j p
  have v : Spoke P b i L y := s.tag_leaf hj hp
  have full : y.pay = y.used := by simp [y,s.full]
  have lone : L \ x.pay = {j} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj)
      (by simp [s.count])).symm
  have all : y.pay = L := Finset.Subset.antisymm v.pay (by
    rw [show y.pay = _ from Axle.pay_tag ..]
    intro k hk
    by_cases m : k ∈ x.pay
    · exact Finset.mem_insert_of_mem m
    have t := Finset.mem_sdiff.mpr ⟨hk,m⟩
    rw [lone, Finset.mem_singleton] at t
    simp [t])
  have sub : y.pay ⊆ insert i L := v.pay.trans (Finset.subset_insert ..)
  have ej : insert i L \ y.pay = {i} := by
    have := s.root
    grind
  have axes : y.d.axes ⊆ insert i y.pay := all.symm ▸ v.axes
  have w : (P.bed b).w y.d i = -a := s.peak
  have price := (g.bill v.legal full sub ej v.axes
    (g.loom.ok.pays_one_off axes)
    (by simpa [w])).2
  have price' : (y.slot F).betti 1 =
      ENNReal.ofReal (y.rate P b ν (insert i L) * a) := by
    rw [Finset.card_singleton, Nat.cast_one, Finset.prod_singleton, w, neg_neg] at price
    exact price
  rw [price', ENNReal.ofReal_mul' ha, sq, ENNReal.ofReal_mul ha, ← mul_assoc]
  exact mul_le_mul_left (s.tag_cost j pw pc) _

/-- One free leaf: push it down until both exterior axes are cold. -/
lemma one (s : Plateau P b ν i L a γ 0 u x) (g0 : 0 ≤ γ) (ga : γ ≤ a) :
    (x.slot F).betti 1 ≤ u * ENNReal.ofReal (a^2) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (L \ x.pay).card by simp [s.count])
  obtain ⟨jl,jp⟩ := Finset.mem_sdiff.mp hj
  have w0 : 0 ≤ (P.bed b).w x.d j + a := by linarith [s.close j hj]
  have wa : (P.bed b).w x.d j + a ≤ a := add_le_of_nonpos_left (s.cold j hj)
  obtain ⟨p,hp,e⟩ := pin_of_width w0
  have van : ((x.shift j (-p)).slot F).Van 1 := by
    have disj : Disjoint {i,j} x.used := by simp [←s.full,jp,s.root_pay]
    refine g.boost.lower s.legal {i,j} disj ?_ 1 (by simp [s.root_ne hj])
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact s.pair _ (Axle.snd_shift ..)
      (by simp [(s.root_ne hj).symm,s.peak]) j jl
      (by simp [e])
  apply (Axle.lower s.legal jp hp g 1).trans
  rw [betti_zero van, zero_add]
  exact last_price g s (g0.trans ga) hj hp (e.symm ▸ w0) (e.trans_le wa)

omit g in
lemma pick (s : Plateau P b ν i L a γ (n+1) u x) :
    ∃ j ∈ L \ x.pay, Frost P b L x →
      ∃ k ∈ L \ x.pay, j ≠ k ∧ (P.bed b).w x.d k = 0 := by
  by_cases h : Frost P b L x
  · obtain ⟨k,hk,e⟩ := h
    obtain ⟨j,hj⟩ := Finset.card_pos.mp
      (show 0 < ((L \ x.pay).erase k).card by rw [Finset.card_erase_of_mem hk,s.count]; omega)
    obtain ⟨ne,jm⟩ := Finset.mem_erase.mp hj
    exact ⟨j,jm,fun _ => ⟨k,hk,ne,e⟩⟩
  · obtain ⟨j,hj⟩ := Finset.card_pos.mp
      (show 0 < (L \ x.pay).card by rw [s.count]; omega)
    exact ⟨j,hj,fun f => (h f).elim⟩

lemma cost (s : Plateau P b ν i L a γ n u x) (g0 : 0 ≤ γ) (ga : γ ≤ a) :
    (x.slot F).betti (n+1) ≤
      u * ENNReal.ofReal γ ^ n * ENNReal.ofReal (a^2) * (n+1) := by
  refine factorByZero (Plateau P b ν i L a γ) (Frost P b L)
    (fun n x => (x.slot F).betti (n+1)) _ _
    (fun _ _ s => by simpa using one g s g0 ga) ?_ n u x s
  intro n u x s
  obtain ⟨j,hj,h⟩ := s.pick
  have w0 := neg_nonneg.mpr (s.cold j hj)
  obtain ⟨p,hp,e⟩ := pin_of_width w0
  let y := x.shift j p
  have v : Plateau P b ν i L a γ (n+1) u y := s.zero g0 hj (by rw [e,add_neg_cancel])
  have j0 : (P.bed b).w y.d j = 0 := by simp [y,e]
  refine ⟨y,y.tag j p,v,v.tag hj hp (e.symm ▸ w0)
    (e.trans_le (neg_le.mp (s.close j hj))), ⟨j,hj,j0⟩,?_,?_⟩
  · simpa using Axle.higher s.legal (Finset.mem_sdiff.mp hj).2 hp g ((n+1 : ℕ)+1 : ℤ)
  intro f
  obtain ⟨k,hk,ne,ez⟩ := h f
  have k0 : (P.bed b).w y.d k = 0 := by simp [y,ne,ez]
  refine ⟨betti_zero (v.vanish g (T := {j,k}) ?_ ?_ ?_ _), k, ?_, k0⟩
  · exact Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hk)
  · simp [ne]
  · simp [j0,k0]
  · simp [y,(Finset.mem_sdiff.mp hk).1, Ne.symm ne,(Finset.mem_sdiff.mp hk).2]

end Plateau
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
