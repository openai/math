module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Axle
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps

/-!
# Inertia of almost cold exterior with exceptional root axis

Ignoring the root, Boost gives lower (`lo`) and upper (`hi`)
bounds differing by one. For every leaf of width zero we further
decrease upper bound; so any two such leaves force vanishing.
Root marking gives purity and length formula (`tag`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

/-- Slot with legal cuts, used axes among payers and root.
All free exterior leaves have nonpositive width; seam billing only concerns root.
There are *no* restrictions at root. -/
structure Spoke (P : Packets K) (b : ℕ → ℝ) (i : ℕ) (L : Finset ℕ) (x : Axle K) : Prop where
  legal : x.Legal
  root : i ∉ L
  pay : x.pay ⊆ L
  used : x.used ⊆ insert i x.pay
  axes : x.d.axes ⊆ insert i L
  free : (P.bed b).Pays {i}ᶜ x.d.2 0
  cold : ∀ j ∈ L \ x.pay, (P.bed b).w x.d j ≤ 0

namespace Spoke

variable {i : ℕ} {L : Finset ℕ} {x : Axle K} (s : Spoke P b i L x)

include s

lemma root_pay : i ∉ x.pay := fun m => s.root (s.pay m)
lemma root_ne {j} (hj : j ∈ L \ x.pay) : i ≠ j :=
  (ne_of_mem_of_not_mem (Finset.mem_sdiff.mp hj).1 s.root).symm

lemma shift_root (p) : Spoke P b i L (x.shift i p) where
  legal := s.legal
  root := s.root
  pay := s.pay
  used := s.used
  axes := x.axes_shift (Finset.mem_insert_self ..) _ s.axes
  free := by rw [Axle.snd_shift]; exact s.free
  cold j hj := by simpa [s.root_ne hj] using s.cold j hj

lemma shift_leaf {j} (hj : j ∈ L \ x.pay) {p}
    (hp : (P.bed b).w x.d j + Pin.width p ≤ 0) : Spoke P b i L (x.shift j p) where
  legal := s.legal
  root := s.root
  pay := s.pay
  used := s.used
  axes := x.axes_shift (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hj).1) _ s.axes
  free := by rw [Axle.snd_shift]; exact s.free
  cold k hk := by
    by_cases e : j = k
    · subst k; simpa
    · simpa [e] using s.cold k hk

lemma tag_leaf {j} (hj : j ∈ L \ x.pay) {p} (hp : 0 ≤ p) :
    Spoke P b i L (x.tag j p) where
  legal := Axle.legal_tag s.legal (Finset.mem_sdiff.mp hj).2 hp
  root := s.root
  pay := by rw [Axle.pay_tag]; exact Finset.insert_subset (Finset.mem_sdiff.mp hj).1 s.pay
  used := by
    rw [Axle.used_tag, Axle.pay_tag, Finset.insert_comm i]
    exact Finset.insert_subset_insert _ s.used
  axes := s.axes
  free := s.free
  cold k hk := s.cold k (by rw [Axle.pay_tag] at hk; grind)

variable (g : Wheel F P b ν)
include g

lemma lo : (x.slot F).AtLeast (L \ x.pay).card := by
  apply g.boost.lower s.legal
  · exact Finset.disjoint_left.mpr fun j hj u =>
      (Finset.mem_sdiff.mp hj).2 ((Finset.mem_insert.mp (s.used u)).resolve_left (s.root_ne hj).symm)
  · refine ⟨_,s.free.subset (fun _ hj => (s.root_ne hj).symm),?_⟩
    intro j hj
    simpa using s.cold j hj


lemma hi' {T : Finset ℕ} (sub : T ⊆ L \ x.pay)
    (warm : ∀ j ∈ T, 0 ≤ (P.bed b).w x.d j) :
    (x.slot F).AtMost (1 + (L \ x.pay).card - T.card) := by
  let J := insert i ((L \ x.pay) \ T)
  have card : (J.card : ℤ) = 1 + (L \ x.pay).card - T.card := by
    rw [Finset.card_insert_of_notMem (by simp [s.root]),
      Finset.card_sdiff_of_subset sub]
    have := Finset.card_le_card sub
    omega
  rw [← card]
  apply g.boost.upper s.legal
  · exact s.used.trans (Finset.insert_subset (by simp [J]) Finset.subset_union_right)
  · refine ⟨_, s.free.subset ?_, ?_⟩
    · exact fun _ hj e => hj (.inl (show _ ∈ J from
        Finset.mem_insert.mpr (.inl e)))
    intro j hj
    suffices 0 ≤ (P.bed b).w x.d j by simpa
    by_cases jt : j ∈ T
    · exact warm j jt
    rw [Bed.w_of_outside_axes]
    · exact (g.pos j).le
    · intro jx
      have ji := Finset.mem_insert.mp (s.axes jx)
      have np : j ∉ x.pay := fun u => hj (.inr u)
      exact hj (.inl (Finset.mem_insert.mpr (ji.imp_right fun jl =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨jl,np⟩,jt⟩)))

lemma hi : (x.slot F).AtMost (1 + (L \ x.pay).card) := by
  simpa using s.hi' g (Finset.empty_subset _) (by simp)

lemma vanish {T : Finset ℕ} (sub : T ⊆ L \ x.pay)
    (many : 2 ≤ T.card) (warm : ∀ j ∈ T, 0 ≤ (P.bed b).w x.d j) (n) :
    (x.slot F).Van n := by
  rcases lt_or_ge n ((L \ x.pay).card : ℤ) with h|h
  · exact s.lo g n h
  · exact s.hi' g sub warm n (by omega)

open scoped ENNReal

/-- Marking the root always has a pure slot under these hypotheses. -/
lemma tag {p} (hp : 0 ≤ p) :
    ((x.tag i p).slot F).Pure (L \ x.pay).card ∧
      ((x.tag i p).slot F).betti (L \ x.pay).card =
        ENNReal.ofReal (x.rate P b ν (insert i L) * Pin.width p *
          ∏ j ∈ L \ x.pay, (-(P.bed b).w x.d j)) := by
  have full : (x.tag i p).pay = (x.tag i p).used := by
    refine Finset.Subset.antisymm ?_ ?_
    · exact Route.pay_sub_used _
    rw [Axle.used_tag, Axle.pay_tag]
    exact Finset.insert_subset (Finset.mem_insert_self ..) s.used
  rw [← Axle.rate_tag]
  have sub : (x.tag i p).pay ⊆ insert i L := by
    rw [Axle.pay_tag]
    exact Finset.insert_subset_insert _ s.pay
  have ej : insert i L \ (x.tag i p).pay = L \ x.pay := by
    rw [Axle.pay_tag]; have := s.root; grind
  exact g.bill (Axle.legal_tag s.legal s.root_pay hp) full sub ej s.axes
    (s.free.subset (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr
      (show i ∈ (x.tag i p).pay from by simp)))) s.cold

end Spoke
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
