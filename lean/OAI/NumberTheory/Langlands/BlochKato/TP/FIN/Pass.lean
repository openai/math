module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Toll
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Sash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Reprice

/-!
# Paying for the move

The single seam chord law supplies a cone of allowable signed
exchanges at each place. For deep widths it's enough to use the
recession slope, which lets the root cost be much larger due to the
geometry. This is the only direction with expanding width requirement.
When changing one or two places to get hot or stake, we instead have
arbitrarily *negative* input widths at those places; fixed such inputs
can reach arbitrarily negative output widths using the reversed cone.

Here and below `S` denotes the set of places to be tracked.
The chosen passes are independent of any particular staff; just
charge the maximum tariff upfront.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio CMP Real Filter

namespace Board

structure Nimble (b : Board) (p : ℕ) : Prop extends b.Fine where
  narrow' : 16*b.τ < Real.log 2 / 10
  fast : rush b * (4*p) < 1

lemma nimble (p) : ∀ᶠ b in boards, b.Nimble p := by
  have p0 : 0 < Real.log 2 / 10 / 16 := by positivity
  have h : ∀ᶠ b in boards, b.τ < Real.log 2 / 10 / 16 :=
    boards_τ.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p0))
  filter_upwards [fine,h,quick p] with b f h' q
  exact ⟨f,by linarith,q⟩

lemma Nimble.span {b p} (n : Nimble b p) {J} (e : Edge J) :
    b.stop e - b.start e < Real.log 2 / 10 :=
  (Fine.len e).trans_lt n.narrow'


variable (b : Board) (K : Type) [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {J : Finset ℕ}

/-- Uniform grant for all subedges with same bounds.
Uses the Loom regularity (no bed parameters in the bound). -/
def till (e : Edge J) : AddSubmonoid (Paint K) where
  carrier := {cost | ∀ {R : Type} [Ring R] {F : Fabric R (Paint K)},
    F.Chord → ∀ {t : Bed (Pole K) (Seam K) ℝ}, F.Loom t (shortRoad K) →
    ∀ {E : Seam K}, E.Sash (b.start e) (b.stop e) b.maxRoot →
      F.Grants {seam e.x e.y E} cost}
  zero_mem' := by
    intro R _ F c t l E s
    exact Fabric.Grants.of_nonneg le_rfl
  add_mem' := by
    intro _ _ i j R _ F c t l E s
    exact (i c l s).add (j c l s)

structure Pass (J : Finset ℕ) (S : Finset VPlace) (c : ℝ) (d d' : Holes) : Prop where
  start : Here S d
  finish : Here S d'
  pays (e : Edge J) :
    -drip K e.x d' - -drip K e.y d - drip K e.x (blanket S (c*b.maxRoot)) ∈ b.till K e

variable {b K}

lemma till_pos (e : Edge J) {r : Paint K} (h : 0 ≤ r) :
    r ∈ b.till K e := by
  intro R _ F c t l E s
  exact Fabric.Grants.of_nonneg h


private lemma can_cone (e : Edge J) {x y : ℕ} {v} {l a : ℝ}
    (h : 4 * exp l ≤ a) (M : ℝ)
    (step : ∀ t s, 0 ≤ t → 0 ≤ s → M ≤ s →
      exp l * t / (1-1/2)^2 ≤ s →
      coin K y v s - coin K x v t ∈ b.till K e) :
    Can (b.till K e) x y v a := by
  apply can_of_pos (L := max M 0) h
  · intro t s ht hs cost
    refine step t s ht hs ?_ ?_
    · linarith [mul_nonneg (exp_pos l).le ht, le_max_left M 0]
    · norm_num
      linarith [le_max_right M 0]
  · intro z t _ ht
    exact till_pos e (drip_nonneg K z (Finsupp.single_nonneg.mpr ht))

namespace Nimble
variable {p} (n : b.Nimble p) (j : J.card = 4)
include n j

private lemma fast_edge (e : Edge J) : 4 * exp (b.stop e) ≤ rush b :=
  mul_le_mul (by norm_num) (exp_le_exp.mpr (n.toFine.stop_le j e)) (exp_pos _).le (by norm_num)


private lemma can_both (e : Edge J) (v) :
    Can (b.till K e) e.x e.y v (rush b) ∧
    Can (b.till K e) e.y e.x v (4 * exp (-b.start e)) := by
  let c := Fabric.feeExtent v / (1/2)^2
  constructor
  · apply can_cone e (n.fast_edge j e) (c * (exp (b.stop e) * b.maxRoot))
    intro t s ht hs h g R _ F f d l E a
    simp only [coin, drip_single]
    exact f.grantsY_nonneg (η := 1/2) l e.val_ne a _ (by norm_num) (by norm_num) ht h g
  · apply can_cone e le_rfl (c*b.maxRoot)
    intro t s ht hs h g R _ F f d l E a
    simp only [coin, drip_single]
    exact f.grantsX_nonneg (η := 1/2) l e.val_ne a _ (by norm_num) (by norm_num) ht h g

variable (K)

/-- Main signed pass estimate. -/
theorem passes (S : Finset VPlace) (c : ℝ) :
    Tickets S (b.Pass K J S c) (4*p) := by
  have u (e : Edge J) := tickets_pay (b.till K e)
    (fun v _ => (n.can_both (K := K) j e v).1)
    (fun v _ => ⟨_,(n.can_both j e v).2⟩)
    (by unfold rush; positivity) n.fast (blanket_here S (c*b.maxRoot))
  obtain ⟨ok,r,fore,back⟩ := Tickets.all u
  exact ⟨ok,fun d d' hd hd' a => ⟨hd,hd',r d d' hd hd' a⟩,fore,back⟩

end Nimble

theorem Pass.grant {S c d d'} (p : b.Pass K J S c d d')
    (e : Edge J)
    {R : Type} [Ring R] {F : Fabric R (Paint K)}
    (ch : F.Chord) {t : Bed (Pole K) (Seam K) ℝ} (l : F.Loom t (shortRoad K))
    {E} (s : Seam.Sash E (b.start e) (b.stop e) b.maxRoot) :
    F.Grants {seam e.x e.y E}
      (-drip K e.x d' - -drip K e.y d - drip K e.x (blanket S (c*b.maxRoot))) :=
  p.pays e ch l s

end Board


/-- Also useful with countably many endpoint exclusions. -/
lemma boards_often (s : Set ℝ) (h : s.Countable) :
    ∃ᶠ b in boards, b.a ∉ s ∧ b.C ∉ s ∧ b.B ∉ s := by
  have f : ∃ᶠ t in atTop, t ∉ s := by
    refine frequently_atTop.mpr fun a => ?_
    by_contra! e
    have i : Function.Injective (fun t => a + exp t) :=
      fun _ _ w => exp_injective (add_left_cancel w)
    have sub : Set.univ ⊆ (fun t => a + exp t) ⁻¹' s := fun t _ =>
      e (a + exp t) (le_add_of_nonneg_right (exp_pos t).le)
    exact Set.not_countable_univ ((h.preimage i).mono sub)
  intro n
  obtain ⟨τ,hτ⟩ := (boards_eventually.mp n).exists
  obtain ⟨m,hm⟩ := hτ.exists
  obtain ⟨a,ha,j⟩ := (f.and_eventually hm).exists
  obtain ⟨H,k⟩ := j.exists
  obtain ⟨C,hC,l⟩ := (f.and_eventually k).exists
  obtain ⟨B,hB,p⟩ := (f.and_eventually l).exists
  exact p ⟨ha,hC,hB⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
