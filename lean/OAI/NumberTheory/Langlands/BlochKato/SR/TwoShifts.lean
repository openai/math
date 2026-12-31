module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Root
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Compensated shifts for stakes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Venue

variable (A : Venue T) (o : Bool)

/-- Compensated stake total. `d` is the shift of meter radius from baseline. -/
def shifted (v : ℕ → T.Vial i X) (x : T.DeskState i X) (d : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (A.s.K+1),
    stakeW A.s.C j * (A.gauge o (v j) x (radii j + d j) + d j)

theorem shifted_zero (v : ℕ → T.Vial i X) (x) :
    A.shifted o v x 0 = A.hum o v x radii := by simp [shifted,hum]

/-- Pressure at hidden state with compensated shifts. -/
def bank (i) (x : T.DeskState i (T.Y i)) (d : ℕ → ℝ) :=
  (T.pot i).mix 1 1 x +
    (∑ o, A.shifted o (fun _ => A.seed i o) x d) - lon x

theorem bank_zero (i x) : A.bank i x 0 = A.pressure i x radii := by
  simp only [bank,shifted_zero]; rfl

namespace Good

variable {A} (h : A.Good) (p : T.Primed i)
include h

theorem shifted_warm (v : ℕ → T.Vial i X) (x d t) :
    A.shifted o v (warm x t) d = A.shifted o v x (fun j => d j + t) := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h.gauge_warm,add_assoc]
  ring_nf

theorem bank_warm {x} (hx : x ∈ (T.pot i).dom) (d t) :
    warm x t ∈ (T.pot i).dom ∧
      A.bank i (warm x t) d =
        A.bank i x (fun j => d j + t) + (T.due i false + T.due i true - mass n m)*t := by
  obtain ⟨a,u⟩ := h.toRunning.plain_warm _ false hx.1 t
  obtain ⟨b,v⟩ := h.toRunning.plain_warm _ true hx.2 t
  refine ⟨⟨a,b⟩, ?_⟩
  unfold bank
  simp_rw [h.shifted_warm, DegreePair.mix_one_one]
  rw [lon_warm]
  have rate : (T.E i).X.rate (T.Y i).lab = mass n m := h.toRunning.rate_house _
  rw [rate]
  change (T.pot i).h _ = (T.pot i).h _ + t * T.due i _ at u
  change (T.pot i).v _ = (T.pot i).v _ + t * T.due i _ at v
  rw [u,v]; ring_nf

section

variable (q : T.Rig i X) (v : T.Vial i X) {x y : T.DeskState i X} {t : ℝ}
    (hx : x ∈ ((T.plain i q).side o).dom) (hy : y ∈ ((T.plain i q).side o).dom)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
include p hx hy ht ht'

private theorem dip_interp (a b) :
    let z := interp x y t
    let f := (T.plain i q).side o
    A.s.force * ((1-t)*A.gauge o v x a + t*A.gauge o v y b -
        A.gauge o v z ((1-t)*a+t*b))
      ≤ f z - ((1-t)*f x + t*f y) := by
  have c := h.toRunning.rule_cold o p
  have m := ((T.plain i q).side o).concave.1 hx hy ht ht'
  obtain ⟨xa,ex⟩ := h.sip (fun _ => v) q o hx (c a).1
  obtain ⟨yb,ey⟩ := h.sip (fun _ => v) q o hy (c b).1
  obtain ⟨_,ez⟩ := h.sip (fun _ => v) q o m (c ((1-t)*a+t*b)).1
  have seg : interp (T.rule i o a) (T.rule i o b) t = T.rule i o ((1-t)*a+t*b) := by
    unfold Screen.rule
    rw [interp_warm _ _ _ _ ht ht',interp_self, mul_neg,mul_neg, ← neg_add]
  have g := (((T.E i).obj (A.sip (fun _ => v) q)).side o).concave.2 xa yb ht ht'
  rw [interp_tens,seg,ex,ey,ez,(c _).2,(c _).2,(c _).2] at g
  dsimp only
  unfold gauge
  linear_combination g

theorem shifted_interp (v : ℕ → T.Vial i X) (a b) :
    let z := interp x y t
    let f := (T.plain i q).side o
    (1-t)*A.shifted o v x a + t*A.shifted o v y b -
      A.shifted o v z (fun j => (1-t)*a j + t*b j) ≤ f z - ((1-t)*f x+t*f y) := by
  dsimp only
  unfold shifted
  rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have c := A.s.share (fun j => h.dip_interp o p q (v j) hx hy ht ht'
    (radii j + a j) (radii j + b j))
  refine (le_of_eq ?_).trans c
  exact Finset.sum_congr rfl (fun _ _ => by ring_nf)

end

include p

theorem bank_interp {x y} {t : ℝ}
    (hx : x ∈ (T.pot i).dom) (hy : y ∈ (T.pot i).dom)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (a b) :
    (1-t)*A.bank i x a + t*A.bank i y b ≤
      A.bank i (interp x y t) (fun j => (1-t)*a j + t*b j) := by
  have f := h.shifted_interp false p (T.rig i) hx.1 hy.1 ht ht' (fun _ => A.seed i false) a b
  have g := h.shifted_interp true p (T.rig i) hx.2 hy.2 ht ht' (fun _ => A.seed i true) a b
  simp only [bank, Screen.pot, DegreePair.mix_one_one,Fintype.sum_bool, lon_interp _ _ ht ht']
  simp only [DegreePair.side] at f g
  linear_combination f+g

end Good
end Venue

namespace Root
variable {A : Venue T} (r : Root A)

/-- Negative shift on first `l` entries. -/
def low (l : ℕ) (L : ℝ) (j : ℕ) := if j < l then -L else 0

/-- Shift on remaining entries. -/
def high (l : ℕ) (s : ℝ) (j : ℕ) := if j < l then 0 else s

def dropBack (i : T.I) (l : ℕ) (s : ℝ) :=
  A.bank i (r.y i) (high l s) - A.bank i (r.y i) 0

theorem shifts (p : T.Primed i) {x} (hx : x ∈ (T.pot i).dom)
    (l) {L s} (hL : 0 ≤ L) (hs : 0 < s) :
    s * ((A.bank i x (low l L) - A.bank i (r.y i) 0) + (mass n m-T.ζ)*L) +
        L * r.dropBack i l (-s) ≤ (L+s)*T.dust i := by
  let t := s/(L+s)
  have pos : 0 < L+s := by positivity
  have ht : 0 ≤ t := div_nonneg hs.le pos.le
  have ht' : t ≤ 1 := (div_le_one pos).mpr (le_add_of_nonneg_left hL)
  obtain ⟨hm,e⟩ := r.good.bank_warm hx (high l L) (-L)
  rw [show (fun j => high l L j + -L) = low l L by
    funext j; unfold high low; split <;> simp] at e
  have c := r.good.bank_interp p (r.mem i) hm ht ht' (high l (-s)) (high l L)
  rw [show (fun j => (1-t)*high l (-s) j + t*high l L j) = 0 by
    funext j
    unfold high
    split
    · simp
    · dsimp [t]; field_simp; ring] at c
  have g : _ ∈ ((T.pot i).mix 1 1).dom :=
    ((T.pot i).mix 1 1).concave.1 (r.mem i) hm ht ht'
  have w := r.upper i _ g
  rw [← A.bank_zero, ← A.bank_zero] at w
  have b := c.trans w
  rw [e] at b
  unfold t at b
  field_simp at b
  unfold dropBack
  linear_combination b + s*L * r.booked.leased.due i

end Root
end OAI.NumberTheory.Langlands.BlochKato.SR
