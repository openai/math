module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Pattern
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Axis
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Numerical recipe

When scales agree on marker units of kit tokens, the spine rank
formula and copy numbers of the kite recipe agree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT Kite Kite.Draw

variable {b : Bank} {m n : Marker} {K : Kit} {s t : Scale}

structure Chart (b : Bank) (m : Marker) (K : Kit) : Prop where
  slots : b.template.slots = m.slots
  cover : face b m ⊆ K.tokens

theorem charts {I : Type} {M : Machine I} {s : Station I} {a b : Stamp M} {t}
    (h : WellStocked s.U s.K s.F)
    (u : a.Scaled s t) (v : b.Scaled s t) :
    ∀ᶠ i in s.U.f, Chart (reserve s a b i) (a.mark i) (s.K i) ∧
      Chart (reserve s a b i) (b.mark i) (s.K i) := by
  obtain ⟨p,q⟩ := spokes h u.ticket v.ticket u.high (.inl v.high)
  filter_upwards [p.fits,p.front_allowed.valid,q.fits,q.front_allowed.valid] with _ p c q d
  exact ⟨⟨p.1,c⟩, q.1,d⟩

def Sync (K : Kit) (s t : Scale) :=
  ∀ m, m.word ⊆ K.tokens → t.unit m = s.unit m

namespace Chart
variable (c : Chart b m K) (h : Sync K s t)
include c

theorem tip_sub : tip b m ⊆ K.tokens := Finset.sdiff_subset.trans c.cover

theorem tab_sub (j) : tab b m j ⊆ K.tokens := Finset.sdiff_subset.trans c.cover

theorem marker : m.word ⊆ K.tokens := Finset.subset_union_left.trans c.cover

theorem bank (j) : (b.mark j).word ⊆ K.tokens :=
  (b.subset j).trans (Finset.subset_union_right.trans c.cover)

include h

theorem copies : b.copies s m = b.copies t m := by
  funext j; rw [Bank.copies,Bank.copies,h _ c.marker,h _ (c.bank j)]

theorem rank (d : Chart b n K) (B : Bench) (X Y : B.N) :
    goal B b m n s X Y = goal B b m n t X Y := by
  funext j; simp only [goal,target,h _ c.marker,h _ d.marker,h _ (c.bank j)]

end Chart

/-- Spine rank. -/
def scale (b : Bank) (m n : Marker) (s : Scale) (x y : ℝ) (j : Fin b.n) :=
  max (s.unit m * x) (s.unit n * y) / (b.n * s.unit (b.mark j))

variable (b m n s) {x y : ℝ}

theorem scale_left (h : 0 ≤ x) (j) :
    (b.copies s m j : ℝ) * x ≤ scale b m n s x y j := by
  have d := mul_nonneg (Nat.cast_nonneg b.n) (s.unit_pos (b.mark j)).le
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.floor_le (div_nonneg (s.unit_pos _).le d)) h) ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right le_sup_left d

theorem scale_nonneg (h : 0 ≤ x) (j) : 0 ≤ scale b m n s x y j :=
  (mul_nonneg (Nat.cast_nonneg _) h).trans (scale_left b m n s h j)

theorem scale_right (h : 0 ≤ y) (j) :
    (b.copies s n j : ℝ) * y ≤ scale b m n s x y j := by
  rw [scale,max_comm]
  exact scale_left _ _ _ _ h _

open Filter Topology in
theorem tendsto_scale {I : Type} {l : Filter I} {f g : I → ℝ}
    (hx : Tendsto f l (𝓝 x)) (hy : Tendsto g l (𝓝 y)) (j) :
    Tendsto (fun i => scale b m n s (f i) (g i) j) l (𝓝 (scale b m n s x y j)) :=
  ((hx.const_mul _).max (hy.const_mul _)).div_const _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
