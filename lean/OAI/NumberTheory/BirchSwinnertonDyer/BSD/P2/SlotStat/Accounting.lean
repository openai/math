module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Leading

/-!
# Slot comparison in leading order determines the star coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat

open BSD.SharedCat Filter Finset Twist
open scoped Classical

variable {I P S : Type*} [Fintype I]
  [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Mass P ℝ] [Mass S ℝ] [Apart S] [Nulls S] [RREnergy S]
  [ParentEdges S] [SeamSite S] [IsDirectedOrder P] [IsDirectedOrder S]
variable {b : SlotStat (Twist I P S)} {s t v : Finset I} {q k : ℤ} {c : ℝ}
variable {Ω : Set (Twist I P S)} {D E : Twist I P S} {i j : I}
variable {ps qs : List (Cut (Twist I P S))} {A : Cut (Twist I P S)}

local notation "T" => Twist I P S

-- Uniform blocks of assumptions in this proof.

variable {K : b.Kit}

/-- For one designated arm, vary the seam x. Take a polynomial
at each such placement (here D is background; add x at the arm).
If c is positive, the arm coefficients divided by c give a function
of x respecting costs. -/
lemma Panel.costs (h : Panel K Ω (insert i s) ps q c)
    (hi : i ∉ s) (hj : j ∈ s) (hc : 0 < c) (hD : D ∈ Ω)
    (a : S → I → ℝ)
    (ha : ∀ x, Script (b.signed q ps) s i c (D + pair i j x) (a x)) :
    b.RespectsCosts i j (fun x => a x j / c) := by
  have ne : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  intro r t p A B G hb hp hp' x
  -- Choose a top ray at x+r+t, ensuring the wide comparisons
  -- apply both to [B,A] and to [G,A].
  let y := x+r+t
  obtain ⟨w,Y,hr,hw⟩ := K.ray (D + pair i j y) hi hj [B,G,A]
  have comp : ∀ᶠ M in atTop, b.signed q (B :: A :: ps) (Y M) ≤
      b.signed q (G :: A :: ps) (Y M) := by
    filter_upwards [hw] with M hM
    refine h.stage.compare (by simp [hj]) (by simp [ne]) ?_ ?_ ?_ hb hp hp' ?_ hM
    · exact (support_pair ..).trans (by simp)
    · exact (support_pair ..).trans (by simp)
    · exact (support_unary ..).trans (by simp)
    · exact h.band (h.bridge hD (by simp) (mem_insert_of_mem hj) y) (hr.band M)
  -- Single-slot leading term, for all rays needed.
  have one (x u z Y) (hr : Ray s i j (D + pair i j x) u z Y) :
      Lead (s.erase j).card (fun M => b.signed q (A :: ps) (Y M))
        (c*u*z - a x j - (c*(u-mass r.val)*(z-mass (rev r.val)) - a (x-r) j)) :=
    K.lead_cons ((ha x).lead hi hj hr) ((ha _).lead hi hj (hr.sub_pair hi hj r.val))
  have top := one y _ _ _ hr
  -- Compare double-slot leading terms.
  have hle := (K.lead_cons (A := B) top (one _ _ _ _ (hr.sub_pair hi hj t.val))).le
    (K.lead_cons (A := G) top (one _ _ _ _ (hr.sub_pin hi hj p.val))) comp
  rw [show y - r = x+t by dsimp [y]; abel, show y - t = x+r by simp [y],
    add_sub_cancel_right] at hle
  dsimp [y] at hle
  rw [← sub_div,← sub_div,← add_div, sub_le_comm, le_div_iff₀ hc]
  linarith only [hle]

namespace Panel

variable (h : Panel K Ω (insert i s) ps q c) (hi : i ∉ s)
include h hi

/-- Identify one coefficient in any width polynomial, by varying
the associated seam and applying rigidity. -/
lemma identify (hD : D ∈ Ω) (hn : D.seam.NullOn s)
    {a₀ : I → ℝ} (ha₀ : Script (b.signed q ps) s i c D a₀)
    (hj : j ∈ s) :
    a₀ j = c * rrEnergy (D.seam i j) := by
  let y := D.seam i j
  rcases h.nonneg.eq_or_lt with hc|hc
  · obtain ⟨_,_,hw,_⟩ := K.cheap y zero_lt_one
    have hh := h.bound hi hD ha₀ hj hw
    rw [← hc, zero_mul] at hh ⊢
    exact le_antisymm hh (ha₀.nonneg _ hj)
  have ne : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  let Z := D + pair i j (-y)
  let F (x) := Z + pair i j x
  have hz : Z ∈ Ω := h.bridge hD (mem_insert_self ..) (mem_insert_of_mem hj) _
  have hf (x) : F x ∈ Ω := h.bridge hz (mem_insert_self ..) (mem_insert_of_mem hj) _
  have hseam (x) : (F x).seam i j = x := by simp [F,Z,y,ne]
  have hnull (x) : (F x).seam.NullOn s :=
    hn.congr (fun k hk l hl => by
      simp [F,Z,SeamTuple.pair_apply,
        ne_of_mem_of_not_mem hk hi, ne_of_mem_of_not_mem hl hi])
  have get (x : S) : ∃ a₁, Script (b.signed q ps) s i c (F x) a₁ ∧ (x = y → a₁ = a₀) := by
    by_cases e : x = y
    · exact ⟨a₀,by simpa [e,F,Z] using ha₀,fun _ => rfl⟩
    · obtain ⟨_,hs⟩ := h.script hi (hf x) (hnull x)
      exact ⟨_,hs,fun h => (e h).elim⟩
  choose a ha hay using get
  have he := K.rigid ne (fun x => a x j / c)
    (fun x => div_nonneg ((ha x).nonneg j hj) hc.le)
    (fun x _ _ hw => (div_le_iff₀' hc).mpr
      (h.bound hi (hf x) (ha x) hj (by rwa [hseam])))
    (h.costs hi hj hc hz a ha) y
  rw [hay y rfl] at he
  rw [mul_comm]
  exact (div_eq_iff hc.ne').mp he

end Panel

/-- RR for stars (in any panel of the recurrence). -/
theorem Panel.star (h : Panel K Ω s ps q c) (hD : D ∈ Ω)
    (hi : i ∈ s) (hn : D.seam.StarOn s i) :
    b.signed q ps D = c * D.rrStar s i := by
  have hn' := SeamTuple.starOn_iff_erase.mp hn
  rw [← insert_erase hi] at h
  obtain ⟨a,ha⟩ := h.script (notMem_erase _ _) hD hn'
  rw [ha.eq .refl, insert_erase hi, rrStar, mul_sub, mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl (fun j hj => by
    rw [h.identify (notMem_erase _ _) hD hn' ha hj, mul_assoc]
    rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat
