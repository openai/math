module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Spectator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SeamTuple.Bill


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open CategoryTheory Limits P2 SharedCat

namespace P4.LegTwist
open Filter
open scoped List

variable {I P S L C : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L]
variable [AddCommGroup W] [PartialOrder W]
variable [Apart S] [Nulls S] [Mass S W]

/-- Can afford the seam bill on the leaf side; no other seam. -/
structure Bid (s : SeamTuple I S) (r i : I) (w : W) : Prop where
  ne : i ≠ r
  single : ∀ j, j ≠ r → s i j = 0
  pay : ∃ x y, Allowance (s i r) x y ∧ x ≤ w

variable [Finite I]
variable [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]
variable [SeamSite S]

private lemma bids {U : Set I} {r : I} {w : I → W} {s : SeamTuple I S}
    (h : ∀ i ∈ U, Bid s r i (w i)) :
    ∃ b : I → W, s.Fits Set.univ b ∧ ∀ i ∈ U, b i ≤ w i := by
  classical
  have hr : r ∉ U := fun z => (h r z).ne rfl
  have free : s.Bill U (0 : I → I → W) :=
    .mk_of_finite (Set.toFinite _) fun i hi j hj => by
      rw [(h i hi).single j (h j hj).ne]
      simp
  let c i (j : I) := if j = r then w i else 0
  have cross : ∀ i ∈ U, ∀ j ∈ Set.univ \ U, ∃ x y, Allowance (s i j) x y ∧ x ≤ c i j := by
    intro i hi j _
    by_cases e : j = r
    · simpa [c,e] using (h i hi).pay
    rw [(h i hi).single j e]
    exact ⟨0,0,by simp,by simp [c,e]⟩
  obtain ⟨d,b,_,fee⟩ := free.enlarge (Set.subset_univ _) (Set.toFinite _) cross
  refine ⟨_, b.fits, fun i hi => (fee i hi).trans (le_of_eq ?_)⟩
  rw [SeamTuple.due_zero, Pi.zero_apply, zero_add,
    SeamTuple.due, finsum_mem_def, finsum_eq_single _ r]
  · simp [c,hr]
  intro j hj
  by_cases hj' : j ∈ U <;> simp [c,hj,hj']

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid L]
variable [IsDirectedOrder W] [Mass P W]
variable {lo hi : (I → L) → I → W}
variable {d : LegTwist I P S L} {ps : List (Cut (LegTwist I P S L))} {U : Set I} {r : I}

private lemma shared_bid
    (away : ∀ i ∈ U, Away ps i)
    (fresh : ∀ i ∈ U, ∀ l : I → L, l i = d.leg i →
      Bid d.twist.seam r i (-d.twist.width i - lo l i)) :
    ∃ b : I → W, (∀ i ∈ U, b i = 0) ∧
      Corners ps d (fun x =>
        x.twist.seam.Fits Set.univ (b - x.twist.width - lo x.leg)) := by
  classical
  let pay (b : I → W) i := if i ∈ U then 0 else b i
  have : IsDirectedOrder (I → W) := ⟨fun f g => by
    choose h fh gh using fun i => exists_ge_ge (f i) (g i)
    exact ⟨h,fh,gh⟩⟩
  suffices ∀ᶠ b in atTop, Corners ps d (fun x =>
      x.twist.seam.Fits Set.univ (pay b - x.twist.width - lo x.leg)) from
    let ⟨b,h⟩ := this.exists
    ⟨pay b, fun i hi => _root_.ite_eq_left hi, h⟩
  apply Corners.eventually
  intro qs hq
  set x := d - _
  have good : ∀ i ∈ U, Bid x.twist.seam r i ((-x.twist.width - lo x.leg) i) := by
    intro i hi
    obtain ⟨-,s,l,w⟩ := (away i hi).corners d qs hq
    have t := fresh i hi x.leg l
    refine ⟨t.ne, fun j n => (s j).trans (t.single j n), ?_⟩
    change x.twist.width i = _ at w
    change ∀ j, x.twist.seam i j = _ at s
    rw [s, Pi.sub_apply, Pi.neg_apply, w]
    exact t.pay
  obtain ⟨b,k,f⟩ := bids good
  filter_upwards [eventually_ge_atTop (b + lo x.leg + x.twist.width)] with b' h
  refine k.mono fun i _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases hi : i ∈ U
  · simpa [pay,hi] using f i hi
  rw [show pay b' i = b' i by exact _root_.ite_eq_right hi, le_sub_iff_add_le, le_sub_iff_add_le]
  exact h i

variable [Category* C] [Abelian C]
variable {R : ChDiagram (LegTwist I P S L) C}
variable {leg : Bool} {E : Cut S → Prop} {vs : List I}

/-- Count assigned axes plus the fresh leaves `U` for all pole shifts at the root;
if the root is not already assigned we can also count it, with a sufficiently
negative budget. The `z` parameter means any threshold works when assigned. -/
lemma Flex.lower_bid (h : Flex R leg E lo hi) (f : Rooted leg E ps vs)
    (away : ∀ i ∈ U, Away ps i)
    (fresh : ∀ i ∈ U, ∀ l : I → L, l i = d.leg i →
      Bid d.twist.seam r i (-d.twist.width i - lo l i))
    (z : W) :
    ∃ t : W, (r ∈ vs → z ≤ t) ∧
      ∀ (V : Set I), (∀ i ∈ V, i ∈ vs ∨ i ∈ U ∨ i = r) →
      ∀ (p : P), (r ∈ V → mass p ≤ t) →
      ((KSlot R ps).obj (d + unary r p)).IsGE (V.ncard - (ps.length : ℤ)) := by
  classical
  obtain ⟨b,bzero,bfit⟩ := shared_bid away fresh
  let target := fun i => if i = r then b i + z else b i
  obtain ⟨δ,m,g,g'⟩ := h.gain_away f target
  refine ⟨δ r - b r, fun hr => le_sub_iff_add_le'.mpr (by simpa [target] using g r hr),
    fun V v p hp => h.lower_move m ?_⟩
  intro qs hq
  rw [← sub_add_eq_add_sub]
  set x := d - _
  have sw :
      (x + unary r p).twist.seam = x.twist.seam := by simp
  have wi :
      (x + unary r p).twist.width = x.twist.width + (Twist.unary r p : Twist I P S).width := by
    simp
  have lg : (x + unary r p).leg = x.leg := by simp
  rw [sw,wi,lg]
  refine ((bfit qs hq).subset (Set.subset_univ V)).mono fun i hv => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  refine sub_le_sub_right ?_ _
  rw [add_comm, sub_add_eq_sub_sub]
  refine sub_le_sub_right ?_ _
  by_cases e : i = r
  · subst i
    rw [Twist.width_unary_eq]
    exact le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp (hp hv))
  rw [Twist.width_unary_ne e, sub_zero]
  rcases v i hv with hi|hi|hi
  · simpa [target,e] using g i hi
  · rw [bzero i hi]
    exact g' i (away i hi)
  · exact (e hi).elim

end P4.LegTwist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
