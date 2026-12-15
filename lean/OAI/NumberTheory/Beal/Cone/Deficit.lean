module
public import OAI.NumberTheory.Beal.Cone.Projection
import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

private theorem log_rows (R : Rows X) :
    Real.log (Nat.card X) = ∑ i, Real.log (Nat.card (R.α i)) := by
  rw [Nat.card_congr R.equiv, Nat.card_pi,Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

/-- For full taps, restricting assignments drops a known amount of price.
This guaranteed drop persists when adding backs, since for each row the
tap upper bound (on the cost of adding the back copies) is sharp with
the unrestricted assignments. -/
private theorem deficit_full (L : PriceModel) (R : Rows X)
    {S : Finset Plane} (hs : S.Nonempty) (r : ℝ)
    {e : Y → X} (he : Function.Injective e) :
    Flat.width S * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((taps L S id).backed R r).ord - (((taps L S id).backed R r).comap e).ord := by
  let f i := coord R i ∘ e
  let T i := tail (R.tag i) r
  have h (i : R.ι) (c : Body L Y) :
      (taps L S id + c + taps L (T i) (f i)).ord ≤ (taps L S id + c).ord +
        (Flat.width (S ∪ T i) - Flat.width S) * Real.log (Nat.card (R.α i)) :=
    ord_taps_le ((sep_taps hs).add_right _) hs
      ((holds_taps.right c).mono (taps_mono L Finset.Subset.rfl
        (fun _ _ => congrArg (f i)))) _
  have k := price_add_sum ord _ h
  rw [ord_taps L Y hs] at k
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← log_rows R] at k
  have eq : ((taps L S id).backed R r).comap e =
      taps L S id + ∑ i, taps L (T i) (f i) := by
    have e' : taps L S e = taps L S id := taps_congr (fun _ _ => he.eq_iff)
    simp only [backed,comap_add,back_sum,comap_sum,comap_taps,Function.id_comp,e',T,f]
  rw [eq,ord_backed_taps]
  linear_combination k

private theorem deficit_std (L : PriceModel) (R : Rows X) {r : ℝ} (hr : 0 ≤ r)
    {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      ((tap L 0 id).backed R r).ord - (((tap L 0 id).backed R r).comap e).ord := by
  have eq : (taps L {0,up (-r)} id).backed R r = (tap L 0 id).backed R r := by
    rw [taps_insert,taps_singleton,backed,add_right_comm]
    exact ((holds_common L R r).left _).eq
  have w : Flat.width {0,up (-r)} = r := by
    rw [Flat.Cap.width_pair]
    simp [up, abs_of_nonneg hr]
  have h := deficit_full L R (Finset.insert_nonempty 0 {up (-r)}) r he
  rwa [w,eq] at h

/-- Conversion to and from the standard body. -/
private theorem deficit_frame (R : Rows X) {b : Body L X} {u v : ℝ}
    (h : b.FrameLE (tap L 0 id) u) (k : (tap L 0 id).FrameLE b v)
    {r : ℝ} (hr : 0 ≤ r) {e : Y → X} (he : Function.Injective e) :
    r * (Real.log (Nat.card X) - Real.log (Nat.card Y)) ≤
      (b.backed R r).ord - ((b.backed R r).comap e).ord + (u+v) := by
  have p : ((b.backed R r).comap e).ord ≤ (((tap L 0 id).backed R r).comap e).ord + u := by
    rw [backed,backed,comap_add,comap_add,add_comm (b.comap e),add_comm ((tap ..).comap e)]
    exact h _ _ ((sep_view (R.backs_separates r)).comap he)
  linear_combination deficit_std L R hr he + p + k.stage R r

/-- Log-size loss on power batches translates to price loss with coefficient r,
up to an O(n) error uniform in r. -/
theorem deficit {b : Body L X} (R : Rows X) (hb : b.Sep) :
    ∃ K : ℝ, ∀ {r : ℝ}, 0 ≤ r → ∀ {n : ℕ} {s : Finset (Fin n → X)}, s.Nonempty →
      r * (n * Real.log (Nat.card X) - Real.log (Nat.card s)) ≤
      n * (b.backed R r).ord - ((b.backed R r).batch s).ord + n * K := by
  obtain ⟨u,h⟩ := exists_frame (sep_tap 0) b
  obtain ⟨v,k⟩ := exists_frame hb (tap L 0 id)
  refine ⟨u+v,?_⟩
  intro r hr n s hs
  have := hs.to_subtype
  have hn := frame_power h n
  have kn := frame_power k n
  rw [power_tap] at hn kn
  have p := deficit_frame (words R n) hn kn hr
    (Subtype.val_injective (p := (· ∈ s)))
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow,
    ← power_backed,ord_power (sep_backed ..)] at p
  rw [batch_power,mul_add _ u]
  exact p

end OAI.NumberTheory.Beal.Cone.Proof
