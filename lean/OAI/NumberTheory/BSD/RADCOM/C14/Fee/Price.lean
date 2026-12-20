module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Formula
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Local

/-!
# Price of a family of cuts

We need the defect paid out of the family fee when we sort and
specialize in opposite orders. Computing rent via the local sector
decomposition splits this defect into an average.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Sector
open Sheet Coh
open scoped BigOperators

variable {W : Coh} {ι : Type*} [Fintype ι]

/-- Hypotheses to have good behavior of family prices, including
submodularity. -/
structure Panel (Z : Sector W ι) (v : W.Place) (T : ℝ) (A : W.C.Ob) : Prop where
  rate : v.Rate T A
  even : Z.Even
  here : Z.Here v

namespace Panel

variable {A B : W.C.Ob} {v : W.Place} {T : ℝ} {Z : Sector W ι}
  (p : Z.Panel v T A)
include p

attribute [wt_fwd] rate

theorem frame : Z.Frame v T :=
  ⟨p.even.toGood, p.here, p.rate.extd, p.rate.tnonneg⟩

theorem register : W.Register A := p.rate.register
theorem bundle : W.Bundle A := p.register.bundle

theorem extend (b : W.Register B) : Z.Panel v T B :=
  ⟨p.rate.extend b, p.even, p.here⟩

variable [W.Metric] [W.TensorCompat] [W.Strict]

theorem rr (b : W.Register B) : Z.Panel v T (A * B) := p.extend (p.register.mul b)
theorem ll (b : W.Register B) : Z.Panel v T (B * A) := p.extend (b.mul p.register)

theorem combined : v.Rate T (A * Z.E) := p.rate.rr p.even.register

variable {U V : ι → W.G.Back.Cut} {X : W.G.Back.Cut}

omit [W.Metric] [W.TensorCompat] in
theorem liftPrice_le_price (u : ∀ i, W.Regular A (U i)) :
    v.liftPrice T (A * Z.E) (v.bar T (A * Z.E) (Z.sum U)) ≤
      Z.price v T A U :=
  le_add_of_nonneg_right (p.register.delta_nonneg p.rate.tpos u)

variable [BackAPI] [BackLocal]

theorem delta_le_price (U) : W.delta T A U ≤ Z.price v T A U :=
  le_add_of_nonneg_left (p.combined.liftPrice_nonneg (v.bar_le ..))

theorem price_nonneg (u : ∀ i, W.Regular A (U i)) : 0 ≤ Z.price v T A U :=
  (p.register.delta_nonneg p.rate.tpos u).trans (p.delta_le_price U)

theorem price_const_eq (x : W.BHost A X) :
    Z.price v T A (fun _ => X) =
      v.liftPrice T A (v.bar T A X) + W.fee T A X := by
  have := p.even.nonempty
  rw [price, delta_const, p.even.sum_const,
      p.rate.extd.bar_mul p.rate.tnonneg x ⟨p.even.bundle,le_rfl⟩,
      v.bar_full p.rate.tnonneg p.even.bundle,
      p.rate.liftPrice_rr (v.bar_le ..) p.even.register]

theorem price_const (x : W.Regular A X) :
    Z.price v T A (fun _ => X) ≤ 2 * W.fee T A X := by
  rw [p.price_const_eq x.toBHost, two_mul]
  gcongr
  exact p.rate.liftPrice_le_fee x

theorem price_free (x : W.Free A X) : Z.price v T A (fun _ => X) = 0 := by
  rw [p.price_const_eq x.toBHost, p.rate.liftPrice_free x, x.fee, zero_add]

theorem price_bot : Z.price v T A (fun _ => ⊥) = 0 :=
  p.price_free p.register.neutral.free_bot

theorem price_full : Z.price v T A (fun _ => (W.H A).full) = 0 :=
  p.price_free p.register.neutral.free_full

omit [W.Metric] [W.TensorCompat] in
theorem rent_lsum {U V : ι → W.C.Back.Cut}
    (u : ∀ i, U i ≤ (v.bred T A).full) (w : ∀ i, V i ≤ (v.bred T A).full) :
    W.rent T (A * Z.E) (Z.lsum v T U) (Z.lsum v T V) =
      𝔼 i, W.rent T A (U i) (V i) := by
  unfold rent
  rw [p.frame.d1_lsum p.bundle u w, p.even.weight, r_mul, ← mul_assoc,
      mul_div_mul_right _ _ p.even.pos.ne', Finset.expect_div]

theorem price_compare (u : ∀ i, W.Regular A (U i)) (w : ∀ i, W.Regular A (V i)) :
    Z.price v T A U ≤ Z.price v T A V + (𝔼 i, dist (U i) (V i) / W.r A) + W.delta T A U := by
  have h := p.combined.liftPrice_compare (v.bar_le T _ (Z.sum U)) (v.bar_le T _ (Z.sum V))
  conv_lhs => rw [price]
  refine add_le_add (h.trans (add_le_add (p.liftPrice_le_price w) ?_)) le_rfl
  rw [p.frame.bar_sum p.bundle (fun i => (u i).le),
      p.frame.bar_sum p.bundle (fun i => (w i).le),
      p.rent_lsum (fun _ => v.bar_le ..) (fun _ => v.bar_le ..)]
  exact Finset.expect_le_expect fun i _ => p.rate.rent_bar (u i).toBHost (w i).toBHost

private theorem le_with {Y : ι → W.C.Back.Cut}
    (u : ∀ i, W.Regular A (U i)) (y : ∀ i, Y i ≤ (v.bred T A).full) :
    Z.price v T A U ≤ v.liftPrice T (A * Z.E) (Z.lsum v T Y) +
      (𝔼 i, (W.rent T A (v.bar T A (U i)) (Y i) + W.fee T A (U i))) := by
  have h := p.combined.liftPrice_compare (v.bar_le T _ (Z.sum U)) (Z.lsum_le p.rate.tnonneg y)
  rw [Finset.expect_add_distrib,
      ← p.rent_lsum (fun _ => v.bar_le ..) y,
      ← p.frame.bar_sum p.bundle (fun i => (u i).le), ← add_assoc]
  exact add_le_add h le_rfl

theorem price_submod (u : ∀ i, W.Regular A (U i)) (w : ∀ i, W.Regular A (V i)) :
    Z.price v T A (fun i => U i ⊓ V i) + Z.price v T A (fun i => U i ⊔ V i) ≤
      Z.price v T A U + Z.price v T A V := by
  have bu := fun i => v.bar_le T A (U i)
  have bv := fun i => v.bar_le T A (V i)
  have hs := p.le_with (fun i => (u i).sup (w i)) (fun i => sup_le (bu i) (bv i))
  have hi := p.le_with (fun i => (u i).inf (w i))
    (fun i => show v.bar T A (U i) ⊓ v.bar T A (V i) ≤ _ from inf_le_left.trans (bu i))
  refine (add_le_add hi hs).trans ?_
  conv_rhs =>
    rw [price, price, add_add_add_comm,
      p.frame.bar_sum p.bundle (fun i => (u i).le), p.frame.bar_sum p.bundle (fun i => (w i).le)]
  rw [add_add_add_comm, p.frame.lsum_inf p.bundle bu bv, p.frame.lsum_sup p.bundle bu bv]
  refine add_le_add (p.combined.liftPrice_submod (Z.lsum_le p.rate.tnonneg bu)
    (Z.lsum_le p.rate.tnonneg bv)) ?_
  rw [delta, delta, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro i _
  rw [add_add_add_comm]
  exact p.rate.rent_defect (u i) (w i)

theorem price_map {f : W.C.Back.Arr} (u : ∀ i, W.Regular A (U i))
    (hf : f :ₒ A.back ⟶ B.back) (iso : f.Iso) :
    Z.price v T B (fun i => (W.Harr f).map (U i)) = Z.price v T A U := by
  have b := p.register.of_back hf iso
  have be := (p.extend b).combined
  have su := (p.even.regular_sum p.bundle u).toBHost
  have on : f * Z.E.back.id :ₒ (A * Z.E).back ⟶ (B * Z.E).back := by wt
  have ii := iso.mul Z.E.back.iso_id
  have le : ∀ i, U i ≤ (W.Harr f).src.full := fun i => by
    rw [(W.Harr_on hf).src]; exact (u i).le
  rw [price, price, ← p.even.map_sum le, ← W.Harr_id, ← W.Harr_mul,
      ← p.rate.extd.map_bar_of_iso p.rate.tnonneg su be.bundle on ii,
      p.combined.liftPrice_map (v.bar_le ..) be.register on ii]
  simp only [delta, (u _).fee_map hf iso]

theorem price_ll (u : ∀ i, W.Regular A (U i)) (b : W.Register B) :
    Z.price v T (B * A) (fun i => (W.H B).full * U i) = Z.price v T A U := by
  have su := (p.even.regular_sum p.bundle u).toBHost
  rw [price, price, mul_assoc, ← Z.mul_sum,
      p.rate.extd.bar_mul p.rate.tnonneg ⟨b.bundle,le_rfl⟩ su,
      v.bar_full p.rate.tnonneg b.bundle,
      p.combined.liftPrice_ll (v.bar_le ..) b]
  simp only [delta, (u _).fee_full_mul b]

theorem price_rr (u : ∀ i, W.Regular A (U i)) (b : W.Register B) :
    Z.price v T (A * B) (fun i => U i * (W.H B).full) = Z.price v T A U := by
  have on : B.back.swap A.back :ₒ (B * A).back ⟶ (A * B).back := by wt
  have h := ((p.ll b).price_map (fun i => b.bundle.regular_full.mul (u i)) on
    (Ob.iso_swap ..)).trans (p.price_ll u b)
  simp only [Harr_swap, Ob.map_swap_mul le_rfl (u _).le] at h
  exact h

end Panel
end OAI.NumberTheory.BSD.RADCOM.C14.Sector
