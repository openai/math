module
public import OAI.NumberTheory.Beal.Cone.Concentration

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y Z : Type}
variable {I : Sector} {S : Finset Plane} {f : X → Y}
variable {r : ℝ} {R : Rows X} {b : Body L X} {n : ℕ}

private def diff (I : Sector) (S T : Finset Plane) (r : ℝ) :=
  Flat.width (S ∪ T ∪ tail I r) - Flat.width (S ∪ tail I r)

private theorem diff_nonneg (I : Sector) (S T : Finset Plane) (r : ℝ) : 0 ≤ diff I S T r :=
  sub_nonneg.mpr (width_mono ((tail_ne ..).mono Finset.subset_union_right)
    (Finset.union_subset_union Finset.subset_union_left Finset.Subset.rfl))

private theorem diff_limit (I : Sector) (hs : S.Nonempty) (T : Finset Plane) :
    Tendsto (diff I S T) atTop (𝓝 (I.w (S ∪ T) - I.w S)) :=
  width_tail_sub I (hs.mono Finset.subset_union_left) hs

/-- Ordinary bound on a projection. Pay width difference with tail, since there's
a free rear copy. Use only the label image on the projection. -/
private theorem ord_diff [Finite X] [Finite Z] [Nonempty Z] {e : Z → X}
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) (he : Function.Injective e) :
    (((b + taps L T f).backed R r).comap e).ord ≤
      ((b.backed R r).comap e).ord + diff I S T r * Real.log (Nat.card (Set.range (f ∘ e))) := by
  let d := (b.backed R r).comap e
  let d' := d + taps L (tail I r) (f ∘ e)
  have hd : d.Sep := (sep_backed ..).comap he
  have hfree : d'.ord ≤ d.ord := free_rear hr hd ((holds_view.left b).comap e) hf
  have h : Holds d (taps L S (f ∘ e)) := by
    rw [← comap_taps]
    exact (htap.right _).comap e
  have h' : Holds d' (taps L (S ∪ tail I r) (f ∘ e)) :=
    (h.right _).union (holds_taps.left _)
  have k := ord_taps_image (hd.add_right _) ((tail_ne ..).mono Finset.subset_union_right) h' T
  rw [Finset.union_right_comm] at k
  rw [backed,add_right_comm,← backed,comap_add,comap_taps]
  exact (ord_mono (hd.add_right _) (add_le_add (d.le_add _) le_rfl)).trans
    (k.trans (add_le_add hfree le_rfl))

theorem cost_taps_eq [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (ht : ∀ s ∈ I, ∀ a ∈ T, temp s a ≤ topTemp S s) :
    (b + taps L T f).cost A = b.cost A := by
  refine le_antisymm ?_ (cost_mono A hb (hb.add_right _) (b.le_add _))
  obtain ⟨R,rfl⟩ := A.rows_exists
  have he : I.w (S ∪ T) = I.w S := by
    apply Sector.width_congr
    intro s hs'
    exact le_antisymm (topTemp_le (hs.mono Finset.subset_union_left) fun a ha =>
      (Finset.mem_union.mp ha).elim (fun k => le_topTemp k s) (ht s hs' a))
      (topTemp_mono hs Finset.subset_union_left s)
  have hl := (diff_limit I hs T).mul_const (Real.log (Nat.card (Set.range f)))
  rw [he,sub_self,zero_mul] at hl
  rw [← sub_nonpos]
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb) hl ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [sub_le_iff_le_add']
  simpa only [Body.comap_id,Function.comp_id] using
    ord_diff hf htap T hr Function.injective_id

private theorem batch_diff [Finite X]
    (hf : R.env.Typed I f) (htap : Holds b (taps L S f)) (T : Finset Plane)
    (hr : 0 ≤ r) {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    (((b + taps L T f).backed R r).batch s).ord ≤
      ((b.backed R r).batch s).ord + diff I S T r *
        Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) := by
  have := hs.to_subtype
  have h : (words R n).env.Typed I (word f n) := by
    rw [words,Rows.env_pi]
    exact fun _ _ k => funext fun i => hf (k i)
  have k := htap.power n
  rw [power_taps] at k
  rw [batch_power,batch_power,power_backed,power_backed,power_add,power_taps]
  exact ord_diff h k T hr Subtype.val_injective

private theorem cost_entropy [Fintype X] [Nonempty X] [Fintype Y] (hb : b.Sep)
    (hf : R.env.Typed I f) (hs : S.Nonempty) (htap : Holds b (taps L S f))
    (T : Finset Plane) (c : Y → ℝ) (hc : ∑ y, Real.exp (-c y) ≤ 1) :
    (b + taps L T f).cost R.env ≤ b.cost R.env +
      (I.w (S ∪ T) - I.w S) * ((∑ x, c (f x)) / Nat.card X) := by
  have hc0 (y : Y) : 0 ≤ c y :=
    neg_nonpos.mp <| Real.exp_le_one_iff.mp <| le_trans
      (Finset.single_le_sum (f := fun y => Real.exp (-c y))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y)) hc
  let C := (∑ x, c (f x)) / Nat.card X
  have ht : Tendsto (fun ε => (I.w (S ∪ T) - I.w S) * ((1+ε)*C) + ε)
      (𝓝[>] 0) (𝓝 ((I.w (S ∪ T) - I.w S) * C)) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((t.const_add 1).mul_const C).const_mul (I.w (S ∪ T) - I.w S)).add t
  rw [← sub_le_iff_le_add']
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine le_of_tendsto_of_tendsto (tendsto_delta R (hb.add_right _) hb)
    (((diff_limit I hs T).mul_const ((1+ε)*C)).add_const ε) ?_
  -- At a sufficiently late stage, take a near-full projection post-increment.
  filter_upwards [concentration R (hb.add_right (taps L T f)) ε hε,
    eventually_ge_atTop 0] with r k hr
  obtain ⟨n,s,hn,hs',hnear,hpay⟩ := k
  have := hs'.to_subtype
  -- The projected f-word alphabet has controlled size.
  have hbnd : Real.log (Nat.card (Set.range (word f n ∘ (Subtype.val : s → _)))) ≤
      n * (1+ε)*C := by
    refine (kraft Subtype.val_injective c (d := 0) (by rwa [Real.exp_zero])
      (B := n * (1+ε)*C) ?_).trans (by rw [mul_zero,add_zero])
    rintro ⟨_,w,rfl⟩
    exact hpay w.val w.2 (fun x => c (f x)) (fun _ => hc0 _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
  linear_combination hnear + batch_diff hf htap T hr hs' + ord_batch_le b R r hs' +
    mul_le_mul_of_nonneg_left hbnd (diff_nonneg I S T r)

theorem cost_taps_le [Finite X] [Nonempty X] {A : Env X} (hb : b.Sep)
    (hf : A.Typed I f) (hs : S.Nonempty) (htap : b + taps L S f ≤ b) (T : Finset Plane)
    (c : Y → ℝ)
    (hc : ∀ y : Finset Y, (y : Set Y) ⊆ Set.range f → ∑ z ∈ y, Real.exp (-c z) ≤ 1) :
    (b + taps L T f).cost A ≤ b.cost A +
      (I.w (S ∪ T) - I.w S) * ((∑' x, c (f x)) / Nat.card X) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  let := Fintype.ofFinite X
  have he (S) : taps L S f = taps L S (Set.rangeFactorization f) :=
    taps_congr (fun _ _ => by rw [Subtype.ext_iff]; rfl)
  rw [he] at htap ⊢
  have h : R.env.Typed I (Set.rangeFactorization f) := fun _ _ k => Subtype.ext (hf k)
  rw [tsum_fintype]
  apply cost_entropy hb h hs htap T (fun y => c y.val)
  let S' := Finset.univ.image (Subtype.val : Set.range f → Y)
  have k : (S' : Set Y) ⊆ Set.range f := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.2
  have k' := hc S' k
  unfold S' at k'
  rwa [Finset.sum_image Subtype.val_injective.injOn] at k'

/-- Below a separating view, each view-observation taps for free. -/
theorem free_low [Finite X] (hb : b.Sep) (I : Sector) :
    ∃ h : ℝ, ∀ {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {f : Y → X},
      A.Typed I f → ∀ c : Body L Y, (c + b.comap f).Sep → ∀ T : Finset Plane,
      (∀ a ∈ T, ∀ s ∈ I, temp s a ≤ h) →
      (c + b.comap f + taps L T f).cost A = (c + b.comap f).cost A := by
  obtain ⟨V,hb,hV⟩ := hb
  let := V.finite_supp.fintype
  let g (p : V.supp) (x : X) := V.encode x p.val
  have hg (p : V.supp) : Holds b (taps L {p.val} (g p)) := by
    rw [taps_singleton]
    apply Holds.mono hb
    apply view_mono
    intro a x y k ha
    subst a
    exact (V.rel_layout_encode ..).mpr k
  choose t ht using (fun p : V.supp =>
    I.isCompact.bddBelow_image (continuous_temp p.val).continuousOn)
  obtain ⟨h,hh⟩ := Finite.exists_ge t
  use h
  intro Y _ _ A f hf c hc T hT
  refine le_antisymm ?_ (cost_mono A hc (hc.add_right _) (le_add ..))
  have e (x y : Y) : f x = f y ↔ ∀ p, (g p ∘ f) x = (g p ∘ f) y := by
    refine ⟨fun k p => congrArg (g p) k,fun k => hV _ _ (fun a => ?_)⟩
    by_cases ha : a ∈ V.supp
    · exact (V.rel_layout_encode ..).mp (k ⟨a,ha⟩)
    · exact V.rel_of_notMem ha _ _
  rw [taps_split _ e]
  refine price_free_sum (fun v => cost v A) _ (fun p d => ?_)
  have hhold := (((hg p).comap f).left c).right d
  rw [comap_taps] at hhold
  refine (cost_taps_eq (hc.add_right d) (hf.post _) (Finset.singleton_nonempty _)
    hhold T ?_).le
  intro s hs a ha
  rw [topTemp_singleton]
  exact (hT a ha s hs).trans ((hh p).trans (ht p ⟨s,hs,rfl⟩))

end OAI.NumberTheory.Beal.Cone.Proof
