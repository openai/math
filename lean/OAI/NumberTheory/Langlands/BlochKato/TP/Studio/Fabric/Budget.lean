module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Walk
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Budgeting

Reserving for corners with fixed seams. Deploying a legal route.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S} {l : Route P S}
  {d : Twist P S} {v : ℕ →₀ B}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
/-- With seams fixed, one surcharge on used axes suffices for all corners
and allowance bills. -/
lemma reserve (ok : t.OK) (l : Route P S) (s : Pair →₀ S) :
    ∃ m : ℕ → B, (∀ i ∉ l.used, m i = 0) ∧
      ∀ ⦃d : Twist P S⦄, d.2 = s → ∀ ⦃e⦄, e ∈ corners l.cuts d →
      ∀ ⦃U σ⦄, t.Pays U d.2 σ →
        ∃ τ, t.Pays U e.2 τ ∧
          (∀ i, t.due τ i + t.w e i ≤ t.due σ i + t.w d i + m i) ∧
          (∀ i, t.due τ i - t.w e i ≤ t.due σ i - t.w d i + m i) := by
  classical
  -- Profiles for finitely many offsets.
  choose p hp using (fun x : Twist P S => ok.pays Set.univ (s+x.2))
  let cost (x : Twist P S) (i : ℕ) :=
    (Bills.total (p x) i + t.shift x i) ⊔ (Bills.total (p x) i - t.shift x i)
  obtain ⟨u,hu⟩ := ((corners_finite l.cuts_finite 0).image cost).bddAbove
  refine ⟨fun i => if i ∈ l.used then u i else 0, fun _ hi => ite_eq_right hi, ?_⟩
  intro d hd e he U σ hσ
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ corners l.cuts 0, e = d+x :=
    ⟨e + -d, by simpa using corners_add he (-d), by rw [add_left_comm, add_neg_cancel, add_zero]⟩
  have ha : x.axes ⊆ l.used := by
    obtain ⟨k,hk,rfl⟩ := hx
    rw [zero_sub,Twist.axes_neg]
    exact Twist.axes_sum_subset (fun i hi => Route.axes_subset (hk hi))
  -- Patch only changed seams.
  let τ := σ.filter (fun r => x.2 r = 0) + (p x).filter (fun r => x.2 r ≠ 0)
  have patch (r) : τ r = if x.2 r = 0 then σ r else p x r := by
    by_cases h : x.2 r = 0 <;> simp [τ, h]
  have pay : t.Pays U (d+x).2 τ := by
    constructor
    · intro r
      rw [patch]
      split
      · exact hσ.1 r
      · exact (hp x).1 r
    · intro r hr
      rw [patch]
      split
      · next h => simpa [h] using hσ.2 r hr
      · simpa [hd] using (hp x).2 r ⟨trivial,trivial⟩
  have post (i) : t.due τ i ≤ t.due σ i + Bills.total (p x) i := by
    have le : τ ≤ σ + p x := by
      intro r
      rw [patch]
      split
      · exact le_add_of_nonneg_right ((hp x).1 r)
      · exact le_add_of_nonneg_left (hσ.1 r)
    unfold Bed.due
    rw [add_assoc, ← Finsupp.add_apply, ← map_add]
    exact add_le_add le_rfl (Bills.total_mono le i)
  refine ⟨τ,pay, ?_⟩
  rw [← forall_and]
  intro i
  rw [Bed.w_add]
  dsimp only
  split
  · have hi : cost x i ≤ u i := hu ⟨x,hx,rfl⟩ i
    constructor
    · refine (add_le_add (post i) le_rfl).trans ?_
      rw [add_add_add_comm]
      exact add_le_add le_rfl (le_sup_left.trans hi)
    · refine (sub_le_sub_right (post i) _).trans ?_
      rw [add_sub_add_comm]
      exact add_le_add le_rfl (le_sup_right.trans hi)
  · next hi =>
      have hn : i ∉ x.axes := fun h => hi (ha h)
      have heq : t.due τ i = t.due σ i := by
        unfold Bed.due
        congr 1
        refine Bills.total_congr fun r hr => ?_
        rw [patch, ite_eq_left]
        exact of_not_not (fun h => hn (Twist.mem_axes.mpr (.inr ⟨r,h,hr⟩)))
      simp [heq, t.shift_of_notMem hn]

lemma Passes.job (passes : F.Passes t a) (al : F.Aligned t)
    {c : Job P S} (hc : c.Legal a) (b : B) :
    ∃ v, F.Debit t c.val v ∧ v c.payer ≤ -b ∧ ∀ i ∉ c.used, v i = 0 := by
  have hb : 0 ≤ b ⊔ 0 := le_sup_right
  cases c with
  | tag i p =>
    refine ⟨_, Debit.tag al.covered al.ok i hc hb, by simp, ?_⟩
    intro k hk
    simp at hk
    simp [Ne.symm hk]
  | edge i j x =>
    obtain ⟨g,hg⟩ := passes hc.1 hc.2.1 hc.2.2 _ hb
    refine ⟨_, hg, by simp [Ne.symm hc.1], ?_⟩
    intro k hk
    simp at hk
    simp [Ne.symm hk.1, Ne.symm hk.2]

lemma Passes.deploy (passes : F.Passes t a) (al : F.Aligned t)
    (hl : l.Legal a) (m : ℕ → B) :
    ∃ v, F.Deploy t l v ∧ (∀ i ∈ l.pay, v i ≤ -m i) ∧
      (∀ i ∉ l.used, v i = 0) := by
  induction l generalizing m with
  | nil => exact ⟨_, Deploy.nil, by simp⟩
  | cons c l ih =>
    obtain ⟨u,hu,hp,hs⟩ := passes.job al hl.1 (m c.payer)
    obtain ⟨v,hv,hp',hs'⟩ := ih hl.2.2 (fun i => m i + u i)
    refine ⟨_, Deploy.cons hu hv, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simpa [hs' _ hl.2.1] using hp
      · simpa [neg_add_rev] using add_le_add_right (hp' i hi) (u i)
    · intro i hi
      simp at hi
      simp [hs i hi.1, hs' i hi.2]

/-- Cool as many axes as there are payers. No regularity hypotheses. -/
lemma Passes.chill (passes : F.Passes t a) (al : F.Aligned t)
    (hl : l.Legal a) (d : Twist P S) :
    ∃ v, F.Deploy t l v ∧ Chill t l.cuts d l.pay.card v := by
  obtain ⟨m,-,hm⟩ := reserve al.ok l d.2
  obtain ⟨σ,hσ⟩ := al.ok.pays l.pay d.2
  obtain ⟨v,mv,hv,-⟩ := passes.deploy al hl (fun i => t.due σ i + t.w d i + m i)
  refine ⟨v,mv, fun e he => ?_⟩
  obtain ⟨τ,hτ,k,-⟩ := hm rfl he hσ
  refine ⟨l.pay,τ,le_rfl,hτ,fun i hi => ?_⟩
  rw [le_neg_iff_add_nonpos_left, ← add_assoc, ← le_neg_iff_add_nonpos_left]
  exact (hv i hi).trans (neg_le_neg (k i))

lemma Loom.budget (h : F.Loom t a) (hl : l.Legal a)
    (s : Pair →₀ S) (M : ℕ → B) :
    ∃ r, F.Threshold t l s M r := by
  obtain ⟨m,ms,hm⟩ := reserve h.ok l s
  obtain ⟨v,mv,hv,vs⟩ := h.passes.deploy h.toAligned hl (fun i => M i + m i)
  let r i := (m i + v i) ⊔ 0
  have pay (i : ℕ) (hi : i ∈ l.pay) (z : B) (hz : z ≤ M i) : z + m i + v i ≤ 0 :=
    (add_le_add (add_le_add hz le_rfl) le_rfl).trans (le_neg_iff_add_nonpos_left.mp (hv i hi))
  have extra (i : ℕ) (z : B) (hz : z + r i ≤ 0) : z + m i + v i ≤ 0 := by
    rw [add_assoc]
    exact (add_le_add le_rfl le_sup_left).trans hz
  refine ⟨r, fun _ => le_sup_right, fun i hi => by simp [r, ms i hi, vs i hi], ?_, ?_⟩
  · intro d hd I hI σ hσ H hc
    apply h.walk_lower hl mv
    intro e he
    obtain ⟨τ,hτ,k,-⟩ := hm hd he hσ
    refine ⟨I ∪ l.pay, τ, by simp [Finset.card_union_of_disjoint hI],
      by rwa [Finset.coe_union], fun i hi => ?_⟩
    rw [le_neg_iff_add_nonpos_left, ← add_assoc]
    refine (add_le_add (k i) le_rfl).trans ?_
    rcases Finset.mem_union.mp hi with hi|hi
    · apply extra
      rw [add_right_comm]
      exact le_neg_iff_add_nonpos_left.mp (hc i hi)
    · exact pay i hi _ (H i hi)
  · intro d hd I σ hσ H hc
    apply h.walk_upper hl mv
    intro e he
    obtain ⟨τ,hτ,-,k⟩ := hm hd he hσ
    refine ⟨I,τ,le_rfl,hτ,fun i hi => ?_⟩
    rw [le_sub_iff_add_le, ← sub_nonpos, ← sub_add_eq_add_sub]
    refine (add_le_add (k i) le_rfl).trans ?_
    by_cases hp : i ∈ l.pay
    · exact pay i hp _ (H i hp)
    · apply extra
      rw [sub_add_eq_add_sub, sub_nonpos]
      exact hc i hi hp

lemma Loom.allBounds (h : F.Loom t a) : F.Bounds t a where
  lower {_} hl {_} move {_} _ test := h.walk_lower hl move test
  upper {_} hl {_} move {_} _ test := h.walk_upper hl move test
  beside_lower {l} hl {d} I hI {σ} hp hc := by
    obtain ⟨r,hr⟩ := h.budget hl d.2 (fun i => t.due σ i + t.w d i)
    apply hr.lower rfl I (hI.mono_right l.pay_sub_used) hp (fun _ _ => le_rfl)
    intro i hi
    rw [hr.support i (Finset.disjoint_left.mp hI hi), add_zero]
    exact hc i hi
  beside_upper {l} hl {d} I hI {σ} hp hc := by
    obtain ⟨r,hr⟩ := h.budget hl d.2 (fun i => t.due σ i - t.w d i)
    apply hr.upper rfl I hp (fun _ _ => le_rfl)
    intro i hi hn
    have hu : i ∉ l.used := fun hu =>
      (Finset.mem_union.mp (hI hu)).elim hi hn
    rw [hr.support i hu, add_zero]
    exact hc i hi hn
  threshold := h.budget

theorem forestTheorem : ForestTheorem := ⟨Loom.allBounds⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
