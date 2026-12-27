module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.DirectSum

/-! Ordinary sums versus stack prices, with equality for arrays disjoint on each alphabet. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable [Field K] {b : Box P} {s : Finset P}

theorem LogVal.sum_le {α : Type*} (v : LogVal K) (s : Finset α) (f : α → K)
    {x} (h : ∀ i ∈ s, v (f i) ≤ x) : v (∑ i ∈ s, f i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (v.map_add_le_max ..).trans <| max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem LogVal.finsum_le {α : Type*} [Finite α] (v : LogVal K) (f : α → K)
    {x} (h : ∀ i, v (f i) ≤ x) : v (∑ᶠ i, f i) ≤ x := by
  let := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype]
  exact v.sum_le _ _ fun _ _ => h _

/-- Collapse a stack in the same box onto an ordinary sum. -/
theorem Ten.IsStack.collapse [Finite L] {u : L → b.I → K} {v : Ten P K}
    (hs : IsStack s (fun l => b.tensor (u l)) v)
    (hb : b.On s) (G : Gate K) :
    ∃ k : Ker v.toBox b K, k.In G ∧ k.act v.val = ∑ᶠ l, u l := by
  obtain ⟨B,e⟩ := hs
  obtain ⟨k,hk,h⟩ := B.exists_ker_stack hb G _ (fun _ => Ker.In.id G b)
  exact ⟨k,hk,by rw [e,h]; simp⟩

variable [Finite L]

namespace TF

variable (F : TF P K)

@[simp] theorem tensor_zero (b : Box P) : F (b.tensor 0) = ⊥ :=
  (F.eq_bot_iff _).mpr fun h => h rfl

theorem finsum_le_lse (hb : b.On s) (u : L → b.I → K) :
    F (b.tensor (∑ᶠ l, u l)) ≤ lse (F.width s) (fun l => F (b.tensor (u l))) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · cases isEmpty_or_nonempty b.I
    · rw [Subsingleton.elim (∑ᶠ l, u l) 0,F.tensor_zero]
      exact bot_le
    let i : b.I := Classical.ofNonempty
    have e (j) : j = i := b.fmt.sep fun _ => hb _ (by simp) ..
    let := Fintype.ofFinite L
    rw [finsum_eq_sum_of_fintype]
    have h : ∑ l, u l = fun _ => ∑ l, u l i := by funext j; rw [Finset.sum_apply,e j]
    rw [h]
    apply le_trans (F.read_le (Ten.scalar (∑ l, u l i)).val (fun _ => ()) (fun _ _ _ _ => trivial))
    rw [F.scalar]
    exact F.logVal.sum_le _ _ fun l _ => (F.entry_le (b.tensor (u l)) i).trans
      (le_lse _ (fun l => F (b.tensor (u l))) l)
  have hu := Ten.isStack_dsum hs (fun l => b.tensor (u l)) (fun _ => hb)
  rw [← F.stack hu]
  exact F.gate_le (hu.collapse hb _)

theorem finsum_le (hb : b.On s) (u : L → b.I → K)
    {x} (h : ∀ l, F (b.tensor (u l)) ≤ x) :
    F (b.tensor (∑ᶠ l, u l)) ≤ x + ↑(F.width s * Real.log (Nat.card L)) :=
  (F.finsum_le_lse hb u).trans <| lse_le (F.width_nonneg s) h

theorem exists_finsum_le [Nonempty L] (hb : b.On s) (u : L → b.I → K) :
    ∃ i, F (b.tensor (∑ᶠ l, u l)) ≤ F (b.tensor (u i)) + ↑(F.width s * Real.log (Nat.card L)) := by
  let := Fintype.ofFinite L
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => F (b.tensor (u i))) Finset.univ_nonempty
  exact ⟨i,F.finsum_le hb u (fun l => h l (Finset.mem_univ _))⟩

theorem sum_le (hb : b.On s) {A : Type} (a : Finset A) (u : A → b.I → K)
    {x} (h : ∀ i ∈ a, F (b.tensor (u i)) ≤ x) :
    F (b.tensor (∑ i ∈ a, u i)) ≤ x + ↑(F.width s * Real.log a.card) := by
  simpa [finsum_eq_sum_of_fintype,Finset.sum_attach] using
    F.finsum_le hb (fun i : a => u i) (fun i => h i i.property)

theorem add_le_lse (hb : b.On s) (u v : b.I → K) :
    F (b.tensor (u+v)) ≤ lse (F.width s)
      (fun i : Bool => cond i (F (b.tensor u)) (F (b.tensor v))) := by
  have := F.finsum_le_lse hb (fun i : Bool => cond i u v)
  rw [finsum_eq_sum_of_fintype,Fintype.sum_bool] at this
  exact this.trans_eq (congrArg _ (funext (by rintro (_|_) <;> rfl)))

theorem add_le (hb : b.On s) (u v : b.I → K) :
    F (b.tensor (u+v)) ≤ max (F (b.tensor u)) (F (b.tensor v)) + ↑(F.width s * Real.log 2) := by
  let x := max (F (b.tensor u)) (F (b.tensor v))
  have := F.finsum_le hb (fun i : Bool => cond i u v) (x := x) (by
    rintro (_|_)
    · exact le_max_right ..
    · exact le_max_left ..)
  simpa [finsum_eq_sum_of_fintype,Fintype.sum_bool,Nat.card_eq_fintype_card] using this

end TF

/-- For arrays disjoint on each alphabet, lift a sum to a stack
by locally adding alphabet labels. Explicit gate kernel. -/
theorem Box.exists_lift_dsum (hs : s.Nonempty) (hb : b.On s)
    (u : L → b.I → K)
    (hd : ∀ p ∈ s, ∀ l m i j, u l i ≠ 0 → u m j ≠ 0 → b.fmt.agrees p i j → l = m)
    (G : Gate K) :
    ∃ k : Ker b (Box.dsum s (fun _ : L => b)) K, k.In G ∧
      k.act (∑ᶠ l, u l) = (Ten.dsum s (fun l => b.tensor (u l))).val := by
  classical
  let B := Box.dsumBlocks hs (fun _ : L => b) (fun _ => hb)
  change ∃ k, Ker.In k G ∧ k.act (∑ᶠ l, u l) = B.stack u
  rw [B.stack_sum]
  cases isEmpty_or_nonempty L
  · let := Fintype.ofFinite L
    exact ⟨0,Ker.In.zero, by simp [finsum_eq_sum_of_fintype]⟩
  have hx (p : s) (x : b.alphabet p) :
      ∃ m, ∀ l i, u l i ≠ 0 → b.coord p i = x → m = l := by
    by_cases h : ∃ l i, u l i ≠ 0 ∧ b.coord p i = x
    · obtain ⟨m,j,hj,rfl⟩ := h
      exact ⟨m,fun l i hi e => hd _ p.property m l j i hj hi (Box.coord_eq.mp e.symm)⟩
    · exact ⟨Classical.ofNonempty,fun l i hi e => (h ⟨l,i,hi,e⟩).elim⟩
  choose label hl using hx
  let c := Box.dsum s (fun _ : L => b)
  let f (i : b.I) : c.I := fun p => ⟨label p (b.coord p i), b.coord p i⟩
  have hf : b.fmt.Morph c.fmt f := by
    rintro _ i j h p rfl
    dsimp only [f]
    rw [Box.coord_eq.mpr h]
  refine ⟨Ker.delta K f hf, Ker.In.delta _ _ _, ?_⟩
  rw [Ker.act_finsum]
  refine finsum_congr fun l => ?_
  rw [← Box.Emb.ker_act]
  funext j
  refine finsum_congr fun i => ?_
  by_cases h : u l i = 0
  · simp [h]
  have e : f i = B.emb l i := by
    funext p
    dsimp only [f]
    rw [hl _ _ l i h rfl]
    rfl
  rw [Ker.delta_val,Box.Emb.ker_val,e]

theorem TF.finsum_eq_lse (F : TF P K) (hs : s.Nonempty) (hb : b.On s)
    (u : L → b.I → K)
    (hd : ∀ p ∈ s, ∀ l m i j, u l i ≠ 0 → u m j ≠ 0 → b.fmt.agrees p i j → l = m) :
    F (b.tensor (∑ᶠ l, u l)) = lse (F.width s) (fun l => F (b.tensor (u l))) := by
  refine le_antisymm (F.finsum_le_lse hb u) ?_
  rw [← F.dsum hs _ (fun _ => hb)]
  exact F.gate_le (Box.exists_lift_dsum hs hb u hd _)

namespace Ten

def entryPart (t : Ten P K) (i : t.I) : t.I → K :=
  (Box.Emb.point i).extend (scalar (t.val i)).val

theorem entryPart_val (t : Ten P K) [DecidableEq t.I] (i j) :
    t.entryPart i j = if i = j then t.val i else 0 := by
  unfold entryPart
  split
  · subst j
    exact Box.Emb.extend_apply _ _ ()
  · rename_i h
    exact Box.Emb.extend_of_not_mem _ _ fun ⟨_,e⟩ => h e

theorem entry_sum (t : Ten P K) : t.val = ∑ᶠ i, t.entryPart i := by
  classical
  let := Fintype.ofFinite t.I
  funext j
  simp [finsum_eq_sum_of_fintype,entryPart_val]

theorem from_diag (hs : s.Nonempty) (t : Ten P K) (ht : t.On s)
    (G : Gate K) (h : ∀ i, t.val i ∈ G) :
    ∃ k : Ker (diag K s t.I).toBox t.toBox K, k.In G ∧ k.act (diag K s t.I).val = t.val := by
  obtain ⟨B,e⟩ := isStack_diag K hs t.I
  obtain ⟨k,hk,h'⟩ := B.exists_ker_stack ht G
    (fun i => t.val i • (Box.Emb.point i).ker K)
    (fun i _ _ => G.mul (h i) (Ker.In.emb _ _ _ _))
  refine ⟨k,hk,?_⟩
  rw [e,h']
  refine Eq.trans ?_ t.entry_sum.symm
  apply finsum_congr
  intro i
  rw [Ker.smul_act,← Ker.act_smul,Box.Emb.ker_act]
  apply congrArg
  funext
  exact mul_one _

theorem le_diag (hs : s.Nonempty) (t : Ten P K) (ht : t.On s) :
    t ≤ diag K s t.I := by
  obtain ⟨k,_,h⟩ := from_diag hs t ht ⊤ (fun _ => trivial)
  exact ⟨k,h⟩

theorem scalar_entry_le (t : Ten P K) (i : t.I) : scalar (t.val i) ≤ t :=
  ⟨((Box.Emb.point i).ker K).transpose, funext fun j => by simp; rfl⟩

theorem NZ.one_le {t : Ten P K} (ht : t.NZ) : 1 ≤ t := by
  obtain ⟨i,hi⟩ := t.nz_iff.mp ht
  rw [show (1 : Ten P K) = (t.val i)⁻¹ • scalar (t.val i) from
    congrArg scalar (inv_mul_cancel₀ hi).symm]
  exact (smul_le ..).trans (scalar_entry_le t i)

end Ten

namespace TF

variable (F : TF P K)

theorem entry_lse (t : Ten P K) (ht : t.On s) :
    F t ≤ lse (F.width s) (fun i => F.logVal (t.val i)) :=
  (F.apply_mk_congr t.entry_sum).trans_le <|
    (F.finsum_le_lse ht t.entryPart).trans (lse_mono _ fun i => by
      rw [Ten.entryPart,F.apply_extend]
      exact (F.scalar _).le)

theorem entry_bound (t : Ten P K) (ht : t.On s)
    {x} (h : ∀ i, F.logVal (t.val i) ≤ x) :
    F t ≤ x + ↑(F.width s * Real.log (Nat.card t.I)) :=
  (F.entry_lse t ht).trans (lse_le (F.width_nonneg s) h)

theorem act_bound {c : Box P} (k : Ker b c K) (u : b.I → K)
    {x} (h : ∀ i j, F.logVal (k.val i j) ≤ x) :
    F (c.tensor (k.act u)) ≤ F (b.tensor u) + x := by
  classical
  by_cases hz : ∀ i j, k.val i j = 0
  · have : k = 0 := Ker.ext (funext (fun i => funext (hz i)))
    simp [this]
  push Not at hz
  obtain ⟨i,j,hij⟩ := hz
  let := Fintype.ofFinite b.I
  let := Fintype.ofFinite c.I
  obtain ⟨⟨p,q⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun z => F.logVal (k.val z.1 z.2)) ⟨(i,j),Finset.mem_univ _⟩
  let a := k.val p q
  have ha (i j) : F.logVal (k.val i j) ≤ F.logVal a := hm (i,j) (Finset.mem_univ _)
  have hne : a ≠ 0 := fun h0 => hij ((F.logVal.eq_bot_iff _).mp
    (le_bot_iff.mp (by simpa only [h0,LogVal.map_zero] using ha i j)))
  have e : c.tensor (k.act u) = a • c.tensor ((a⁻¹ • k).act u) := by
    rw [Ker.smul_act]
    exact congrArg c.tensor (funext fun _ => (mul_inv_cancel_left₀ hne _).symm)
  rw [e,F.apply_smul,add_comm]
  exact add_le_add (F.act_le _ (fun i j => F.logVal.ratio_le (ha i j)) _) (h p q)

namespace Triv

variable {F : TF P K}

theorem real_nonneg (h : F.Triv) (t : Ten P K) : 0 ≤ F.real t := by
  by_cases ht : t.NZ
  · rw [← WithBot.coe_le_coe,F.coe_real ht]
    exact h.nonneg ht
  exact (F.real_eq_zero ht).symm.le

theorem real_bound (h : F.Triv) (t : Ten P K) (ht : t.On s) :
    F.real t ≤ F.width s * Real.log (Nat.card t.I) := by
  by_cases hz : t.NZ
  · have := F.entry_bound t ht (x := 0) (fun i => by rw [h]; exact LogVal.trivial_le _)
    rwa [zero_add, ← F.coe_real hz, WithBot.coe_le_coe] at this
  rw [F.real_eq_zero hz]
  exact mul_nonneg (F.width_nonneg s) (log_card_nonneg _)

end Triv
end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
