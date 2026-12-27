module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpAxes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! # Fees and cuts under axis extension; further lemmas on costs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat LegTwist

variable {I J : Type} {x y : Wrd I}

namespace WKey

variable (k : WKey I)

/-- Under an embedding, key cuts use passive extension. -/
lemma cuts_reaxis (σ : I ↪ J) :
    (k.reaxis σ).cuts = k.cuts.map (TMap.ofHom (extendHom σ)).cut := by
  cases k <;> simp [Subtype.ext_iff]

lemma scuts_reaxis (σ : I ↪ J) (p : Nat.Primes) :
    (k.reaxis σ).scuts p = (k.scuts p).map (TMap.ofHom (extendHom σ)).cut := by
  cases k <;> simp [Subtype.ext_iff]

lemma live_cuts : ∀ c ∈ k.cuts, c.val.live 0 ⊆ k.axes := by
  cases k with
  | glob => simp
  | edge => simp; exact live_pair ..
  | pin => simp; exact live_unary ..

lemma live_scuts (p : Nat.Primes) :
    ∀ c ∈ k.scuts p, c.val.live 0 ⊆ k.axes := by
  cases k with
  | glob => simp
  | edge => simp; exact live_pair ..
  | pin => simp; exact live_unary ..

end WKey

lemma wCost_reaxis (l : List (I × Pole × Leg)) (σ : I ↪ J) :
    wCost (l.map (Prod.map σ id)) = (wCost l).extend σ := by
  induction l <;> simp_all [wEntry]

lemma live_wCost (l : List (I × Pole × Leg)) {s : Set I} (h : ∀ c ∈ l, c.1 ∈ s) :
    (wCost l).live 0 ⊆ s := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.forall_mem_cons] at h
    rw [wCost_cons, wEntry]
    have hc : ({c.1} : Set I) ⊆ s := Set.singleton_subset_iff.mpr h.1
    exact (live_add ..).trans (Set.union_subset
      ((live_add ..).trans (Set.union_subset ((live_unary ..).trans hc)
        ((live_oneLeg ..).trans hc))) (ih h.2))

@[simp] lemma seam_wCost (l : List (I × Pole × Leg)) :
    (wCost l).twist.seam = 0 := by
  induction l <;> simp_all [wEntry]

lemma twist_wCost_nonneg (l : List (I × Pole × Leg)) (h : ∀ c ∈ l, 0 ≤ c.2.1) :
    0 ≤ (wCost l).twist := by
  induction l with
  | nil => exact le_rfl
  | cons c l ih =>
    rw [List.forall_mem_cons] at h
    rw [wCost_cons, wEntry]
    simp only [twist_add, twist_unary, twist_oneLeg, add_zero]
    exact add_nonneg (map_nonneg (Twist.unaryHom _) h.1) (ih h.2)

lemma isPin_wCost (l : List (I × Pole × Leg)) (h : ∀ c ∈ l, c.2.1.IsPin) (i : I) :
    ((wCost l).twist.pole i).IsPin := by
  classical
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.forall_mem_cons] at h
    rw [wCost_cons, wEntry]
    simp only [twist_add, twist_unary, twist_oneLeg, add_zero]
    refine Pole.IsPin.add ?_ (ih h.2)
    by_cases hi : i = c.1
    · subst i; simpa using h.1
    · simp [hi]

namespace WAtom

lemma cost_reaxis (a : WAtom x y) (σ : I ↪ J) :
    (a.reaxis σ).cost = a.cost.extend σ :=
  wCost_reaxis ..

lemma live_cost (a : WAtom x y) : a.cost.live 0 ⊆ a.axes :=
  live_wCost _ a.fee_mem

@[simp] lemma seam_cost (a : WAtom x y) : a.cost.twist.seam = 0 :=
  seam_wCost _

lemma WF.twist_nonneg {a : WAtom x y} (ha : a.WF) : 0 ≤ a.cost.twist :=
  twist_wCost_nonneg _ fun c hc => (ha.2 c hc).1

lemma WF.isPin {a : WAtom x y} (ha : a.WF) (i : I) : (a.cost.twist.pole i).IsPin :=
  isPin_wCost _ (fun c hc => (ha.2 c hc).2) i

end WAtom

namespace WOp

variable (f : WOp x y)

lemma cuts_reaxis (σ : I ↪ J) :
    (f.reaxis σ).cuts = f.cuts.map (TMap.ofHom (extendHom σ)).cut := by
  induction f <;> simp_all [WKey.cuts_reaxis]

lemma scuts_reaxis (σ : I ↪ J) (p : Nat.Primes) :
    (f.reaxis σ).scuts p = (f.scuts p).map (TMap.ofHom (extendHom σ)).cut := by
  induction f <;> simp_all [WKey.scuts_reaxis]

lemma cost_reaxis (σ : I ↪ J) :
    (f.reaxis σ).cost = f.cost.extend σ := by
  simp [cost_eq, wCost_reaxis]

lemma live_cuts : ∀ c ∈ f.cuts, c.val.live 0 ⊆ f.axes := by
  intro c hc
  obtain ⟨k,hk,hc⟩ := List.mem_flatMap.mp hc
  exact (k.live_cuts c hc).trans (f.key_subset k hk)

lemma live_scuts (p : Nat.Primes) : ∀ c ∈ f.scuts p, c.val.live 0 ⊆ f.axes := by
  intro c hc
  obtain ⟨k,hk,hc⟩ := List.mem_flatMap.mp hc
  exact (k.live_scuts p c hc).trans (f.key_subset k hk)

lemma live_cost : f.cost.live 0 ⊆ f.axes := by
  rw [cost_eq]
  exact live_wCost _ f.fee_mem

@[simp] lemma seam_cost : f.cost.twist.seam = 0 := by simp [cost_eq]

variable {f}

lemma WF.keys (hf : f.WF) : ∀ k ∈ f.keys, k.WF := by
  rw [← all_keys]
  exact All.imp hf fun _ ha => ha.1

lemma WF.fee (hf : f.WF) : ∀ c ∈ f.fee, 0 ≤ c.2.1 ∧ c.2.1.IsPin := by
  rw [← all_fee]
  exact All.imp hf fun _ ha => ha.2

lemma WF.twist_nonneg (hf : f.WF) : 0 ≤ f.cost.twist := by
  rw [cost_eq]
  exact twist_wCost_nonneg _ fun c hc => (hf.fee c hc).1

lemma WF.isPin (hf : f.WF) (i : I) : (f.cost.twist.pole i).IsPin := by
  rw [cost_eq]
  exact isPin_wCost _ (fun c hc => (hf.fee c hc).2) i

end WOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
