module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Germ

/-!
# Root realization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {α β : Type}

theorem Obs.sub_mono {A B : Obs W α} (h : A ≤ B) (f : α → β) :
    A.sub f ≤ B.sub f := fun i _ t => h i t

def System.sub (T : System W α) (f : α → β) : System W β where
  basis := (·.sub f) '' T.basis
  top := ⟨_,T.top,rfl⟩
  directed := by
    rintro _ ⟨_,a,rfl⟩ _ ⟨_,b,rfl⟩
    obtain ⟨_,c,h⟩ := T.directed _ a _ b
    exact ⟨_,⟨_,c,rfl⟩,Obs.sub_mono h f⟩

def System.sat (T : System W α) (x : α → X W) : Prop :=
  ∀ A ∈ T.basis, x ∈ eval A

theorem fee_rename (A B : Obs W α) (f : α → β) (hf : Function.Injective f) :
    fee (A.sub f) (B.sub f) = fee A B := by
  apply fee_pre
  intro i
  exact image_preimage_eq _ (fun x => ⟨Function.extend f x (fun _ => Classical.ofNonempty),
    funext fun _ => hf.extend_apply ..⟩)

/-- Install a feasible system on a node with no parents. -/
theorem install (T : System W α) (ok : ∀ A ∈ T.basis, A.Possible)
    (e : α → ℕ) (he : Function.Injective e) (tag : ℕ) :
    ∃ n : Node W, n.tag = tag ∧ Base {n} ∧
      ctx {n} = (T.sub (fun i => (n,e i))).basis := by
  let L : Label W := ⟨∅, T.sub (Sum.inr ∘ e)⟩
  let n := Node.make L tag true (fun i => i.prop.elim)
  have rr : Ready {n} n := fun i => i.prop.elim
  refine ⟨n,rfl,fun m h => (mem_singleton_iff.mp h).symm ▸ rr,?_⟩
  have a : n ∈ active := by
    apply activate rfl
    rintro _ ⟨A,h,rfl⟩
    apply need_top.next
    apply fee_zero'
    filter_upwards [ok _ h] with i hi
    intro x _
    obtain ⟨y,hy⟩ := hi
    apply Obs.mem_left.mpr
    refine ⟨Function.extend e y (fun _ => Classical.ofNonempty),?_⟩
    change Function.extend e y (fun _ => Classical.ofNonempty) ∘ e ∈ A.test i
    convert hy using 2
    exact funext fun _ => he.extend_apply ..
  apply Subset.antisymm
  · rintro _ ⟨m,hm,_,B,h,rfl⟩
    rw [mem_singleton_iff] at hm
    subst m
    obtain ⟨_,h,rfl⟩ := h
    exact ⟨_,h,rfl⟩
  · rintro _ ⟨_,h,rfl⟩
    exact ⟨n,rfl,a,_,⟨_,h,rfl⟩,rfl⟩

theorem generic [Countable α] (T : System W α) (ok : ∀ A ∈ T.basis, A.Possible) :
    ∃ x : α → X W, ∀ B, x ∈ eval B ↔ Need T.basis B := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat α
  obtain ⟨n,_,base,eq⟩ := install T ok e he 0
  let f (i : α) : Var W := (n,e i)
  have ie : Function.Injective f := fun _ _ h => he (congrArg Prod.snd h)
  change ctx {n} = (T.sub f).basis at eq
  refine ⟨var ∘ f,fun B => ?_⟩
  rw [eval_inst]
  have on : On (B.sub f).test (vars {n}) := by
    intro i x y h
    change x ∘ f ∈ B.test i → y ∘ f ∈ B.test i
    rw [show x ∘ f = y ∘ f from funext fun _ => h (show _ ∈ _ from rfl)]
    exact id
  rw [Need,marginal base on,eq]
  change Need _ _ ↔ _
  constructor
  · intro h
    refine le_zero_iff.mp (le_trans ?_ h.le)
    refine le_iInf₂ (fun A a => ?_)
    obtain ⟨_,⟨C,hc,rfl⟩,le⟩ := (T.sub f).refine a
    exact le_trans ((Conj.gen hc).bound _)
      ((fee_rename C B f ie).symm.trans_le (fee_mono _ le))
  · exact need_sub f (fun _ t => (Conj.gen (show _ ∈ (T.sub f).basis from ⟨_,t,rfl⟩)).need)

theorem entailed [Countable α] (T : System W α) (B : Obs W α) :
    (∀ x, T.sat x → x ∈ eval B) ↔ Need T.basis B := by
  refine ⟨fun h => ?_,fun t _ sat => eval_need sat t⟩
  by_cases ok : ∀ A ∈ T.basis, A.Possible
  · obtain ⟨x,hx⟩ := generic T ok
    exact (hx B).mp (h _ (fun _ t => (hx _).mpr (Conj.gen t).need))
  · obtain ⟨A,a,bad⟩ := not_forall₂.mp ok
    refine (Conj.gen a).need.next (fee_zero' ?_)
    exact (Ultrafilter.eventually_not.mpr bad).mono (fun _ h _ hx => (h ⟨_,hx⟩).elim)

/-- A node exists. -/
instance : Nonempty (Node W) :=
  ⟨.make ⟨∅,.generate ∅⟩ 0 false (fun i => i.prop.elim)⟩

instance : Nonempty (X W) := ⟨var Classical.ofNonempty⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
