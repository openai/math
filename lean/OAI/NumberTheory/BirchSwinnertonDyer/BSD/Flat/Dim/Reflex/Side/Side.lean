module
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Pi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BN.Bitonic
import Mathlib.Data.Fintype.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
Semantic universality lemma for the "side" circuit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Side

variable {m : ℕ} {I : Type}

@[expose] public def walk [Add I] (d : Fin m → I)
    (sw : Fin m → I → Bool) (x : I → Bool) (k : Fin (m+1)) : I → Bool :=
  Fin.induction x (fun t y i ↦ y (if sw t i then i + d t else i)) k

@[simp] public lemma walk_zero [Add I] (d : Fin m → I) (sw x) : walk d sw x 0 = x := by
  simp [walk]

public lemma walk_succ [Add I] (d : Fin m → I) (sw x) (t : Fin m) :
    walk d sw x t.succ = fun i ↦ walk d sw x t.castSucc (if sw t i then i + d t else i) := by
  simp [walk]

@[expose] public def Reaches [Add I] (d : Fin m → I) : Prop :=
  ∀ p : I ≃ I, ∃ sw, ∀ x i, walk d sw x (Fin.last m) i = x (p i)

open BN


public theorem reaches (n : ℕ) (I : Type) [AddCommGroup I] [Fintype I]
    (card : Fintype.card I = 2^n) (bin : ∀ i : I, i+i=0) :
    ∃ m ≤ n^2, ∃ d : Fin m → I, Reaches d := by
  classical
  obtain ⟨l,r,len,xor,sort⟩ := exists_sorter_xor n I card bin
  choose d hd using fun t : Fin l.length ↦ xor l[t] (List.getElem_mem ..)
  refine ⟨_,len,d,?_⟩
  intro p
  let e := p.symm.trans r
  obtain ⟨q,hq⟩ := run_perm l e
  let z := r.symm.trans (q.trans e)
  have hz : Monotone z := by
    intro i j hij
    change e (q _) ≤ e (q _)
    rw [← hq, ← hq]
    exact sort e _ _ (by simpa using hij)
  have hz' : ⇑z = id :=
    ((hz.strictMono_of_injective z.injective).range_inj_of_wellFoundedLT
      strictMono_id).mp (by simp)
  have fin (i) : run l e i = r i := by
    rw [hq]
    simpa [z] using congrFun hz' (r i)
  let val (t : ℕ) := run (l.take t) e
  let sw (t : Fin l.length) (i : I) :=
    decide (l[t].route (val t) i ≠ i)
  have step (t : Fin l.length) i : val (t.1+1) i =
      val t (if sw t i then i + d t else i) := by
    simp only [val,List.take_succ_eq_append_getElem t.2, run_append, run_cons, run_nil]
    rw [Stage.run_apply]
    congr 1
    simp only [sw, decide_eq_true_eq]
    split
    · rename_i h
      unfold Stage.route at *
      grind
    · grind

  refine ⟨sw, fun x i ↦ ?_⟩
  have all (k : Fin (l.length+1)) (j : I) :
      walk d sw x k j = x (e.symm (val k j)) := by
    induction k using Fin.induction generalizing j with
    | zero => simp [val]
    | succ t ih =>
      simp only [walk_succ, ih, Fin.val_castSucc, Fin.val_succ, step]
  simp [all,val,fin]
  simp [e]

lemma cycle_aux (n : ℕ) (x : Fin n → Bool) (h : ∀ i, x (finRotate n i) = x i) (i j) :
    x i = x j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have c (k) : x k = x 0 := by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have rot : finRotate _ k.castSucc = k.succ := finRotate_of_lt k.2
        rw [← rot, h, ih]
    exact (c i).trans (c j).symm

variable {V : Type}

lemma cycle [Fintype I] (f : I → V) :
    ∃ p : I ≃ I, ∀ x : I → Bool, (∀ i, x (p i) = x i) ↔
      (∀ i j, f i = f j → x i = x j) := by
  classical
  let e (v) := Fintype.equivFin {i // f i = v}
  let c := (Equiv.sigmaCongrRight fun v ↦ (e v).symm).trans (Equiv.sigmaFiberEquiv f)
  let p := c.symm.trans ((Equiv.sigmaCongrRight fun _ ↦ finRotate _).trans c)
  have fc (v) i : f (c ⟨v,i⟩) = v := ((e v).symm i).2

  have pc (v) i : p (c ⟨v,i⟩) = c ⟨v,finRotate _ i⟩ := by simp [p]
  refine ⟨p, fun x ↦ ⟨?_,?_⟩⟩
  · intro h i j hij
    obtain ⟨⟨v,i⟩,rfl⟩ := c.surjective i
    obtain ⟨⟨w,j⟩,rfl⟩ := c.surjective j
    rw [fc,fc] at hij
    subst w
    exact cycle_aux _ (fun k ↦ x (c ⟨v,k⟩)) (fun k ↦ by rw [← pc, h]) i j
  · intro h i
    obtain ⟨⟨v,i⟩,rfl⟩ := c.surjective i
    apply h
    rw [pc,fc,fc]


open Function
open scoped Classical

variable {P T Key : Type} {J : Type}

/-- Universal programmable tensor kernel. P pins, T test sites, I permutation positions,
J test ports. Program = switches and Keys (test tables). -/
@[expose] public def eval
    [Add I] [Fintype I] [Fintype T]
    (d : Fin m → I) (pin : P → I) (slot : T → J → I)
    (test : Key → (J → Bool) → ℚ)
    (sw : Fin m → I → Bool) (key : T → Key) (bits : P → Bool) : ℚ :=
  ∑ x : I → Bool, if walk d sw x (Fin.last m) = x ∧ x ∘ pin = bits then
    ∏ t : T, test (key t) (x ∘ slot t) else 0

/-- Simulates tensors on smaller index sets V vars, S tests. -/
public theorem universal
    {S : Type} [Add I] [Fintype I] [Fintype V] [Nonempty V] [Fintype S] [Fintype T]
    {d : Fin m → I} (hd : Reaches d)
    {pin : P → I} {slot : T → J → I} {seat : V → I}
    (ha : Injective (Sum.elim pin (Sum.elim (uncurry slot) seat)))
    {test : Key → (J → Bool) → ℚ} (neutral : ∃ k, ∀ x, test k x = 1)
    {e : S → T} (he : Injective e)
    (obs : P → V) (refs : S → J → V) (rules : S → Key) :
    ∃ sw key, ∀ bits, eval d pin slot test sw key bits =
      ∑ x : V → Bool, if x ∘ obs = bits then
        ∏ s : S, test (rules s) (x ∘ refs s) else 0 := by

  obtain ⟨k0, h0⟩ := neutral
  let key := extend e rules (fun _ ↦ k0)
  let v0 : V := Classical.ofNonempty
  let f := extend (Sum.elim pin (Sum.elim (uncurry slot) seat))
    (Sum.elim obs (Sum.elim (uncurry (extend e refs (fun _ _ ↦ v0))) id)) (fun _ ↦ v0)
  have seat_eq (v) : f (seat v) = v := ha.extend_apply _ _ (.inr (.inr v))
  have pin_eq : f ∘ pin = obs := funext fun u ↦ show f _ = _ from ha.extend_apply _ _ (.inl u)
  have slot_eq (s) : f ∘ slot (e s) = refs s := by
    funext j
    change f _ = _
    calc
      _ = extend e refs (fun _ _ ↦ v0) (e s) j := ha.extend_apply _ _ (.inr (.inl (e s,j)))
      _ = _ := by rw [he.extend_apply]
  obtain ⟨p,hp⟩ := cycle f
  obtain ⟨sw,hw⟩ := hd p
  have ok (x) : walk d sw x (Fin.last m) = x ↔ (∀ i j, f i = f j → x i = x j) := by
    rw [funext_iff, ← hp]; simp only [hw]
  refine ⟨sw,key, fun bits ↦ Eq.symm ?_⟩
  unfold eval
  apply Fintype.sum_of_injective (fun x ↦ x ∘ f)
  · intro x y h
    funext v
    simpa [seat_eq] using congrFun h (seat v)
  · intro x hx
    rw [_root_.ite_eq_right]
    intro h
    apply hx
    exact ⟨x ∘ seat, funext fun i ↦ (ok _).mp h.1 _ _ (seat_eq _)⟩

  · intro x
    have yes := (ok (x ∘ f)).mpr fun _ _ ↦ congrArg x
    simp only [yes, true_and, comp_assoc, pin_eq]
    congr 1
    apply Fintype.prod_of_injective _ he
    · intro t ht
      rw [show key t = k0 from extend_apply' _ _ _ ht, h0]
    · intro s
      rw [show key (e s) = _ from he.extend_apply _ _ _, slot_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Side
