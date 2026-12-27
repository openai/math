module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.BlockOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.BlockKernel
public import Mathlib.SetTheory.Cardinal.NatCard

/-! Histogram decomposition and binary power corollary. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable {n : ℕ}

/-- Histogram with each coordinate bounded. -/
def hist (x : Fin n → L) (l : L) : Fin (n+1) :=
  ⟨Nat.card {i // x i = l}, Nat.lt_succ_of_le <|
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_fin n).le⟩

def histSort (x : Fin n → L) (m : L → Fin (n+1)) (hm : hist x = m) :
    (Σ l, Fin (m l)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun l =>
    (Finite.equivFinOfCardEq (congrArg Fin.val (congrFun hm l))).symm)).trans
      (Equiv.sigmaFiberEquiv x)

theorem histSort_ok (x : Fin n → L) (m : L → Fin (n+1)) (hm : hist x = m)
    (l i) : x (histSort x m hm ⟨l,i⟩) = l :=
  ((Finite.equivFinOfCardEq (α := {i // x i = l}) _).symm i).property

theorem hist_sum (x : Fin n → L) [Fintype L] : ∑ l, (hist x l : ℕ) = n := by
  simpa [Nat.card_sigma] using Nat.card_congr (histSort x _ rfl)

namespace Ten

def Iso.ofEq {t u : Ten P K} (h : t = u) : Iso t u := h ▸ Iso.refl t

def Iso.piCongr [CommMonoid K] [Finite L] [Finite M] (t : L → Ten P K) (u : M → Ten P K)
    (e : M ≃ L) (h : ∀ m, t (e m) = u m) :
    Iso (Ten.pi t) (Ten.pi u) :=
  (piReindex t e).trans (.ofEq (congrArg _ (funext h)))

/-- Sort a word product by histogram. -/
def Iso.histogram [CommMonoid K] [Finite L] (t : L → Ten P K)
    (x : Fin n → L) (m : L → Fin (n+1)) (hm : hist x = m) :
    Iso (Ten.pi fun i => t (x i)) (Ten.pi fun l => t l ^ (m l : ℕ)) :=
  let v := fun j : Σ l, Fin (m l) => t j.1
  (piCongr _ v (histSort x m hm) (by rintro ⟨l,i⟩; exact congrArg _ (histSort_ok ..))).trans
    (piSigma v)

abbrev WordsOf (m : L → Fin (n+1)) := {x : Fin n → L // hist x = m}

/-- Power of a stack presented as stack over words, grouped by histogram. -/
theorem IsStack.histogram [CommMonoidWithZero K] [Finite L]
    {t : L → Ten P K} {s} {u} (hu : IsStack s t u) (n : ℕ) :
    IsStack s (fun x : Σ m : L → Fin (n+1), WordsOf m =>
      Ten.pi fun l => t l ^ (x.1 l : ℕ)) (u^n) :=
  ((hu.pow n).equiv (Equiv.sigmaFiberEquiv hist)).ofIso
    fun x => .histogram t x.2.1 x.1 x.2.2

def Iso.piBool [CommMonoid K] (t : Bool → Ten P K) :
    Iso (Ten.pi t) (t true * t false) :=
  let e : Unit ⊕ Unit ≃ Bool :=
    (Equiv.sumComm ..).trans Equiv.boolEquivPUnitSumPUnit.symm
  (piReindex t e).trans ((piSum _).trans (mul (piUnique _) (piUnique _)))

def Iso.histBin [CommMonoid K] (t : Bool → Ten P K)
    (x : Fin n → Bool) (j : Fin (n+1)) (hj : hist x true = j) :
    Iso (Ten.pi fun i => t (x i)) (t true ^ (j : ℕ) * t false ^ (n-j)) :=
  have h : (hist x false : ℕ) = n-j := by
    have := hist_sum x
    rw [Fintype.sum_bool,hj] at this
    omega
  (histogram t x _ rfl).trans ((piBool _).trans (.ofEq (by rw [hj,h])))

abbrev BinWord (j : Fin (n+1)) := {x : Fin n → Bool // hist x true = j}

abbrev BinWords (n : ℕ) := Σ j : Fin (n+1), BinWord j

theorem isStack_add_pow [CommMonoidWithZero K] [Finite P] [Nonempty P]
    (t u : Ten P K) (n : ℕ) :
    IsStack (full P) (fun x : BinWords n => t^(x.1 : ℕ) * u^(n-x.1)) ((t+u)^n) :=
  (((isStack_add t u).pow n).equiv (Equiv.sigmaFiberEquiv fun x => hist x true)).ofIso
    fun x => Iso.histBin (fun i => cond i t u) x.2.1 x.1 x.2.2

end Ten

namespace Box.Blocks

variable {s : Finset P} {A : L → Type} {b : (Σ l, A l) → Box P} {c : Box P}
variable (B : Blocks s b c)

def fiber (l) : Blocks s (fun x => b ⟨l,x⟩) c :=
  B.reindex _ sigma_mk_injective

theorem stack_sum_fiber [AddCommMonoid K] [Finite L] [∀ l, Finite (A l)]
    (u : ∀ x, (b x).I → K) :
    B.stack u = ∑ᶠ l, (B.fiber l).stack (fun a => u ⟨l,a⟩) := by
  let := Fintype.ofFinite L
  let : ∀ l, Fintype (A l) := fun _ => Fintype.ofFinite _
  simp only [stack_sum,finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma _

end Box.Blocks

namespace Box.Blocks

variable {s : Finset P} {b : L → Box P} {c : Box P} (B : Blocks s b c)

theorem stack_reindex [Zero K] (f : M → L) (hf : Function.Injective f)
    (u : ∀ l, (b l).I → K) (h : ∀ l ∉ Set.range f, u l = 0) :
    B.stack u = (B.reindex f hf).stack (fun m => u (f m)) := by
  apply eq_stack
  · exact fun _ _ => B.stack_apply ..
  intro j hj
  by_cases hn : j ∈ Set.range B.index
  · obtain ⟨⟨l,i⟩,rfl⟩ := hn
    have hl : l ∉ Set.range f := by
      rintro ⟨m,rfl⟩
      exact hj ⟨⟨m,i⟩,rfl⟩
    exact (B.stack_apply ..).trans (congrFun (h l hl) i)
  exact B.stack_of_not_mem _ hn

theorem exists_ker_reindex [Field K] [Finite L] (f : M → L) (hf : Function.Injective f)
    (G : Gate K) :
    ∃ k : Ker c c K, k.In G ∧ ∀ u, k.act (B.stack u) =
      (B.reindex f hf).stack (fun m => u (f m)) := by
  classical
  let k := fun l => if l ∈ Set.range f then Ker.id (b l) K else 0
  obtain ⟨g,hg,h⟩ := B.exists_ker_stack_stack B G k (by
    intro l; unfold k; split
    · exact Ker.In.id G _
    · exact Ker.In.zero)
  refine ⟨g,hg,fun u => ?_⟩
  rw [h,B.stack_reindex f hf]
  · refine congrArg _ (funext fun m => ?_)
    rw [show k (f m) = _ from _root_.ite_eq_left (Set.mem_range_self m),Ker.act_id]
  · intro l hl
    simp only [k,_root_.ite_eq_right hl,Ker.zero_act]

end Box.Blocks

namespace Ten.IsStack

variable [Field K] {s : Finset P} [Finite L] {t : L → Ten P K} {u w : Ten P K}

theorem exists_substack (hu : IsStack s t u) (G : Gate K)
    (f : M → L) (hf : Function.Injective f) :
    ∃ k : Ker u.toBox u.toBox K, k.In G ∧
      IsStack s (fun m => t (f m)) (u.toBox.tensor (k.act u.val)) := by
  obtain ⟨B,e⟩ := hu
  obtain ⟨k,hk,h⟩ := B.exists_ker_reindex f hf G
  refine ⟨k,hk,B.reindex f hf,?_⟩
  change k.act u.val = _
  rw [e,h]

theorem mono_of_injection {v : M → Ten P K}
    (hw : IsStack s v w) (hu : IsStack s t u)
    (f : M → L) (hf : Function.Injective f) (h : ∀ m, v m ≤ t (f m)) : w ≤ u := by
  have : Finite M := Finite.of_injective _ hf
  obtain ⟨k,_,hk⟩ := hu.exists_substack ⊤ f hf
  exact (hw.mono hk h).trans ⟨k,rfl⟩

/-- Sum of gated restrictions according to a partition of blocks. -/
theorem partition {A : L → Type} [∀ l, Finite (A l)]
    {t : (Σ l, A l) → Ten P K} (hu : IsStack s t u) (G : Gate K) :
    ∃ k : L → Ker u.toBox u.toBox K, (∀ l, (k l).In G) ∧
      (∀ l, IsStack s (fun a => t ⟨l,a⟩)
        (u.toBox.tensor ((k l).act u.val))) ∧
      u.val = ∑ᶠ l, (k l).act u.val := by
  obtain ⟨B,e⟩ := hu
  choose k hk ek using (fun l : L => B.exists_ker_reindex (Sigma.mk l) sigma_mk_injective G)
  refine ⟨k,hk,fun l => ⟨B.fiber l,?_⟩,?_⟩
  · change (k l).act u.val = _
    rw [e]
    exact ek l _
  · rw [e]
    exact (B.stack_sum_fiber _).trans (finsum_congr fun l => (ek l (fun i => (t i).val)).symm)

end Ten.IsStack

/-- A direct sum of `L` copies of `t` is represented on the product
with the `L` diagonal. -/
theorem Ten.isStack_repeat [CommMonoidWithZero K]
    {s : Finset P} (hs : s.Nonempty) (t : Ten P K) (ht : t.On s)
    (L : Type) [Finite L] :
    IsStack s (fun _ : L => t) (t * diag K s L) :=
  ((isStack_diag K hs L).mul_left ht).ofIso fun _ => .mulOne t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
