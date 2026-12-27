module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Put

/-!
# Reading operators in white coordinates

`S.Tints i f M` says `f` is an expression in the white operators
at axis i and ordinary (global) operators, giving matrix M in
white coordinates there. Specifically coordinates white at i
and ordinary at other axes.

This certificate is on one slot, requiring no regularity.
Uniqueness and external compatibility follow on moored slots,
see separate modules. Thus for instance it certifies coherence
with structural operations such as permutations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped Kronecker
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (STw p I))}

/-- Compatibility of an ordinary matrix with a white matrix at i. -/
def Dyed (i : I) (x y : Wrd I) (F : Matrix y.ι x.ι ℤ)
    (M : Matrix y.ι x.ι (Brume p)) : Prop :=
  (S.basis y i).val * (M.map (Brume.red p S.n)).map S.per.incl =
    F.castInt _ * (S.basis x i).val

inductive Tints (i : I) :
    {x y : Wrd I} → (S.slot x ps ⟶ S.slot y ps) → Matrix y.ι x.ι (Brume p) → Prop
  | id {x : Wrd I} : Tints i (𝟙 (S.slot x ps)) 1
  | comp {x y z} {f : S.slot x ps ⟶ S.slot y ps} {g : S.slot y ps ⟶ S.slot z ps} {M N}
      (hf : Tints i f M) (hg : Tints i g N) : Tints i (f ≫ g) (N * M)
  | zero {x y} : Tints i (0 : S.slot x ps ⟶ S.slot y ps) 0
  | add {x y} {f g : S.slot x ps ⟶ S.slot y ps} {M N}
      (hf : Tints i f M) (hg : Tints i g N) : Tints i (f + g) (M + N)
  | neg {x y} {f : S.slot x ps ⟶ S.slot y ps} {M}
      (hf : Tints i f M) : Tints i (-f) (-M)
  | brume {x} {m : S.Moored ps i} {a} :
      Tints i (S.brume x m a) (a • 1)
  | ι {x bg hx} {m : S.Moored ps i} {a} :
      Tints i ((S.white x bg hx m).ι a) (x.put bg _ a)
  | π {x bg hx} {m : S.Moored ps i} {a} :
      Tints i ((S.white x bg hx m).π a) (x.take bg _ a)
  | glob {x y} {f : S.X x ⟶ S.X y} {F M}
      (h : S.Dyed i x y F M)
      (hd : S.DisplayX (Sat.ofNat f) (F.castInt _)) :
      Tints i (QSlot.map ps f) M

namespace Tints

variable {S} {i : I} {x y z : Wrd I} {M N : Matrix y.ι x.ι (Brume p)}
variable {f g : S.slot x ps ⟶ S.slot y ps}

lemma sub (hf : S.Tints i f M) (hg : S.Tints i g N) :
    S.Tints i (f-g) (M-N) := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {α : Type*} (t : Finset α) {f : α → (S.slot x ps ⟶ S.slot y ps)}
    {M : α → Matrix y.ι x.ι (Brume p)}
    (h : ∀ a ∈ t, S.Tints i (f a) (M a)) :
    S.Tints i (∑ a ∈ t, f a) (∑ a ∈ t, M a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert a t ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun _ hp => h _ (Finset.mem_insert_of_mem hp))

lemma nsmul (hf : S.Tints i f M) (n : ℕ) : S.Tints i (n • f) (n • M) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa only [succ_nsmul] using ih.add hf

lemma zsmul (hf : S.Tints i f M) (z : ℤ) : S.Tints i (z • f) (z • M) := by
  cases z with
  | ofNat n => simpa using hf.nsmul n
  | negSucc n => simpa using (hf.nsmul (n+1)).neg

lemma congr (hf : S.Tints i f M) (e : M = N) : S.Tints i f N := e ▸ hf

lemma brume_pre (hf : S.Tints i f M) (m : S.Moored ps i) (a) :
    S.Tints i (S.brume x m a ≫ f) (a • M) :=
  (brume.comp hf).congr (by simp)

lemma brume_post (hf : S.Tints i f M) (m : S.Moored ps i) (a) :
    S.Tints i (f ≫ S.brume y m a) (a • M) :=
  (hf.comp brume).congr (by simp)

lemma eval {w : WOp x y} (hg : w.Single .glob) (hr : w.Ready S)
    {F} (h : S.Dyed i x y F M)
    (ht : w.testMat p S.n 1 = F.castInt _)
    (le : STw.ofTT p w.cost ≤ 0) :
    S.Tints i ((w.eval S ps).relax le).nat M := by
  rw [← ((hg.tuned_glob (g := 1)).heard hr).qslot_eval,
    ← Sat.relax_qslot, Sat.nat_qslot]
  refine glob h ?_
  rw [Sat.ofNat_nat, ← ht]
  exact displayX_iff.mpr ((hg.display_glob hr 1).relax le)

end Tints
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
