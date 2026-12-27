module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display

/-!
# Matrix tests, with support

`S.Shows K f M` certifies a slot operation `f` with matrix function `M`
using tests with keys from `K`. If the slot has suitable geometry (for
instance, the single edge slot, with `K` allowing that edge and global
operations), this is an accurate certificate: it detects equations by
matrix tests on label tuples present in that geometry.

`S.Accurate K ps T` states this conclusion with a specified test region
`T`; to prove it we can use tune-and-certify on a common sufficiently
fine splitting, since supports in `Shows` are finite.

Crucially we also require extension to other slots where the support
is heard. This lets us increase pin durations while checking the equations;
it also facilitates working on further quotients that need not be regular.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {x y z : Wrd I} {ps qs : List (Cut (STw p I))} {d e : STw p I}
variable {S : Sense R p I} {K K' : WKey I → Prop}

abbrev TestMatrix (S : Sense R p I) (x y : Wrd I) :=
  Matrix y.ι x.ι (ZMod (p.val ^ S.n))

abbrev TestMat (S : Sense R p I) (x y : Wrd I) :=
  (I → GQ) → S.TestMatrix x y

structure Print (S : Sense R p I) (M : S.TestMat x y) (d : STw p I) where
  support : List (WArrow I)
  family (ps : List (Cut (STw p I))) : Sat (S.slot x ps) (S.slot y ps) d
  descend {ps qs : List (Cut (STw p I))} (h : S.Restr ps qs) (hs : ∀ a ∈ support, a.op.Heard S ps) :
    (family ps).descend (h x) (h y) = family qs
  display {ps : List (Cut (STw p I))} {g} (hs : ∀ a ∈ support, a.op.Heard S ps)
    (ht : ∀ a ∈ support, a.op.Tuned S ps g) : S.Display (family ps) (M g)

/-- A finite support using keys in K, heard on ps, along with a compatible
family of arrows (specializing to `f`) displaying the matrices whenever
the support is tuned. We allow the trivial arrow and matrix as well, even
at costs which would not admit a display. -/
def Shows (S : Sense R p I) (K : WKey I → Prop)
    (f : Sat (S.slot x ps) (S.slot y ps) d) (M : S.TestMat x y) : Prop :=
  (f = 0 ∧ M = 0) ∨
  ∃ w : S.Print M d, w.family ps = f ∧
    (∀ a ∈ w.support, a.op.Heard S ps) ∧
    (∀ a ∈ w.support, ∀ k ∈ a.op.keys, K k)

def Accurate (S : Sense R p I) (K : WKey I → Prop) (ps : List (Cut (STw p I)))
    (T : (I → GQ) → Prop) : Prop :=
  ∀ ⦃x y d⦄ ⦃f : Sat (S.slot x ps) (S.slot y ps) d⦄ ⦃M : S.TestMat x y⦄,
    S.Shows K f M → (∀ g, T g → M g = 0) → f = 0

variable {f f' : Sat (S.slot x ps) (S.slot y ps) d}
variable {M M' : S.TestMat x y}

namespace Shows

lemma zero : S.Shows K (0 : Sat (S.slot x ps) (S.slot y ps) d) 0 :=
  .inl ⟨rfl,rfl⟩

lemma eval {a : WOp x y} (ha : a.Heard S ps) (hk : ∀ k ∈ a.keys, K k) :
    S.Shows K (a.eval S ps) (a.testMat p S.n) :=
  .inr ⟨{
    support := [a.box]
    family := a.eval S
    descend h hs := (hs a.box (by simp)).descend h
    display _ ht := (ht a.box (by simp)).display ha.ready
  },rfl,by simp; exact ha,by simp; exact hk⟩

lemma id : S.Shows K (Sat.id (S.slot x ps)) 1 :=
  .inr ⟨{
    support := []
    family _ := Sat.id _
    descend _ _ := Sat.descend_id _
    display _ _ := Display.id
  },rfl,by simp,by simp⟩

lemma mono (hf : S.Shows K f M) (he : ∀ k, K k → K' k) :
    S.Shows K' f M :=
  hf.imp_right fun ⟨w,h,hs,hk⟩ => ⟨w,h,hs,fun a ha k km => he k (hk a ha k km)⟩

lemma descend (hf : S.Shows K f M) (h : S.Restr ps qs) :
    S.Shows K (f.descend (h x) (h y)) M := by
  rcases hf with ⟨rfl,rfl⟩|⟨w,rfl,hs,hk⟩
  · rw [Sat.descend_zero]; exact zero
  · exact .inr ⟨w,(w.descend h hs).symm,fun a ha => (hs a ha).res h,hk⟩

lemma relax (hf : S.Shows K f M) (he : d ≤ e) :
    S.Shows K (f.relax he) M := by
  rcases hf with ⟨rfl,rfl⟩|⟨w,rfl,hs,hk⟩
  · exact zero
  · exact .inr ⟨{
      support := w.support
      family ps := (w.family ps).relax he
      descend h hs := by rw [Sat.descend_relax, w.descend h hs]
      display hs ht := (w.display hs ht).relax he
    },rfl,hs,hk⟩

private lemma chain {α : Type*} {s t : List α} {P : α → Prop} :
    (∀ a ∈ s ++ t, P a) ↔ (∀ a ∈ s, P a) ∧ (∀ a ∈ t, P a) := by
  simp [or_imp,forall_and]

lemma add (hf : S.Shows K f M) (hf' : S.Shows K f' M') :
    S.Shows K (f + f') (M + M') := by
  rcases hf with ⟨rfl,rfl⟩|hf
  · simpa
  rcases hf' with ⟨rfl,rfl⟩|hf'
  · rw [add_zero, add_zero]; exact .inr hf
  obtain ⟨u,rfl,s,k⟩ := hf
  obtain ⟨v,rfl,s',k'⟩ := hf'
  exact .inr ⟨{
    support := u.support ++ v.support
    family ps := u.family ps + v.family ps
    descend h hs := by
      obtain ⟨hu,hv⟩ := chain.mp hs
      rw [Sat.descend_add, u.descend h hu, v.descend h hv]
    display hs ht := by
      obtain ⟨hu,hv⟩ := chain.mp hs
      obtain ⟨tu,tv⟩ := chain.mp ht
      exact (u.display hu tu).add (v.display hv tv)
  },rfl,chain.mpr ⟨s,s'⟩,chain.mpr ⟨k,k'⟩⟩

lemma zsmul (hf : S.Shows K f M) (z : ℤ) :
    S.Shows K (z • f) (z • M) := by
  rcases hf with ⟨rfl,rfl⟩|⟨w,rfl,s,k⟩
  · rw [smul_zero, smul_zero]; exact zero
  · exact .inr ⟨{
      support := w.support
      family ps := z • w.family ps
      descend h hs := by rw [Sat.descend_zsmul, w.descend h hs]
      display hs ht := (w.display hs ht).zsmul z
    },rfl,s,k⟩

lemma comp {f' : Sat (S.slot y ps) (S.slot z ps) e} {N : S.TestMat y z}
    (hf : S.Shows K f M) (hf' : S.Shows K f' N) :
    S.Shows K (f.comp f') (fun g => N g * M g) := by
  rcases hf with ⟨rfl,rfl⟩|⟨u,rfl,s,k⟩
  · left; exact ⟨Sat.zero_comp _, funext fun _ => Matrix.mul_zero _⟩
  rcases hf' with ⟨rfl,rfl⟩|⟨v,rfl,s',k'⟩
  · left; exact ⟨Sat.comp_zero _, funext fun _ => Matrix.zero_mul _⟩
  exact .inr ⟨{
    support := u.support ++ v.support
    family ps := (u.family ps).comp (v.family ps)
    descend h hs := by
      obtain ⟨hu,hv⟩ := chain.mp hs
      rw [Sat.descend_comp _ _ _ (h y), u.descend h hu, v.descend h hv]
    display hs ht := by
      obtain ⟨hu,hv⟩ := chain.mp hs
      obtain ⟨tu,tv⟩ := chain.mp ht
      exact (u.display hu tu).comp (v.display hv tv)
  },rfl,chain.mpr ⟨s,s'⟩,chain.mpr ⟨k,k'⟩⟩

lemma nsmul (hf : S.Shows K f M) (n : ℕ) : S.Shows K (n • f) (n • M) := by
  simpa using hf.zsmul n

lemma neg (hf : S.Shows K f M) : S.Shows K (-f) (-M) := by
  simpa using hf.zsmul (-1)

lemma sub (hf : S.Shows K f M) (hf' : S.Shows K f' M') :
    S.Shows K (f - f') (M - M') := by simpa [sub_eq_add_neg] using hf.add hf'.neg

lemma sum {α : Type*} (s : Finset α)
    {f : α → Sat (S.slot x ps) (S.slot y ps) d} {M : α → S.TestMat x y}
    (h : ∀ i ∈ s, S.Shows K (f i) (M i)) :
    S.Shows K (∑ i ∈ s, f i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Shows

namespace Accurate

variable {T T' : (I → GQ) → Prop}

lemma zero (acc : S.Accurate K ps T) (hf : S.Shows K f M) (h : ∀ g, T g → M g = 0) :
    f = 0 := acc hf h

lemma eq (acc : S.Accurate K ps T) (hf : S.Shows K f M) (hf' : S.Shows K f' M')
    (h : ∀ g, T g → M g = M' g) :
    f = f' :=
  sub_eq_zero.mp (acc (hf.sub hf') (fun g hg => sub_eq_zero.mpr (h g hg)))

lemma mono (acc : S.Accurate K ps T) (hk : ∀ k, K' k → K k) (ht : ∀ g, T g → T' g) :
    S.Accurate K' ps T' :=
  fun _ _ _ _ _ hf h => acc (hf.mono hk) fun g hg => h g (ht g hg)

lemma restrict (acc : S.Accurate K ps T) (hl : ∀ k, K k → S.Listens ps k)
    (h : S.Restr ps qs) :
    S.Accurate K qs T := by
  rintro x y d f M (⟨rfl,_⟩|⟨w,rfl,hs,hk⟩) hm
  · rfl
  have hs' (a) (ha : a ∈ w.support) : a.op.Heard S ps :=
    ⟨(hs a ha).ready,fun k km => hl k (hk a ha k km)⟩
  have hw : w.family ps = 0 := acc (.inr ⟨w,rfl,hs',hk⟩) hm
  rw [← w.descend h hs', hw, Sat.descend_zero]

lemma eval_eq {a b : WOp x y} (acc : S.Accurate K ps T)
    (ha : a.Heard S ps) (hb : b.Heard S ps)
    (ka : ∀ k ∈ a.keys, K k) (kb : ∀ k ∈ b.keys, K k)
    (da : STw.ofTT p a.cost ≤ d) (db : STw.ofTT p b.cost ≤ d)
    (h : ∀ g, T g → a.testMat p S.n g = b.testMat p S.n g) :
    (a.eval S ps).relax da = (b.eval S ps).relax db :=
  acc.eq ((Shows.eval ha ka).relax da) ((Shows.eval hb kb).relax db) h

lemma eval_zero {a : WOp x y} (acc : S.Accurate K ps T)
    (ha : a.Heard S ps) (ka : ∀ k ∈ a.keys, K k)
    (h : ∀ g, T g → a.testMat p S.n g = 0) :
    a.eval S ps = 0 :=
  acc (Shows.eval ha ka) h

lemma sum_eval_eq_zero {α : Type*} (acc : S.Accurate K ps T)
    (s : Finset α) (a : α → WOp x y) (z : α → ℤ)
    (ha : ∀ i ∈ s, (a i).Heard S ps) (ka : ∀ i ∈ s, ∀ k ∈ (a i).keys, K k)
    (da : ∀ i, STw.ofTT p (a i).cost ≤ d)
    (h : ∀ g, T g → ∑ i ∈ s, z i • (a i).testMat p S.n g = 0) :
    ∑ i ∈ s, z i • ((a i).eval S ps).relax (da i) = 0 := by
  refine acc (M := ∑ i ∈ s, z i • (a i).testMat p S.n) (Shows.sum s ?_) ?_
  · exact fun i hi => ((Shows.eval (ha i hi) (ka i hi)).relax (da i)).zsmul (z i)
  · simpa [Finset.sum_apply]

end Accurate

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Heard.shows {a : WOp x y}
    (ha : a.Heard S ps) (ka : ∀ k ∈ a.keys, K k) :
    S.Shows K (a.eval S ps) (a.testMat p S.n) :=
  Shows.eval ha ka

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Admits.shows {a : WOp x y}
    (ha : a.Admits S ps) (ka : ∀ k ∈ a.keys, K k) :
    S.Shows K (a.eval S ps) (a.testMat p S.n) :=
  Shows.eval ha.heard ka

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
