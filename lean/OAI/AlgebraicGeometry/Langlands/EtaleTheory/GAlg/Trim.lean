module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.PowerCalc
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dropping a generator of a power basis

In the Chern character application A=H(X), B=H(P(V)), C=H(P(W)),
where V surjects onto W with kernel a line. We want the trace difference
of multiplication by h^d on B and C, given compatible power bases and
the eigenvalue on the restriction kernel. Here we carry out the abstract
graded trace calculation, using the monic relation over C to exhibit a
kernel element, avoiding matrix manipulation over a graded ring.

For coefficient i<n and z homogeneous, we have the key identity

    [i](z|C) = [i]z + [n](a_i z),

where a_i is coefficient i of h^n over C. Applying this to z=h^{d+i}
and summing gives the trace difference as

    [n](h^d (h^n − ∑ a_i h^i)).

The relation in parentheses maps to zero and is monic, so the answer
is the given eigenvalue raised to d.

-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg

set_option autoImplicit false

variable {K : Type} [CommRing K]

lemma pow_split_add (A : GAlg K) {m : ℕ} (x : A m) (i j : ℕ) :
    A.pow x (i+j) = A.cup (Nat.mul_add ..).symm (A.pow x i) (A.pow x j) := by
  induction j with
  | zero => exact (A.cup_one rfl _).symm
  | succ j ih =>
    change A.pow x ((i+j)+1) = _
    rw [pow_succ,ih,cup_assoc _ _ _ (Nat.mul_succ ..).symm,pow_succ]

namespace PowerBasis

variable {A B C : GAlg K}
  {f : A.Hom B} {g : A.Hom C}
  {h : B 2} {k : C 2} {n u v w : ℕ}
  (p : PowerBasis f n h)


def take (i : Fin n) (e : v + 2*i.val = u) : B u →ₗ[K] A v :=
  (LinearMap.proj (⟨i,v,e⟩ : PSlot n u)).comp p.coord.toLinearMap

lemma take_self (i : Fin n) (e : v + 2*i.val = u) (x : A v) :
    p.take i e (B.cup e (f _ x) (B.pow h i.val)) = x := by
  let s : PSlot n u := ⟨i,v,e⟩
  have y := congrFun (p.coord_expand (Pi.single s x)) s
  rw [expand_single,Pi.single_eq_same] at y
  exact y

lemma take_ne {i j : Fin n} (ne : i ≠ j) (e : v + 2*i.val = u) (d : w + 2*j.val = u)
    (x : A w) :
    p.take i e (B.cup d (f _ x) (B.pow h j.val)) = 0 := by
  let s : PSlot n u := ⟨j,w,d⟩
  let t : PSlot n u := ⟨i,v,e⟩
  have y := congrFun (p.coord_expand (Pi.single s x)) t
  rw [expand_single,Pi.single_eq_of_ne (show t ≠ s from fun h => ne (congrArg Slot.i h))] at y
  exact y

lemma take_cup {l m : ℕ} (i : Fin n) (e : v + 2*i.val = u)
    (ee : w + v = l) (d : w + u = m)
    (a : A w) (z : B u) :
    p.take i (by omega) (B.cup d (f _ a) z) = A.cup ee a (p.take i e z) := by
  induction z using p.induction with
  | zero => simp
  | add _ _ s t => simp [s,t]
  | cup s x =>
    obtain ⟨j,b,hb⟩ := s
    change p.take _ _ (B.cup _ _ (B.cup _ (f b x) (B.pow _ j.val))) = _
    rcases eq_or_ne i j with rfl | ne
    · obtain rfl := show v = b by omega
      rw [← B.cup_assoc ee, ← Hom.map_cup, p.take_self, p.take_self]
      omega
    · rw [← B.cup_assoc rfl, ← Hom.map_cup, p.take_ne ne,p.take_ne ne,map_zero]
      omega

lemma take_self_power (i : Fin n) :
    p.take i (zero_add _) (B.pow h i.val) = A.one := by
  simpa using p.take_self i (zero_add _) A.one

def tracePow (d : ℕ) : A (2*d) :=
  ∑ i : Fin n, p.take i (Nat.mul_add ..).symm (B.pow h (d+i.val))

private lemma restEq (i : Fin n) : 2*(n-i.val) + 2*i.val = 2*n := by omega

private def minor (i : Fin n) :=
  p.take i (restEq i) (B.pow h n)

private lemma minor_sum :
    ∑ i : Fin n, B.cup (restEq i) (f _ (minor p i)) (B.pow h i.val) = B.pow h n := by
  calc
    _ = expand _ _ _ _ (p.coord (B.pow h n)) := by
      rw [expand_apply]
      refine Finset.sum_bij' (fun i _ => ⟨i,_,restEq i⟩) (fun s _ => s.i)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => rfl) (fun _ _ => Slot.i_injective rfl)
        (fun _ _ => rfl)
    _ = _ := p.expand_coord _

section

variable (P : PowerBasis f (n+1) h) (Q : PowerBasis g n k)
  (r : B.Hom C) (rg : ∀ i x, r i (f i x) = g i x) (rk : r _ h = k)

private lemma last_ne (i : Fin n) : Fin.last n ≠ i.castSucc := by
  intro h
  have : n = i.val := congrArg Fin.val h
  omega

include rg rk in
private lemma take_restrict (i : Fin n) (e : v + 2*i.val = u)
    (d : 2*(n-i.val) + u = w) (z : B u) :
    Q.take i e (r _ z) = P.take i.castSucc e z +
      P.take (Fin.last n) (by simp; omega)
        (B.cup d (f _ (minor Q i)) z) := by
  induction z using P.induction with
  | zero => simp
  | add _ _ s t =>
    simp only [map_add,s,t]
    exact add_add_add_comm ..
  | cup s x =>
    obtain ⟨j,b,hb⟩ := s
    dsimp only at x ⊢
    induction j using Fin.lastCases with
    | cast j =>
      rw [Hom.map_cup,rg,Hom.map_pow,rk]
      rw [← B.cup_assoc rfl,← Hom.map_cup,P.take_ne (last_ne j),add_zero]
      · rcases eq_or_ne i j with rfl|ne
        · obtain rfl := show v = b from Nat.add_right_cancel (e.trans hb.symm)
          exact (Q.take_self i e x).trans (P.take_self i.castSucc e x).symm
        · exact (Q.take_ne ne e hb x).trans (P.take_ne (fun h => ne (Fin.castSucc_injective n h)) e hb x).symm
      · omega
    | last =>
      have t : b + 2*n = u := hb
      have eq : 2*(n-i.val) + b = v := by omega
      rw [Hom.map_cup,rg,Hom.map_pow,rk,P.take_ne (last_ne i).symm,zero_add,
        ← B.cup_assoc eq, ← Hom.map_cup, P.take_self]
      · exact (Q.take_cup i (restEq i) (by omega) t x (C.pow k n)).trans
          (A.comm_even_left eq (Q.minor i) x).symm
      · omega


variable (f h) in
private def rel :=
  B.pow h n - ∑ i : Fin n, B.cup (restEq i) (f _ (minor Q i)) (B.pow h i.val)

include rg rk in
private lemma rel_zero : r _ (rel f h Q) = 0 := by
  simp only [rel,map_sub,map_sum,Hom.map_pow,Hom.map_cup,rg,rk,minor_sum,sub_self]

private lemma monic : P.take (Fin.last n) (zero_add _) (rel f h Q) = A.one := by
  rw [rel,map_sub,map_sum,Finset.sum_eq_zero,sub_zero]
  · exact P.take_self_power (Fin.last n)
  · exact fun i _ => P.take_ne (last_ne i) _ (restEq i) _

include rg rk in
private lemma trace_diff (d : ℕ) :
    P.take (Fin.last n) (Nat.mul_add 2 d n).symm
      (B.cup (Nat.mul_add ..).symm (B.pow h d) (rel f h Q)) =
    P.tracePow d - Q.tracePow d := by
  rw [rel,map_sub,map_sub,map_sum,map_sum,← pow_split_add,
    tracePow,tracePow, Fin.sum_univ_castSucc]

  refine (show ∀ (a s b c : A (2*d)), c = b+s → a-s = b+a-c from
    fun a s b c he => by rw [he,add_sub_add_left_eq_sub]) _ _ _ _ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← B.cup_assoc rfl, B.comm_even_left rfl (B.pow ..), B.cup_assoc _ _ (Nat.mul_add ..).symm,
    ← pow_split_add]
  have := take_restrict P Q r rg rk i (Nat.mul_add ..).symm
    (w:=2*(d+n)) (by omega) (B.pow h (d+i.val))
  rw [Hom.map_pow,rk] at this
  exact this
  omega

private lemma power_eigen {y : B 2} (z : B u) (eigen : B.cup rfl h z = B.cup rfl y z)
    (d : ℕ) (e : 2*d + u = v) :
    B.cup e (B.pow h d) z = B.cup e (B.pow y d) z := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ,pow_succ,B.cup_assoc _ _ rfl,eigen,← B.cup_assoc (Nat.mul_succ ..).symm e,
      B.comm_even_left _ (B.pow h d), B.comm_even_left _ (B.pow y d),
      B.cup_assoc _ _ rfl,B.cup_assoc _ _ rfl,ih]

include rg rk in
lemma tracePow_trim (x : A 2)
    (ker : ∀ z : B (2*n), r _ z = 0 → B.cup rfl h z = B.cup rfl (f _ x) z)
    (d : ℕ) :
    P.tracePow d = A.pow x d + Q.tracePow d := by
  rw [← sub_eq_iff_eq_add,← trace_diff P Q r rg rk,
    power_eigen _ (ker _ (rel_zero Q r rg rk)),← Hom.map_pow]
  refine (P.take_cup (Fin.last n) (zero_add _) rfl
    (Nat.mul_add ..).symm (A.pow x d) (rel f h Q)).trans ?_
  rw [monic,cup_one]

end

end PowerBasis
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
