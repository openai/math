module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Collision.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.CrossingDefs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

namespace Collision
open Finset Block

/-!
The non-asymptotic crossing lemma. A tropical initial term argument gives
a diagonal submatrix for the jet kernel. The two factorizations were
established on the level of arbitrary jets, so apply to these windows.
-/

variable {m : ℕ}

def blockExp (b : Block) (k : Fin m → ℕ) : Expn (Site m) :=
  ∑ i, k i • eVar (b,i)

lemma blockExp_apply (b : Block) (k : Fin m → ℕ) (c : Block) (j : Fin m) :
    blockExp b k (c,j) = if b = c then k j else 0 := by
  by_cases h : b = c <;> simp [blockExp, Finsupp.finsetSum_apply, eVar,
    Finsupp.single_apply, h]

lemma block_weight (w : Site m → ℤ) (b : Block) (k : Fin m → ℕ) :
    wt w (blockExp b k) = ∑ i, w (b,i) * (k i : ℤ) := by
  simp only [blockExp, map_sum, map_nsmul, wt_eVar, nsmul_eq_mul, mul_comm]

lemma block_uses {g : Grade (Site m)} {b : Block} {k : Fin m → ℕ}
    (h : ∀ i, (b,i) ∈ g.zone) : Uses g (blockExp b k) := by
  rintro ⟨c,i⟩ hi
  rw [blockExp_apply, _root_.ite_eq_right]
  rintro rfl
  exact hi (h i)

lemma block_secondary {w : Site m → ℤ} (b : Block) (k : Fin m → ℕ)
    (h : ∀ i, w (b,i) = 2 * (i.val:ℤ) + 1) :
    wt w (blockExp b k) = (wgt k : ℤ) := by
  simp [block_weight, wgt, h]

lemma kernel_initial {e t : ℕ} (S : Slice m e t) (a : Fin t)
    {b c : Block} {w : Site m → ℤ}
    (hb : ∀ i, w (b,i) = -2 * S.r a i)
    (hc : ∀ j, w (c,j) = 2 * (j.val:ℤ) + 1) :
    Initial w (kernel m b c) (blockExp b (S.r a) + blockExp c (S.c a)) := by
  let p (i j : Fin m) : ℕ := if j.val < S.r a i then 1 else 0
  have hp (i j : Fin m) : Initial w (1 + letter b i * letter c j)
      (p i j • eVar (b,i) + p i j • eVar (c,j)) := by
    have h := (Initial.varJet (w := w) (b,i)).mul (Initial.varJet (c,j))
    dsimp only [p]
    split
    · rw [one_smul, one_smul, add_comm 1]
      exact h.add Initial.one (by rw [map_add,wt_eVar,wt_eVar,map_zero,hb,hc]; omega)
    · rw [zero_smul,zero_smul,add_zero]
      exact Initial.one.add h (by rw [map_add,wt_eVar,wt_eVar,map_zero,hb,hc]; omega)
  suffices (blockExp b (S.r a) + blockExp c (S.c a)) =
      ∑ i, ∑ j, (p i j • eVar (b,i) + p i j • eVar (c,j)) by
    rw [this]
    exact Initial.prod fun i _ => Initial.prod fun j _ => hp i j
  simp only [sum_add_distrib, blockExp]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have hi : ∑ j, p i j = S.r a i := sum_ilt (S.le a i)
    rw [← hi, sum_smul]
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hj : ∑ i, p i j = S.c a j := (S.eq a j).symm
    rw [← hj, sum_smul]

variable {e f t u : ℕ}

def target (S : Slice m e t) (T : Slice m f u)
    (i i' : Fin t) (j j' : Fin u) : Expn (Site m) :=
  (blockExp B (S.r i) + blockExp A (S.c i')) +
    (blockExp C' (T.r j) + blockExp D (T.c j'))

lemma diagonal (S : Slice m e t) (T : Slice m f u)
    (i i' : Fin t) (j j' : Fin u) :
    cf (target S T i i' j j') (kernel m B A * kernel m C' D) =
      if i = i' ∧ j = j' then 1 else 0 := by
  let w : Site m → ℤ
    | (B,k) => -2 * S.r i k
    | (A,k) => 2 * (k.val:ℤ) + 1
    | (C',k) => -2 * T.r j k
    | (D,k) => 2 * (k.val:ℤ) + 1
  have h : Initial w (kernel m B A * kernel m C' D) (target S T i i j j) :=
    (kernel_initial S i (fun _ => rfl) (fun _ => rfl)).mul
      (kernel_initial T j (fun _ => rfl) (fun _ => rfl))
  have hw : wt w (target S T i i' j j') = wt w (target S T i i j j) := by
    simp only [target,map_add,block_secondary (w := w) A _ (fun _ => rfl),
      block_secondary (w := w) D _ (fun _ => rfl)]
    rw [S.level i' i, T.level j' j]
  split
  · next hij =>
      rw [← hij.1, ← hij.2]
      exact h.coeff
  · next hij =>
      by_contra! hn
      have he := (h.unique hn hw.le).symm
      refine hij ⟨S.inj ?_, T.inj ?_⟩
      · funext k
        simpa [target,blockExp_apply] using congrArg (fun z : Expn (Site m) => z (A,k)) he
      · funext k
        simpa [target,blockExp_apply] using congrArg (fun z : Expn (Site m) => z (D,k)) he

/-- Finite crossing inequality. Energies `e,f` of the two wires, energies
`a,b` at the cuts. The rank bounds have simple polynomial prefactors.
The auxiliary `m` (number of spins per group) may be taken as max e f. -/
theorem crosses_of_energy {a b p q : ℕ}
    (he : e ≤ m) (hf : f ≤ m)
    (ht : (2*m^2+1) * t ≤ N e)
    (hu : (2*m^2+1) * u ≤ N f)
    (h : 2*(e+f) ≤ a+b)
    (hp : N a * (e+1) ≤ p)
    (hq : N b * (e+1) ≤ q) :
    Crosses (Fin t) (Fin u) p q := by
  obtain ⟨S⟩ := slice_exists he ht
  obtain ⟨T⟩ := slice_exists hf hu
  obtain ⟨w,z,lo,hi,hcol⟩ := collision m ((a:ℤ)-e-f)
  obtain ⟨F,G,hFG⟩ := (expansion_low m).factor (disjoint_lo m) rfl
    (l := (e:ℤ)+f) (w := w) (fun i j _ h => by
      have := lo _ h
      simp only [leftLo,one_mul]
      omega) hp
  obtain ⟨F',G',hFG'⟩ := (expansion_high m).factor (disjoint_hi m) rfl
    (l := f) (w := z) (fun i j hj hz => by
      have := hi _ hz
      simp only [leftHi,neg_one_mul]
      omega) hq
  refine ⟨(fun i j => F (blockExp B (S.r i) + blockExp C' (T.r j))),
    (fun i j => G (blockExp A (S.c i) + blockExp D (T.c j))),
    (fun i j => F' (blockExp B (S.r i) + blockExp D (T.c j))),
    (fun i j => G' (blockExp A (S.c i) + blockExp C' (T.r j))), ?_⟩
  intro i i' j j'
  trans (if i = i' ∧ j = j' then 1 else 0 : ℤ)
  · congr
  dsimp only
  refine (diagonal S T i i' j j').symm.trans ?_
  rw [← hcol,map_add, ← hFG, ← hFG']
  · unfold target; ac_rfl
  all_goals first
    | exact Uses.add (block_uses (fun _ => Or.inl rfl)) (block_uses (fun _ => Or.inr rfl))
    | rw [map_add,block_weight,block_weight]
  · simp [leftHi]
    exact_mod_cast T.bound' j'
  · simp [rhs]
    exact_mod_cast S.bound' i'
  · simp [leftLo]
    exact_mod_cast Nat.add_le_add (S.bound i) (T.bound j)
  · simp [rhs]
    exact_mod_cast S.bound' i'

end Collision
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
