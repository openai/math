module

public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Transport rules and unscaled limits
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X : ∀ i, (C i).Obj} {x : D.Obj}
variable {u : Ultrafilter ι}

namespace Link
variable (l : P.Link X x)

@[xfer] theorem rel_natCast (n : ℕ) : l.relHom l (fun _ => n) n := by
  induction n with
  | zero => simpa using l.rel_zero l
  | succ n ih =>
    simp only [Nat.cast_succ]
    exact ih.add l.rel_id

@[xfer] theorem rel_intCast (n : ℤ) : l.relHom l (fun _ => n) n := by
  cases n with
  | ofNat n => simpa using l.rel_natCast n
  | negSucc n => simpa using (l.rel_natCast (n+1)).neg

variable [P.Exact] [∀ i, (C i).Full] [D.Full]
variable {l} {κ : Sort*} [Finite κ]
variable {W : ∀ i, κ → (X i).Cut} {w : κ → x.Cut}

@[xfer] theorem rel_iSup (h : ∀ j, l.relCut (fun i => W i j) (w j)) :
    l.relCut (fun i => iSup (W i)) (iSup w) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  simp only [← e.symm.iSup_comp, ← Finset.sup_univ_eq_iSup]
  exact rel_finset_sup (fun _ _ => h _)

@[xfer] theorem rel_iInf (h : ∀ j, l.relCut (fun i => W i j) (w j)) :
    l.relCut (fun i => iInf (W i)) (iInf w) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  simp only [← e.symm.iInf_comp, ← Finset.inf_univ_eq_iInf]
  exact rel_finset_inf (fun _ _ => h _)

end Link

namespace Limit
variable (h : P.Limit u)
include h

theorem tendsto_vol_one (l : P.Link X x) :
    Tendsto (fun i => (X i).vol) u (𝓝 x.vol) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto_vol l

variable [P.Exact] {l : P.Link X x} {U V : ∀ i, (X i).Cut} {a b : x.Cut}

theorem tendsto_len_one (k : l.relCut U a) :
    Tendsto (fun i => len (U i)) u (𝓝 (len a)) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto_len k

theorem tendsto_gap_one (k : l.relCut U a) (g : l.relCut V b) :
    Tendsto (fun i => gap (U i) (V i)) u (𝓝 (gap a b)) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto_gap k g

theorem tendsto_d1_one (k : l.relCut U a) (g : l.relCut V b) :
    Tendsto (fun i => d1 (U i) (V i)) u (𝓝 (d1 a b)) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto_d1 k g

end Limit

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
