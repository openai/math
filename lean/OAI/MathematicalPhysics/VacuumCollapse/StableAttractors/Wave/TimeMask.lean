module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Recover mixed jets one time derivative at a time

Tools for the argument "given spacetime regularity and spatial bounds,
get all spacetime bounds from the equation". We want pointwise
`Gauge.Sym` estimates with isotropic derivative cost. Induct on
number of time indices allowed in derivative words (the mask).
For the step, take a bound with one fewer time index, estimate
acceleration by the equation and permute partials to advance.

* `reach`: induction principle
* `start`: get the mask 1 bound by slicing
* `linear_acc`: example of the acceleration bound, for a linear wave
* `linear_reach`: recovery for linear waves

When taking jets of the equation at a boundary see also `Sym.via_thick`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask

set_option autoImplicit false
noncomputable section

open Gauge
open scoped Accelerate FastAdditive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At most `j` time indices. -/
@[expose] public def mask (j : ℕ) : Mask (Fin 4) where
  words := {w | w.count 0 ≤ j}
  nil' := Nat.zero_le _
  sub' h hj := (h.count_le 0).trans hj
  perm' h hj := (h.count_eq 0).ge.trans hj

variable {G : Gauge} {u : ℋ (X 4 → E)} {x : ℋ (X 4)} {L r : ℋ ℝ} {n j : ℕ}

public lemma mem {w : List (Fin 4)} : w ∈ mask j ↔ w.count 0 ≤ j := .rfl

public lemma full (hn : n ≤ j) (h : G.Sym n u x (fun _ => L) r (mask j)) :
    G.Sym n u x (fun _ => L) r :=
  ⟨h.uc, fun w hw _ => h.bound w hw (List.count_le_length.trans ((Nat.cast_le.mp hw).trans hn))⟩

public lemma climb (h : G.Sym n u x (fun _ => L) r (mask j))
    (h' : G.Sym (n-1 : ℕ) (pd 0 u) x (fun _ => L) (r*L) (mask j)) :
    G.Sym n u x (fun _ => L) r (mask (j+1)) := by
  refine .of_iso_cost h.uc (fun w hw hm => ?_)
  by_cases hz : 0 ∈ w
  · let v := w.erase 0
    have e : (v ++ [0]).Perm w :=
      (List.perm_append_singleton ..).trans (List.perm_cons_erase hz).symm
    have len : w.length = v.length+1 := by simpa using e.length_eq.symm
    have hv : v.length ≤ n-1 := by have := Nat.cast_le.mp hw; omega
    have c : v.count 0 ≤ j := by
      simpa using (e.count_eq 0).le.trans (mem.mp hm)
    simp only [len, pow_succ', ← mul_assoc]
    refine (h'.bound_iso v (Nat.cast_le.mpr hv) c).congr ?_
    exact (h.uc _ hw).mono fun hc => by rw [pds_perm e.symm hc, pds_append]; rfl
  · exact h.bound_iso w hw (by simp [mem, List.count_eq_zero.mpr hz])

public lemma advance (hn : 2 ≤ n)
    (h : G.Sym n u x (fun _ => L) r (mask (j+1)))
    (acc : G.Sym (n-2 : ℕ) (pds [0, 0] u) x (fun _ => L) (r*L^2) (mask j)) :
    G.Sym n u x (fun _ => L) r (mask (j+2)) := by
  apply climb h
  refine climb (h.pd_mask 0 ?_ ?_) ?_
  · exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).le
  · intro w hw
    simpa [mem] using Nat.add_le_add_right (mem.mp hw) 1
  · simpa only [pow_two, ← mul_assoc, Nat.sub_sub] using! acc

/-- Time-index induction. -/
public lemma reach (h : G.Sym n u x (fun _ => L) r (mask 1))
    (acc : ∀ j, 2 ≤ n → G.Sym n u x (fun _ => L) r (mask (j+1)) →
      G.Sym (n-2 : ℕ) (pds [0, 0] u) x (fun _ => L) (r*L^2) (mask j)) :
    G.Sym n u x (fun _ => L) r := by
  by_cases hn : n ≤ 1
  · exact full hn h
  suffices ∀ j, G.Sym n u x (fun _ => L) r (mask (j+1)) from
    full (Nat.le_succ _) (this n)
  intro j
  have hn : 2 ≤ n := by omega
  induction j with
  | zero => exact h
  | succ j ih => exact advance hn ih (acc j hn ih)

/-! ### Slicing -/

/-- Only spatial indices. -/
public lemma space_word {w : List (Fin 4)} (hw : w ∈ mask 0) :
    ∃ v : List (Fin 3), w = v.map Fin.succ := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    cases i using Fin.cases with
    | zero => simp [mem] at hw
    | succ i =>
      obtain ⟨v, rfl⟩ := ih (by simpa [mem] using hw)
      exact ⟨_, List.map_cons.symm⟩

public lemma spatial (hc : UCAt n u x)
    (hs : G.Sym n (slice u (x 0)) (X.tail x) (fun _ => L) r) :
    G.Sym n u x (fun _ => L) r (mask 0) := by
  refine .of_iso_cost hc fun w hw hm => ?_
  obtain ⟨v, rfl⟩ := space_word hm
  rw [List.length_map] at hw ⊢
  refine (hs.bound_iso v hw).congr ?_
  evt [hc _ hw] with hc
  rw [pds_slice v (by rwa [X.cons_tail]), X.cons_tail]

public lemma start (hc : UCAt n u x)
    (hs : G.Sym n (slice u (x 0)) (X.tail x) (fun _ => L) r)
    (hv : 1 ≤ n →
      G.Sym (n-1 : ℕ) (slice (pd 0 u) (x 0)) (X.tail x) (fun _ => L) (r*L)) :
    G.Sym n u x (fun _ => L) r (mask 1) := by
  by_cases hn : 1 ≤ n
  · exact climb (spatial hc hs)
      (spatial (hc.pd 0 (by exact_mod_cast (Nat.sub_add_cancel hn).le)) (hv hn))
  · exact (full (by omega) (spatial hc hs)).mask le_top

/-! ### Acceleration -/

public lemma lower_jet (hn : 2 ≤ n)
    (h : G.Sym n u x (fun _ => L) r (mask (j+1)))
    (w : List (Fin 4)) (hw : w.length ≤ 2) (hm : w.count 0 ≤ 1) :
    G.Sym (n-2 : ℕ) (pds w u) x (fun _ => L) (r*L^w.length) (mask j) := by
  simp only [← List.prod_replicate, ← List.map_const']
  refine h.pds_mask w (by exact_mod_cast (show n - 2 + w.length ≤ n by omega)) ?_
  intro v hv
  simpa only [mem, List.count_append] using Nat.add_le_add (mem.mp hv) hm

public lemma principal_acc {p : ℋ (X 4 → WP)} (hn : 2 ≤ n)
    (h : G.Sym n u x (fun _ => L) r (mask (j+1)))
    (hp : G.Sym (n-2 : ℕ) p x (fun _ => L) 1 (mask j)) :
    G.Sym (n-2 : ℕ) (fun z => (p z).acc u z) x (fun _ => L) (r*L^2) (mask j) := by
  unfold WP.acc WP.vel
  refine .add (.sum _ (fun i _ => .sum _ (fun k _ => ?_))) (.sum _ (fun i _ => ?_))
  · simpa only [one_mul] using!
      ((hp.fst.apply i).apply k).smul (lower_jet hn h [i.succ, k.succ] le_rfl (by simp))
  · simpa only [one_mul] using!
      ((Sym.fixed (2 : ℝ)).mul (hp.snd.apply i)).smul
        (lower_jet hn h [i.succ, 0] le_rfl (by simp))

lemma increase (hL : G.Dom (1 : ℋ ℝ) L) {a b : ℕ} (hab : a ≤ b) :
    G.Dom (r*L^a) (r*L^b) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa only [pow_add, one_pow, mul_one, mul_assoc] using
    (Dom.refl (a := r*L^a)).mul (hL.pow c)

public lemma jet_acc (hn : 2 ≤ n)
    (h : G.Sym n u x (fun _ => L) r (mask (j+1)))
    (hL : G.Dom (1 : ℋ ℝ) L) :
    G.Sym (n-2 : ℕ) (jet u (pd 0 u)) x (fun _ => L) (r*L^2) (mask j) := by
  have d (w : List (Fin 4)) (hw : w.length ≤ 1) :=
    (lower_jet hn h w (hw.trans (by decide)) (List.count_le_length.trans hw)).mono
      (increase hL (hw.trans (by decide : 1 ≤ 2)))
  apply Sym.pi
  rintro (_ | i)
  · exact d [] (by simp)
  · cases i using Fin.cases with
    | zero => exact d [0] le_rfl
    | succ i => exact d [i.succ] le_rfl

/-- One step of acceleration estimate for linear waves. -/
public lemma linear_acc {ι : Type} [Fintype ι] {u : ℋ (X 4 → ι → E)}
    {A : ℋ (LinearEq ι)} (hn : 2 ≤ n)
    (h : G.Sym n u x (fun _ => L) r (mask (j+1)))
    (hA : G.Sym (n-2 : ℕ) A x (fun _ => L) 1 (mask j))
    (hL : G.Dom (1 : ℋ ℝ) L) :
    G.Sym (n-2 : ℕ) (fun z => (A z).acc u z) x (fun _ => L) (r*L^2) (mask j) := by
  unfold Coeff.acc Coeff.vel Coeff.lower
  refine .add (principal_acc hn h hA.fst)
    (.pi fun i => .sum _ fun k _ => .sum _ fun l _ => ?_)
  simpa only [one_mul] using!
    (((hA.snd.apply k).apply i).apply l).smul (((jet_acc hn h hL).apply k).apply l)

/-- Recovery for linear waves. -/
public lemma linear_reach {ι : Type} [Fintype ι] {u f : ℋ (X 4 → ι → E)}
    {A : ℋ (LinearEq ι)}
    (h : G.Sym n u x (fun _ => L) r (mask 1))
    (eqn : Ev (x ∈ closure (interior {z | (A z).acc u z + f z = pds [0, 0] u z})))
    (hA : G.Sym (n-2 : ℕ) A x (fun _ => L) 1)
    (hf : G.Sym (n-2 : ℕ) f x (fun _ => L) r)
    (hL : G.Dom (1 : ℋ ℝ) L) :
    G.Sym n u x (fun _ => L) r := by
  refine reach h fun j hn hu => ?_
  have hacc := linear_acc hn hu (hA.mask le_top) hL
  have cost : G.Dom r (r*L^2) := by
    simpa only [pow_zero, mul_one] using increase (r := r) hL (Nat.zero_le 2)
  exact (hacc.add ((hf.mono cost).mask le_top)).via_dense
    (hu.uc.pds _ (by exact_mod_cast (Nat.sub_add_cancel hn).le)) eqn

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask
