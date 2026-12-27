module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Bright.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Sinhc

/-! The interpolation lift supports FP computation. -/

set_option autoImplicit false
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
open FP

variable {α : Type} [Code α]
variable {b n T k : α → ℕ}

@[fun_prop] theorem slots_F (hb : F b) (hT : F T) :
    F (fun x => slots (b x) (T x)) := by
  unfold slots
  with_reducible_and_instances fun_prop

@[fun_prop] theorem shift_FR (hb : F b) (hk : F k) :
    FR (fun x => shift (b x) (k x)) := by
  unfold shift
  with_reducible_and_instances fun_prop

@[fun_prop] theorem shift_AR (hb : F b) (hk : F k) :
    AR (fun x => shift (b x) (k x)) :=
  (shift_FR hb hk).af

@[fun_prop] theorem run_F (hb : F b) (hT : F T) :
    F (fun x => run (b x) (T x)) := by
  unfold run
  with_reducible_and_instances fun_prop

@[fun_prop] theorem nodes_F (hb : F b) (hT : F T) :
    F (fun x => nodes (b x) (T x)) := by
  unfold nodes
  with_reducible_and_instances fun_prop

@[fun_prop] theorem node_AR (hb : F b) (hn : F n) (hT : F T) (hk : F k) :
    AR (fun x => node (b x) (n x) (T x) (k x)) := by
  unfold node clock
  with_reducible_and_instances fun_prop

@[fun_prop] theorem center_F (hb : F b) (hn : F n) (hT : F T) :
    F (fun x => center (b x) (n x) (T x)) := by
  unfold center
  with_reducible_and_instances fun_prop

@[fun_prop] theorem bump_AC (hb : F b) (hn : F n) (hT : F T) (hk : F k)
    {v : α → ℝ} (hv : AR v) :
    AC (fun x => bump (b x) (n x) (T x) (k x) (v x)) := by
  unfold bump
  with_reducible_and_instances fun_prop

@[fun_prop] theorem weight_AC (hb : F b) (hn : F n) (hT : F T) (hk : F k) :
    AC (fun x => weight (b x) (n x) (T x) (k x)) := by
  let d (x : α) := nodes (b x) (T x)
  let a (x : α) (i j : ℕ) := bump (b x) (n x) (T x) j (node (b x) (n x) (T x) i)
  have hd : F d := nodes_F hb hT
  have ha : AC (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2) := by
    unfold a
    with_reducible_and_instances fun_prop
  exact AF.invN' (a := a) hd ha ((AF.det hd ha).invC (b := fun x => (d x + 1) * d x)
    (by with_reducible_and_instances fun_prop) (fun x => gram_det ..))
    hk (center_F hb hn hT)

@[fun_prop] theorem J_AC (hb : F b) (hn : F n) (hT : F T)
    {v : α → ℝ} (hv : AR v) :
    AC (fun x => J (b x) (n x) (T x) (v x)) := by
  unfold J
  with_reducible_and_instances fun_prop

private theorem brightFilter (hb : F b) (hn : F n) (hT : F T) (hk : F k)
    {g : α → ℂ → ℂ} (hg : Fan.Bright g) :
    Fan.Bright (fun x => filterAt (b x) (n x) (T x) (k x) (g x)) := by
  let r (x : α) := (b x : ℝ) / 16
  let t (x : α) := node (b x) (n x) (T x) (k x)
  have hr : AR r := by unfold r; with_reducible_and_instances fun_prop
  have ht : AR t := node_AR hb hn hT hk
  have h : ∃ a : α → ℕ, F a ∧ ∀ x, |r x| + |t x| ≤ a x := by
    refine ⟨fun x => b x + (k x + T x + 2 + n x + k x * 512 + slots (b x) (T x) * 512),
      by with_reducible_and_instances fun_prop, fun x => ?_⟩
    rw [Nat.cast_add]
    refine add_le_add ?_ (node_bound ..)
    unfold r
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by norm_num)
  exact (hg.fan hr ht h).fan hr ht h

theorem fast (hb : F b) (hn : F n) (hT : F T) :
    Fan.Fast (fun x => lift (b x) (n x) (T x)) := by
  intro β _ a g v ha hg hv
  let c (x : β × ℕ) := a x.1
  have hc : F c := ha.comp F.ident.fst
  unfold lift
  refine AF.sum_range (nodes_F (hb.comp ha) (hT.comp ha)) ?_
  refine AF.mul (weight_AC (hb.comp hc) (hn.comp hc) (hT.comp hc) F.ident.snd) ?_
  exact (brightFilter (hb.comp hc) (hn.comp hc) (hT.comp hc) F.ident.snd (hg.comp F.ident.fst)).eval
    F.ident (hv.comp F.ident.fst)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
