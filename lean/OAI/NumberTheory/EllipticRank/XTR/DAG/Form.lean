module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.List

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {N : ℤˢ} (cap : FitsZ G N)

def gate (n i j : ℤˢ) (a : V.Sector) :=
  if i ≤ 0 then v.north else
    if i ≤ j ∧ j ≤ n then a ⊓ v.north ⊔ v.south else v.south

def form (n : ℤˢ) (z : ZSeg 0 N → V.Sector) (i : ℤˢ) :=
  letI := (cap.mono v.fine).seg
  Sector.join fun j => v.gate n i (ZSeg.val j) (z j)

@[legal] theorem legal_gate : Legal v.gate := by unfold gate; legal
@[legal] theorem legal_form : Legal (@form G H D κ C κ₂ E V O v) := by unfold form; legal

theorem ready_gate {n} (p : 0 ≤ n) (j a) : v.Ready n (fun i => v.gate n i j a) where
  leg := by legal
  below lo := ite_eq_left lo
  above hi := by rw [gate, ite_eq_right (not_le_of_gt (p.trans_lt hi)), ite_eq_right
    (fun h => not_le_of_gt hi (h.1.trans h.2))]
  anti i k e := by
    simp only [gate]
    by_cases lo : i ≤ 0
    · rw [ite_eq_left lo]; split; exact le_rfl; split
      · exact sup_le inf_le_right v.ord
      · exact v.ord
    rw [ite_eq_right lo,ite_eq_right (fun h => lo (e.trans h))]
    split
    · next h => rw [ite_eq_left ⟨e.trans h.1,h.2⟩]
    · split; exact le_sup_right; exact le_rfl

theorem le_form (n z i j) :
    v.gate n i (ZSeg.val j) (z j) ≤ v.form cap n z i := by
  have := (cap.mono v.fine).seg
  exact Sector.le_join (fun k => v.gate n i (ZSeg.val k) (z k)) j

theorem ready_form {n} (p : 0 ≤ n) {z} (lz : Legal z) : v.Ready n (v.form cap n z) := by
  have := (cap.mono v.fine).seg
  let j := ZSeg.mk 0 le_rfl cap.nn
  unfold form
  exact {
    leg := by legal
    anti _ _ e := Sector.join_le (fun k => le_trans ((v.ready_gate p _ _).anti e)
      (v.le_form cap n z _ k))
    below lo := le_antisymm (Sector.join_le (fun _ => ((v.ready_gate p _ _).below lo).le))
      (le_trans ((v.ready_gate p _ _).below lo).ge (v.le_form cap n z _ j))
    above hi := le_antisymm (Sector.join_le (fun _ => ((v.ready_gate p _ _).above hi).le))
      (le_trans ((v.ready_gate p _ _).above hi).ge (v.le_form cap n z _ j))
  }

variable {v} {n : ℤˢ} {x : ℤˢ → V.Sector}

theorem gate_of {a : V.Sector} (l : v.south ≤ a) (u : a ≤ v.north) (i j) (p : 0 < i) :
    v.gate n i j a = if i ≤ j ∧ j ≤ n then a else v.south := by
  rw [gate,ite_eq_right (not_le.mpr p),inf_eq_left.mpr u,sup_eq_left.mpr l]

theorem Ready.form_eq (r : v.Ready n x) (p : 0 ≤ n) (s : n ≤ N) :
    v.form cap n (fun j => x (ZSeg.val j)) = x := by
  have lx : Legal x := r.leg
  have := (cap.mono v.fine).seg
  have h := v.ready_form cap p (z := fun j => x (ZSeg.val j)) (by legal)
  funext i
  rcases le_or_gt i 0 with lo|lo
  · rw [h.below lo,r.below lo]
  rcases lt_or_ge n i with hi|hi
  · rw [h.above hi,r.above hi]
  apply le_antisymm
  · refine Sector.join_le ?_
    intro j
    rw [gate_of (r.lower _) (r.upper _) _ _ lo]
    split
    · next e => exact r.anti e.1
    · exact r.lower i
  · apply le_trans _ (v.le_form cap _ _ _ (ZSeg.mk i lo.le (hi.trans s)))
    rw [ZSeg.val_mk,gate_of (r.lower _) (r.upper _) _ _ lo,ite_eq_left ⟨le_rfl,hi⟩]

theorem tight_gate {a : V.Sector} (t : v.Tight a) (n i j) : v.Tight (v.gate n i j a) := by
  unfold gate
  split
  · exact v.tight_north
  split
  · exact v.tight_sup (v.tight_inf t v.tight_north) v.tight_south
  · exact v.tight_south

end OAI.NumberTheory.RankCircuits.XTR.Vertical
