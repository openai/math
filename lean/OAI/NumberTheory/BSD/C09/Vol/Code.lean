module

public import OAI.NumberTheory.BSD.C09.Vol.Full
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
import OAI.NumberTheory.BSD.C08.Ext.SyncProd

/-! # Arena cuts in the code deck -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} (D : Deck G) {B : D.A.Bundle}

section
variable {ι : Sort*} [Finite ι] {X : ι → B.Cut}

theorem code_iInf (hb : B.Neutral) (h : ∀ i, D.Code B (X i)) :
    D.Code B (⨅ i, X i) := by
  cases nonempty_fintype (PLift ι)
  rw [← iInf_plift_down X]
  simpa only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true] using
    D.code_finset_inf (s := Finset.univ) (U := fun i : PLift ι => X i.down) hb (fun _ _ => h _)

theorem tr_iInf (hb : B.Neutral) (h : ∀ i, D.Code B (X i)) (z : Z G) :
    D.tr B (⨅ i, X i) z = ⨅ i, D.tr B (X i) z := by
  cases nonempty_fintype (PLift ι)
  rw [← iInf_plift_down X, ← iInf_plift_down (fun i => D.tr B (X i) z)]
  simpa only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true] using
    D.tr_finset_inf (s := Finset.univ) (U := fun i : PLift ι => X i.down) hb (fun _ _ => h _) z
end

section
variable {ι : Sort*} [Finite ι] {X : ι → B.Cut}

theorem code_iSup (hb : B.Neutral) (h : ∀ i, D.Code B (X i)) :
    D.Code B (⨆ i, X i) := by
  cases nonempty_fintype (PLift ι)
  rw [← iSup_plift_down X]
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using
    D.code_finset_sup (s := Finset.univ) (U := fun i : PLift ι => X i.down) hb (fun _ _ => h _)

theorem tr_iSup (hb : B.Neutral) (h : ∀ i, D.Code B (X i)) (z : Z G) :
    D.tr B (⨆ i, X i) z = ⨆ i, D.tr B (X i) z := by
  cases nonempty_fintype (PLift ι)
  rw [← iSup_plift_down X, ← iSup_plift_down (fun i => D.tr B (X i) z)]
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using
    D.tr_finset_sup (s := Finset.univ) (U := fun i : PLift ι => X i.down) hb (fun _ _ => h _) z
end

end OAI.NumberTheory.BSD.Deck

namespace OAI.NumberTheory.BSD.C09.Arena

open ShaFiniteness Stage Obj

variable [ArenaAPI] [SectionAPI] {G : PhaseGroup} {D : Deck G} {ι : Type} [Finite ι]

section
variable {T : Kernel D.A G} [T.Sound] (a : Arena T ι)

theorem code_cyl (i) {U} (h : D.Code (T.tape (a.w i)) U) :
    D.Code a.X (a.cyl i U) := by
  obtain ⟨b, e, _, he⟩ := a.exists_split i
  rw [← he, Iso.cut_eq_map, ← AC.Bundle.Iso.hom_fiber]
  exact D.code_map e.hom (h.tens (D.code_top b.neutral)) a.neutral

theorem tr_cyl (i) {U} (h : D.Code (T.tape (a.w i)) U) (z : Z G) :
    D.tr a.X (a.cyl i U) z = a.cyl i (D.tr (T.tape (a.w i)) U z) := by
  obtain ⟨b, e, _, he⟩ := a.exists_split i
  have htop := D.code_top b.neutral
  simp only [← he, Iso.cut_eq_map, ← AC.Bundle.Iso.hom_fiber]
  rw [D.tr_map e.hom (h.tens htop) a.neutral, D.tr_tens h htop, D.tr_top b.neutral]

omit [ArenaAPI] in
theorem code_sec (P : PGraph G ι) : D.Code a.X (a.sec P) :=
  D.code_clear (a.clear_sec P)

omit [ArenaAPI] in
theorem tr_sec (P : PGraph G ι) (z : Z G) : D.tr a.X (a.sec P) z = a.sec P :=
  D.tr_clear (a.clear_sec P) _

end

variable {P : Player D} [P.Full] (a : Arena P.T ι)

theorem code_K (i) {p} (hp : P.T.cost.Regular p) :
    D.Code a.X (a.K i p) :=
  a.code_cyl i (P.code_K _ hp)

theorem tr_K (i) {p} (hp : P.T.cost.Regular p) (z : Z G) :
    D.tr a.X (a.K i p) z = a.K i (p.tr z) := by
  unfold K
  rw [a.tr_cyl i (P.code_K _ hp), P.tr_K _ hp]

variable {p : ι → Profile G}

theorem code_slots (hp : ∀ i, P.T.cost.Regular (p i)) :
    D.Code a.X (a.slots p) :=
  D.code_iInf a.neutral (fun i => a.code_K i (hp i))

theorem tr_slots (hp : ∀ i, P.T.cost.Regular (p i)) (z : Z G) :
    D.tr a.X (a.slots p) z = a.slots (fun i => (p i).tr z) := by
  rw [slots, D.tr_iInf a.neutral (fun i => a.code_K i (hp i)), slots]
  exact iInf_congr fun i => a.tr_K i (hp i) z

theorem code_opp (B : PGraph G ι) (hp : ∀ i, P.T.cost.Regular (p i)) :
    D.Code a.X (a.opp B p) :=
  D.code_inf (a.code_sec B) (a.code_slots hp)

theorem tr_opp (B : PGraph G ι) (hp : ∀ i, P.T.cost.Regular (p i)) (z : Z G) :
    D.tr a.X (a.opp B p) z = a.opp B (fun i => (p i).tr z) := by
  unfold opp
  rw [D.tr_inf (a.code_sec B) (a.code_slots hp), a.tr_sec, a.tr_slots hp]

variable {Q : D.A.Bundle} {M : (a.X ⊗ᵦ Q).Cut}

theorem code_target (hQ : Q.Neutral) (hp : ∀ i, P.T.cost.Regular (p i))
    (hM : D.Code (a.X ⊗ᵦ Q) M) :
    D.Code (a.X ⊗ᵦ Q) (a.target Q p M) :=
  hM.inf ((a.code_slots hp).tens (D.code_top hQ))

theorem tr_target (hQ : Q.Neutral) (hp : ∀ i, P.T.cost.Regular (p i))
    (hM : D.Code (a.X ⊗ᵦ Q) M) (z : Z G) :
    D.tr (a.X ⊗ᵦ Q) (a.target Q p M) z =
      a.target Q (fun i => (p i).tr z) (D.tr (a.X ⊗ᵦ Q) M z) := by
  unfold target
  have hc := a.code_slots hp
  have ht := D.code_top hQ
  rw [D.tr_inf hM (hc.tens ht), D.tr_tens hc ht, a.tr_slots hp, D.tr_top hQ]
end OAI.NumberTheory.BSD.C09.Arena
