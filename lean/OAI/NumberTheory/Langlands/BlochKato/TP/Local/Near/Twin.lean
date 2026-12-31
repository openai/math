module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Front
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Erase
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PinPure

/-!
# Two-axis cap

Regularity and purity from the finite grid.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function DC
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {S T : List (ℝ →+o D)} {e e' : ℝ →+o D}
variable {C C' : Set D} {d d' : D} {a : ℝ}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

def Plan (e e' : ℝ →+o D) (S : List (ℝ →+o D)) : Prop := S.Perm [e,e']

section
omit [IsOrderedAddMonoid D]

lemma Plan.flip (h : Plan e e' S) : Plan e' e S :=
  List.Perm.trans h (.swap ..)

lemma Plan.mem (h : Plan e e' S) : e ∈ S :=
  (List.Perm.mem_iff h).mpr (by simp)

lemma Plan.sub (h : Plan e e' S) : [e] ⊆ S :=
  by intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ h.mem

lemma Plan.panes (h : Plan e e' S) (a : ℝ) : Local.panes S ∅ a = {e a, e' a} := by
  ext z
  rw [mem_panes]
  simp [List.Perm.mem_iff h]

end

structure Twin (F : Fabric R D) (e e' : ℝ →+o D) : Prop where
  reg (a : ℝ) : 0 ≤ a → F.RadReg e {e' a}
  reg' (a : ℝ) : 0 ≤ a → F.RadReg e' {e a}

lemma Twin.flip (g : Twin F e e') : Twin F e' e := ⟨g.reg',g.reg⟩

lemma Twin.front (g : Twin F e e') (h : Plan e e' S) : Front F e S ∅ :=
  ⟨[e'],h,fun t ht => by simpa [panes] using g.reg t ht⟩

def Clean (F : Fabric R D) (e : ℝ →+o D) (C : Set D) (d : D) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → (F.slot (insert (e x) C) (d - e y)).Van 1

namespace Clean
variable (cl : Clean F e C d)
include cl

omit [IsOrderedAddMonoid D] in
lemma slot (ha : 0 ≤ a) : (F.slot (insert (e a) C) d).Van 1 := by
  simpa using cl a 0 ha le_rfl

lemma epi (g : F.RadReg e C) (ha : 0 ≤ a) {b} (ab : a ≤ b) :
    Surjective (Γ (F.shortenTo e C d ha ab).map) :=
  ((g.interval d ha ab).ses_cycles 0 (cl _ _ (sub_nonneg.mpr ab) ha)).surj

lemma cap (g : F.RadReg e C) : (F.cap [e] C d).Van 1 :=
  F.van_cap _ _ _ 1 (fun _ ha => cl.slot ha) (fun ha ab => cl.epi g ha ab)

lemma eval (g : F.RadReg e C) (ha : 0 ≤ a) :
    Surjective (Γ (F.capEval [e] C d a ha)) :=
  F.capEval_cycles_surj [e] C d 0 (fun hb bc => cl.epi g hb bc) _ ha

end Clean

private def Dense (F : Fabric R D) (d : D) (C C' : Set D) : Prop :=
  ∃ i : F.To C d C' d, Surjective (Γ i.map)

omit [IsOrderedAddMonoid D] in
private lemma Dense.trans (f : Dense F d C C') {C''} (g : Dense F d C' C'') :
    Dense F d C C'' := by
  obtain ⟨i,u⟩ := f
  obtain ⟨j,v⟩ := g
  refine ⟨i.trans j, fun z => ?_⟩
  obtain ⟨y,rfl⟩ := v z
  obtain ⟨x,rfl⟩ := u y
  exact ⟨x,Subtype.ext (i.map_trans j x).symm⟩

lemma Twin.van (g : Twin F e e') (h : Plan e e' S)
    (cl : ∀ a, 0 ≤ a → Clean F e {e' a} d)
    (cl' : ∀ a, 0 ≤ a → Clean F e' {e a} d) :
    (F.cap S ∅ d).Van 1 := by
  apply F.van_cap
  · intro a ha
    rw [h.panes]
    exact (cl _ ha).slot ha
  intro a b ha ab
  suffices Dense F d (panes S ∅ b) (panes S ∅ a) from this.choose_spec
  rw [h.panes,h.panes]
  have hb := ha.trans ab
  refine Dense.trans ⟨_, (cl _ hb).epi (g.reg _ hb) ha ab⟩ ?_
  rw [Set.pair_comm _ (e' _), Set.pair_comm _ (e' _)]
  exact ⟨_, (cl' _ ha).epi (g.reg' _ ha) ha ab⟩

/-- Criterion to pay a y-leaf in a two-axis cap. -/
structure Pay (F : Fabric R D) (e e' : ℝ →+o D) (c : D) : Prop where
  monic (a : ℝ) : 0 ≤ a → F.Monic {e a} c
  co : F.CoTimer e e' {c}

namespace Pay
variable (q : Pay F e e' d') (h : Plan e e' S)
include q

lemma nn : 0 ≤ d' := (q.monic 0 le_rfl).nonneg

include h

lemma erase : F.CapErase S [e] {d'} := by
  intro t ht
  obtain ⟨u,hu,k⟩ := q.co t ht
  refine ⟨u,hu,fun f hf ne => ?_⟩
  rcases List.mem_cons.mp ((List.Perm.mem_iff h).mp hf) with rfl|j
  · exact (ne (by simp)).elim
  · rw [List.mem_singleton.mp j]
    exact k

lemma edge : F.CapTo S ∅ d [e] {d'} d :=
  (F.capResTo _ (Set.empty_subset _) d).trans ((q.erase h).capTo d)

/-- Two-axis exact sequence before sections. -/
lemma short (w : d - d' ≤ d) :
    Short (F.capUp S ∅ w) (q.edge h).map := by
  have k : F.CapErase S [e] (insert d' ∅) := by simpa using q.erase h
  have m t (ht : 0 ≤ t) : F.Monic (panes [e] ∅ t) d' := by
    simpa [panes] using q.monic t ht
  have z : ∃ i : F.CapTo S ∅ d [e] (insert d' ∅) d, Short (F.capUp S ∅ w) i.map :=

    ⟨_, .ofSES (k.ses (fun _ h' => h.sub h') m d)⟩
  rw [show insert d' (∅ : Set D) = {d'} by simp] at z
  exact z.choose_spec

lemma sections (w : d - d' ≤ d) (hv : (F.cap S ∅ (d-d')).Van 1) :
    SES (Γ (F.capUp S ∅ w)) (Γ (q.edge h).map) :=
  (q.short h w).ses_cycles 0 hv

end Pay

lemma Twin.pay (g : Twin F e e') (ha : 0 ≤ a) : Pay F e e' (e' a) where
  monic _ ht := (g.reg' _ ht).monic ha
  co _ _ := ⟨a,ha,F.guard_mem (by simp) (map_nonneg _ ha)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
