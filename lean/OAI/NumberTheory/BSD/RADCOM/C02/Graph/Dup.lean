module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Laws
public import OAI.NumberTheory.BSD.RADCOM.C02.FocusZero
public import OAI.NumberTheory.BSD.RADCOM.C02.Stable

/-!
# Transporting graphs through duplication, trim and reset
-/

public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter

variable {P : Type} {ν : P → ℝ} {K : Type} [Field K]
  {v : P → K → ℝ} {active : P → Prop} {S : Stage ν} {r : ℝ}

theorem Has.reset [ResetAPI] (h : Has K v active S) : Has K v active S.reset := by
  intro r hr
  obtain ⟨w⟩ := h r hr
  exact ⟨{ w with bound := fun c => (S.reset_le _).trans (w.bound c) }⟩

namespace General

variable {A : Powers S.F} (w : Witness K v active S r A)

def Witness.trim : Witness K v active S.trim r A where
  U := w.U
  fine := w.fine
  g c := ⟨w.g c, S.mem_trimSet (ne_top_of_le_ne_top WithTop.coe_ne_top (w.bound c))⟩
  laws := laws_sub w.laws
  bound c := w.bound c
  rank c c' := w.rank c c'
  spec p := w.spec p

variable [Dup.Rich S.F]

private lemma pres_dup : Preserves (fun x => Dup.inject S.X x) A where
  zero := Emb.zero ..
  anch := Dup.inject_law.anchor
  act := Emb.act _
  ten := Emb.ten _
  stk := Dup.inject_stack
  mx := Dup.inject_mix
  sup := Dup.inject_law.sup
  len := Dup.inject_law.len
  size := Emb.size_map _

def Witness.dup : Witness K v active (Dup.stage S) r A where
  U := w.U
  fine := w.fine
  g c := Dup.inject S.X (w.g c)
  laws := pres_dup.laws w.laws
  bound c := (Dup.height_inject ..).trans_le (w.bound c)
  rank c c' := by rw [← Dup.inject_law.sup, Dup.inject_law.len]; exact w.rank c c'
  spec p _ _ c c' d t hp h ht hr := by
    rw [← Emb.dil, ← Emb.dil, Dup.R_inject, Dup.R_inject, w.spec p c c' d t hp h ht hr]

end General

theorem Has.trim (h : Has K v active S) : Has K v active S.trim :=
  fun r hr => ⟨(h r hr).some.general.trim.witness⟩

theorem Has.dup [Dup.Rich S.F] (h : Has K v active S) : Has K v active (Dup.stage S) :=
  fun r hr => ⟨(h r hr).some.general.dup.witness⟩

end OAI.NumberTheory.BSD.RADCOM.Graph
