module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Cascade.Flowing.Accent
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tail
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Probe

/-!
# Providing the cascade
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

namespace Tactus

/-- Reflect an eventual statement by proving it at every probe. -/
lemma probe_reflect {Q : ℕ → Prop}
    (h : ∀ {t} [Epoch t] (k), Probe k → ∀ᶠ n in uf.f, Q (k n)) :
    ∀ᶠ k in atTop, Q k := by
  apply Amp.by_probe
  intro U large k p
  let : Epoch () := ⟨U,large⟩
  exact h k p

/-- Some probe suffices. -/
lemma from_probe {Q : Prop} (h : ∀ {t} [Epoch t] (k), Probe k → Q) : Q :=
  eventually_const.mp (probe_reflect (Q := fun _ => Q)
    (fun k p => .of_forall fun _ => h k p))

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}

lemma Prepared.soft (h : P.Prepared) (theory : APICall) : P.Soft where
  toSteady := h.toSteady
  theory := theory
  legal_decline b x y a r := by
    apply probe_reflect
    intro t _ k p
    obtain ⟨_,_,g⟩ := h.popcorn (t := t)
    exact g.declineAt_uniform h.toSteady b p x y a r

variable {x y : ℕ} {f : C.Edge x y} {r : ℝ≥0}

lemma Steady.audit (s : P.Steady) (b : Band) (o : P.OK f)
    {u v} (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
      F.Flowing P ∧ (∀ k, Probe k → F.Beep f k u v)) :
    C.Horizontal f u v := by
  suffices C.costGear f u v ≤ᶠ[atTop] debit from
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds debit_decay
      (.of_forall fun _ => bot_le) this
  apply probe_reflect
  intro t _ k p
  obtain ⟨_,_,g,beep⟩ := test (t := t)
  exact g.cost_beep s o hu hv p (beep k p)

variable {S : Finset ℕ} {η : ℝ}

lemma Steady.oracle (s : P.Steady) (η' : 0 < η)
    (z : C.Score) (bound : ∀ x, z x ∈ (C.line x).ball r)
    (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
      F.Flowing P ∧ F.Takes S η z) :
    z ∈ C.Ball S (P.tests η) r := by
  have good : z ∈ C.stage.ball r ∧ ∀ x ∉ S, z x = 0 := by
    let := Epoch.standard
    obtain ⟨_,_,g,take⟩ := test (t := ())
    exact ⟨g.stage take bound,fun _ hx => g.inactive take η' hx (bound _)⟩
  refine ⟨good.1,good.2,?_⟩
  intro x hx y hy f m
  have o := s.genuine η x y f m
  refine s.audit slow o (C.stage_ball.mp good.1 x) (C.stage_ball.mp good.1 y) ?_
  intro t _
  obtain ⟨T,F,g,take⟩ := test (t := t)
  exact ⟨T,F,g,fun _ p => Cascade.Takes.edge take g.toAlive s η' hx hy m (s.probe o p)⟩

/-- Proof context: enough instances, and deterioration laws. -/
structure Rehearsed (P : Tactus C) : Prop extends P.Prepared, P.Soft

namespace Rehearsed

variable (s : P.Rehearsed)
include s

lemma runs (b : Band) (o : P.OK f) : (C.atRate b).Runs f where
  frame := s.framed o
  decline := s.toSoft.decline b o
  zero := by
    refine s.toSteady.audit b o (r := 0) (ACloud.zero _ _) (ACloud.zero _ _) ?_
    intro t _
    obtain ⟨T,F,g⟩ := s.popcorn (t := t)
    exact ⟨T,F,g,fun _ p => g.zero_beep s.toSteady (s.toSteady.probe o p)⟩
  sub_ball hu hv hu' hv' h h' := by
    refine s.toSteady.audit b o (ACloud.sub _ hu hu') (ACloud.sub _ hv hv') ?_
    intro t _
    obtain ⟨T,F,g⟩ := s.popcorn (t := t)
    exact ⟨T,F,g,fun _ p => g.sub_beep s.toSteady (s.toSteady.covered b o p)
      hu hv hu' hv' (s.toSoft.beep g o hu hv h p) (s.toSoft.beep g o hu' hv' h' p)⟩
  desmul pos hu hv h := by
    refine s.toSteady.audit b o hu hv ?_
    intro t _
    obtain ⟨T,F,g⟩ := s.popcorn (t := t)
    exact ⟨T,F,g,fun _ p => g.desmul_beep (s.toSteady.covered b o p) pos hu hv
      (s.toSoft.beep g o (ACloud.nsmul _ _ hu) (ACloud.nsmul _ _ hv) h p)⟩

lemma sharp (b : Band) {t} (h : P.Genuine t) : (C.atRate b).Ready S t :=
  ready_running (s.theory _) (fun _ _ _ m => s.runs b (h _ _ _ m)) S

lemma ready (S η) : C.Ready S (P.tests η) :=
  s.sharp slow (s.genuine η)

lemma predicts (b : Band) (boost : P.booster f)
    {u u' v} (hu : u ∈ ((C.atRate b).tune x).tame)
    (hu' : u' ∈ ((C.atRate b).tune x).tame)
    (hv : v ∈ ((C.atRate b).tune y).tame)
    (h : C.Horizontal f u v) (h' : C.Horizontal f u' v) : u = u' := by
  have o := s.boost_ok boost
  refine (s.runs b o).determines ?_ hu hu' hv h h'
  intro r u hu h
  apply from_probe
  intro t _ k p
  obtain ⟨_,_,g⟩ := s.popcorn (t := t)
  exact g.boost_zero s.toSteady boost (s.toSteady.covered b o p) hu
    (s.toSoft.beep g o hu (ACloud.zero _ _) h p)

lemma determines : P.Determinism :=
  fun {_ _ _} b {_ _ _} hu hu' hv => s.predicts slow b hu hu' hv

lemma span (many : 2 ≤ S.card) {θ} (η' : 0 < η) (θ' : 0 < θ)
    {z} (h : C.Solution S (P.tests η) z) : C.Solution S (P.tests θ) z := by
  refine (s.ready S η).span_of_ball (s.ready S θ) ?_ h
  intro r z hz
  refine s.toSteady.oracle θ' z (fun x => (C.stage_ball.mp hz.1 x).1) ?_
  intro t _
  obtain ⟨T,F,g⟩ := s.popcorn (t := t)
  exact ⟨T,F,g,Cascade.Takes.span ((s.toSoft.evaluates g).takes small_seats η' hz)
    g.toAlive η' θ' many⟩

lemma pressure (many : 2 ≤ S.card) (η' : 0 < η) : P.Pressure S η := by
  intro r x hx
  have non := Finset.one_lt_card_iff_nontrivial.mp many
  obtain ⟨y,hy,ne⟩ := non.exists_ne x
  obtain ⟨f,m,b⟩ := s.boost η' ne.symm
  apply probe_reflect
  intro t _ k p
  obtain ⟨_,_,g⟩ := s.popcorn (t := t)
  exact g.pressure_fee s.toSteady b p (s.toSoft.evaluates g) hx hy m r

lemma audition (many : 2 ≤ S.card) (η' : 0 < η)
    (hx : x ∉ S) (hy : y ∈ S) (m : f ∈ P.tests η x y) (b : P.booster f) :
    C.Boost f S (P.tests η) where
  fresh := hx
  lower := s.lower x
  framed := s.framed (s.boost_ok b)
  start r := by
    apply probe_reflect
    intro t _ k p
    obtain ⟨_,_,g⟩ := s.popcorn (t := t)
    exact g.kick_start s.toSteady b p (s.toSoft.evaluates g) η' many hx hy m r
  step r := by
    apply probe_reflect
    intro t _ k p
    obtain ⟨_,_,g⟩ := s.popcorn (t := t)
    exact g.kick_step s.toSteady b p S η r
  extend {r t z u} hz hu hor := by
    have stage := C.stage_ball.mp (C.stage.mono (le_max_left r t) hz.1)
    have hu' := (C.tune x).mono (le_max_right r t) hu
    have bound : ∀ i, Function.update z x u i ∈ (C.line i).ball (max r t) := by
      intro i
      rcases eq_or_ne i x with rfl|ne
      · rw [Function.update_self]
        exact hu'.1
      · rw [Function.update_of_ne ne]
        exact (stage i).1
    refine (s.toSteady.oracle η' _ bound ?_).2
    intro tick _
    obtain ⟨T,F,g⟩ := s.popcorn (t := tick)
    have v := s.toSoft.evaluates g
    exact ⟨T,F,g,Cascade.Takes.insert (v.takes small_seats η' hz)
      g.toAlive s.toSteady many η' hx hy m b (g.tag hu)
      (fun _ => v.beep small_seats hu' (stage y) hor)⟩
  unique hz eq := Determinism.keep_zero s.determines s.toSteady η' (s.ready _ η) ⟨_,hy⟩ hz eq

theorem result : P.Result where
  ready := s.ready
  span many η' θ' _ := ⟨s.span many η' θ',s.span many θ' η'⟩
  recovers η' sub many := by
    refine recover_all_of_boost (s.theory _) (fun S => s.ready S _) ?_ sub many
    intro V v x hx
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    have ne : x ≠ y := ne_of_mem_of_not_mem hy hx |>.symm
    obtain ⟨f,m,b⟩ := s.boost η' ne
    exact ⟨y,f,s.audition v η' hx hy m b⟩
  finite η' many := (s.theory C).finite (s.ready _ _)
    (Pressure.compressed (s.pressure many η')) (fun _ _ => s.finite _)
  pressure η' many := s.pressure many η'
  determines := s.determines

theorem service : P.Service where
  toResult := s.result
  steady := s.toSteady
  horizontal_local b _ _ _ ok _ _ hu hv :=
    Runs.local_iff (s.theory (C.atRate b)) (s.runs b ok) hu hv
  sharp b _ _ h := s.sharp b h
  predicts b _ _ _ boost _ _ _ hu hu' hv h h' := s.predicts b boost hu hu' hv h h'
  forward g := s.toSoft.evaluates g
  authentic g _ _ _ _ ok _ _ _ hu hv h := s.toSoft.authentic g ok hu hv h
  enhanced g _ _ _ _ ok _ _ _ hu hv h _ p := s.toSoft.enhanced g ok hu hv h p
  audit b _ _ _ ok _ _ _ hu hv := s.toSteady.audit b ok hu hv
  oracle η' := s.toSteady.oracle η'

end Rehearsed

theorem provider (theory : APICall) : Provider := by
  intro E C P h
  exact Rehearsed.service { h, h.soft theory with }
