module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Sounding

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point}

namespace Tactus

variable {C : Concerto E Amp.w}

/-- Enough zoom instances across precisions for the recovery and
reflection theory. This premise isn't treated as free: supplied
in the actual application using architectural inputs. -/
structure Prepared (P : Tactus C) : Prop extends P.Steady where
  popcorn : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats), F.Flowing P

/-- Outputs of Cascade; available when `Prepared`. -/
structure Service (P : Tactus C) : Prop extends P.Result where
  steady : P.Steady
  horizontal_local (b : Band) {x y} {a : C.Edge x y} (ok : P.OK a)
      {u v} (hu : u ∈ ((C.atRate b).tune x).tame)
      (hv : v ∈ ((C.atRate b).tune y).tame) :
    C.Horizontal a u v ↔ ∀ᶠ m in free E,
      C.Horizontal a (m • u) (m • v) ∧ ∃ r,
      m • u ∈ ((C.atRate b).tune x).ball r ∧
      m • v ∈ ((C.atRate b).tune y).ball r
  sharp (b : Band) (S : Finset ℕ) {t : C.Test} (h : P.Genuine t) :
    (C.atRate b).Ready S t
  predicts (b : Band) {x y} {f : C.Edge x y} (boost : P.booster f)
      {u u' v} (hu : u ∈ ((C.atRate b).tune x).tame)
      (hu' : u' ∈ ((C.atRate b).tune x).tame)
      (hv : v ∈ ((C.atRate b).tune y).tame)
      (h : C.Horizontal f u v) (h' : C.Horizontal f u' v) : u = u'
  forward {t} [Epoch t] {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
      {F : Cascade C T I} (flow : F.Flowing P) :
    F.Evaluates P
  authentic {t} [Epoch t] {T : Zoom E} {F : Cascade C T seats} (flow : F.Flowing P)
      (b : Band) {x y} {a : C.Edge x y} (ok : P.OK a)
      {r u v} (hu : u ∈ ((C.atRate b).tune x).ball r)
      (hv : v ∈ ((C.atRate b).tune y).ball r)
      (h : C.Horizontal a u v) :
    F.Check a (MulAction.orbit E.M (u,v))
  enhanced {t} [Epoch t] {T : Zoom E} {F : Cascade C T seats} (flow : F.Flowing P)
      (b : Band) {x y} {a : C.Edge x y} (ok : P.OK a)
      {r u v} (hu : u ∈ ((C.atRate b).tune x).ball r)
      (hv : v ∈ ((C.atRate b).tune y).ball r)
      (h : C.Horizontal a u v) {k} (p : Probe k) :
    F.Beep a (extended k) u v
  audit (b : Band) {x y} {a : C.Edge x y} (ok : P.OK a)
      {r u v} (hu : u ∈ ((C.atRate b).tune x).ball r)
      (hv : v ∈ ((C.atRate b).tune y).ball r)
      (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
        F.Flowing P ∧ (∀ k, Probe k → F.Beep a k u v)) :
    C.Horizontal a u v
  oracle {S : Finset ℕ} {η} (η' : 0 < η)
      {r} (z : C.Score) (bound : ∀ x, z x ∈ (C.line x).ball r)
      (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
        F.Flowing P ∧ F.Takes S η z) :
    z ∈ C.Ball S (P.tests η) r

/-- Universal form of the single-score criterion. -/
theorem Service.criterion {P : Tactus C} (h : P.Service)
    {S : Finset ℕ} {η} (η' : 0 < η)
      {r} {D : Set C.Score} (st : E.Stable D) (bounded : C.BoundedBy D r)
      (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
        F.Flowing P ∧ F.Hears S η D) :
    D ⊆ C.Ball S (P.tests η) r := by
  intro z hz
  refine h.oracle η' z (bounded z hz) ?_
  intro t _
  obtain ⟨T,F,flow,hear⟩ := test (t := t)
  exact ⟨T,F,flow,hear.takes st hz⟩

/-- Check at probes (a slightly stronger test than required for audit). -/
theorem Service.detect {P : Tactus C} (h : P.Service)
    (b : Band) {x y} {a : C.Edge x y} (ok : P.OK a)
    {r u v} (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (test : ∀ {t} [Epoch t], ∃ (T : Zoom E) (F : Cascade C T seats),
      F.Flowing P ∧ F.Check a (MulAction.orbit E.M (u,v))) :
  C.Horizontal a u v := by
  refine h.audit b ok hu hv ?_
  intro t _
  obtain ⟨T,F,flow,check⟩ := test (t := t)
  exact ⟨T,F,flow,fun _ => check.beep⟩

def Provider : Prop :=
  ∀ {E : Point} {C : Concerto E Amp.w} {P : Tactus C}, P.Prepared → P.Service
