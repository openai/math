module
public import OAI.NumberTheory.EllipticRank.Low.Spool
public import OAI.NumberTheory.EllipticRank.Low.Theater

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

namespace Spool

variable {s : Spool h}

section
open Extend
variable {I : NSA.Obj.{3}} {D : I → NSA.Obj.{0}} {A : ∀ i, D i → r.sig.Wire}

def Round (s : Spool h) (U : ∀ i k, Film h (A i k)) :=
  ∀ ⦃K : NSA.Obj.{3}⦄ (u : K → I), IsInternal u →
    ∀ k : ∀ x, D (u x), Boxed k → s.Stock (fun x => U (u x) (k x))

theorem round_choose (d : IsInternal D)
    (R : ∀ i k, Film h (A i k) → Prop)
    (H : ∃ V, s.Stock V ∧ ∀ i : Extend D, R (index i) (d.slot i) (V i)) :
    ∃ U, s.Round U ∧ ∀ i k, R i k (U i k) := by
  obtain ⟨V,hV,g⟩ := H
  let U : ∀ i k, Film h (A i k) := d.curry V
  refine ⟨U,?_,?_⟩
  · intro K u hu k hk
    let Goal (p : K → Σ i, D i) := s.Stock (fun x => U (p x).1 (p x).2)
    change Goal (fun x => ⟨u x,k x⟩)
    rw [← funext (fun x => d.slot_pair (u x) (k x))]
    dsimp [Goal,U]
    simp only [IsInternal.curry_slot]
    exact hV.pull _ (d.pair_internal hu hk)
  · rw [d.forall_slot]
    simpa only [U, IsInternal.curry_slot] using g

variable {U : ∀ i k, Film h (A i k)}

theorem Round.legal (hU : s.Round U) (i) (hA : Legal (A i)) : Legal (U i) := by
  legal_intro K k hk

  exact plot_iff_legal.mpr ((hU (fun _ => i) (by is_internal) k hk.asLegal.isBoxed).legal (by legal))

theorem Round.script_pi (hU : s.Round U) (i) [r.L.Small (D i)] (hA : Legal (A i)) :
    s.Script (Film.pi (U i)) :=
  s.pi hA (hU.legal i hA) (fun k =>
    (hU (fun _ : Probe.solo => i) (by is_internal) (fun _ => k)
      ((isInternal_const ..).boxed)).script (std PUnit.unit))

end

theorem lag_pi {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (hg : IsInternal g)
    {D : P → NSA.Obj.{0}} [∀ p, r.L.Small (D p)]
    (A : ∀ p, D p → r.sig.Wire) (hD : Legal D) (hA : Legal A)
    {U : ∀ i k, Film h (A (g i) k)}
    (hU : s.Round U) :
    s.Stock (fun i => s.lag (Film.pi (U i))) :=
  lag_stock g (fun p => Knobs.pi (A p))
    (Rush.pi g A U (fun u hu k hk => (hU u hu k hk).rush)
      (fun i => hU.legal i (by legal)) s.pos hg)
    (by intro; linarith) (fun i => hU.script_pi i (by legal)) hg

theorem round_joint [Ready s t]
    {P : Probe} {D : P → NSA.Obj.{0}} [∀ p, Testable (D p)]
    {A : ∀ p, D p → r.sig.Wire} {U : ∀ p k, Film h (A p k)}
    (hD : Legal D) (hA : Legal A) (hU : Legal U)
    (all : ∀ p k, s.Dubs t (U p k)) :
    ∃ V : ∀ p k, Film h (A p k), s.Round V ∧ ∀ p k, (V p k).Same t (U p k) := by
  have d := hD.internal
  have l := d.boxed_slot.legal
  have l' := d.index_internal.legal
  exact round_choose d (fun i k v => v.Same t (U i k)) (Ready.joint (U := fun p => U (Extend.index p) (d.slot p)) (P := ⟨_,d.testable_extend⟩)
    (by legal) (by legal) (fun p => all _ _))

variable [Sized h t] [Ready s t]

theorem Cheap.io {U : Film h a} (hU : s.Cheap U) (f : r.sig.Arr a b) :
    s.Cheap (s.lag (U.image f)) ∧ s.Cheap (s.lag (U.ker f)) :=
  lag_io (fun i : Probe.solo => i) (fun _ => a) (fun _ => b) (fun _ => f)
    hU (by is_internal)

theorem Dubs.io {U : Film h a} (hU : s.Dubs t U) (f : r.sig.Arr a b) :
    s.Dubs t (U.image f) ∧ s.Dubs t (U.ker f) :=
  let ⟨_,hX,e⟩ := hU
  ⟨⟨_,(hX.io f).1,(Ready.lag (s.image f hX.script)).trans (e.image f)⟩,
   ⟨_,(hX.io f).2,(Ready.lag (s.ker f hX.script)).trans (e.ker f)⟩⟩

def bill (s : Spool h) (t : Tune r.G r.L) [Sized h t] [Ready s t] : Playbill h t where
  OK := s.Dubs t
  sat e k := k.of_same e
  bot := s.cheap_bot.dubs
  top := s.cheap_top.dubs
  image f hU := (hU.io f).1
  ker f hU := (hU.io f).2
  prod {a b U V} hU hV := by
    obtain ⟨X,hX,e⟩ := hU; obtain ⟨Y,hY,f⟩ := hV
    exact ⟨_, lag_prod (fun i : Probe.solo => i) (fun _ => a) (fun _ => b) hX hY (by is_internal),
      (Ready.lag (s.prod hX.script hY.script)).trans (e.prod f)⟩
  pi {I} _ {A U} hA hU k := by
    obtain ⟨V,hV,e⟩ := round_joint (U := fun _ : Probe.solo => U)
      (by legal) (by legal) (by legal) (fun _ => k)
    let j : (Probe.solo : NSA.Obj) := std PUnit.unit
    exact ⟨_, (lag_pi (fun i : Probe.solo => i) (by is_internal)
        (fun _ => A) (by legal) (by legal) hV).cheap j,
      (Ready.lag (hV.script_pi j hA)).trans (Film.Same.pi hA (hV.legal j hA) hU (e j))⟩
  Stock := s.Stock

abbrev low (s : Spool h) (t : Tune r.G r.L) [Sized h t] [Ready s t] : HX r.L r.sig :=
  (s.bill t).theater

end Spool
