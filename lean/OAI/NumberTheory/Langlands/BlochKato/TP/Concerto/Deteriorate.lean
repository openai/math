module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Sounding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Fork

/-!
# Amplified deterioration
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

namespace Tactus

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C} {x y : ℕ}

/-- Uniform deterioration, an input to positive evaluation obtained
by working at probes across epochs. -/
structure Soft (P : Tactus C) : Prop extends P.Steady where
  theory : APICall
  legal_decline (b : Band) (x y) (a : P.Chart) (r : ℝ≥0) :
    ∀ᶠ k in atTop, ∀ f : C.Edge x y, P.Legal a f k → (C.atRate b).DeclineAt f r k

namespace Soft

variable (s : P.Soft)
include s

theorem decline (b) {f : C.Edge x y} (o : P.OK f) : (C.atRate b).Decline f := by
  obtain ⟨a,ha⟩ := s.chart o
  intro r
  filter_upwards [s.legal_decline b x y a r,ha] with k d h
  exact d f ⟨o,h⟩

variable {e : ℕ → C.Edge x y} {k : ℕ → ℕ}

/-- Decay estimate, uniform along a drive. -/
theorem decay (d : P.Drive e k) (b : Band) (r) :
    ∀ᶠ n in uf.f, ∀ u : C.Stream x, ∀ v : C.Stream y,
      u ∈ ((C.atRate b).tune x).ball r →
      v ∈ ((C.atRate b).tune y).ball r →
      C.Horizontal (e n) u v →
      C.costGear (e n) u v (k n) ≤ debit (k n) * 2 := by
  obtain ⟨a,ha⟩ := d.legal
  obtain ⟨i,hi⟩ := eventually_atTop.mp (s.legal_decline b x y a r)
  filter_upwards [ha,d.tendsto.eventually (eventually_ge_atTop i)] with n legal le
  intro u v hu hv h
  exact (s.theory (C.atRate b)).decay (fun j hj => hi j (le.trans hj) _ (s.legal_mono legal hj))
    hu hv h

end Soft
end Tactus

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}
variable {b : Band} {r : ℝ≥0} {f : C.Edge x y}

namespace Cascade.Flowing

variable {F : Cascade C T I}
variable (a : F.Flowing P)
variable {u : C.SongTrack T I x} {v : C.SongTrack T I y}

include a

/-- Gear at k+1 implies Gear at k. -/
lemma worsen (g : P.Steady) (d : P.Drive e k) (p : Probe k)
    (hu : u.Modest b r) (hv : v.Modest b r)
    (h : C.AtGear e (fun n => k n + 1) (u.read _).val (v.read _).val) :
    C.AtGear e k (u.read k).val (v.read _).val := by
  have pre := g.cover_probe b d p
  have post := g.cover_probe_succ b d p
  have high := a.high post.drive p.high (hu.quiet post.root) (hv.quiet post.leaf) h
  exact a.probe d p (hu.quiet pre.root) (hv.quiet pre.leaf)
    (a.read_down g post d (.of_forall fun _ => Nat.le_succ _) hu hv high)

end Cascade.Flowing

namespace Cascade.Flowing

variable {F : Cascade C T seats} (a : F.Flowing P)
include a

theorem cost_deteriorate (g : P.Steady) (d : P.Drive e k) (p : Probe k)
    (u : ℕ → C.Stream x) (v : ℕ → C.Stream y)
    (hu : ∀ᶠ n in uf.f, u n ∈ ((C.atRate b).tune x).ball r)
    (hv : ∀ᶠ n in uf.f, v n ∈ ((C.atRate b).tune y).ball r)
    (h : ∀ᶠ n in uf.f, (u n (k n+1), v n (C.lag (e n) (k n+1))) ∈ C.gear (e n) (k n+1)) :
    ∀ᶠ n in uf.f, C.costGear (e n) (u n) (v n) (k n) ≤ debit (k n) := by
  apply Fork.costGear T p g d
  intro m
  refine a.worsen g d p (m.modest u hu) (m.modest v hv) ((Track.atGear ..).mpr ?_)
  filter_upwards [atSlots T seats d.ok,atSlots T seats h] with s o pair
  exact g.stable o _ (m s) pair

theorem declineAt (g : P.Steady) (b : Band) (d : P.Drive e k) (p : Probe k) (r) :
    ∀ᶠ n in uf.f, (C.atRate b).DeclineAt (e n) r (k n) := by
  refine uf.eventually_forall.mpr fun u => Ultrafilter.eventually_imp.mpr fun hu =>
    uf.eventually_forall.mpr fun v => Ultrafilter.eventually_imp.mpr fun hv =>
    Ultrafilter.eventually_imp.mpr fun h => a.cost_deteriorate g d p u v hu hv h

/-- Deterioration, uniform in legal edges. -/
theorem declineAt_uniform (g : P.Steady) (b : Band) (p : Probe k) (x y) (chart) (r) :
    ∀ᶠ n in uf.f, ∀ f : C.Edge x y, P.Legal chart f (k n) → (C.atRate b).DeclineAt f r (k n) := by
  rcases isEmpty_or_nonempty (C.Edge x y) with _|_
  · exact .of_forall fun _ f => isEmptyElim f
  refine uf.eventually_forall.mpr fun e => Ultrafilter.eventually_imp.mpr fun h => ?_
  exact a.declineAt g b ⟨p.fine,Tactus.probe_reaches p,chart,h⟩ p r

theorem cost_beep (g : P.Steady) (o : P.OK f)
    {u v} (hu : u ∈ ((C.atRate b).tune x).ball r)
    (hv : v ∈ ((C.atRate b).tune y).ball r)
    (p : Probe k) (h : F.Beep f k u v) :
    ∀ᶠ n in uf.f, C.costGear f u v (k n) ≤ debit (k n) :=
  let c := g.covered b o p
  Fork.costGear T p g c.drive (fun _ => u) (fun _ => v)
    (fun m => a.probe c.drive p (blow_low m b hu c.root) (blow_low m b hv c.leaf) (h m))
