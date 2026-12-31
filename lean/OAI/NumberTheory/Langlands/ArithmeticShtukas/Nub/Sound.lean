module

public import OAI.NumberTheory.Langlands.Cyc.Point
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Restore
public import OAI.NumberTheory.Langlands.UFrame.Branch

/-!
# Moving one high-packet coordinate

Geography throughout the horizontal arc and vertical trajectories.
We use coordinates

* `k`: high-packet lags, ignoring one packet `y`,
* `z`: the new point on the `y` disk.

`Sound` is used to construct Hall witnesses: a mission-angle
family of such coordinates with the other lags escaping
and then `z` chosen residually. Also assume its depth tends
to infinity, easing the climate argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub

open Filter
variable {p : ℕ} [Fact p.Prime] {I J : Type} {I' : Type}

/-- Disk arguments, varying one packet. -/
def points [DecidableEq J] (y : J) (k : J → ℤ) (z : Cyc.Pt p) : J → Cyc.K p :=
  Function.update (fun j => Cyc.base p (k j)) y z.val

structure Sound (U : UFrame I) (y : J) (k : I → J → ℤ) (z : I → Cyc.Pt p) : Prop where
  escape : Pulse.PartialEscape U k y
  picks (P : (J → ℤ) → Cyc.Pt p → Prop) :
    (∀ k, ∀ᶠ z in residual (Cyc.Pt p), P k z) → ∀ᶠ i in U.f, P (k i) (z i)
  deep : Tendsto (fun i => Cyc.v (z i).val) U.f atTop

variable {U : UFrame I} {y : J} {k : I → J → ℤ} {z : I → Cyc.Pt p}

lemma Sound.after_k (h : Sound U y k z) (P : (J → ℤ) → Cyc.Pt p → Prop)
    (hp : ∀ᶠ i in U.f, ∀ᶠ z in residual (Cyc.Pt p), P (k i) z) :
    ∀ᶠ i in U.f, P (k i) (z i) := by
  let A k := ∀ᶠ z in residual (Cyc.Pt p), P k z
  have H : ∀ᶠ i in U.f, A (k i) → P (k i) (z i) := by
    refine h.picks (fun k z => A k → P k z) fun k => ?_
    by_cases hk : A k
    · exact (show ∀ᶠ z in _, P k z from hk).mono (fun _ hz _ => hz)
    · exact .of_forall (fun _ ha => (hk ha).elim)
  filter_upwards [hp,H] with _ ha hh using hh ha

lemma Sound.reindex (h : Sound U y k z) {V : UFrame I'} {f : I' → I} (hf : Tendsto f V.f U.f) :
    Sound V y (k ∘ f) (z ∘ f) where
  escape := ⟨fun j hj => (h.escape.high j hj).comp hf,
    fun j j' hj hj' hne => (h.escape.sep j j' hj hj' hne).comp hf⟩
  picks P hP := hf.eventually (h.picks P hP)
  deep := h.deep.comp hf

lemma Sound.of_branch {B : Type} {V : UFrame B} (b : V.Branch U)
    (h : ∀ᶠ i in V.f, Sound (b.over i) y k z) :
    Sound U y k z where
  escape :=
    ⟨fun j hj => b.limits (h.mono fun _ hi => hi.escape.high j hj),
      fun j j' hj hj' hne => b.limits (h.mono fun _ hi => hi.escape.sep j j' hj hj' hne)⟩
  picks P hp := b.eventually_iff.mpr (h.mono fun _ hi => hi.picks P hp)
  deep := b.limits (h.mono fun _ hi => hi.deep)

/-- Lag distribution. -/
def kFrame (U : UFrame I) (k : I → J → ℤ) : UFrame (J → ℤ) :=
  ⟨U.ultra.map k⟩

lemma Sound.curry (h : Sound U y k z) :
    Tendsto (fun i => (k i,z i)) U.f ((kFrame U k).f.curry (residual (Cyc.Pt p))) :=
  fun s hs => h.after_k (fun l z => (l,z) ∈ s) hs

lemma Sound.escape_k (h : Sound U y k z) :
    Pulse.PartialEscape (kFrame U k) id y where
  high j hj := tendsto_map'_iff.mpr (h.escape.high j hj)
  sep j j' hj hj' hne := tendsto_map'_iff.mpr (h.escape.sep j j' hj hj' hne)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub

