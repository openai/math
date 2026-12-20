module

public import OAI.NumberTheory.BSD.C10.Reactor.Reactor
public import OAI.NumberTheory.BSD.C10.Project.Sound
import OAI.NumberTheory.BSD.Prob.Penalty.EndpointClosed
import OAI.NumberTheory.BSD.Cat.Scale

/-!
# Beam and horizontal models from a reactor

* Build a `Beam` (horizontal pressure) from coats.
* For a sound profile, a pressure test on regular penalties suffices
  to certify a closed horizontal model.
* The coats give the regularity test required by the reactor: finite degree there
  under every probe implies regular (on visible).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Carrier

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] {P : Carrier L M}
variable {π : P.Profile} {I : Idx} [Nonempty I] {E : L.Obj}

theorem Profile.Sound.horizontal (h : π.Sound) {x : QCol I}
    {U : Type*} [RankLat U] {i : (P.cube I E).Cut → U}
    (hi : Embed 1 i)
    {D : Degree U} (hD : D.Closed)
    (hw : ∀ t p, (∀ a ∈ p, (π.D I E).reg a) → D.pressure t (p.push i) = π.W I E x t p) :
    Horizontal (π.D I E) (π.W I E) x i D where
  embed := hi
  closed := hD
  pressure := hw
  agree a ha := by
    have eq (u) :
        capCost len D.pressure (i a) u u = π.F I E x a u u := by
      rw [Beam.F, capCost, capCost, ← hw _ _ (by simpa), Penalty.one_push, hi.len_eq, one_mul]
    have hr : D.reg (i a) := by
      obtain ⟨c,hc⟩ := h.finite I E x ha
      have bound : ↑(-c) ≤ D.extd (i a) := by
        apply hD.le_extd_iff_capCost.mpr
        intro u hu
        rw [neg_neg, eq]
        exact hc u hu
      exact (D.coe_le_extd.mp bound).1
    refine ⟨hr, neg_injective ?_⟩
    rw [QDegree.d_probe]
    exact tendsto_nhds_unique
      ((D.tendsto_capCost_diag hr (hD.regularUSC _ hr)).congr eq)
      (h.cap I E x ha)

namespace Reactor

variable {A : AC} [A.Tensor] {f : AddFun M A.G} [f.Monoidal]
variable (R : P.Reactor f)

/-- Read the horizontal pressure everywhere against the coats. -/
def beam : P.Beam where
  W I _ E x t p :=
    (R.coat I E x).D.pressure t (p.push f.cut)

variable [f.Exact] [f.Vol]

omit [M.Full] in
theorem beam_ok {x : QCol I} (hn : (R.coat I E x).Neutral) :
    PressureOK len (R.beam.W I E x) :=
  let h := (R.coat I E x).neutral_D.mpr hn
  let k := (R.coat I E x).D.pressureOK (fun a _ => h.nonpos a) h.top
  k.pullback f.cut (by simp) (by simp) (by simp) (by simp)
    zero_le_one (fun a => by simp) (fun t p => by rw [one_mul]; rfl)

variable (hb : π.toBeam = R.beam) (h : π.Sound)
include hb h

theorem beam_horizontal (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) :
    Horizontal (π.D I E) (π.W I E) x f.cut (R.coat I E x).D :=
  h.horizontal (f.embed _) (R.coat I E x).closed_D (fun t p _ => by rw [hb]; rfl)

theorem beam_regular : π.Regular where
  box I _ E := {
    closed := h.closed _ _
    top := h.d_top _ _
    horizontal := fun x => ⟨_,_,_,_, R.beam_horizontal hb h I E x⟩
    continuous := fun p hp => h.cont I E p (fun a ha => π.visible (hp a ha))
    scale := fun x t p hp _ hr => h.scale I E x t p (fun a ha => π.visible (hp a ha)) hr
  }
  regularUSC I _ E _ hX := h.usc I E hX
  nonpos I _ E := h.nonpos I E

theorem reg_of_coat {a} (hv : π.Visible I E a)
    (hr : ∀ x, (R.coat I E x).D.reg (f.cut a)) :
    (π.D I E).reg a := by
  refine (h.reg I E a).mpr ⟨hv, fun i => ?_⟩
  let x : QCol I := .e i
  refine ⟨-(R.coat I E x).D.d (f.cut a), fun u _ => ?_⟩
  rw [hb, beam, capCost]
  have hk := (R.coat I E x).D.capCost_le_neg (hr x) u u
  rw [capCost, f.len_cut] at hk
  simpa only [Penalty.one_push] using hk

end Reactor
end OAI.NumberTheory.BSD.C10.Carrier
