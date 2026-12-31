module

public import OAI.NumberTheory.Langlands.BlochKato.Yield
public import OAI.NumberTheory.Langlands.BlochKato.Mirror
import OAI.NumberTheory.Langlands.BlochKato.InkAPI

/-!
# Inverting the stencil label

# Symmetry of yield laws

# Axis fresh

Companion of Engine.PayLaw.fresh, ordinary axes version.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {L : Type} {Y Z : ALab finiteKit}

namespace Stencil

lemma Narrow.check {f : Age G} (h : Narrow f) : Narrow f.check := by
  obtain ⟨a,b,e,g⟩ := h
  refine ⟨-b,-a,by rw [neg_sub_neg]; exact e,g.check.mono ?_⟩
  intro x hx
  exact ⟨neg_le.mp hx.2, le_neg.mpr hx.1⟩

lemma Aligned.check {f g : Age G} (h : Aligned f g) : Aligned f.check g.check := by
  rcases h with h | ⟨t,ht,rfl⟩
  · left; rw [← Age.check_inf, h, Age.check_zero]
  · exact .inr ⟨t,ht,Age.check_smul ..⟩


lemma Thickness.check {i f T} (h : Thickness (G := G) i f T) :
    Thickness (!i) f.check T := by
  intro z
  rw [Age.check_apply]
  cases i
  · simpa [← mul_assoc, (Age.u_pos z).ne'] using h z⁻¹
  · exact h z⁻¹

variable [Group L] {S : Stencil G L}

structure Reflects (S : Stencil G L) : Prop where
  inv (g : G) : S.label g⁻¹ = (S.label g)⁻¹
  same {a b} : S.same a⁻¹ b⁻¹ → S.same a b

lemma Slot.check {f} (h : S.Slot f) (r : Reflects S) : S.Slot f.check where
  nonneg := by simpa using Age.check_mono h.nonneg
  narrow := h.narrow.check
  coarse z w h1 h2 := by
    rw [Age.check_apply, Age.check_apply, h.coarse _ w⁻¹]
    · congr 1
      simp [Age.u, h1]
    · simp [h1]
    · simp [r.inv,h2]
  same z w hz hw := by
    rw [Age.check_apply] at hz hw
    apply r.same
    simpa [r.inv] using h.same _ _ (right_ne_zero_of_mul hz) (right_ne_zero_of_mul hw)

end Stencil

variable [Group L]

/-- Same pulse after axis swap. -/
def Pulse.reflect (p : Pulse G L Y Z) : Pulse G L Y Z :=
  ⟨p.age.check, fun l => p.read l⁻¹⟩


@[simp] lemma Pulse.age_reflect (p : Pulse G L Y Z) : p.reflect.age = p.age.check := rfl
@[simp] lemma Pulse.read_reflect (p : Pulse G L Y Z) (l) : p.reflect.read l = p.read l⁻¹ := rfl
@[simp] lemma Pulse.tone_reflect (p : Pulse G L Y Z) (l) : p.reflect.tone l = p.tone l⁻¹ := rfl

namespace Stencil

variable {S : Stencil G L} (B : Surface G) {ι : Type}

lemma Chord.reflect {Z : ι → ALab finiteKit} {p : (i : ι) → Pulse G L Y (Z i)}
    (h : S.Chord p) (r : Reflects S) : S.Chord (fun i => (p i).reflect) where
  slot i := (h.slot i).check r
  aligned i j := (h.aligned i j).check

variable [Fintype L]

lemma Reflects.flip_ink (r : Reflects S) (p : Pulse G L Y Z) :
    (S.ink B p).flip = S.ink B p.reflect := by
  funext a b
  apply B.extDiv
  · ext z
    have : (S.ink B p).flip.rel z = (S.ink B p.reflect).rel z := by
      simp only [Script.flip_rel, rel_ink, Pulse.age_reflect, Pulse.tone_reflect, Age.check_apply]
      rw [smul_smul, Prod.snd_inv, r.inv]
    exact congrFun (congrFun this a) b
  · simp [Script.flip]

lemma Reflects.flip_chord [Fintype ι] (r : Reflects S)
    {Z : ι → ALab finiteKit} (p : (i : ι) → Pulse G L Y (Z i)) :
    (S.chord B p).flip = S.chord B (fun i => (p i).reflect) := by
  funext a b
  rw [Script.flip, chord_apply, chord_apply, map_peak _ (map_sup _) (map_zero _)]
  exact congrArg peak (funext fun i => congrFun (congrFun (r.flip_ink B _) a) b)

end Stencil
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {Y Z : ALab finiteKit}
  {A C : Lab finiteKit}

namespace Remote

variable {X : Geo finiteKit} (R : Remote B X)

lemma unflip_positive {q} (h : R.flip.Positive Y q) : R.Positive Y (R.unflipRefs q)
  | false => h true
  | true => h false

lemma unflip_zero : R.unflipRefs (A := A) 0 = 0 := by funext i; cases i <;> rfl

lemma unflip_tens (q : R.flip.Refs A) (q' : R.flip.Refs C) :
    R.unflipRefs (R.flip.tens q q') = R.tens (R.unflipRefs q) (R.unflipRefs q') := by
  funext i; cases i <;> rfl

lemma unflip_push (q : R.flip.Refs A) (e : Gate A C) :
    R.unflipRefs (R.flip.push e q) = R.push e (R.unflipRefs q) := by
  funext i; cases i <;> rfl

lemma unflip_slice (q : R.flip.Refs A) (i) :
    R.unflipRefs (R.flip.slice i q) = R.slice (!i) (R.unflipRefs q) := by
  funext j; cases i <;> cases j <;> rfl

lemma unflip_bill (q : R.flip.Refs A) (i) :
    R.bill (!i) (R.unflipRefs q) = R.flip.bill i q := by cases i <;> rfl

end Remote

namespace Script

lemma Positive.flip {s : Script B.D Y.lab} (h : s.Positive Y) : s.flip.Positive Y where
  nonneg a b := by
    change 0 ≤ B.turn (s a b)
    simpa using B.turn.monotone (h.nonneg a b)
  invariant a b u := congrArg _ (h.invariant a b u)

lemma flip_product (s : Script B.D A) (t : Script B.D C) :
    (s.product t).flip = s.flip.product t.flip := by
  funext a b
  unfold flip product
  split_ifs <;> simp

end Script

namespace Engine

variable (E : Engine B)

lemma flip_pay_mk (s : Script B.D A) (q : E.remote.flip.Refs A) :
    E.flip.pay ⟨s,q⟩ = E.pay ⟨s.flip, E.remote.unflipRefs q⟩ := rfl

variable (hb : B.score.Sound)

include hb in
lemma flip_face (f : Age G) (A : Lab finiteKit) :
    E.flip.face f A = E.face f.check A := by
  simp only [face,B.score.I_self, hb.Q_check, Age.H_check, Age.V_check]
  rw [mul_comm (Age.H f)]
  rfl

include hb

lemma PayLaw.flip {E : Engine B} (h : E.PayLaw) : E.flip.PayLaw where
  pay_zero A := by
    change E.flip.pay ⟨0,0⟩ = 0
    rw [flip_pay_mk, Script.flip_zero, Remote.unflip_zero]
    exact h.pay_zero A
  push e _ hv := by
    erw [flip_pay_mk, flip_pay, Remote.unflip_push]
    exact h.push e hv.unflip
  pad hv C := by
    erw [flip_pay_mk, flip_pay, Remote.unflip_tens, Remote.unflip_zero, Script.flip_product, Script.flip_zero]
    exact h.pad hv.unflip C
  rig hs ps hr hq := by
    rw [flip_pay_mk, flip_pay_mk, Remote.unflip_zero]
    exact h.rig hs.flip ps.flip (by rw [Script.flip_relOnly,hr]) (E.remote.unflip_positive hq)
  axes hs ps hq := by
    rw [flip_pay_mk, flip_pay_mk, ← Script.flip_relOnly]
    exact h.axes hs.flip ps.flip (E.remote.unflip_positive hq)
  fresh {A m} hv C f hp hf ap t := by
    erw [flip_pay_mk, flip_pay, Remote.unflip_tens, Remote.unflip_zero, Script.flip_product,
      Script.flip_single, Surface.turn_rel, flip_face _ hb]
    refine h.fresh hv.unflip C (by simpa using Age.check_mono hp) hf.check ?_ t
    intro z hz
    rw [Age.check_apply] at hz
    change m.s.flip.rel z = 0
    rw [Script.flip_rel, ap _ (right_ne_zero_of_mul hz), smul_zero]
  kernel hs ps hr hc q := by
    erw [flip_pay_mk, flip_pay_mk, Remote.unflip_tens, Remote.unflip_zero]
    refine h.kernel hs.flip ps.flip (by rw [Script.flip_relOnly,hr]) ?_ _
    intro z c
    obtain ⟨y,hy⟩ := hc z⁻¹ c
    exact ⟨y,by simp [hy]⟩

variable {L : Type} [Group L] [Fintype L] {S : Stencil G L}
variable (r : S.Reflects)

include r

omit hb in
lemma flip_priceMask (p : Pulse G L Y Z) (q) :
    E.flip.priceMask S p q = E.priceMask S p.reflect (E.remote.unflipRefs q) := by
  unfold priceMask
  erw [flip_pay_mk, Remote.unflip_tens, Remote.unflip_zero, r.flip_ink]
  rfl

lemma YieldLaw.flip {E : Engine B} (h : E.YieldLaw S) : E.flip.YieldLaw S where
  toPayLaw := h.toPayLaw.flip hb
  assemble hp o _ hs q hq := by
    erw [flip_pay_mk, Remote.unflip_tens, Remote.unflip_zero, r.flip_chord]
    refine le_trans ?_ (h.assemble (hp.reflect r) (fun j => !o j) hs (E.remote.unflip_positive hq))
    exact (Finset.sum_congr rfl (fun j _ => by erw [flip_priceMask E r, Remote.unflip_slice])).le
  fee {_ _ p} hp i q hq := by
    erw [flip_priceMask E r, flip_priceMask E r, Remote.unflip_slice, Remote.unflip_zero,
      ← E.remote.unflip_bill]
    have eq : Surface.moment p.age (!i) = Surface.moment p.reflect.age (!!i) := by
      cases i <;> simp
    rw [eq]
    exact h.fee (p := p.reflect) (hp.check r) (!i) (E.remote.unflip_positive hq)
  diminish {_ _ p} hp o _ hf hl := by
    rw [flip_pay_mk, flip_pay_mk, Remote.unflip_zero, r.flip_ink, r.flip_ink,
      flip_face _ hb, flip_face _ hb]
    exact h.diminish (p := p.reflect) (hp.check r) (fun l => o _) (by simpa using Age.check_mono hf)
      (Age.check_mono hl)

end Engine
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

namespace Engine

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

structure AxisFresh (E : Engine B) : Prop where
  fresh {A : Lab finiteKit} {m : Act E.remote A} (h : m.Valid) (C : Lab finiteKit)
    (i : Bool) {p : Nat.Primes} (hp : p ∈ B.good) {x : Mask (B.m p)} (hx : 0 ≤ x)
    (apart : ∀ z, m.s.axis i p z = 0) (t : ℝ) :
    E.pay
      ⟨m.s.product (Script.single (B.axis i (B.prime p x)) (Tone.full C t)),
        E.remote.tens m.rig 0⟩ = E.pay m

lemma AxisFresh.flip {E : Engine B} (h : E.AxisFresh) : E.flip.AxisFresh where
  fresh {A m} hv C i _ hp _ hx ap t := by
    erw [flip_pay_mk, flip_pay, Remote.unflip_tens, Remote.unflip_zero,
      Script.flip_product, Script.flip_single, Surface.turn_axis]
    refine h.fresh hv.unflip C _ hp hx ?_ t
    intro z
    change m.s.flip.axis _ _ _ = 0
    simp [ap]

end Engine
end OAI.NumberTheory.Langlands.BlochKato
