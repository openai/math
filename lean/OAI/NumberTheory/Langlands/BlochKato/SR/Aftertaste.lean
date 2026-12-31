module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Venue.Good.Runoff
public import OAI.NumberTheory.Langlands.BlochKato.SR.TwoShifts
import OAI.NumberTheory.Langlands.BlochKato.SR.Carry

/-!
# Metered deletion and passive insertion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

variable {Y Z : ALab finiteKit}

section
variable (j : Tack X.lab Y.lab Z.lab) (v : T.Vial i X) (V : T.Vial i Z)

/-- The extra response is additive and depends only on the second factor. -/
def Residue : Prop :=
  ∀ l, ∃ u : Y →+ T.tile i, ∀ z, V l z = v l (j.l z) + u (j.r z)

/-- No extra response. -/
def Silent : Prop :=
  ∀ l z, V l z = v l (j.l z)

variable {j v V}

lemma Silent.residue (h : Silent j v V) : Residue j v V :=
  fun l => ⟨0, fun z => (h l z).trans (add_zero _).symm⟩

end

variable {j : Tack X.lab Y.lab Z.lab} {v : T.Vial i X} {V : T.Vial i Z}
  {q : T.Rig i X} {Q : T.Rig i Z}

lemma Residue.pour (h : Residue j v V) (l) :
    ∃ u : Y →+ T.tile i, ∀ x y,
      V.pour l ((j.retain (T.tile i).lab).gate.symm (x,y)) = v.pour l x + u y := by
  obtain ⟨u,e⟩ := h l
  refine ⟨u,fun x y => ?_⟩
  change x.2 + V l (j.gate.symm (x.1,y)) = _
  rw [e, Tack.l,Tack.r,j.gate.apply_symm_apply, ← add_assoc]
  rfl

lemma Residue.agree (h : Residue j v V) (A : Venue T) (l) :
    Tone.pull (fun z => (j.retain (T.tile i).lab).gate.symm (z,(0:Y))) (A.dose V l) =
      A.dose v l := by
  obtain ⟨u,e⟩ := h.pour l
  change Tone.single (fun z => V.pour l ((j.retain (T.tile i).lab).gate.symm (z,(0:Y))))
    A.s.d = Tone.single (v.pour l) A.s.d
  exact congrArg (Tone.single · A.s.d) (funext fun z => (e z _).trans (by rw [map_zero,add_zero]))

lemma Residue.veil (h : Residue j v V) (A : Venue T) (l) :
    Tone.Veil Y (X.prod (T.tile i))
      (Tone.pull (j.retain (T.tile i).lab).swap.gate.symm (A.dose V l)) := by
  obtain ⟨u,e⟩ := h.pour l
  let f : (Y.prod (X.prod (T.tile i))) →+ T.tile i :=
    combine (fun z => v.pour l z.2 + u z.1)
      (fun a b => by
        change v.pour l (a.2+b.2)+u (a.1+b.1) = _
        rw [map_add,map_add,add_add_add_comm])
  have c := Tone.Chime.single f A.s.dpos.le
  convert (show Tone.Veil Y (X.prod (T.tile i)) (Tone.single f A.s.d) from
    ⟨⟨c.nonneg,c.trans⟩, fun y => ?_⟩) using 1
  · change Tone.single (A := (Y.prod (X.prod (T.tile i))).lab)
       (fun z => V.pour l ((j.retain (T.tile i).lab).gate.symm (z.2,z.1)))
      A.s.d = Tone.single f A.s.d
    exact congrArg (Tone.single · A.s.d) (funext fun z => e z.2 z.1)
  · obtain ⟨x,hx⟩ := v.onto l (-u y)
    refine ⟨x, ite_eq_left ?_⟩
    change v.pour l x + u y = f 0
    rw [hx,neg_add_cancel,map_zero]

namespace Venue.Good
variable {A : Venue T} (h : A.Good) (o : Bool)
include h

theorem silent_gauge (s : Silent j v V) (x y r) :
    A.gauge o V (j.merge x y) r = A.gauge o v x r := by
  let k := j.retain (T.tile i).lab
  have e : A.dose V = fun l => k.carry (A.dose v l) := by
    funext l
    rw [k.carry_proj (h.dose v l).good (h.dose v l).nonneg]
    change Tone.single (V.pour l) A.s.d = Tone.single (fun z => v.pour l (k.l z)) A.s.d
    exact congrArg (Tone.single · A.s.d) (funext fun z => congrArg (z.2 + ·) (s l z.1))
  rw [gauge,gauge,probe,probe,e, ← Tack.retain_merge,
    h.axis_carry k o (fun l => (h.dose v l).good)]


variable (p : T.Primed i) (g : QuietOn j q Q)
  {x} (hx : x ∈ ((T.plain i Q).side o).dom)
include p g hx

theorem residue_gauge (s : Residue j v V) (r) :
    A.s.d * A.s.P * (A.gauge o V x r - A.gauge o v (j.trim x) r) ≤
      (T.plain i q).side o (j.trim x) - (T.plain i Q).side o x := by
  have : Split (T.E i).X := h.split i
  have m := (h.toRunning.quiet_trim (Y := Y) o g hx).1
  have z := (h.toRunning.rule_cold o p r).1
  obtain ⟨a,b⟩ := h.toRunning.plain_tens Q o hx z
  have c := (h.toRunning.plain_tens q o m z).2
  have e := h.axis_trim (Y := Y) (X := X.prod (T.tile i)) (Z := Z.prod (T.tile i))
    o (g.retain _) _ _ (fun l => (h.dose V l).good) (s.veil A) (s.agree A) a
  rw [Tack.retain_trim,b,c] at e
  unfold gauge probe
  rw [← sub_div,mul_comm A.s.d,mul_assoc,mul_div_cancel₀ _ A.s.dpos.ne']
  linear_combination e


theorem residue_shifted {v : ℕ → T.Vial i X} {V : ℕ → T.Vial i Z}
    (s : ∀ k, Residue j (v k) (V k)) (d) :
    (T.plain i Q).side o x + A.shifted o V x d ≤
      (T.plain i q).side o (j.trim x) + A.shifted o v (j.trim x) d := by
  rw [← sub_le_iff_le_add, add_sub_assoc, ← le_sub_iff_add_le', shifted, shifted,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, add_sub_add_right_eq_sub]
  exact A.s.share (fun k => A.s.dilute (h.residue_gauge o p g hx (s k) _)
    (sub_nonneg.mpr (h.toRunning.quiet_trim (Y := Y) o g hx).2))

end Venue.Good
end OAI.NumberTheory.Langlands.BlochKato.SR
