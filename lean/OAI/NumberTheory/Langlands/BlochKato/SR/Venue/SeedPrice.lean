module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Dipper
public import OAI.NumberTheory.Langlands.BlochKato.SR.Booked
public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
import OAI.NumberTheory.Langlands.BlochKato.Drop
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic

/-!
# Prefix coercivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}
  {i : T.I} {X : ALab finiteKit}

namespace Venue

abbrev bud (A : Venue T) (i) := A.sip (A.seed i) (T.rig i)

variable {A : Venue T}

lemma Good.veil (g : A.Good) (v : T.Vial i X) (l) :
    Tone.Veil X (T.tile i) (A.dose v l) where
  nonneg := (g.dose v l).nonneg
  add := (g.dose v l).trans
  cold x := by
    refine ⟨-v l x, ?_⟩
    unfold Venue.dose Tone.single
    exact ite_eq_left (show -v l x + v l x = 0 + v l 0 by simp)

namespace Booked

variable (h : A.Booked) (i : T.I)
include h

private theorem veiled :
    (T.E i).Veiled (T.Y i) (T.tile i) (A.bud i) 1 1 1 B.D.ℓ.val := by
  have g := h.toGood.dipper (A.seed i)
  refine ⟨zero_lt_one,zero_lt_one,g.valid (T.extend i (T.tile i).lab (T.rig i)), ?_, ?_, ?_⟩
  · obtain ⟨_,L,l⟩ := h.leased
    refine ⟨L,l.pos.le,?_, T.rig i, rfl, (l.grant false i).positive, (l.grant false i).shell⟩
    change _ * overhang B * L ≤ _
    linarith [l.small]
  · refine Eventually.of_forall fun z => ?_
    rw [bud,sip, Decal.rel _ _ _ () (fun _ ne => (ne rfl).elim)]
    change Tone.Veil _ _ (_ • 0)
    rw [smul_zero]
    exact .zero ..
  · intro o k p
    refine Eventually.of_forall fun z => ?_
    unfold bud sip
    by_cases hp : p = A.p
    · subst p; erw [Decal.at_axis _ _ g.outline]
      cases k
      · exact .zero ..
      · exact h.toGood.veil (A.seed i o) _
    · rw [Decal.away _ _ _ _ hp]
      exact .zero ..

private theorem reads :
    (T.E i).PrefixAxis B.D n m (T.tile i) (A.bud i) 1 1 1 := by
  obtain ⟨δ,d,hd,r⟩ := h.recovery
  let f (k : Bool) := if k then A.s.d else 0
  refine ⟨A.p,A.pair i,δ,fun _ => f,d.le,r i,
    fun _ => fun | false => le_rfl | true => A.s.dpos.le, fun _ => ?_, fun o k => ?_⟩
  · change 1 ≤ _ * (A.s.coin.avg f * _ * _)
    rw [ite_self, one_mul, ← h.prime, A.s.coin_avg f rfl]
    refine hd.trans (?_ : _ ≤ A.s.fill * A.s.d * δ * A.s.P)
    apply le_trans (mul_le_mul_of_nonneg_left A.s.le_force d.le)
    rw [← A.s.fill_force]
    exact le_of_eq (by ring)
  · refine Eventually.of_forall fun z y ne => ?_
    unfold bud sip
    erw [Decal.at_axis _ _ (h.toGood.dipper (A.seed i)).outline]
    cases k; · exact le_rfl
    let v := A.seed i o (T.mark i z)
    have vn : v y ≠ 0 := by cases o <;> exact ne
    change A.s.d ≤ A.dose _ _ _ _
    unfold Venue.dose Tone.single
    rw [ite_eq_right]; exact show 0 + v y ≠ 0 + v 0 by simpa

theorem bud_price [Engine.PrefixAPI] {x}
    (hx : x ∈ (T.plain i (T.rig i)).dom) :
    (T.plain i (T.rig i)).mix 1 1 x +
      ∑ o, A.s.force * A.probe o (A.seed i o) x 0 ≤ lon x := by
  have e : (T.E i).PrefixBound (T.Y i) (T.tile i) (A.bud i) 1 1 1 :=
    Engine.prefix_bound (h.positive i) (h.sound false i).toWorks (h.split_ok false i)
      (h.veiled i) (.inr (h.reads i))
  let D := (T.E i).obj (A.bud i)
  have hy (o) : x ⊗ₑ (0 : T.Ruler i) ∈ (D.side o).dom ∧
      D.side o (x ⊗ₑ (0 : T.Ruler i)) = (T.plain i (T.rig i)).side o x +
        A.s.force * A.probe o (A.seed i o) x 0 := by
    have w := ((h.sound false i).remote_only o).law
    obtain ⟨m,k⟩ := h.toGood.sip (A.seed i) (T.rig i) o (x := x)
      (by cases o; exact hx.1; exact hx.2) (w.zero_mem _)
    refine ⟨m,k.trans ?_⟩
    rw [show (T.cold i _).side o 0 = _ from w.zero _, add_zero]
  have b := e x ⟨(hy false).1, (hy true).1⟩
  rw [DegreePair.mix_one_one, one_mul] at b
  rw [DegreePair.mix_one_one, Fintype.sum_bool, add_comm (_ * _) (_ * _), add_add_add_comm]
  exact le_trans (add_le_add (hy false).2.ge (hy true).2.ge) b

end Booked
end Venue
end OAI.NumberTheory.Langlands.BlochKato.SR
