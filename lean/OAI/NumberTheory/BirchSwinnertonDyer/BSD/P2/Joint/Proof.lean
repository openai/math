module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Fragments

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ultra

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LiftTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Realize

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.UL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBounds


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Joint

open _root_.CategoryTheory CategoryTheory SharedCat Purify Lift


public theorem fragment (u : Factorial) (L : Menu) [Nonempty L.K]
    (p : Pole) (pos : 0 < p.width) :
    ∃ f : Fragment, f.cap = p ∧ f.Answers u L := by
  obtain ⟨t⟩ := tile_exists u L.pens L.geom
  have := L.arith
  have grid := Grid.fullGrid (fun i => (L.geom i).isFull) (Ops.assemble L.geom t)

  let S := L.stage u p.width pos _ grid
  have sh := t.sharp 1 (fun _ => one_pos)
  rw [Rectangle.factor_one, mul_one] at sh
  let comp : Witness := { C := t.C, V := (t.T.wire 1).square, sharp := sh }
  exact L.fragments_at _ _ _ _ grid comp rfl (S.finiteModels.realization S.pos) p rfl

end BSD.P2.Joint


noncomputable section

namespace BSD.P2.Joint

open _root_.CategoryTheory CategoryTheory SharedCat Filter Topology

abbrev Ticket := {s : PencilSlot // s.P.IsGeom}
abbrev Index := ℕ × Finset Ticket

lemma gather (s : Finset Ticket) :
    ∃ L : Menu, Nonempty L.K ∧ ∀ x ∈ s, x.val ∈ Set.range L.slot := by
  classical
  let line : Ticket :=
    ⟨⟨Pencil.line,Pencil.line_isGeom.coded,1,one_pos,0⟩, Pencil.line_isGeom⟩
  let S := insert line s
  let e := Fintype.equivFin S
  refine ⟨⟨_, ⟨fun i => (e.symm i).val.val, (Subtype.val_injective.comp
    Subtype.val_injective).comp e.symm.injective⟩, fun i => (e.symm i).val.prop⟩,
    ⟨e ⟨line, Finset.mem_insert_self ..⟩⟩, fun x hx => ?_⟩
  let z : S := ⟨x, Finset.mem_insert_of_mem hx⟩
  exact ⟨e z, congrArg (fun j : S => j.val.val) (e.symm_apply_apply z)⟩

variable {u : Factorial}

structure Net (u : Factorial) where
  f : Index → Fragment
  v : Ultrafilter Index
  [inc : CountablyIncomplete v]
  caps (p : Pole) : ∀ᶠ i in v, p ≤ (f i).cap
  answers (r) : ∀ᶠ i in v, (f i).Answers u r

attribute [instance] Net.inc


def topPole (n : ℕ) : Pole := (n:ℝ) • Pole.fence n

lemma cofinal_pos (n : ℕ) : 0 < (topPole (n+1)).width := by
  simp [topPole, Pole.fence]
  rw [show (n:ℝ) + 1 - (-1+ -(n:ℝ)) = 2*((n:ℝ)+1) by ring,
    posPart_eq_self.mpr (by positivity)]
  positivity

theorem exists_net (u : Factorial) (v : Ultrafilter Index)
    (h : (v : Filter Index) ≤ atTop ×ˢ atTop) : Nonempty (Net u) := by
  classical
  choose L ne hl using gather
  choose f hf hr using fun i : Index =>
    @fragment u (L i.2) (ne i.2) _ (cofinal_pos i.1)
  have fst : Tendsto (fun i : Index => i.1) v atTop := tendsto_fst.mono_left h
  have snd : Tendsto (fun i : Index => i.2) v atTop := tendsto_snd.mono_left h
  refine ⟨{
    f := f
    v := v
    inc := ⟨_, fst⟩
    caps p := ?_
    answers r := ?_
  }⟩
  · obtain ⟨B,hB⟩ := p.exists_boundedBy
    filter_upwards [fst.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop B))] with i hi
    have h : B < ((i.1 + 1 : ℕ) : ℝ) := hi.trans (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    rw [hf]
    exact (le_abs_self p).trans ((hB.le_fence h).trans
      (smul_le_smul_of_nonneg_right h.le (Pole.fence_nonneg _)))
  · have ev (x : Ticket) : ∀ᶠ i : Index in v, x.val ∈ Set.range (L i.2).slot := by
      filter_upwards [snd.eventually (eventually_ge_atTop {x})] with i hi
      exact hl _ x (hi (Finset.mem_singleton_self x))
    filter_upwards [eventually_all.mpr (fun j => ev ⟨r.slot j,r.geom j⟩)] with i hi
    exact fun p hp => (hr i p hp).sub hi

namespace Net

variable (n : Net u)

abbrev U := Ultra.std (fun i => (n.f i).C) n.v

def w (i) := (n.f i).W

lemma hw (p) : ∀ᶠ i in n.v, (n.w i).HasLengthsBelow 1 p :=
  (n.caps p).mono (fun i hi => (n.f i).lengths.mono hi)

lemma bounded : ∀ p, n.U.Bounded (fun i => (n.w i).obj p) :=
  Wire.bounded_ultra_of_local n.w n.hw

abbrev W := Wire.stdUL n.w n.bounded

lemma lengths : n.W.HasLengths 1 := Wire.lengths_ultra n.w n.bounded n.hw

instance : CountablyIncomplete n.U.u := n.inc

lemma size_len (p) :
    ∀ᶠ i in n.v, len ((n.W.obj p).rep i) = 1 * p.width⁺ :=
  (n.hw p).mono fun _ hi => hi _ le_rfl


attribute [local instance 2000] Preorder.smallCategory

def vSheet (i) := (n.f i).compare.V

lemma vSharp (i) : (n.vSheet i).IsSharp 1 := (n.f i).compare.sharp

lemma vBounded (D) : (Ultra.std _ n.v).Bounded (fun i => (n.vSheet i).obj D) :=
  Ultra.std_bounded (.of_forall fun i => ((n.vSharp i).lengths D).le)

lemma sharp : n.W.square.IsSharp 1 := by
  have : CountablyIncomplete (Ultra.std (fun i => (n.f i).compare.C) n.v).u := n.inc
  let c := PairSheet.convergesStd n.vSheet n.vBounded
  refine (c.sharp (r := 1) ?_ (.of_forall n.vSharp)).from_tables ?_
  · simp
  · intro D
    exact tendsto_nhds_unique_of_eventuallyEq (c.tables D)
      (Wire.ultra_square_table n.w n.bounded D)
      (((n.caps D.1).and (n.caps D.2)).mono fun i ⟨hi,hj⟩ =>
        ((n.f i).table hi hj).symm)

lemma depth (p d t) :
    (n.W.depth p d).level t =
      n.U.cut _ (fun i => ((n.w i).depth p d).level t) :=
  Wire.depth_ultra n.w n.U n.bounded
    ((n.hw p).mono fun _ hi => ⟨_, hi⟩) (n.lengths.below p) d t


lemma lift (p : Pole) (x : JetIndex) :
    ∃ s : Score (Subobject (n.W.obj p)), ∀ t,
      s.level t = n.U.cut _ (fun i => ((n.f i).j p x).level t) := by
  by_cases hx : x.1.P.IsGeom
  · let r : Menu :=
      ⟨Unit,⟨fun _ => x.1, fun _ _ _ => Subsingleton.elim ..⟩, fun _ => hx⟩
    let e : Term (Marker r.pens) := .atom (.jet () x.2)
    exact Score.exists_level_std (n.W.obj p) (fun i => (n.f i).j p x)
      (s := reference u r.pens r.a p.width e)
      (n.size_len p)
      (((n.answers r).and (n.caps p)).mono fun _ ⟨a,b⟩ => a p b e)
  · refine ⟨0, fun t => ?_⟩
    simp_rw [(n.f _).dummy _ _ hx, Score.level_zero]
    split
    · exact (n.U.cut_top _).symm
    · exact (n.U.cut_bot _).symm


def j (p x) := (n.lift p x).choose

lemma level (p x t) :
    (n.j p x).level t =
      n.U.cut _ (fun i => ((n.f i).j p x).level t) :=
  (n.lift p x).choose_spec t

lemma tracks (p x) :
    Score.Tracks (n.U.cutHom (n.W.obj p))
      (fun i => (n.f i).j p x) (n.j p x) :=
  .of_exact (n.level p x)

lemma bounds (p x) :
    0 ≤ n.j p x ∧ n.j p x ≤ Score.const x.1.a :=
  (n.tracks p x).bounds (a:=0) fun i => ⟨(n.f i).nonneg p x, (n.f i).upper p x⟩


lemma restricts : n.W.Restricts n.j where
  bounded p x := ⟨0,_, n.bounds p x⟩
  pull {p q} le x t := by
    rw [n.level, n.level]
    have e : n.W.incl le = n.U.arrow _ _ (fun i => (n.w i).incl le) := rfl
    rw [e]
    refine (n.U.cut_pull ..).symm.trans (n.U.cut_congr _ ?_)
    exact .of_forall fun i => (n.f i).restricts.pull le x t


lemma entropy {ι : Type} [Finite ι] (R : ι → Pole) :
    EntropyLaw (n.W.onRect n.j R) := by
  apply Wire.ultra_entropy n.w n.bounded (fun i => (n.f i).j)
  · rintro a (c|x) t
    · exact n.depth _ _ _
    · exact n.level _ _ _
  · exact (eventually_all.mpr fun a => n.caps (R a)).mono
      fun i => (n.f i).entropy R


lemma answer (r : Menu) (p) :
    r.Answered n.W p (n.j p) u := by
  have T (m) : Score.Tracks (n.U.cutHom (n.W.obj p))
      (fun i => r.flags (n.w i) p ((n.f i).j p) m)
      (r.flags n.W p (n.j p) m) := by
    cases m with
    | jet => exact n.tracks ..
    | pin d =>
      unfold Menu.flags
      by_cases h : d.IsPin
      · simp_rw [Wire.mark_pin _ _ _ _ h]
        exact .of_exact (n.depth p d)
      · simp_rw [Wire.mark_pin_of_neg _ _ _ _ (fun hh => h hh.1)]
        exact .zero
  intro e
  exact (Score.Tracks.eval T e).size_std (n.size_len p)
    (((n.answers r).and (n.caps p)).mono fun _ ⟨a,b⟩ => a p b e)


def joint : Joint u where
  C := n.U.UL
  W := n.W
  standard p := by rw [n.lengths, one_mul]
  admits := Pencil.IsGeom
  j := n.j
  restricts := n.restricts
  nonneg p x := (n.bounds p x).1
  upper p x := (n.bounds p x).2
  displays {ι} _ s h p e t := by
    let := Fintype.ofFinite ι
    exact (n.answer ⟨_,s,h⟩ p e t).trans (one_mul _).symm
  entropy := n.entropy

theorem full : n.joint.Full where
  geom _ := id
  sharp := n.sharp
  dummy p x hx := by
    change n.j p x = _
    refine Score.ext fun t => ?_
    rw [level]
    simp_rw [(n.f _).dummy _ _ hx, Score.level_zero]
    split
    · exact n.U.cut_top _
    · exact n.U.cut_bot _

end Net

public theorem realization (u : Factorial) : ∃ J : Joint u, J.Full := by
  classical
  obtain ⟨n⟩ := exists_net u _ (Ultrafilter.of_le _)
  exact ⟨n.joint,n.full⟩

end BSD.P2.Joint

end
end OAI.NumberTheory.BirchSwinnertonDyer
