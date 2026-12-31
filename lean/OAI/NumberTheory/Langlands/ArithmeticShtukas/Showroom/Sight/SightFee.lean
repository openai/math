module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows

/-! # Gap estimates on matching -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {I : Type} {B : Cloud} [B.Central] {U : UFrame I} [Blend]
open Display
variable {M J : Type} {V : UFrame M} {D : DiskChart} {S : Slots B D V} {a : Band D}
  {W : UFrame J} {A : Rig S a U}

namespace Sight

variable {T : Stage A.actor.op} {R : Stage B.op} {r : W.Reindex U}
  (q : Sight T R r)
  {d : ℝ} {X Y Z : A.actor.op.N}

open Filter Topology

lemma top (hd : 0 < d) (X : A.actor.op.N) :
    q.Matches hd (X := X) ⊤ (fun _ => ⊤) where
  on := (T.door.top hd _).on
  eq := (q.wash.top hd _).trans (q.frame.top _ _).symm

lemma bot (hd : 0 < d) (X : A.actor.op.N) :
    q.Matches hd (X := X) ⊥ (fun _ => ⊥) where
  on := (T.door.bot hd _).on
  eq := (q.wash.bot hd _).trans (q.frame.bot _ _).symm

lemma reps {hd : 0 < d} {u : T.Cut d X} (h : T.door.On hd u) :
    ∃ us, q.Matches hd u us :=
  let ⟨_,k⟩ := q.frame.onto (q.wash.wash hd u)
  ⟨_,h,k.symm⟩

variable {q} {hd : 0 < d}
  {u : T.Cut d X} {us : Via R r d X}
  {v : T.Cut d Y} {vs : Via R r d Y}

lemma Matches.size (hu : q.Matches hd u us) :
    Tendsto (fun j => rk (us j)) W.f (𝓝 (rk u)) := by
  rw [Sb.rk_eq,← q.wash.size hu.on,hu.eq]
  exact q.frame.length us

lemma Matches.gap_lim {t : T.Cut d X} {ts}
    (hu : q.Matches hd u us) (ht : q.Matches hd t ts) :
    ∃ x ≤ gap u t, Tendsto (fun j => gap (us j) (ts j)) W.f (𝓝 x) := by
  refine ⟨_, ?_, q.frame.gap_lim us ts⟩
  rw [← hu.eq,← ht.eq]
  exact q.wash.gap_le hu.on ht.on

variable {f : Mid A.actor.op X Y} {fs : ViaMid B r X Y}

lemma MatchesArrow.push_le (h : q.MatchesArrow d f fs) (hu : q.Matches hd u us) :
    q.frame.stitch (fun j => (R.edge d (fs j)).push (us j)) ≤
      q.wash.wash hd ((T.edge d f).push u) := by
  rw [q.toShuttle.push hd,← hu.eq]
  apply (((q.ends.arrow hd _).push (q.wash.pair hu.on.pair)).le
    (q.wash.pair ((T.arrow hd _).push hu.on.pair))).mp
  exact h.rel.push_le _

lemma MatchesArrow.fee (h : q.MatchesArrow d f fs) (hu : q.Matches hd u us)
    (hv : q.Matches hd v vs) :
    ∃ x ≤ gap ((T.edge d f).push u) v,
      Tendsto (fun j => gap ((R.edge d (fs j)).push (us j)) (vs j)) W.f (𝓝 x) := by
  refine ⟨_,?_, q.frame.gap_lim (fun j => (R.edge d (fs j)).push (us j)) vs⟩
  rw [← hv.eq]
  exact (gap_mono_left (h.push_le hu) _).trans
    (q.wash.gap_le ((T.arrow hd _).push hu.on.pair).on hv.on)

lemma Matches.cyl (hu : q.Matches hd u us) (Y : A.actor.op.N) :
    q.Matches hd ((port T.F hd).cyl Y u)
      (fun j => (port R.F hd).cyl (room B U (r j) Y) (us j)) where
  on := (T.door.cyl Y hu.on.pair).on
  eq := by
    have e : ((route B r).mul X Y).hom = aid _ := rfl
    erw [q.wash.cyl hu.on,e, AF.map_aid,Mor.aid_push, hu.eq]
    change (gadget q.ends.F hd).rectangle (q.frame.stitch us)
      (⊤ : q.ends.Cut d (route B r Y)) = _
    rw [← q.frame.top,← q.frame.rectangle]
    refine congrArg q.frame.stitch (funext fun j => ?_)
    change ((eval R.F d).map (aid _)).push _ = _
    rw [AF.map_aid, Mor.aid_push]
    rfl

lemma Matches.down_pull {c} (hu : q.Matches hd u us) (le : d ≤ c) :
    q.Matches (hd.trans_le le) ((down _ le).pull u) (fun j => (down _ le).pull (us j)) where
  on := hu.on.down_pull le
  eq := by rw [q.frame.down_pull,q.wash.down_pull hu.on,hu.eq]

lemma Matches.up_push {c} (hu : q.Matches hd u us) (le : d ≤ c) :
    q.Matches (hd.trans_le le) ((up _ le).push u) (fun j => (up _ le).push (us j)) where
  on := hu.on.up_push le
  eq := by rw [q.frame.up_push,q.wash.up_push hu.on,hu.eq]

end Sight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
